"""Module scheduler: build every module needed by $ROOT, in dependency order.
python3 build_dag.py [JOBS]   env ROOT = root module      env FCG = source root (holds FourColorGeometry/, Lean632/; default: current dir)
LEAN_PATH mode (no lakefile): set LEAN_PATH to the dirs holding Mathlib, the FourColor port and their deps' .olean files
(build.sh sets these up); LEAN = lean binary or wrapper (default `lean` on PATH, or LEAN_BIN dir).
Without LEAN_PATH it runs `lake env lean` (needs a lakefile in the source root).
Our oleans go to $FCG/.lake/build/lib/lean (prepended to LEAN_PATH). Module-level DAG scheduler: a module starts when all its
imports are built; JOBS at once, biggest-cost modules first among the ready ones. Resumable: a module is skipped when its
.olean is newer than its .lean. Stops at the first failure (error, nonzero rc, or sorryAx in a printed axiom list).
Log: build.log (time, module, rc, secs, peak GB, printed axioms; progress with % of source bytes and ETA).
"""
import sys, os, re, shutil, subprocess, time, resource, platform, threading, heapq
FCG = os.path.abspath(os.environ.get('FCG', '.')); B = f'{FCG}/.lake/build/lib/lean'
JOBS = int(sys.argv[1]) if len(sys.argv) > 1 else 4
for d in [os.environ.get('LEAN_BIN', ''), os.path.expanduser('~/.elan/bin')]:
    if d and os.path.isdir(d): os.environ['PATH'] = d + ':' + os.environ['PATH']
LP = os.environ.get('LEAN_PATH'); LEANX = os.environ.get('LEAN', 'lean')
if LP: CMD = [LEANX]; os.environ['LEAN_PATH'] = B + ':' + LP
else: CMD = ['lake', 'env', 'lean']
if not shutil.which(CMD[0]): sys.exit(f'{CMD[0]} not found: set LEAN_BIN (dir of lake/lean) or LEAN')
LOG = open(os.environ.get('BUILD_LOG', f'{FCG}/build.log'), 'a'); lk = threading.Lock(); FAILED = []
KB = 1 if platform.system() == 'Darwin' else 1024
def log(s):
    with lk: LOG.write(time.strftime('%H:%M:%S ') + s + '\n'); LOG.flush(); print(s, flush=True)
def src(m): return f'{FCG}/' + m.replace('.', '/') + '.lean'
def ole(m): return f'{B}/' + m.replace('.', '/') + '.olean'
OWN = tuple(os.environ.get('OWN', 'FourColorGeometry. Lean632. F7Link. F7Even.').split())
deps, seen, st = {}, set(), [os.environ.get('ROOT', 'FourColorGeometry.Fan3N.F3All')]
while st:
    m = st.pop()
    if m in seen: continue
    seen.add(m); ds = []
    for l in open(src(m)):
        mm = re.match(r'\s*import\s+(\S+)', l)
        if mm and mm.group(1).startswith(OWN): ds.append(mm.group(1))
    deps[m] = ds; st += ds
size = {m: os.path.getsize(src(m)) for m in deps}
rdeps = {m: [] for m in deps}
for m, ds in deps.items():
    for d in ds: rdeps[d].append(m)
cost = {}                                         # critical-path cost (source bytes + 20 KB per module) for priority
for m in sorted(deps, key=lambda m: -len(m)): pass
def cp(m):
    if m in cost: return cost[m]
    cost[m] = 0; c = size[m] + 20000 + max((cp(r) for r in rdeps[m]), default=0); cost[m] = c; return c
sys.setrecursionlimit(100000)
for m in deps: cp(m)
def fresh(m): return os.path.exists(ole(m)) and os.path.getmtime(ole(m)) >= os.path.getmtime(src(m))
TOT = sum(size.values()); done_b = [0]; t0 = time.time(); ndone = [0]
def comp(m):
    os.makedirs(os.path.dirname(ole(m)), exist_ok=True); t = time.time()
    p = subprocess.Popen(CMD + ['-o', ole(m)] + (['-i', ole(m)[:-6] + '.ilean'] if os.environ.get('ILEAN') == '1' else []) + [os.path.relpath(src(m), FCG)],
                         cwd=FCG, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out, _ = p.communicate(); peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * KB / 1e9
    ax = re.findall(r"depends on axioms: \[[^\]]*\]", out)
    bad = p.returncode != 0 or any('sorryAx' in a for a in ax) or re.search(r'\berror\b', out) is not None
    log(f"{m} rc {p.returncode} {round(time.time() - t, 1)} s peak<= {peak:.1f} GB {' '.join(ax)[:200]}" + (f" | {out[-800:]}" if bad else ''))
    if bad:
        try: os.remove(ole(m))
        except OSError: pass
    return not bad
def main():
    log(f'start JOBS {JOBS} FCG {FCG} modules {len(deps)} source {TOT/1e6:.0f} MB')
    left = {m: len(deps[m]) for m in deps}; ready = []; running = [0]; cv = threading.Condition()
    for m in deps:
        if left[m] == 0: heapq.heappush(ready, (-cost[m], m))
    def finish(m, ok):
        with cv:
            running[0] -= 1
            if not ok: FAILED.append(m)
            else:
                ndone[0] += 1; done_b[0] += size[m]
                for r in rdeps[m]:
                    left[r] -= 1
                    if left[r] == 0: heapq.heappush(ready, (-cost[r], r))
                if ndone[0] % 200 == 0:
                    el = time.time() - t0; f = done_b[0] / TOT
                    log(f'progress {ndone[0]}/{len(deps)} modules, {100*f:.1f}% of source bytes, elapsed {el/3600:.2f} h' + (f', ETA {el*(1-f)/max(f,1e-9)/3600:.1f} h (rough; skipped modules count as done)' if f > 0.02 else ''))
            cv.notify_all()
    def work(m):
        ok = True if fresh(m) else comp(m)
        finish(m, ok)
    # HEAVY (regex, e.g. 'KF$'): modules that need most of the RAM run alone (H6OKF peaks ~12.6 GB)
    heavy = re.compile(os.environ['HEAVY']) if os.environ.get('HEAVY') else None
    hv = [False]
    def pick():  # index in `ready` of the next module to start, or None
        if not ready or running[0] >= JOBS or hv[0]: return None
        order = sorted(range(len(ready)), key=lambda i: ready[i])
        for i in order:
            if not (heavy and heavy.search(ready[i][1])): return i
            if running[0] == 0: return i
        return None
    def blocked(): return pick() is None
    def work2(m, h):
        try: work(m)
        finally:
            if h:
                with cv: hv[0] = False; cv.notify_all()
    while True:
        with cv:
            while not FAILED and blocked() and (ready or running[0]): cv.wait()
            if FAILED or (not ready and not running[0]): break
            i = pick(); _, m = ready[i]; ready[i] = ready[-1]; ready.pop(); heapq.heapify(ready); running[0] += 1
            h = bool(heavy and heavy.search(m))
            if h: hv[0] = True
        threading.Thread(target=work2, args=(m, h)).start()
    with cv:
        while running[0]: cv.wait()
    if FAILED: log(f'STOPPED at failure: {FAILED}')
    else: log(f'ALL DONE {ndone[0]} modules in {(time.time()-t0)/3600:.2f} h')
main()
