"""Block-count weights for a piece, solved with HiGHS.

Usage: python3 hs_weights.py LP RING NS OUT

LP is the linear program written by generators/lpgen/WriteLP.lean: integer weights w (one per trace
code in U) with G w >= h, where the orbit rows (h = 0) say every balanced chromogram has a non-negative
weighted sum, and the class rows (h = 1 for contract traces, else 0) bound each color class.

1. Solve with HiGHS (SciPy's linprog, interior point + crossover) the LP  max h.y  s.t.  G^T y = 0,
   0 <= y <= 1.
   Its optimum is 0 exactly when some w has G w >= h, and the row duals of an optimal vertex are such
   a w, as rationals with small denominators.
2. Round:  for L = 1, 2, ..., try w = round(L * w_float)  and check  G w >= h  exactly in integer
   arithmetic.  Any integer solution is a valid certificate (the class bound h = 1 scales with L).
3. Write PieceW<NS>.lean in the packed format of FourColor.Count (one natural number).

Nothing here is trusted: the Lean kernel re-checks every weight when the piece modules are built.
Another machine or SciPy version may write a different (equally valid) weight file: an LP can have many optimal solutions.
Needs numpy and scipy only (SciPy ships HiGHS).
"""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

sys.set_int_max_str_digits(0)   # the packed weights are one very long natural number


def read_lp(path):
    with open(path) as f:
        nvar, nrow, _ = map(int, f.readline().split())
        ptr, idx, val, h, codes = (np.array(f.readline().split(), dtype=np.int64) for _ in range(5))
    assert len(ptr) == nrow + 1 and len(h) == nrow and len(codes) == nvar
    return nvar, nrow, ptr, idx, val, h, codes


def solve(nvar, nrow, ptr, idx, val, h):
    """Weights from the dual of   max h.y  s.t.  G^T y = 0,  0 <= y <= 1.

    By LP duality its optimum is   min sum(s)  s.t.  G w + s >= h,  s >= 0  (w free), so when the optimum
    is 0, the duals w of the equality rows satisfy G w >= h."""
    G = csr_matrix((val.astype(float), idx, ptr), shape=(nrow, nvar))
    res = linprog(-h.astype(float), A_eq=G.T.tocsr(), b_eq=np.zeros(nvar), bounds=(0, 1), method="highs-ipm")
    if res.status != 0 or res.fun < -1e-9:
        sys.exit(f"no certificate: HiGHS status {res.status} ({res.message}), optimum {-res.fun}")
    return res.eqlin.marginals


def exact_ok(w, row, idx, val, h):
    """G w >= h, in exact int64 arithmetic (|w| < 2^40 and entries +-1, so no overflow)."""
    assert np.abs(w).max() < 2 ** 40
    act = np.zeros(len(h), np.int64)
    np.add.at(act, row, val * w[idx])
    return bool(np.all(act >= h))


def round_exact(wf, row, idx, val, h, lmax=1000):
    """Smallest L such that round(L * wf) (or its negative: dual sign conventions vary) passes exactly."""
    for L in range(1, lmax + 1):
        for w in (np.rint(L * wf).astype(np.int64), np.rint(-L * wf).astype(np.int64)):
            if exact_ok(w, row, idx, val, h):
                return L, w
    sys.exit(f"no exact integer solution for L <= {lmax}")


def write_w(path, ns, ring, codes, w):
    ents = sorted((int(c), int(x)) for c, x in zip(codes, w) if x != 0)
    cb = 2 * ring
    ab = max(abs(x) for _, x in ents).bit_length() + 1
    eb = cb + 1 + ab
    packed = 0
    for c, x in reversed(ents):
        packed = (packed << eb) | c | (int(x < 0) << cb) | (abs(x) << (cb + 1))
    with open(path, "w") as f:
        f.write(f"""import FourColor.Count.Check

/-! Block-count certificate weights of piece {ns} (ring {ring}), in the Lean trace frame: {len(ents)} non-zero
weights, computed with the HiGHS LP solver via SciPy (untrusted; the kernel checks them), packed
into one natural number, {eb} bits per entry (code {cb} bits base 4 first color least significant, sign,
absolute value). -/

namespace FourColor
namespace Count
namespace {ns}

def wcount : ℕ := {len(ents)}

def wbits : ℕ := {eb}

def wpacked : ℕ := {packed}

end {ns}
end Count
end FourColor
""")
    return len(ents), eb


def main():
    lp_path, ring, ns, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    nvar, nrow, ptr, idx, val, h, codes = read_lp(lp_path)
    row = np.repeat(np.arange(nrow), np.diff(ptr))             # row of each matrix entry
    wf = solve(nvar, nrow, ptr, idx, val, h)
    L, w = round_exact(wf, row, idx, val, h)
    nz, eb = write_w(out, ns, ring, codes, w)
    print(f"{lp_path}: {nvar} weights, {nrow} rows; exact at L = {L}; {nz} non-zero, max |w| {np.abs(w).max()}, {eb} bits/entry")


if __name__ == "__main__":
    main()
