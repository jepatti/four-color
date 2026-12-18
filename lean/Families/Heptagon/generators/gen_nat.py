"""Generate a Lean proof that two program fragments give pointed-isomorphic maps.
  N1, N2: on top of ANY map whose ring is  a0 :: (mid ++ [b2, b1, b0])  (found automatically);
  Fin:    on top of the base map cpmap0 (ring [false, true]).
Symbolic model: a ring list of named darts; each step acts on it exactly as the Lean lemmas yM_* / hM_*
(Shape/FarYY, Shape/StepH) say. The dart bijection is forced by the two final ring lists and propagated along
edge and node; the script stops if it is not consistent. Programs are lists as written (outermost first), with
signed rotations; two rotations in a row are merged.
Usage: python3 gen_nat.py NAME > FourColorGeometry/Shape/NAME.lean   (NAME in N1, N2, Fin)
Not trusted: the Lean kernel checks the emitted file."""
import sys
MID='MID'
def new(L,k): return ('new',L,k)
def old(n): return ('old',n)
class Side:
    def __init__(s,tag,ops,front,back,mid=True):
        s.tag=tag; s.d=0; s.ring=[old(a) for a in front]+([MID] if mid else [])+[old(b) for b in back]
        s.base=list(s.ring); s.stages=[]; s.final=None
        seq=[]; r_=None             # (rotation or None, kind); merge rotations
        for op in reversed(ops):
            if isinstance(op,int): r_=(r_ or 0)+op
            else: seq.append((r_,op)); r_=None
        fin=r_; fin_k=r_
        for (k,kind) in seq:
            pre=list(s.ring)
            cut,amt=s.rot(k) if k is not None else (None,None)
            st=dict(kind=kind,pre=pre,cut=cut,amt=amt,ring=list(s.ring),d0=s.d,det={})
            d=s.d; r=s.ring
            if kind=='Y':
                m1=r[0]; assert m1!=MID
                s.ring=[new(d+1,'Xe'),new(d+2,'X')]+r[1:]
                st['det']={new(d+1,'X'):(new(d+2,'Xe'),'yM_node_X'), new(d+2,'Xe'):(m1,'yM_node_Xe'), m1:(new(d+1,'X'),'yM_node_m')}
                s.d+=2
            else:
                m1,m2=r[0],r[1]; assert MID not in (m1,m2)
                s.ring=[new(d+1,'Xe'),new(d+3,'X')]+r[2:]
                st['det']={new(d+2,'X'):(new(d+3,'Xe'),'hM_node_X'), new(d+3,'Xe'):(m2,'hM_node_Xe'), m2:(new(d+2,'X'),'hM_node_m2'),
                           new(d+2,'Xe'):(m1,'hM_node_yXe'), new(d+1,'X'):(new(d+2,'Xe'),'hM_node_yX'), m1:(new(d+1,'X'),'hM_node_m1')}
                s.d+=3
            st['d1']=s.d; st['post']=list(s.ring); s.stages.append(st)
        if fin is not None:
            pre=list(s.ring); cut,amt=s.rot(fin_k); s.final=dict(pre=pre,cut=cut,amt=amt,ring=list(s.ring),d=s.d)
        s.fring=list(s.ring)
    def rot(s,k):
        r=s.ring; n=len(r)
        if MID not in r:
            cut=k%n; assert cut!=0; s.ring=r[cut:]+r[:cut]; return cut,str(cut)
        im=r.index(MID)
        if k>=0:
            assert 0<k<=im, 'need more front names'; cut=k; amt=str(k)
        else:
            cut=n+k; assert cut>im, 'need more back names'; amt='n' if cut-1==0 else 'n + %d'%(cut-1)
        s.ring=r[cut:]+r[:cut]; return cut,amt
    def node(s,t):
        """returns (list of (stage index, 'off'|lemma, term)), value) for the node of t in the final map"""
        chain=[]
        for i in range(len(s.stages)-1,-1,-1):
            st=s.stages[i]
            if t in st['det']: v,lem=st['det'][t]; chain.append((i,lem,t)); return chain,v
            if t[0]=='new' and t[1]>st['d0']: raise ValueError('on ring new %r'%(t,))
            if t in st['ring']: raise ValueError('on ring %r'%(t,))
            chain.append((i,'off',t))
        return chain,('nodeold',t[1])
def pt(t,d):
    if t[0]=='new': w=d-t[1]; core='EcpDart.'+t[2]
    elif t[0]=='old': w=d; core=t[1]
    else: w=d; core='(G.node %s)'%t[1]
    return core if w==0 else '('+'EcpDart.icp ('*(w-1)+'EcpDart.icp '+core+')'*w
def pmid(d): return 'mid' if d==0 else '('+'List.map EcpDart.icp ('*(d-1)+'List.map EcpDart.icp mid'+')'*d
def plist(items,d):
    if MID not in items: return '['+', '.join(pt(t,d) for t in items)+']'
    i=items.index(MID); pre=''.join(pt(t,d)+' :: ' for t in items[:i]); suf=items[i+1:]
    body=pmid(d) if not suf else '('+pmid(d)+' ++ ['+', '.join(pt(t,d) for t in suf)+'])'
    return pre+body
BASE='D'
def ty(d): return BASE if d==0 else '('+'EcpDart ('*(d-1)+'EcpDart '+BASE+')'*d
def gen(name,opsA,opsB,nf,nb,mid=True):
    global BASE; BASE='D' if mid else 'Bool'
    front=['a%d'%i for i in range(nf)]; back=['b%d'%i for i in range(nb-1,-1,-1)]
    if not mid: front,back=['false','true'],[]
    names=front+back
    A=Side('A',opsA,front,back,mid); Bs=Side('B',opsB,front,back,mid); D=A.d; assert D==Bs.d
    assert len(A.fring)==len(Bs.fring)
    # bijection
    e={}
    for u,v in zip(A.fring,Bs.fring):
        if mid and (u==MID or u[0]=='old'): assert u==v,(u,v)
        elif mid: assert v[0]=='new'; e[u]=v
        else: e[u]=v
    news=[new(L,k) for L in range(1,D+1) for k in ('X','Xe')]
    par=lambda t:new(t[1],'Xe' if t[2]=='X' else 'X') if t[0]=='new' else old('true' if t[1]=='false' else 'false')
    alld=news+([] if mid else [old(a) for a in names])
    def table(S):
        tb={}
        for t in news+[old(a) for a in names]:
            if t in S.fring: continue
            try: tb[t]=S.node(t)
            except ValueError: assert False,('no node',S.tag,t)
        return tb
    tA,tB=table(A),table(Bs)
    if mid: assert {t for t in tA if t[0]=='old'}=={t for t in tB if t[0]=='old'}
    E=(lambda t:t if t[0]=='old' else e.get(t)) if mid else (lambda t:e.get(t))
    fixedold=lambda t: mid and t[0]=='old'
    ch=True
    while ch:
        ch=False
        for u in list(e):
            if par(u) not in e: e[par(u)]=par(e[u]); ch=True
        for u,(c,v) in tA.items():
            if E(u) is not None and E(u) in tB:
                w=tB[E(u)][1]
                if v[0]!='nodeold' and not fixedold(v) and v not in e: e[v]=w; ch=True
        inv={v:k for k,v in e.items()}
        for u2,(c,w) in tB.items():               # backwards
            u=u2 if fixedold(u2) else inv.get(u2)
            if u is not None and u in tA and w[0]!='nodeold' and not fixedold(w) and w not in inv:
                v=tA[u][1]
                if not fixedold(v): e[v]=w; ch=True; inv[w]=v
    assert len(e)==len(alld) and len(set(e.values()))==len(alld),(len(e))
    for u in alld: assert e[par(u)]==par(e[u])
    for u,(c,v) in tA.items():
        assert E(u) in tB and tB[E(u)][1]==(E(v) if v[0]!='nodeold' else v),('node clash',u)
    inv={v:k for k,v in e.items()}
    # ---------- emit
    o=[]; P=o.append; T=ty(D); ML='mid.length' if mid else '0'; MV=' {mid : List D}' if mid else ''
    P('import FourColorGeometry.Shape.MkSteps\n')
    P('/-! # %s: two program fragments give pointed-isomorphic maps on top of any map\n'%name)
    P('Generated by `generators/gen_nat.py` (the generator only proposes; this file is the proof).')
    P('Side A, as written: `%s`. Side B: `%s`. Rotations are signed in this comment; in the statements a rotation'%(opsA,opsB))
    P('by `-k` on a ring of length `L` is the rotation by `L - k`, written with `n = mid.length`.')
    P('The ring of the base map is `%s`. -/\n'%plist(A.base,0))
    P('namespace FourColor\nnamespace %s\n\nopen Hypermap\n\nset_option linter.unusedSectionVars false\nset_option linter.unusedVariables false\nset_option linter.unusedTactic false\nset_option linter.unusedSimpArgs false\nset_option linter.unreachableTactic false\nset_option synthInstance.maxSize 100000\nset_option synthInstance.maxHeartbeats 2000000\nset_option maxRecDepth 100000\n'%name)
    if mid: P('variable {D : Type} [Finite D] [DecidableEq D]\n')
    else: P('open PointedMap\n')
    for k in range(1,D+1):
        P('instance instDec%d : DecidableEq %s := inferInstance'%(k,ty(k)))
        P('instance instFin%d : Finite %s := inferInstance'%(k,ty(k)))
    P('')
    def gname(S,i,nexpr): return 'G' if i==0 else '(g%s%d G x %s)'%(S.tag,i,nexpr)
    def point(S,i,nexpr):   # point before stage i (0-based)
        st=S.stages[i]
        if st['amt'] is None: return 'x' if i==0 else 'EcpDart.X'
        amt=st['amt'].replace('n',nexpr) if nexpr!='n' else st['amt']
        return '(%s.ecpRPoint %s (%s))'%(gname(S,i,nexpr),'x' if i==0 else 'EcpDart.X',amt)
    def fpoint(S,nexpr):
        if S.final is None: return 'EcpDart.X'
        amt=S.final['amt'].replace('n',nexpr) if nexpr!='n' else S.final['amt']
        return '(%s.ecpRPoint EcpDart.X (%s))'%(gname(S,len(S.stages),nexpr),amt)
    for S in (A,Bs):
        for i,st in enumerate(S.stages):
            P(('noncomputable abbrev g%s%d (G : Hypermap '+BASE+') (x : '+BASE+') (n : ℕ) : Hypermap %s :=\n  %s %s %s')%(
                S.tag,i+1,ty(st['d1']),'yM' if st['kind']=='Y' else 'hM',gname(S,i,'n'),point(S,i,'n')))
    P('')
    def lit(t): return pt(t,D)
    cases=[new(L,k) for L in range(D,0,-1) for k in ('X','Xe')]+([] if mid else [old('false'),old('true')])
    def defn(nm,f):
        P(('def %s (D : Type) : %s → %s' if mid else 'def %s : %s → %s')%(nm,T,T))
        for t in cases: P('  | %s => %s'%(lit(t)[1:-1] if lit(t).startswith('(') else lit(t), lit(f[t])))
        y='EcpDart.icp ('*(D-1)+'EcpDart.icp y'+')'*(D-1)
        P('  | %s => %s\n'%(y,y) if mid else '')
    defn('efun',e); defn('einv',inv)
    pat='_ | _ | y' if mid else '_ | _ | (_ | _)'
    for _ in range(D-1): pat='_ | _ | (%s)'%pat
    P('def eqv (D : Type) : %s ≃ %s :=\n  ⟨efun D, einv D, fun u => by rcases u with %s <;> rfl,\n    fun u => by rcases u with %s <;> rfl⟩\n'%(T,T,pat,pat))
    P(('section\nvariable {G : Hypermap D} {x : D} {%s : D}'%' '.join(names) if mid else 'section\nvariable {G : Hypermap Bool} {x : Bool}')+MV+'\n  (h : G.cpring x = %s)\ninclude h\n'%plist(A.base,0))
    facts=[]
    nb_=plist([old(a) for a in front],0)+' ++ ('+plist([old(b) for b in back],0)+' ++ mid)' if mid else plist(A.base,0)
    if not mid: P('theorem nodup_base : (%s).Nodup := h ▸ nodup_cpring'%nb_)
    else: P('theorem nodup_base : (%s).Nodup := by\n  have h0 : (%s).Nodup := h ▸ nodup_cpring\n  exact (List.Perm.append_left %s List.perm_append_comm).nodup_iff.mp h0'%(nb_,plist(A.base,0),plist([old(a) for a in front],0)))
    for a in (names if mid else []):
        for b in names:
            if a!=b:
                P('theorem ne_%s_%s : %s ≠ %s := by\n  have hnd := nodup_base h\n  intro e; rw [e] at hnd; simp at hnd'%(a,b,a,b))
                facts.append('ne_%s_%s h'%(a,b))
        if mid: P('theorem nm_%s : %s ∉ mid := by\n  have hnd := nodup_base h\n  intro hm; simp [hm] at hnd'%(a,a))
        if mid: facts.append('nm_%s h'%a)
    P('')
    F=', '.join(facts)
    def rotproof(prevring,pre,cut,amt,d,target):
        l1,l2=pre[:cut],pre[cut:]
        return ('  rw [cpring_ecpR, %s]\n  have e1 : ∀ L : List %s, L = (%s) ++ (%s) →\n      L.rotate (%s) = %s := by\n'
                '    intro L hL; rw [hL, rot_app _ _ _ (by simp <;> omega)]; simp\n  exact e1 _ (by simp)')%(
                prevring,ty(d),plist(l1,d),plist(l2,d),amt.replace('n',ML),target)
    def ringof(S,i):   # proof term: ring (base X) after stage i (1-based), 0 = h
        if i==0: return 'h'
        return '%s (r%s%d h)'%('yM_ring' if S.stages[i-1]['kind']=='Y' else 'hM_ring',S.tag,i)
    for S in (A,Bs):
        for i,st in enumerate(S.stages):
            tgt=plist(st['ring'],st['d0'])
            P('theorem r%s%d : %s.cpring %s =\n    %s := by'%(S.tag,i+1,gname(S,i,ML),point(S,i,ML),tgt))
            if st['amt'] is None: P('  exact h' if i==0 else '  rw [%s]; simp'%ringof(S,i))
            else: P(rotproof(ringof(S,i),st['pre'],st['cut'],st['amt'],st['d0'],tgt))
        n=len(S.stages); tgt=plist(S.fring,D)
        P('theorem r%sF : %s.cpring %s =\n    %s := by'%(S.tag,gname(S,n,ML),fpoint(S,ML),tgt))
        if S.final is not None: P(rotproof(ringof(S,n),S.final['pre'],S.final['cut'],S.final['amt'],D,tgt))
        else: P('  rw [%s]; simp'%ringof(S,n))
        P('')
    def chainstr(S,chain,simpargs):
        out=[]
        for (i,lem,t) in chain:
            st=S.stages[i]
            if lem=='off':
                cond='(by rw [r%s%d h]; simp%s)'%(S.tag,i+1,' [%s]'%simpargs if simpargs else '')
                y=pt(t,st['d0'])
                if st['kind']=='Y': out.append('yM_off (G := %s) (x := %s) (y := %s) %s'%(gname(S,i,ML),point(S,i,ML),y,cond))
                else: out.append('hM_off (r%s%d h) (y := %s) %s'%(S.tag,i+1,y,cond))
            else: out.append('%s (r%s%d h)'%(lem,S.tag,i+1))
        return ',\n    '.join(out)
    key=lambda t: ('%s%d'%(t[2],t[1]) if t[0]=='new' else t[1])
    for S,tb in ((A,tA),(Bs,tB)):
        n=len(S.stages)
        for t,(chain,v) in tb.items():
            P('theorem n%s_%s : %s.node %s = %s := by\n  rw [%s]'%(S.tag,key(t),gname(S,n,ML),lit(t),lit(v),chainstr(S,chain,F)))
        chain=[(i,'off',old('y')) for i in range(n-1,-1,-1)]
        if mid: P('theorem n%s_gen {y : D} (hy : y ∉ G.cpring x) : %s.node %s = %s := by'%(S.tag,gname(S,n,ML),lit(old('y')),pt(('nodeold','y'),D)))
        if mid: P('  have hy\' := hy\n  rw [h] at hy\'\n  simp at hy\'\n  rw [%s]\n'%chainstr(S,chain,"hy'"))
    nA,nB=len(A.stages),len(Bs.stages); GA,GB=gname(A,nA,ML),gname(Bs,nB,ML)
    if mid: P('theorem nat_edge (u : %s) : efun D (%s.edge u) = %s.edge (efun D u) := by\n  rcases u with %s <;> rfl\n'%(T,GA,GB,pat))
    P('theorem nat_ring : (%s.cpring %s).map (eqv D) = %s.cpring %s := by\n  rw [rAF h, rBF h]; simp [eqv, efun]\n'%(GA,fpoint(A,ML),GB,fpoint(Bs,ML)))
    P('theorem nat_off (u : %s) (hu : u ∉ %s.cpring %s) :\n    efun D (%s.node u) = %s.node (efun D u) := by\n  rw [rAF h] at hu\n  rcases u with %s'%(T,GA,fpoint(A,ML),GA,GB,pat))
    def case(t,ind):
        return ('%sshow efun D (%s.node %s) = %s.node %s\n%srw [nA_%s h, nB_%s h]; try rfl'%(ind,GA,lit(t),GB,lit(E(t)),ind,key(t),key(E(t))))
    for t in cases:
        if t in A.fring: P('  · simp at hu')
        else: P('  ·'+case(t,'    ')[3:])
    if mid:
        cons=[t for t in tA if t[0]=='old']; ind='  '
        P('  · show efun D (%s.node %s) = %s.node %s'%(GA,lit(old('y')),GB,lit(old('y'))))
        ind='    '
        for t in cons:
            P('%sby_cases h_%s : y = %s\n%s· rw [h_%s]\n%s'%(ind,t[1],t[1],ind,t[1],case(t,ind+'  ')))
            P('%s·'%ind); ind+='  '
        rem=[t for t in A.fring if t!=MID and t[0]=='old']
        for t in rem: P('%shave k_%s : y ≠ %s := by rintro rfl; simp at hu'%(ind,t[1],t[1]))
        if mid: P('%shave k_mid : y ∉ mid := by intro hm; simp [hm] at hu'%ind)
        P('%shave hy : y ∉ G.cpring x := by rw [h]; simp [%s]'%(ind,', '.join(['h_%s'%t[1] for t in cons]+['k_%s'%t[1] for t in rem]+(['k_mid'] if mid else []))))
        P('%srw [nA_gen h hy, nB_gen h hy]; try rfl\n'%ind)
    P('end\n')
    if not mid: P('theorem nat_edge (u : %s) : efun D (%s.edge u) = %s.edge (efun D u) := by\n  rcases u with %s <;> rfl\n'%(T,GA.replace('G x','cpmap0Map true'),GB.replace('G x','cpmap0Map true'),pat))
    # pointed-map statement
    def pm(S):
        s='M'
        for st in S.stages:
            if st['amt'] is not None: s='(%s.ecpR (%s))'%(s,st['amt'].replace('n',ML))
            s='(%s.%s)'%(s,'ecpY' if st['kind']=='Y' else 'ecpH')
        if S.final is not None: s='(%s.ecpR (%s))'%(s,S.final['amt'].replace('n',ML))
        return s
    if mid:
        P('set_option maxHeartbeats 1600000 in\n/-- **%s**: the two fragments give pointed-isomorphic maps on top of any pointed map whose ring is\n`%s`. -/'%(name,plist(A.base,0)))
        P('noncomputable def piso (M : PointedMap) {%s : M.Dart} {mid : List M.Dart}\n    (h : M.cpring = %s) :\n    PIso %s\n      %s := by'%(' '.join(names),plist(A.base,0),pm(A),pm(Bs)))
        P('  obtain ⟨D, fin, dec, G, x⟩ := M\n  have h\' : G.cpring x = %s := h\n  simp only [ecpR_mk, ecpY_mk, ecpH_mk]\n  exact PIso.ofRing (eqv D) (nat_edge h\') (nat_ring h\') (nat_off h\')\n'%plist(A.base,0))
    else:
        P('set_option maxHeartbeats 1600000 in\n/-- **%s**: the two fragments give pointed-isomorphic maps on top of the base map `cpmap0`. -/'%name)
        P('noncomputable def piso :\n    PIso %s\n      %s := by'%(pm(A).replace('M','cpmap0',1),pm(Bs).replace('M','cpmap0',1)))
        P('  unfold cpmap0\n  simp only [ecpR_mk, ecpY_mk, ecpH_mk]\n  exact PIso.ofRing eqv nat_edge (nat_ring cpring_cpmap0Map) (nat_off cpring_cpmap0Map)\n')
    P('end %s\nend FourColor'%name)
    txt='\n'.join(o)
    if not mid: txt=txt.replace('def eqv (D : Type)','def eqv').replace('efun D','efun').replace('einv D','einv').replace('eqv D','eqv')
    return txt,dict(D=D,mid=mid)
Z=[3,'Y',1,'Y',1,'H',-3]; B=['H',1,'Y',-1]; HF=['H',-1,'H',1,'H',-2]; HG=[2,'H',1,'H',-3]
CORE=[1,'H',1,'Y','H',2,'Y','H',1,'Y',1,'Y','Y','Y']
TAILIN=[2,'Y',8,'H',8,'H',1,'H',8,'H',8,'Y','Y',1,'Y','Y','Y',1,'Y',1,'Y']     # f7Tail = [H, R 1, Y] ++ TAILIN
JOBS={'N2':(Z+B,B+Z,True),'N1':(HG+B+B,HF+Z,True),'Fin':(TAILIN,[-1]+Z+CORE,False)}
if __name__=='__main__':
    name=sys.argv[1]; a,b,mid=JOBS[name]; best=None
    if not mid: best=gen(name,a,b,1,1,False); nf=tot=None
    else:
      for tot in range(2,20):
        for nf in range(1,tot):
            try: best=gen(name,a,b,nf,tot-nf); break
            except AssertionError as ex: err=ex
        if best: break
    if not best: print('FAILED',err,file=sys.stderr); sys.exit(1)
    txt,info=best; print(info,file=sys.stderr); print(txt)
