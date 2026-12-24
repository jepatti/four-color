module

public import Fam.Sym.Join
public import Fam.Member

@[expose] public section

/-!
# One Kempe step for a set of classes, from its tables

`Frame` holds what all steps of one half share: the automaton `V0` of the ring words that extend, and the deterministic automaton `K` that
tells the classes apart. `Step` holds the tables of one step, and `Step.OK` lists the finite checks. `Step.sound` says that the checks
prove the step, and `leads_of_steps` joins the steps: every ring word that `V` accepts leads by Kempe chains to a word that extends.
-/

namespace Fam

open Color Fam.Sym

/-- the first `n` base 4 digits -/
def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, k => k % 4 :: digs n (k / 4)

/-- the label of an extension state from its row in the table: a phase, and colors packed as the digits of a number -/
def labL : List ℕ → ℕ × List Color
  | p :: n :: k :: _ => (p, (digs n k).map ofn)
  | _ => (0, [])

def labOf (t : ST) (q : ℕ) : ℕ × List Color := labL (t.cols q)

/-- what the steps share -/
structure Frame where
  V0 : VA
  /-- the edges of `V0`, forward -/
  G0 : ST
  /-- the automaton of the classes, by its edges backward and forward -/
  KR : ST
  KF : ST
  hG0 : ckG0 G0 V0 = true
  hKR : wf KR = true
  hKF : ckKF KF KR = true

def Frame.K (S : Frame) : KA := ⟨S.KR, [0]⟩

/-- the tables of one step: the automaton `VT` of the class words (`Vs`, `Vf` its start and accepting states) with a simulation `sim`
from the states `A` of `K`; the automata `WT` and `G` of the color sums of the class words and of the words to land in; the automaton
`MR` of the lower classes to land in, with a map `Q` into `K`; and the certificate `T`, `atomT` of the step -/
structure Step where
  level : ℕ
  g : Ren
  A : List ℕ
  VT : ST
  Vs : List ℕ
  Vf : List ℕ
  sim : ST
  WT : ST
  Ws : List ℕ
  Wf : ℕ
  word : ST
  G1 : ST
  G2 : ST
  G3 : ST
  Gs : List ℕ
  Gf : ℕ
  back : ST
  MR : ST
  MF : ST
  Ms : List ℕ
  Mf : ST
  Q : ST
  T : CT
  into : KT (ℕ × Color)
  out : KT (ℕ × Color)
  atomT : KT AItem

namespace Step

def G (d : Step) : Color → ST
  | c0 => .nil
  | c1 => d.G1
  | c2 => d.G2
  | c3 => d.G3

def M (d : Step) : KA := ⟨d.MR, d.Ms⟩
def atoms (d : Step) : AStore := d.atomT.toL
def W (d : Step) : Edges := edgesOf d.WT
def cls (d : Step) : KCls := ⟨d.VT, d.Vs, d.Vf, d.g, d.A, d.sim, d.g, d.level⟩

/-- the check of the certificate, item by item -/
noncomputable def items (d : Step) (t : CT) : Bool := allT (ckQ d.into d.out d.atomT d.G d.T (ckF d.Ws d.Wf d.Gs d.Gf)) t

/-- the brackets at each state are listed in `into` and `out` -/
noncomputable def indexed (d : Step) : Bool := d.W.all fun e => isC1 e.2.1 || ((d.into.get e.2.2).any (fun a => Nat.beq a.1 e.1 && ceq a.2 e.2.1) &&
  (d.out.get e.1).any (fun a => Nat.beq a.1 e.2.2 && ceq a.2 e.2.1))

structure OK (S : Frame) (acc : ST) (d : Step) : Prop where
  sim : ckSim S.KR d.VT d.g [0] d.A d.Vs d.Vf d.sim = true
  word : ckFwd d.VT d.Vs d.Vf d.WT d.Ws d.Wf d.word = true
  lower : (wf d.MR && ckFsim d.M S.K d.Mf S.KF acc d.Q) = true
  fwd : ckKF d.MF d.MR = true
  back : ckBwd2 (kOrc3 S.V0 d.g d.M d.Mf S.G0 S.hG0) (kNxt2 S.V0 d.g d.M d.Mf d.MF S.G0 fwd S.hG0) d.G d.Gs d.Gf d.back = true
  ends : (!d.Gs.contains d.Gf && d.Ws.all fun p => !Nat.beq p d.Wf) = true
  atomA : ckA d.W d.G d.atoms = true
  atomE : d.W.all (ckE d.W d.G d.atoms) = true
  atomD : ckD d.T d.atoms = true
  keys : d.atomT.wf = true
  index : d.indexed = true
  items : d.items d.T = true

/-- **The checks prove the step.** -/
theorem OK.sound {S : Frame} {acc : ST} {d : Step} (h : d.OK S acc) (cs : List Cls)
    (low : ∀ u, (S.K.va (accOf acc)).Acc u → ∃ c' ∈ Fam.Sym.lower cs d.level, ∃ a : Ren, c'.Vf.Acc (u.map a)) :
    StepP S.V0 cs d.cls.toCls := by
  have hl := h.lower
  have he := h.ends
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hl he
  intro l h1 h2 h3 w hm
  exact stepP_gen (c := d.cls.toCls) (K := d.M) _ _ (fwdOK_of_ck h.word)
    ⟨he.2, h.atomA, h.atomE, all_of_ckQ (IdxOK.of_wf h.keys h.index) h.items, h.atomD⟩ h.back he.1 (fun u hu => low u (fsim hl.2 hl.1 S.hKF hu)) h1 h2 h3 hm

end Step

/-- **The steps together.** Each accepting state of `K` belongs to a step (`all`), a step lands in lower ones only (`steps`), and the table
`cover` shows that every word of `V` extends or belongs to a class. -/
theorem leads_of_steps {S : Frame} {V : VA} (ds : List Step)
    (steps : ∀ d ∈ ds, ∃ acc, d.OK S acc ∧ ckAcc (ds.map Step.cls) d.level acc = true)
    {n : ℕ} {all : ST} (hall : ckAcc (ds.map Step.cls) n all = true) {cover : ETree}
    (start : stF (kOrc3 S.V0 1 S.K all S.G0 S.hG0) V cover [0] = true)
    (rows : cover.rows.all (rowF (kOrc3 S.V0 1 S.K all S.G0 S.hG0) V cover) = true) :
    ∀ et, WordTr V et → Leads (GoodTr S.V0) et := by
  have sim : ∀ k ∈ ds.map Step.cls, SimOK S.K k := by
    intro k hk
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hk
    exact (steps d hd).choose_spec.1.sim
  refine coclosure_of_chunks S.hKR sim (fun k hk => ?_) hall _ start rows
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hk
  obtain ⟨acc, h, ha⟩ := steps d hd
  exact h.sound _ (low_of_mem S.hKR sim ha)

end Fam
