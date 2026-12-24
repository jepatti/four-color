module

public import Bernhart.Step
public import Fam.Member

@[expose] public section

/-!
# Classes of ring colorings that are won

`KC L`: the ring coloring `0 L` leads by Kempe chains to a coloring with the same places that extends to the wheel. `KL A`: this holds for every
word of the automaton `A`. `kl_step` gets `KL A` from a step into classes that are won already, and `kl_cover` gets it when every word of `A`
belongs to one of several classes that are won, up to a renaming of the colors: a finite simulation, `covR`.
-/

namespace Bernhart
open List Fam Fam.Color Fam.Sym

/-- the ring colorings `0 L` with the tags `tg` that extend to the wheel -/
def Good (tg : List Bool) (z : List Color) : Prop := ∃ L, z = c0 :: L.map Prod.fst ∧ tgs L = tg ∧ Prp c0 L ∧ URun none ((c0, false) :: L)

/-- `0 L` leads to a coloring that extends -/
def KC (L : CL) : Prop := Leads (Traces (Good (tgs L))) (trace (c0 :: L.map Prod.fst))

/-- every word of the automaton is won -/
def KL (A : Auto) : Prop := ∀ L, A.Lang L → Prp c0 L → KC L

def rn (g : Ren) (L : CL) : CL := L.map fun d => (g d.1, d.2)

theorem tgs_rn (g : Ren) (L : CL) : tgs (rn g L) = tgs L := by simp [tgs, rn]

theorem trace_rn (g : Ren) (L : CL) : trace (c0 :: (rn g L).map Prod.fst) = (trace (c0 :: L.map Prod.fst)).map g := by
  rw [← trace_map, map_cons, Ren.apply_c0]; simp [rn, Function.comp_def]

theorem kc_of_map (g : Ren) {L : CL} (h : KC (rn g L)) : KC L := by
  unfold KC at h; rw [tgs_rn, trace_rn] at h; exact leads_of_map g h

theorem kc_of_ext {L : CL} (hx : Prp c0 L) (h : URun none ((c0, false) :: L)) : KC L :=
  fun _ _ hq => ⟨_, ⟨1, _, ⟨L, rfl, rfl, hx, h⟩, by simp⟩, hq⟩

def ren (g : Ren) (A : Auto) : Auto := ⟨fun k c t => A.step k (g⁻¹ c) t, A.acc⟩

theorem ren_run (g : Ren) (A : Auto) : ∀ (L : CL) (k : ℕ), A.Run k L → (ren g A).Run k (rn g L)
  | [], _, h => h
  | (c, t) :: L, _, ⟨k', h1, h2⟩ => ⟨k', by simpa [ren] using h1, ren_run g A L k' h2⟩

theorem prp_rn (g : Ren) {L : CL} (h : Prp c0 L) : Prp c0 (rn g L) := by
  have := prp_map g (Ren.apply_c0 g) _ _ h; rwa [Ren.apply_c0] at this

/-- **A Kempe step into classes that are won.** -/
theorem kl_step {A : Auto} {g : Ren} {cs : List Cp} (h : AStep (ren g A) cs) (hc : ∀ p ∈ cs, KL p.2) : KL A := by
  intro L hL hx
  apply kc_of_map g
  have hL' : (ren g A).Lang (rn g L) := by
    show (ren g A).Run 0 _
    have := ren_run g A _ _ hL
    simpa only [rn, map_cons, Ren.apply_c0] using this
  have hx' := prp_rn g hx
  generalize rn g L = M at hL' hx' ⊢
  intro Q hQ hq
  obtain ⟨-, w, hw, hall⟩ := hQ _ hq
  obtain ⟨M', h1, h2, h3, h4⟩ := auto_step h hL' hx' hw
  have key : KC M' := by
    rcases h4 with h4 | ⟨p, hp, h4⟩
    · exact kc_of_ext h3 h4
    · exact kc_of_map p.1⁻¹ (hc p hp _ h4 (prp_rn _ h3))
  unfold KC at key; rw [h2] at key
  exact key Q hQ (hall _ h1)

/-! ### Covering one class by others -/

def KLs (l : List Cp) : Prop := ∀ p ∈ l, KL p.2
theorem kls_nil : KLs [] := by simp [KLs]
theorem kls_cons {p : Cp} {l : List Cp} (h : KL p.2) (h' : KLs l) : KLs (p :: l) := by
  intro x hx; rcases mem_cons.1 hx with rfl | hx
  · exact h
  · exact h' x hx

/-- letters as numbers: `cn c`, plus 4 if tagged -/
def lcd (c : Color) (t : Bool) : ℕ := cond t (Nat.add (cn c) 4) (cn c)
def selc (n : ℕ) (l : List (ℕ × ℕ)) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => cond (Nat.beq a.1 n) (a.2 :: ih) ih) l
/-- the automaton of a table: state `↦` pairs (letter, next state), and the accepting states as the bits of a number -/
noncomputable def tabA (T : LT) (F : ℕ) : Auto := ⟨fun k c t => selc (lcd c t) (T.get k), fun k => tb F k⟩

/-- simulation: `K i` is a state of `A`, `Q i` a set of states of the classes `cs`, `N i` the successors (letter, number) -/
noncomputable def coverB (A : Auto) (cs : List Cp) (n : ℕ) (K : TR) (Q N : LT) (ids : List ℕ) : Bool :=
  allL (fun i => Nat.blt i n && (cond (A.acc (K.get i)) (anyL (accG cs) (Q.get i)) true &&
    allL (fun c => allL (fun t => allL (fun k => anyL (fun r => Nat.beq r.1 (lcd c t) && (Nat.beq (K.get r.2) k && (Nat.blt r.2 n &&
      allL (fun q => anyL (fun p => stepG cs p c t q) (Q.get i)) (Q.get r.2)))) (N.get i)) (A.step (K.get i) c t)) BS) CS)) ids

theorem cover_run {A : Auto} {cs : List Cp} {n : ℕ} {K : TR} {Q N : LT} {ids : List ℕ} (hn : ∀ i < n, i ∈ ids)
    (h : coverB A cs n K Q N ids = true) : ∀ (L : CL) {i : ℕ}, i < n → A.Run (K.get i) L → ∃ p ∈ Q.get i, RunC cs p L
  | [], i, hi, hr => by
    have h1 := allL_iff.1 h i (hn i hi)
    simp only [Bool.and_eq_true] at h1
    have h2 := h1.2.1
    have hr : A.acc (K.get i) = true := hr
    rw [hr, Bool.cond_true] at h2
    obtain ⟨p, hp, h3⟩ := anyL_iff.1 h2
    refine ⟨p, hp, ?_⟩
    obtain ⟨j, k⟩ := p
    cases j <;> exact h3
  | (c, t) :: L, i, hi, ⟨k, hk, hr⟩ => by
    have h1 := allL_iff.1 h i (hn i hi)
    simp only [Bool.and_eq_true] at h1
    obtain ⟨r, -, h3⟩ := anyL_iff.1 (allL_iff.1 (allL_iff.1 (allL_iff.1 h1.2.2 c (mem_CS c)) t (mem_BS t)) k hk)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h3
    obtain ⟨-, rfl, h4, h5⟩ := h3
    obtain ⟨q, hq, h6⟩ := cover_run hn h L (blt_iff.1 h4) hr
    obtain ⟨p, hp, h7⟩ := anyL_iff.1 (allL_iff.1 h5 q hq)
    exact ⟨p, hp, runC_cons h7 h6⟩

/-- the simulation on the states `a, …, a + k - 1`; such runs are checked one by one and joined -/
noncomputable def covR (A : Auto) (cs : List Cp) (n : ℕ) (K : TR) (Q N : LT) (a k : ℕ) : Bool := coverB A cs n K Q N (List.range' a k)

theorem covR_join {A : Auto} {cs : List Cp} {n : ℕ} {K : TR} {Q N : LT} {a k c m : ℕ} (h : covR A cs n K Q N a k = true)
    (h' : covR A cs n K Q N c m = true) (e : (Nat.beq (Nat.add a k) c) = true) : covR A cs n K Q N a (Nat.add k m) = true := by
  obtain rfl : a + k = c := Nat.eq_of_beq_eq_true e
  unfold covR coverB at *
  refine allL_iff.2 fun i hi => ?_
  have hi : i ∈ List.range' a (k + m) := hi
  rw [List.mem_range'_1] at hi
  by_cases h1 : i < a + k
  · exact allL_iff.1 h i (List.mem_range'_1.2 ⟨hi.1, h1⟩)
  · exact allL_iff.1 h' i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

/-- the simulation begins with the start states -/
noncomputable def cov0 (n k : ℕ) (K : TR) (Q : LT) : Bool :=
  Nat.blt 0 n && (Nat.beq (K.get 0) 0 && (allL (fun p => Nat.beq p.2 0) (Q.get 0) && Nat.beq k n))

theorem nthC_mem : ∀ {cs : List Cp} {j : ℕ} {L : CL} {d : Color × Bool}, (nthC cs j).2.Run 0 (d :: L) → nthC cs j ∈ cs
  | [], _, _, _, ⟨_, h, _⟩ => by simp [nthC] at h
  | _ :: _, 0, _, _, _ => mem_cons_self
  | _ :: _, _ + 1, _, _, h => mem_cons_of_mem _ (nthC_mem h)

/-- **A class that is covered by classes that are won is won.** -/
theorem kl_cover {A : Auto} {cs : List Cp} {n k : ℕ} {K : TR} {Q N : LT} (hc : KLs cs) (h0 : cov0 n k K Q = true)
    (h : covR A cs n K Q N 0 k = true) : KL A := by
  intro L hr hx
  simp only [cov0, Bool.and_eq_true, Nat.beq_eq] at h0
  obtain ⟨h1, h2, h3, rfl⟩ := h0
  have hr : A.Run 0 ((c0, false) :: L) := hr
  rw [← h2] at hr
  have h : coverB A cs k K Q N (List.range k) = true := by rw [List.range_eq_range']; exact h
  obtain ⟨p, hp, h4⟩ := cover_run (fun i hi => mem_range.2 hi) h _ (blt_iff.1 h1) hr
  have p0 := allL_iff.1 h3 p hp
  obtain ⟨j, k⟩ := p
  obtain rfl : k = 0 := Nat.eq_of_beq_eq_true p0
  cases j with
  | zero => exact kc_of_ext hx h4
  | succ j =>
    have h4 : (nthC cs j).2.Run 0 (((c0, false) :: L).map fun d => ((nthC cs j).1⁻¹ d.1, d.2)) := h4
    simp only [map_cons, Ren.apply_c0] at h4
    exact kc_of_map (nthC cs j).1⁻¹ (hc _ (nthC_mem h4) _ h4 (prp_rn _ hx))

end Bernhart
