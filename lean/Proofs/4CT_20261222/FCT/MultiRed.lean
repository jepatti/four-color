module

public import FCT.MultiFace
public import FCT.MultiVd
public import FCT.ReduceM

@[expose] public section

/-!
# Reducibility by a multi-edge contract

A configuration certificate lists the contract darts `xs` (one dart per contracted edge), the
faces they meet (representative darts `rp`, edge ends `al`, `be`), the face-distinctness facts
(`factsOK`), the no-edge facts (`naOK`), the merged country `mu` of every ring position and the pairs of
merged countries that stay neighbors. With a bulk certificate `CRedF C mu R` this gives `Reducible C`:
in a minimal counterexample, delete the contract edges (`delMany`, valid by `vd_of_labels`),
color the smaller map, and glue (`reduce_F_of`).
The validity argument (no merged face meets a kept edge on both sides) is inspired by Gonthier's "no contract ring" condition; the distance-three
face witnesses are inspired by Harry Wang's Lean proof. No code was taken from either.
-/

set_option linter.unusedSectionVars false

namespace FCT.Dred

def labC (al be : List ℕ) : ℕ → ℕ → ℕ := FCT.Map.labN (get al) (get be)

/-- Each contract edge joins two different labels when it is deleted. -/
def forestOK (xs al be : List ℕ) : Bool :=
  (List.range xs.length).all (fun j => labC al be j (get al j) != labC al be j (get be j))

end FCT.Dred

namespace FCT.Dred.Conf

variable (C : Conf)

def kept (xs : List ℕ) (x : ℕ) : Bool := !(xs.contains x) && !((xs.map C.eC).contains x)

def priorOf (facts : List (ℕ × ℕ × List ℕ)) : List (ℕ × ℕ) := facts.map (fun f => (f.1, f.2.1))

/-- Every dart of the kernel face of `r` is a contract dart or its edge leads to a face known
to differ from `r'`. -/
def kernSide (xs : List ℕ) (pr : List (ℕ × ℕ)) (r r' : ℕ) : Bool :=
  decide (r < C.m) && decide (C.k ≤ C.face r) &&
  (List.range C.m).all (fun d => C.face d != C.face r || xs.contains d ||
    (xs.map C.eC).contains d || C.known pr (C.ni d) r')

def mc1 (xs rp al be : List ℕ) : Bool :=
  decide (0 < xs.length) && al.length == xs.length && be.length == xs.length &&
  decide (0 < rp.length) && xs.all (fun x => decide (x < C.m) && C.inner x) &&
  rp.all (fun r => decide (r < C.m)) && al.all (fun t => decide (t < rp.length)) &&
  be.all (fun t => decide (t < rp.length))

def mc2 (xs rp al be : List ℕ) : Bool :=
  (List.range xs.length).all (fun i => C.sameF (get xs i) (get rp (get al i)) &&
    C.sameF (C.eC (get xs i)) (get rp (get be i)))

def mc4 (rp : List ℕ) (pr : List (ℕ × ℕ)) : Bool :=
  (List.range rp.length).all (fun t => (List.range rp.length).all (fun t' =>
    t == t' || C.known pr (get rp t) (get rp t')))

def mc5 (xs : List ℕ) : Bool :=
  (List.range xs.length).all (fun j => (List.range j).all (fun i =>
    get xs j != get xs i && get xs j != C.eC (get xs i)))

def mc8 (xs rp : List ℕ) : Bool :=
  rp.all (C.kept xs) && (List.range C.k).all (fun a => C.kept xs (C.ring a))

def sideD (rp : List ℕ) (lab : ℕ → ℕ) (x r : ℕ) : Bool :=
  C.sameF r x || (List.range rp.length).any (fun t1 => C.sameF x (get rp t1) &&
    (List.range rp.length).any (fun t2 => C.sameF r (get rp t2) && lab t1 == lab t2))

/-- Representative darts of the configuration faces: kept and in range. -/
def fdOK (xs fd : List ℕ) : Bool := fd.all (fun r => decide (r < C.m) && C.kept xs r)

/-- Each ring position lies in the merged face `mu i` (its representative dart). -/
def mc9F (xs rp al be mu fd : List ℕ) : Bool :=
  (List.range C.k).all (fun i => decide (get mu i < fd.length) &&
    C.sideD rp (labC al be xs.length) (C.ring i) (get fd (get mu i)))

/-- Each allowed pair `(a, b)` of merged faces is joined by a kept inner edge `d`; the list holds `(a, b, d)`. -/
def mcW (xs rp al be fd : List ℕ) (W : List (ℕ × ℕ × ℕ)) : Bool :=
  W.all (fun e => (decide (e.1 < fd.length) && decide (e.2.1 < fd.length)) && decide (e.2.2 < C.m) &&
    (C.inner e.2.2 && C.kept xs e.2.2 && C.kept xs (C.eC e.2.2) &&
      C.sideD rp (labC al be xs.length) e.2.2 (get fd e.1) &&
      C.sideD rp (labC al be xs.length) (C.eC e.2.2) (get fd e.2.1)))

end FCT.Dred.Conf

namespace FCT.Dred
/-- The pairs alone -/
def pairsOf (W : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) := W.map fun e => (e.1, e.2.1)
end FCT.Dred

namespace FCT.Map

open Equiv Function FCT.Dred

theorem get_eq {xs : List ℕ} {i : ℕ} (hi : i < xs.length) : Dred.get xs i = xs[i] := by
  simp [Dred.get, List.getElem?_eq_getElem hi]

theorem mem_iff_get {xs : List ℕ} {x : ℕ} : xs.contains x = true ↔
    ∃ i < xs.length, Dred.get xs i = x := by
  rw [List.contains_iff_mem, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, get_eq hi⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, (get_eq hi).symm⟩

theorem get_mem_all {xs : List ℕ} {P : ℕ → Bool} (h : xs.all P = true) {i : ℕ}
    (hi : i < xs.length) : P (Dred.get xs i) = true := by
  rw [List.all_eq_true] at h
  apply h
  rw [get_eq hi]
  exact List.getElem_mem hi

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D}

omit [DecidableEq D] [Finite D] in
theorem n_cases (hc : G.Cubic) : ∀ (i : ℕ) (y : D),
    (G.n ^ i) y = y ∨ (G.n ^ i) y = G.n y ∨ (G.n ^ i) y = G.n.symm y
  | 0, y => Or.inl rfl
  | i + 1, y => by
    rw [pow_succ', Perm.mul_apply]
    rcases n_cases hc i y with h | h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (nn_eq hc y))
    · exact Or.inl (by simp)

/-- An edge is never a loop at a node in a counterexample. -/
theorem no_node_loop (hp : G.Plain) (hc : G.Cubic) (hn : G.NoPinch) (y : D) :
    ¬ G.n.SameCycle y (G.e y) := by
  intro h
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  have key : ∀ w : D, G.e w ≠ G.n w := by
    intro w hw
    have h1 := e_sc (G := G) w
    rw [hw] at h1
    apply hn (G.n w)
    rw [nn_eq hc]; exact h1
  rcases n_cases hc i y with h' | h' | h' <;> rw [h'] at hi
  · exact (hp y).2 hi.symm
  · exact key y hi.symm
  · apply key (G.e y)
    rw [(hp y).1, ← hi]; simp

section Main

variable {C : Conf}

theorem get_mem {xs : List ℕ} {i : ℕ} (hi : i < xs.length) : Dred.get xs i ∈ xs := by
  rw [get_eq hi]; exact List.getElem_mem hi

theorem kept_phi (S : C.Spec) (o : Occ C G) {xs : List ℕ}
    (hxs : xs.all (fun x => decide (x < C.m) && C.inner x) = true)
    {x : ℕ} (hx : x < C.m) (hk : C.kept xs x = true) :
    KeptS G (fun z => ∃ i < xs.length, z = o.φ (Dred.get xs i)) (o.φ x) := by
  rintro _ ⟨i, hi, rfl⟩
  have hxi := get_mem_all hxs hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hxi
  simp only [Conf.kept, Bool.and_eq_true, Bool.not_eq_true'] at hk
  constructor
  · intro h
    have e := o.inj _ hx _ hxi.1 h
    have : xs.contains x = true := mem_iff_get.2 ⟨i, hi, e.symm⟩
    rw [hk.1] at this; exact absurd this (by simp)
  · intro h
    rw [o.he _ hxi.1 hxi.2] at h
    have e := o.inj _ hx _ (S.eC_lt _ hxi.1) h
    have : (xs.map C.eC).contains x = true := by
      rw [List.contains_iff_mem, e]; exact List.mem_map_of_mem (get_mem hi)
    rw [hk.2] at this; exact absurd this (by simp)

theorem kern_case (hG : Good G) (S : C.Spec) (o : Occ C G) {xs : List ℕ} {pr : List (ℕ × ℕ)}
    (hpr : ∀ uv ∈ pr, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2))
    (hxs : xs.all (fun x => decide (x < C.m) && C.inner x) = true) {r r' : ℕ}
    (hk : C.kernSide xs pr r r' = true) {z : D} (hz : G.f.SameCycle z (o.φ r))
    (hkz : KeptS G (fun z => ∃ i < xs.length, z = o.φ (Dred.get xs i)) z)
    (hez : G.f.SameCycle (G.e z) (o.φ r')) : False := by
  have hp := hG.hp
  unfold Conf.kernSide at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨hr, hkr⟩, hall⟩ := hk
  obtain ⟨i, hi⟩ := hz.symm.exists_nat_pow_eq
  obtain ⟨d, hd, hfd, hφ⟩ := kernel_orbit hp S o i hr hkr
  rw [hi] at hφ
  subst hφ
  rcases hall d hd with ((h | h) | h) | h
  · exact h hfd
  · obtain ⟨j, hj, e⟩ := mem_iff_get.1 h
    exact (hkz _ ⟨j, hj, rfl⟩).1 (by rw [e])
  · rw [List.contains_iff_mem, List.mem_map] at h
    obtain ⟨x, hx, e⟩ := h
    obtain ⟨j, hj, ej⟩ := mem_iff_get.1 (List.contains_iff_mem.2 hx)
    have hxi := get_mem_all hxs hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxi
    apply (hkz _ ⟨j, hj, rfl⟩).2
    rw [o.he _ hxi.1 hxi.2, ej, e]
  · apply known_sound hp S o hpr h
    have := e_sc (G := G) (o.φ d)
    rw [phi_ni S o hd] at this
    exact this.symm.trans hez

/-- A coloring of the map without the edges `xs`: countries keep one color, neighbors differ, and `rp t`, `rp t'` have one color
when their labels agree. -/
structure SideCol (G : Map D) (o : Occ C G) (xs rp al be : List ℕ) (c : D → Fin 4) : Prop where
  hf : ∀ u w, KeptS G (· ∈ xs.map o.φ) u → KeptS G (· ∈ xs.map o.φ) w → G.f.SameCycle u w → c u = c w
  he : ∀ z, KeptS G (· ∈ xs.map o.φ) z → c (G.e z) ≠ c z
  hl : ∀ t t', t < rp.length → t' < rp.length → labC al be xs.length t = labC al be xs.length t' → c (o.φ (Dred.get rp t)) = c (o.φ (Dred.get rp t'))

namespace SideCol
variable {o : Occ C G} {xs rp al be mu fd : List ℕ} {c : D → Fin 4} (H : SideCol G o xs rp al be c) (hG : Good G) (S : C.Spec)
  (hxs : xs.all (fun x => decide (x < C.m) && C.inner x) = true) (h8 : C.mc8 xs rp = true) (h11 : C.fdOK xs fd = true)
include H hG S hxs h8

theorem side {x r : ℕ} (hx : x < C.m) (hkx : C.kept xs x = true) (hr : r < C.m) (hkr : C.kept xs r = true)
    (h : C.sideD rp (labC al be xs.length) x r = true) : c (o.φ x) = c (o.φ r) := by
  have SF := fun {s t : ℕ} (h : C.sameF s t = true) => sameF_sound hG.hp S o h
  have KP : ∀ {x}, x < C.m → C.kept xs x = true → KeptS G (· ∈ xs.map o.φ) (o.φ x) := by
    intro x hx hk z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨i, hi, e⟩ := mem_iff_get.1 (List.contains_iff_mem.2 hy)
    exact kept_phi S o hxs hx hk _ ⟨i, hi, by rw [e]⟩
  unfold Conf.mc8 at h8
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h8
  unfold Conf.sideD at h
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  have hkρ : ∀ {s t}, C.sameF s (Dred.get rp t) = true → t < rp.length → KeptS G (· ∈ xs.map o.φ) (o.φ (Dred.get rp t)) := by
    intro s t h ht
    refine KP ?_ (h8.1 _ (get_mem ht))
    simp only [Conf.sameF, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  rcases h with h | ⟨t1, ht1, h1, t2, ht2, h2, h3⟩
  · exact (H.hf _ _ (KP hr hkr) (KP hx hkx) (SF h)).symm
  · rw [H.hf _ _ (KP hx hkx) (hkρ h1 ht1) (SF h1), H.hl t1 t2 ht1 ht2 h3]
    exact H.hf _ _ (hkρ h2 ht2) (KP hr hkr) (SF h2).symm

include h11
theorem fd_ok {y : ℕ} (hy : y < fd.length) : Dred.get fd y < C.m ∧ C.kept xs (Dred.get fd y) = true := by
  have := get_mem_all h11 hy
  simpa using this

/-- The pairs joined by a kept edge get different colors. -/
theorem pair_ne {W : List (ℕ × ℕ × ℕ)} (h10 : C.mcW xs rp al be fd W = true) :
    ∀ e ∈ pairsOf W, c (o.φ (Dred.get fd e.1)) ≠ c (o.φ (Dred.get fd e.2)) := by
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
  unfold Conf.mcW at h10
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h10
  obtain ⟨⟨⟨h1, h2⟩, hd⟩, ⟨⟨⟨hi, hk1⟩, hk2⟩, hs1⟩, hs2⟩ := h10 e he
  obtain ⟨f1, k1⟩ := fd_ok H hG S hxs h8 h11 h1
  obtain ⟨f2, k2⟩ := fd_ok H hG S hxs h8 h11 h2
  rw [← side H hG S hxs h8 hd hk1 f1 k1 hs1, ← side H hG S hxs h8 (S.eC_lt _ hd) hk2 f2 k2 hs2, ← o.he _ hd hi]
  refine (H.he _ fun z hz => ?_).symm
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  obtain ⟨i, hi, e⟩ := mem_iff_get.1 (List.contains_iff_mem.2 hy)
  exact kept_phi S o hxs hd hk1 _ ⟨i, hi, by rw [e]⟩

/-- Such a coloring is impossible when the ring words it can give are ruled out. -/
theorem no_col (hv : C.valid = true) (h9 : C.mc9F xs rp al be mu fd = true) {R : List (ℕ × ℕ)}
    (hR : ∀ e ∈ R, c (o.φ (Dred.get fd e.1)) ≠ c (o.φ (Dred.get fd e.2))) (hd : CRedF C mu R) : False := by
  have hp := hG.hp
  apply hG.hnc
  refine reduce_F_of G C hv hG.hP hp o hd (fun z => ¬ KeptS G (· ∈ xs.map o.φ) z) ?_ c
    (fun u w hu hw h => H.hf u w (not_not.1 hu) (not_not.1 hw) h) (fun z hz => H.he z (not_not.1 hz))
    (fun y => (c (o.φ (Dred.get fd y))).val) (fun y => (c _).isLt) (fun e he h => hR e he (Fin.ext h)) ?_
  · intro z hz hX
    apply hX
    intro w hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    have hxi := List.all_eq_true.1 hxs x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxi
    have hin : C.inner (C.eC x) = true := by
      simp only [Conf.inner, bne_iff_ne, ne_eq] at hxi ⊢
      rw [S.ee _ hxi.1]
      exact fun h => hxi.2 h.symm
    have hK1 : o.K (o.φ x) := ⟨_, hxi.1, hxi.2, rfl⟩
    have hK2 : o.K (G.e (o.φ x)) := ⟨_, S.eC_lt _ hxi.1, hin, (o.he _ hxi.1 hxi.2).symm⟩
    refine ⟨fun h => hz ?_, fun h => hz ?_⟩
    · subst h; exact ⟨hK1, hK2⟩
    · subst h; exact ⟨hK2, by rw [(hp _).1]; exact hK1⟩
  · intro i hi
    unfold Conf.mc9F at h9
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range] at h9
    obtain ⟨hm, hs⟩ := h9 i hi
    obtain ⟨f1, k1⟩ := fd_ok H hG S hxs h8 h11 hm
    have h8' := h8
    unfold Conf.mc8 at h8'
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h8'
    rw [side H hG S hxs h8 (S.ring_lt i hi) (h8'.2 i hi) f1 k1 hs]
end SideCol

end Main

end FCT.Map
