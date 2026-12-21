import FCT.EdgeOps
import FCT.Perm.FirstReturn

/-!
# Removing a set of edges at once ("faces just lose darts")

For a plain map `M` and a set `K` of darts closed under `e` (the darts we keep), `M.ctr K` keeps
`e` on `K`, lets every face lose the darts outside `K` (first return of `f` to `K`), and leaves the
removed darts isolated. Nodes are whatever `n ∘ f ∘ e = id` forces: removing an edge between two
nodes merges them, so removing all edges inside a configuration shrinks it to one node.

* `defect_ctr_le`: the Euler defect never grows (one `contractIso` per removed edge, in any order),
  so `M.ctr K` is planar when `M` is.
* `M.shrink K`: the same map on the subtype `K` (isolated darts dropped): planar, plain,
  bridgeless whenever `M` is, and smaller when something was removed.

Ours; nothing here comes from the Lean port.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function Relation

universe u

namespace Map

variable {D : Type u}

/-- A map is determined by its `e` and `f`. -/
theorem ext_ef {M N : Map D} (he : M.e = N.e) (hf : M.f = N.f) : M = N := by
  obtain ⟨e, n, f, h⟩ := M
  obtain ⟨e', n', f', h'⟩ := N
  simp only at he hf
  subst he hf
  have : n = n' := by
    ext x
    have h1 := h (e⁻¹ (f⁻¹ x))
    have h2 := h' (e⁻¹ (f⁻¹ x))
    rw [show f (e (e⁻¹ (f⁻¹ x))) = x by simp] at h1 h2
    rw [h1, h2]
  subst this; rfl

variable [DecidableEq D] (M : Map D)

theorem isoNF_f {y : D} (hy : M.e y = y) : (M.isoNF y).f = skip1 M.f y := by
  unfold isoNF skip1
  split_ifs with h
  · have : M.f y = y := by
      rw [M.f_eq_inv_n_of_e hy]
      conv_lhs => rw [← h]
      simp
    rw [this, swap_self]; rfl
  · show swap y (M.n⁻¹ y) * M.f = _
    rw [M.f_eq_inv_n_of_e hy]

theorem contractIso_e (x : D) : (M.contractIso x).e = M.e * swap x (M.e x) := by
  unfold contractIso; rw [isoNF_e, isoNF_e]; rfl

theorem contractIso_f (x : D) (hx : M.e (M.e x) = x) :
    (M.contractIso x).f = skip1 (skip1 M.f x) (M.e x) := by
  unfold contractIso
  have h1 : (M.stepEN x (M.e x)).e x = x := by
    show M.e (swap x (M.e x) x) = x; rw [swap_apply_left, hx]
  have h2 : ((M.stepEN x (M.e x)).isoNF x).e (M.e x) = M.e x := by
    rw [isoNF_e]; show M.e (swap x (M.e x) (M.e x)) = M.e x; rw [swap_apply_right]
  rw [isoNF_f _ h2, isoNF_f _ h1]; rfl

theorem defect_contractIso_le [Finite D] (x : D) (hx1 : M.e (M.e x) = x) (hx2 : M.e x ≠ x) :
    (M.contractIso x).defect ≤ M.defect := by
  have hxy : x ≠ M.e x := Ne.symm hx2
  have hsc : M.e.SameCycle x (M.e x) := (Perm.SameCycle.refl _ _).apply_right
  have f1 : (M.stepEN x (M.e x)).e x = x := by
    show M.e (swap x (M.e x) x) = x; rw [swap_apply_left, hx1]
  have f2 : (M.stepEN x (M.e x)).e (M.e x) = M.e x := by
    show M.e (swap x (M.e x) (M.e x)) = M.e x; rw [swap_apply_right]
  have s1 : (M.stepEN x (M.e x)).defect ≤ M.defect := by
    by_cases hl : M.n.SameCycle x (M.e x)
    · exact defect_stepEN_le M x (M.e x) hxy hsc hl
    apply le_of_eq
    apply defect_stepEN_eq_of_split_merge M x (M.e x) hsc hl hxy
    apply conn_of_sameCycle_n
    show (swap x (M.e x) * M.n).SameCycle x (M.e x)
    rw [swap_mul_eq_mul_swap]
    set p := M.n⁻¹ x
    set q := M.n⁻¹ (M.e x)
    have hpq : ¬ M.n.SameCycle p q := by
      intro h; apply hl
      have := (Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h))
      simpa [p, q] using this
    have h := sameCycle_swapR_of_not M.n p q hpq
    have h2 := Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h)
    have ep : (M.n * swap p q) p = M.e x := by simp [p, q]
    have eq : (M.n * swap p q) q = x := by simp [p, q]
    unfold swapR at h2
    rw [ep, eq] at h2
    exact h2.symm
  have s2 := (M.stepEN x (M.e x)).defect_isoNF_le f1
  have s3 := ((M.stepEN x (M.e x)).isoNF x).defect_isoNF_le (x := M.e x)
    (by rw [isoNF_e]; exact f2)
  have s3' : (M.contractIso x).defect ≤ ((M.stepEN x (M.e x)).isoNF x).defect := s3
  omega

/-! ### Contracting a set of edges -/

variable [Finite D]

/-- Keep the darts of `K`: `e` restricted, faces lose the other darts, the rest isolated. -/
noncomputable def ctr (K : D → Prop) : Map D :=
  ⟨frPerm M.e K, (frPerm M.f K * frPerm M.e K)⁻¹, frPerm M.f K, fun x => by simp⟩

/-- `K` is closed under `e`. -/
def EClosed (K : D → Prop) : Prop := ∀ z, K (M.e z) ↔ K z

theorem ctr_e_of_mem (_hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) {z : D} (hz : K z) :
    (M.ctr K).e z = M.e z :=
  frPerm_eq_of_mem M.e K hz ((hK z).2 hz)

theorem ctr_e_of_not {K : D → Prop} {z : D} (hz : ¬ K z) : (M.ctr K).e z = z :=
  frPerm_of_not M.e K hz

theorem ctr_iso {K : D → Prop} {z : D} (hz : ¬ K z) :
    (M.ctr K).e z = z ∧ (M.ctr K).n z = z ∧ (M.ctr K).f z = z := by
  have he : (M.ctr K).e z = z := frPerm_of_not M.e K hz
  have hf : (M.ctr K).f z = z := frPerm_of_not M.f K hz
  refine ⟨he, ?_, hf⟩
  have := (M.ctr K).nfe z
  rwa [he, hf] at this

theorem ctr_true : M.ctr (fun _ => True) = M := by
  apply ext_ef
  · ext z; exact frPerm_eq_of_mem M.e (fun _ => True) (x := z) trivial trivial
  · ext z; exact frPerm_eq_of_mem M.f (fun _ => True) (x := z) trivial trivial

/-- Keep everything except the edges of the darts in `L`. -/
def keepL : List D → D → Prop
  | [], _ => True
  | x :: L, z => (keepL L z ∧ z ≠ x) ∧ z ≠ M.e x

theorem keepL_eclosed (hp : M.Plain) (L : List D) : M.EClosed (M.keepL L) := by
  induction L with
  | nil => intro z; simp [keepL]
  | cons x L ih =>
    intro z
    simp only [keepL]
    rw [ih z]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun e => h3 (by rw [e])⟩, fun e => h2 (by rw [e, (hp x).1])⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, fun e => h3 (by rw [← e, (hp z).1])⟩, fun e => h2 (M.e.injective e)⟩

theorem ctr_cons (hp : M.Plain) (L : List D) (x : D) (hx : M.keepL L x) :
    M.ctr (M.keepL (x :: L)) = (M.ctr (M.keepL L)).contractIso x := by
  have hK := M.keepL_eclosed hp L
  have hex : (M.ctr (M.keepL L)).e x = M.e x := M.ctr_e_of_mem hp hK hx
  apply ext_ef
  · rw [contractIso_e, hex]
    ext z
    show frPerm M.e (M.keepL (x :: L)) z = (frPerm M.e (M.keepL L)) (swap x (M.e x) z)
    by_cases hzx : z = x
    · subst hzx
      rw [swap_apply_left, frPerm_of_not M.e _ (fun h => h.1.2 rfl),
        frPerm_eq_of_mem M.e _ ((hK z).2 hx) (by rw [(hp z).1]; exact hx), (hp z).1]
    by_cases hzy : z = M.e x
    · subst hzy
      rw [swap_apply_right, frPerm_of_not M.e _ (fun h => h.2 rfl)]
      exact (M.ctr_e_of_mem hp hK hx).symm
    rw [swap_apply_of_ne_of_ne hzx hzy]
    by_cases hz : M.keepL L z
    · have hz' : M.keepL (x :: L) z := ⟨⟨hz, hzx⟩, hzy⟩
      rw [frPerm_eq_of_mem M.e _ hz' ((M.keepL_eclosed hp (x :: L) z).2 hz')]
      exact (M.ctr_e_of_mem hp hK hz).symm
    · rw [frPerm_of_not M.e _ (fun h => hz h.1.1)]
      exact (M.ctr_e_of_not hz).symm
  · have hx1 : (M.ctr (M.keepL L)).e ((M.ctr (M.keepL L)).e x) = x := by
      rw [hex]; exact (M.ctr_e_of_mem hp hK ((hK x).2 hx)).trans (hp x).1
    rw [contractIso_f _ x hx1, hex]
    show frPerm M.f (M.keepL (x :: L)) = _
    have : M.keepL (x :: L) = fun z => (fun z => M.keepL L z ∧ z ≠ x) z ∧ z ≠ M.e x := rfl
    rw [this, frPerm_skip, frPerm_skip]; rfl

theorem defect_ctr_keepL_le (hp : M.Plain) (L : List D) :
    (M.ctr (M.keepL L)).defect ≤ M.defect := by
  induction L with
  | nil => show (M.ctr fun _ => True).defect ≤ _; rw [ctr_true]
  | cons x L ih =>
    by_cases hx : M.keepL L x
    · rw [M.ctr_cons hp L x hx]
      have hK := M.keepL_eclosed hp L
      have hex : (M.ctr (M.keepL L)).e x = M.e x := M.ctr_e_of_mem hp hK hx
      refine le_trans (defect_contractIso_le _ x ?_ ?_) ih
      · rw [hex]; exact (M.ctr_e_of_mem hp hK ((hK x).2 hx)).trans (hp x).1
      · rw [hex]; exact (hp x).2
    · have : M.keepL (x :: L) = M.keepL L := by
        funext z; apply propext
        refine ⟨fun h => h.1.1, fun h => ⟨⟨h, fun e => hx (e ▸ h)⟩, fun e => ?_⟩⟩
        exact hx ((M.keepL_eclosed hp L x).1 (e ▸ h))
      rw [this]; exact ih

/-- **Removing edges never raises the Euler defect.** -/
theorem defect_ctr_le (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) :
    (M.ctr K).defect ≤ M.defect := by
  classical
  have : Fintype D := Fintype.ofFinite D
  set L := (Finset.univ.filter (fun z => ¬ K z)).toList
  have hL : M.keepL L = K := by
    have key : ∀ (L' : List D), M.keepL L' = fun z => ∀ y ∈ L', z ≠ y ∧ z ≠ M.e y := by
      intro L'
      induction L' with
      | nil => funext z; simp [keepL]
      | cons x L' ih =>
        funext z; simp only [keepL, ih, List.mem_cons, forall_eq_or_imp]; apply propext; tauto
    rw [key]; funext z; apply propext
    constructor
    · intro h; by_contra hz
      exact (h z (by simp [L, hz])).1 rfl
    · intro hz y hy
      have hy' : ¬ K y := by simpa [L] using hy
      refine ⟨fun e => hy' (e ▸ hz), fun e => hy' ?_⟩
      rw [← hK y, ← e]; exact hz
  rw [← hL]; exact M.defect_ctr_keepL_le hp L

/-! ### The shrunk map on the kept darts -/

theorem ctr_invariant (K : D → Prop) : (M.ctr K).Invariant K :=
  invariant_of_iso K fun _ hz => M.ctr_iso hz

/-- The map on the kept darts only. -/
noncomputable def shrink (K : D → Prop) : Map {z // K z} := (M.ctr K).restrict (M.ctr_invariant K)

theorem shrink_e (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (z : {z // K z}) :
    ((M.shrink K).e z).1 = M.e z.1 := M.ctr_e_of_mem hp hK z.2

theorem shrink_f (K : D → Prop) (z : {z // K z}) :
    ((M.shrink K).f z).1 = frPerm M.f K z.1 := rfl

theorem planar_shrink (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (hM : M.Planar) :
    (M.shrink K).Planar := by
  classical
  rw [planar_iff_defect] at hM ⊢
  unfold shrink
  rw [defect_drop_isolated _ (fun _ hz => M.ctr_iso hz)]
  have := M.defect_ctr_le hp hK
  omega

theorem plain_shrink (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) : (M.shrink K).Plain := by
  intro z
  refine ⟨Subtype.ext ?_, fun h => (hp z.1).2 ?_⟩
  · rw [shrink_e M hp hK, shrink_e M hp hK]; exact (hp z.1).1
  · rw [← shrink_e M hp hK, h]

theorem bridgeless_shrink (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K)
    (hb : M.Bridgeless) : (M.shrink K).Bridgeless := by
  intro z h
  apply hb z.1
  have h1 : (frPerm M.f K).SameCycle z.1 ((M.shrink K).e z).1 :=
    (Perm.sameCycle_subtypePerm (h := (M.ctr_invariant K).f)).1 h
  rw [shrink_e M hp hK] at h1
  exact sameCycle_of_frPerm M.f K h1

theorem card_shrink_lt {K : D → Prop} {z : D} (hz : ¬ K z) :
    Nat.card {z // K z} < Nat.card D := by
  classical
  have : Fintype D := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt hz

end Map

end FCT
