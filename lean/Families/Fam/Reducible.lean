module

public import Fam.Near

@[expose] public section

/-!
# Reducibility by contracting a sparse set of edges, for configurations of any size

`X` is a set of inner darts of the configuration `C`, closed under crossing the edge. `CSparse C X` lists what has to hold inside
`C`; all of it can be proved for a whole family of configurations at once. `reducible_contract` then reduces the claim
"`C` occurs in no minimal counterexample" to a statement about colorings of the faces of `C` alone.
-/

namespace FCT.Dred.Conf

variable (C : Conf)

/-- The faces of `a` and `b` are joined by at most four kernel faces (`near2` to `near5`), or are neighbors. -/
inductive Sep (a b : ℕ) : Prop
  | adj {p} (h : C.Lk p b) (ha : a < C.m) (e : C.face a = C.face p) : Sep a b
  | adj' {p} (h : C.Lk p a) (hb : b < C.m) (e : C.face b = C.face p) : Sep a b
  | one {p q} (h1 : C.Lk p a) (h2 : C.Lk q b) (e : C.face p = C.face q) : Sep a b
  | two {p s q} (h1 : C.Lk p a) (hs : C.Lk s q) (h2 : C.Lk q b) (e : C.face s = C.face p) : Sep a b
  | three {p s t q} (h1 : C.Lk p a) (hs : C.Lk s t) (ht : C.Lk t q) (h2 : C.Lk q b) (e : C.face s = C.face p) : Sep a b
  | four {p s t r q} (h1 : C.Lk p a) (hs : C.Lk s t) (ht : C.Lk t r) (hr : C.Lk r q) (h2 : C.Lk q b) (e : C.face s = C.face p)
      (hx : ¬ (C.fC (C.nC s) = C.nC (C.eC p) ∧ C.fC (C.nC t) = C.nC s ∧ C.fC (C.nC r) = C.nC t ∧ C.fC (C.nC q) = C.nC r))
      (hy : ¬ (C.fC (C.nC p) = C.nC (C.eC s) ∧ C.fC (C.nC (C.eC s)) = C.nC (C.eC t) ∧ C.fC (C.nC (C.eC t)) = C.nC (C.eC r) ∧
        C.fC (C.nC (C.eC r)) = C.nC (C.eC q))) : Sep a b

/-- `r` steps across darts of `X`, never straight back -/
def XWalk (X : ℕ → Prop) (r : ℕ) (u : ℕ → ℕ) : Prop :=
  (∀ i < r, X (u i)) ∧ ∀ i, i + 1 < r → C.face (C.eC (u i)) = C.face (u (i + 1)) ∧ u (i + 1) ≠ C.eC (u i)

/-- What a set of contracted darts must satisfy inside `C` -/
structure CSparse (X : ℕ → Prop) : Prop where
  inner : ∀ y, X y → y < C.m ∧ C.inner y = true
  edge : ∀ y, X y → X (C.eC y)
  node : ∀ y, X y → ¬ X (C.nC y)
  sep : ∀ y z, X y → X z → C.face y ≠ C.face z → C.Sep y z ∨ C.Sep z y
  short : ∀ u, ¬ C.XWalk X 5 u
  apex : ∀ u, C.XWalk X 4 u → ¬ ((C.inner (C.nC (u 1)) = true → C.fC (C.nC (u 1)) = C.nC (u 0)) ∧
    (C.inner (C.nC (u 2)) = true → C.fC (C.nC (u 2)) = C.nC (u 1)) ∧ (C.inner (C.nC (u 3)) = true → C.fC (C.nC (u 3)) = C.nC (u 2)) ∧
    (C.inner (C.nC (u 0)) = true → C.inner (C.fC (C.nC (u 0))) = true → C.fC (C.fC (C.nC (u 0))) = C.nC (u 3)))

end FCT.Dred.Conf

namespace FCT.Map

open Equiv Function FCT.Dred

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D} {C : Conf}

theorem sep_sound (hG : Good G) (S : C.Spec) (hC : C.Conn) (o : Occ C G) {a b : ℕ} (h : C.Sep a b)
    (e : G.f.SameCycle (o.φ a) (o.φ b)) : C.face a = C.face b := by
  cases h with
  | adj h ha e' => exact absurd e (across hG S hC o h (same hG S hC o h.1 ha e'.symm))
  | adj' h hb e' => exact absurd e.symm (across hG S hC o h (same hG S hC o h.1 hb e'.symm))
  | one h1 h2 e' => exact near2 hG S hC o h1 h2 e' e
  | two h1 hs h2 e' => exact near3 hG S hC o h1 hs h2 e' e
  | three h1 hs ht h2 e' => exact near4 hG S hC o h1 hs ht h2 e' e
  | four h1 hs ht hr h2 e' hx hy => exact near5 hG S hC o h1 hs ht hr h2 e' hx hy e

theorem sparse_of (hG : Good G) (S : C.Spec) (hC : C.Conn) (o : Occ C G) {X : ℕ → Prop} (hX : C.CSparse X) :
    Sparse G fun d => ∃ y, X y ∧ o.φ y = d := by
  have lift : ∀ {r u}, Walk G (fun d => ∃ y, X y ∧ o.φ y = d) r u → Reduced G r u →
      ∃ v, C.XWalk X r v ∧ ∀ i < r, o.φ (v i) = u i := by
    intro r u w rd
    have h : ∀ i, ∃ y, i < r → X y ∧ o.φ y = u i := fun i => by
      by_cases hi : i < r
      · obtain ⟨y, h1, h2⟩ := w.1 i hi; exact ⟨y, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose v hv using h
    refine ⟨v, ⟨fun i hi => (hv i hi).1, fun i hi => ?_⟩, fun i hi => (hv i hi).2⟩
    obtain ⟨x1, e1⟩ := hv i (by omega)
    obtain ⟨x2, e2⟩ := hv (i + 1) hi
    obtain ⟨l1, n1⟩ := hX.inner _ x1
    have he : G.e (u i) = o.φ (C.eC (v i)) := by rw [← e1, o.he _ l1 n1]
    refine ⟨?_, fun h => rd i hi (by rw [he, ← h, e2])⟩
    by_contra hne
    have h2 := w.2 i hi
    rw [he, ← e2] at h2
    rcases hX.sep _ _ (hX.edge _ x1) x2 hne with k | k
    · exact hne (sep_sound hG S hC o k h2)
    · exact hne (sep_sound hG S hC o k h2.symm).symm
  refine ⟨?_, ?_, fun u w rd => ?_, fun u w rd h => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hX.edge _ hy, (o.he _ (hX.inner _ hy).1 (hX.inner _ hy).2).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, e⟩
    rw [o.hn _ (hX.inner _ hy).1] at e
    have := o.inj _ (hX.inner _ hz).1 _ (S.nC_lt _ (hX.inner _ hy).1) e
    exact hX.node _ hy (this ▸ hz)
  · obtain ⟨v, hv, -⟩ := lift w rd
    exact hX.short v hv
  · obtain ⟨v, hv, e⟩ := lift w rd
    have lt : ∀ i < 4, v i < C.m := fun i hi => (hX.inner _ (hv.1 i hi)).1
    have nl : ∀ i < 4, C.nC (v i) < C.m := fun i hi => S.nC_lt _ (lt i hi)
    have fl : ∀ {y}, y < C.m → C.fC y < C.m := fun hy => S.ni_lt _ (S.eC_lt _ hy)
    have nn : ∀ i < 4, G.n (u i) = o.φ (C.nC (v i)) := fun i hi => by rw [← e i hi, o.hn _ (lt i hi)]
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [nn 0 (by omega), nn 1 (by omega)] at h1
    rw [nn 1 (by omega), nn 2 (by omega)] at h2
    rw [nn 2 (by omega), nn 3 (by omega)] at h3
    rw [nn 0 (by omega), nn 3 (by omega)] at h4
    refine hX.apex v hv ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_, fun hi hi' => ?_⟩
    · rw [f_occ hG S o (nl 1 (by omega)) hi] at h1; exact o.inj _ (fl (nl 1 (by omega))) _ (nl 0 (by omega)) h1
    · rw [f_occ hG S o (nl 2 (by omega)) hi] at h2; exact o.inj _ (fl (nl 2 (by omega))) _ (nl 1 (by omega)) h2
    · rw [f_occ hG S o (nl 3 (by omega)) hi] at h3; exact o.inj _ (fl (nl 3 (by omega))) _ (nl 2 (by omega)) h3
    · have l0 := nl 0 (by omega)
      rw [f_occ hG S o l0 hi, f_occ hG S o (fl l0) hi'] at h4
      exact o.inj _ (fl (fl l0)) _ (nl 3 (by omega)) h4

/-- **Reducibility by contraction.** `ψ` colors the faces of `C`: equal across `X`, different across the other inner edges. If
every ring set that holds the ring colors of such a `ψ` holds a good ring vector, then `C` is reducible. -/
theorem reducible_contract (hv : C.valid = true) (hC : C.Conn) {X : ℕ → Prop} (hX : C.CSparse X) {xs : List ℕ} (hne : xs ≠ [])
    (hxl : ∀ y ∈ xs, X y) (hxs : ∀ y, X y → y ∈ xs ∨ C.eC y ∈ xs) (hd : xs.Pairwise fun a b => b ≠ a ∧ b ≠ C.eC a)
    (H : ∀ Λ : List ℕ → Prop, RingSet C.k Λ → ∀ ψ : ℕ → ℕ, (∀ x, ψ x < 4) →
      (∀ y < C.m, C.inner y = true → ¬ X y → ψ (C.face (C.eC y)) ≠ ψ (C.face y)) → (∀ y, X y → ψ (C.face (C.eC y)) = ψ (C.face y)) →
      Λ ((List.range C.k).map ψ) → ∃ v, Λ v ∧ C.Good v) : Reducible C := by
  classical
  intro D _ _ G hG o
  have S := C.spec_of_valid hv
  obtain ⟨c, cf, cn, ce⟩ := contract_col hG (sparse_of hG S hC o hX) (L := xs.map o.φ) (by simpa using hne) (by
    intro d
    simp only [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := hX.inner _ hy
      rcases hxs y hy with h | h
      · exact Or.inl ⟨y, h, rfl⟩
      · exact Or.inr ⟨_, h, (o.he _ h1 h2).symm⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, e⟩)
      · exact ⟨y, hxl y hy, rfl⟩
      · obtain ⟨h1, h2⟩ := hX.inner _ (hxl y hy)
        exact ⟨_, hX.edge _ (hxl y hy), by rw [← o.he _ h1 h2, e, ee' hG]⟩) (by
    rw [List.pairwise_map]
    refine hd.imp_of_mem fun {a b} ha hb h => ?_
    obtain ⟨a1, a2⟩ := hX.inner _ (hxl a ha)
    obtain ⟨b1, -⟩ := hX.inner _ (hxl b hb)
    exact ⟨fun e => h.1 (o.inj _ b1 _ a1 e), fun e => h.2 (o.inj _ b1 _ (S.eC_lt _ a1) (by rw [e, o.he _ a1 a2]))⟩)
  have csc : ∀ {u w}, G.f.SameCycle u w → c u = c w := fun h =>
    sameCycle_rec _ (R := fun u w => c u = c w) ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun z => (cf z).symm) h
  let ψ : ℕ → ℕ := fun x => if h : ∃ y < C.m, C.face y = x then (c (o.φ h.choose)).val else 0
  have hψ : ∀ y < C.m, ψ (C.face y) = (c (o.φ y)).val := fun y hy => by
    have h : ∃ z < C.m, C.face z = C.face y := ⟨y, hy, rfl⟩
    simp only [ψ, dite_eq_left h]
    rw [csc (same hG S hC o h.choose_spec.1 hy h.choose_spec.2)]
  have ψ4 : ∀ x, ψ x < 4 := fun x => by simp only [ψ]; split_ifs <;> omega
  apply hG.hnc
  refine reduce_of G C hv hG.hP hG.hp o fun Λ hΛ hall => H Λ hΛ ψ ψ4 ?_ ?_ ?_
  · intro y hy hi hx
    rw [hψ _ (S.eC_lt _ hy), hψ _ hy, ← o.he _ hy hi]
    refine fun h => cn (o.φ y) ?_ (Fin.ext h)
    rintro ⟨z, hz, e⟩
    exact hx (o.inj _ (hX.inner _ hz).1 _ hy e ▸ hz)
  · intro y hy
    obtain ⟨h1, h2⟩ := hX.inner _ hy
    rw [hψ _ (S.eC_lt _ h1), hψ _ h1, ← o.he _ h1 h2, ce _ ⟨y, hy, rfl⟩]
  · set Pd := G.Outer o.K with hPdef
    have hPe := G.outer_eclosed hG.hp o.K
    have hnX : ∀ z, Pd z → ¬ ∃ y, X y ∧ o.φ y = z := by
      rintro z hz ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := hX.inner _ hy
      obtain ⟨h3, h4⟩ := hX.inner _ (hX.edge _ hy)
      exact hz ⟨⟨y, h1, h2, rfl⟩, ⟨_, h3, h4, (o.he _ h1 h2).symm⟩⟩
    let κO : {z // Pd z} → Fin 4 := fun z => c z.val
    have hκO : (G.shrink Pd).Coloring κO := by
      intro z
      refine ⟨?_, ?_⟩
      · have ef : (G.shrink Pd).f z = ⟨frPerm G.f Pd z.val, (frPerm_mem_iff G.f Pd z.val).2 z.2⟩ :=
          Subtype.ext (G.shrink_f Pd _)
        rw [ef]
        show c (frPerm G.f Pd z.val) = c z.val
        obtain ⟨j, -, hj, -, -⟩ := isFR_frPerm G.f Pd z.2
        refine csc ?_
        rw [hj]; exact (sameCycle_iter _ _ _).symm
      · have e1 : (G.shrink Pd).e z = ⟨G.e z.val, (hPe z.val).2 z.2⟩ := Subtype.ext (G.shrink_e hG.hp hPe _)
        rw [e1]
        exact cn _ (hnX _ z.2)
    have hvO := hall κO hκO
    have : o.vecL κO = (List.range C.k).map ψ := by
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      have hcut := S.ring_cut i hi
      have hr := S.ring_lt i hi
      have hPr : Pd (o.φ (C.ring i)) := fun h => by
        obtain ⟨y', hy', hin', e⟩ := h.1
        rw [o.inj _ hy' _ hr e, hcut] at hin'
        exact absurd hin' (by simp)
      have hr' := hψ _ hr
      rw [S.ring_face i hi] at hr'
      rw [liftCol_of κO hPr]; exact hr'.symm
    rwa [this] at hvO

/-- The same with the list of darts chosen here. -/
theorem reducible_of_sparse (hv : C.valid = true) (hC : C.Conn) {X : ℕ → Prop} (hX : C.CSparse X) (hne : ∃ y, X y)
    (H : ∀ Λ : List ℕ → Prop, RingSet C.k Λ → ∀ ψ : ℕ → ℕ, (∀ x, ψ x < 4) →
      (∀ y < C.m, C.inner y = true → ¬ X y → ψ (C.face (C.eC y)) ≠ ψ (C.face y)) → (∀ y, X y → ψ (C.face (C.eC y)) = ψ (C.face y)) →
      Λ ((List.range C.k).map ψ) → ∃ v, Λ v ∧ C.Good v) : Reducible C := by
  classical
  have S := C.spec_of_valid hv
  have hmem : ∀ y, y ∈ (List.range C.m).filter (fun y => decide (X y ∧ y < C.eC y)) ↔ X y ∧ y < C.eC y := fun y => by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(hX.inner _ h.1).1, h⟩⟩
  have hor : ∀ y, X y → y < C.eC y ∨ C.eC y < C.eC (C.eC y) := fun y hy => by
    obtain ⟨h1, h2⟩ := hX.inner _ hy
    rw [S.ee _ h1]
    have : C.eC y ≠ y := by simpa [Conf.inner] using h2
    omega
  refine reducible_contract hv hC hX (xs := (List.range C.m).filter fun y => decide (X y ∧ y < C.eC y)) ?_
    (fun y hy => ((hmem y).1 hy).1) (fun y hy => ?_) ?_ H
  · obtain ⟨y, hy⟩ := hne
    rcases hor y hy with h | h
    · exact List.ne_nil_of_mem ((hmem y).2 ⟨hy, h⟩)
    · exact List.ne_nil_of_mem ((hmem _).2 ⟨hX.edge _ hy, h⟩)
  · rcases hor y hy with h | h
    · exact .inl ((hmem y).2 ⟨hy, h⟩)
    · exact .inr ((hmem _).2 ⟨hX.edge _ hy, h⟩)
  · refine (List.nodup_range.filter _).pairwise_of_forall_ne fun a ha b hb hab => ⟨hab.symm, ?_⟩
    rintro rfl
    have h1 := ((hmem a).1 ha)
    have h2 := ((hmem _).1 hb).2
    rw [S.ee _ (hX.inner _ h1.1).1] at h2
    omega

end FCT.Map
