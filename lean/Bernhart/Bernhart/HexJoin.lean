module

public import Bernhart.Join
public import Wheels.Spider

@[expose] public section

/-!
# The contraction for an odd hub with hexagons only

The neighbors of the hub are `n` hexagons, `n` odd. The hub is contracted with the neighbors `0, 2, …, n-3` and with the ring places that these touch
at their two ends. These are all the ring places between two neighbors but one, the place between the neighbors `n-2` and `n-1`. The border between these
two is the extra edge of `join_col`, so that the last place is joined to the hub too (`hex_col`). `reducible_of_hex`: it is enough to look at the
ring colorings that have one color at every second place.
-/

namespace FCT.Map
open Equiv Function FCT.Dred

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D} {C : Conf}

/-- the edges of `X` in the map, each written once -/
theorem darts_list (hG : Good G) (S : C.Spec) (o : Occ C G) {X : ℕ → Prop} (hX : C.CSparse X) :
    ∃ L : List D, (∀ d, (∃ y, X y ∧ o.φ y = d) ↔ d ∈ L ∨ G.e d ∈ L) ∧ L.Pairwise fun a b => b ≠ a ∧ b ≠ G.e a := by
  classical
  have hmem : ∀ y, y ∈ (List.range C.m).filter (fun y => decide (X y ∧ y < C.eC y)) ↔ X y ∧ y < C.eC y := fun y => by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(hX.inner _ h.1).1, h⟩⟩
  refine ⟨((List.range C.m).filter fun y => decide (X y ∧ y < C.eC y)).map o.φ, fun d => ?_, ?_⟩
  · simp only [List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := hX.inner _ hy
      have : C.eC y ≠ y := by simpa [Conf.inner] using h2
      by_cases h : y < C.eC y
      · exact .inl ⟨y, (hmem y).2 ⟨hy, h⟩, rfl⟩
      · exact .inr ⟨_, (hmem _).2 ⟨hX.edge _ hy, by rw [S.ee _ h1]; omega⟩, (o.he _ h1 h2).symm⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, e⟩)
      · exact ⟨y, ((hmem y).1 hy).1, rfl⟩
      · have hy := ((hmem y).1 hy).1
        obtain ⟨h1, h2⟩ := hX.inner _ hy
        exact ⟨_, hX.edge _ hy, by rw [← o.he _ h1 h2, e, ee' hG]⟩
  · rw [List.pairwise_map]
    refine (List.nodup_range.filter _).pairwise_of_forall_ne fun a ha b hb hab => ?_
    have h1 := (hmem a).1 ha; have h2 := (hmem b).1 hb
    obtain ⟨a1, a2⟩ := hX.inner _ h1.1
    obtain ⟨b1, -⟩ := hX.inner _ h2.1
    refine ⟨fun e => hab (o.inj _ b1 _ a1 e).symm, fun e => ?_⟩
    have e := o.inj _ b1 _ (S.eC_lt _ a1) (by rw [e, o.he _ a1 a2])
    rw [e, S.ee _ a1] at h2; omega

/-- **Reducibility from colorings of the map.** Every minimal counterexample in which `C` occurs has a coloring that may go wrong only at the inner edges
`J`, and in which the darts related by `R` have one color. If every ring set that holds such a coloring holds a good one, then `C` is reducible. -/
theorem reducible_of_col (hv : C.valid = true) (hC : C.Conn) {J : ℕ → Prop} (hJ : ∀ y, J y → y < C.m ∧ C.inner y = true) (hJe : ∀ y, J y → J (C.eC y))
    {R : ℕ → ℕ → Prop} (hR : ∀ a b, R a b → a < C.m ∧ b < C.m)
    (hc : ∀ (D : Type) [DecidableEq D] [Finite D] (G : Map D) (_ : Good G) (o : Occ C G), ∃ c : D → Fin 4, (∀ y, c (G.f y) = c y) ∧
      (∀ z, (¬ ∃ y, J y ∧ o.φ y = z) → c (G.e z) ≠ c z) ∧ ∀ a b, R a b → c (o.φ a) = c (o.φ b))
    (H : ∀ Λ : List ℕ → Prop, RingSet C.k Λ → ∀ ψ : ℕ → ℕ, (∀ x, ψ x < 4) → (∀ a b, R a b → ψ (C.face a) = ψ (C.face b)) →
      Λ ((List.range C.k).map ψ) → ∃ v, Λ v ∧ C.Good v) : Reducible C := by
  classical
  intro D _ _ G hG o
  have S := C.spec_of_valid hv
  obtain ⟨c, cf, cn, ce⟩ := hc D G hG o
  have csc : ∀ {u w}, G.f.SameCycle u w → c u = c w := fun h =>
    sameCycle_rec _ (R := fun u w => c u = c w) ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun z => (cf z).symm) h
  let ψ : ℕ → ℕ := fun x => if h : ∃ y < C.m, C.face y = x then (c (o.φ h.choose)).val else 0
  have hψ : ∀ y < C.m, ψ (C.face y) = (c (o.φ y)).val := fun y hy => by
    have h : ∃ z < C.m, C.face z = C.face y := ⟨y, hy, rfl⟩
    simp only [ψ, dite_eq_left h]
    rw [csc (same hG S hC o h.choose_spec.1 hy h.choose_spec.2)]
  have ψ4 : ∀ x, ψ x < 4 := fun x => by simp only [ψ]; split_ifs <;> omega
  apply hG.hnc
  refine reduce_of G C hv hG.hP hG.hp o fun Λ hΛ hall => H Λ hΛ ψ ψ4 ?_ ?_
  · intro a b h
    obtain ⟨h1, h2⟩ := hR _ _ h
    rw [hψ _ h1, hψ _ h2, ce _ _ h]
  · set Pd := G.Outer o.K with hPdef
    have hPe := G.outer_eclosed hG.hp o.K
    have hnX : ∀ z, Pd z → ¬ ∃ y, J y ∧ o.φ y = z := by
      rintro z hz ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := hJ _ hy
      obtain ⟨h3, h4⟩ := hJ _ (hJe _ hy)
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

end FCT.Map
