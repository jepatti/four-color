import FourColorGeometry.H6.H6Words

/-! # H6 (hexagon-tail family), every hub degree `j + 9`, from one Kempe statement per parity

Every hub degree `j + 9 ≥ 10`.  `HO` / `HE` are the statements the certificate build proves (the analogue of the even heptagon's `H`):
every contract-compatible frame word (normalised, accepted by `VO` resp. `VE`) has its trace in the
Kempe co-closure of the good traces of `G0H6.V0`.  Everything else is proved here. -/

namespace FourColor

open _root_.List Hypermap Sym.H6Link

theorem kc_of_map6 {P : List Color → Prop} {et : List Color} (g : EdgePerm)
    (h : KempeCoclosure P (et.map g)) : KempeCoclosure P et := by
  intro P₁ hP₁ hP₁et
  exact h P₁ hP₁ ((hP₁ et hP₁et).1 g)

/-- the frame word of a contract coloring is in the co-closure of the good traces -/
theorem h6_frame_kc
    (HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et)
    (HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et)
    {j : ℕ} (hj0 : j ≠ 0) {w : List Color} (hl : w.length = j + 11) (hO : j % 2 = 0 → CompatO w)
    (hE : j % 2 = 1 → CompatE w) :
    KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) (trace w) := by
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have hw := hO hj
    obtain ⟨H, a1, p0, p1, X, p3, p5, p7, zs, hwe, h1, -⟩ := compatO_form hw
    rw [hwe] at hw ⊢
    obtain ⟨φ, g, hφ, ha, hb, htr⟩ := normalise6 (l := H :: ((zs.flatMap fun r => [r, H]) ++
      [p0, p1, X, p3, X, p5, X, p7])) (Ne.symm h1)
    have hl' : 13 ≤ ((H :: a1 :: H :: ((zs.flatMap fun r => [r, H]) ++
        [p0, p1, X, p3, X, p5, X, p7])).map φ).length := by
      rw [List.length_map, ← hwe, hl]; omega
    have := HO _ (compatO_wordTr (compatO_map hφ hw) ha hb hl')
    rw [htr] at this
    exact kc_of_map6 g this
  · have hw := hE hj
    obtain ⟨H, a1, a2, p0, p1, p2, p4, Y, p6, zs, hwe, h1, -⟩ := compatE_form hw
    rw [hwe] at hw ⊢
    obtain ⟨φ, g, hφ, ha, hb, htr⟩ := normalise6 (l := a2 :: H :: ((zs.flatMap fun r => [r, H]) ++
      [p0, p1, p2, H, p4, Y, p6, H])) h1
    have := HE _ (compatE_wordTr (compatE_map hφ hw) ha hb)
    rw [htr] at this
    exact kc_of_map6 g this

/-- **Coclosure, at the level of the construction map.** -/
theorem h6_coclosure_cp
    (HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et)
    (HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et)
    (j : ℕ) (hj0 : j ≠ 0) (et : List Color)
    (h : (cpmap (h6Prog (j + 2))).map.CcRingTrace
      (listMask (cfcontractMask (cfH6 j)) (ctrenum (h6Prog (j + 2)))) (cpmap (h6Prog (j + 2))).cpring et) :
    KempeCoclosure ((cpmap (h6Prog (j + 2))).map.RingTrace (cpmap (h6Prog (j + 2))).cpring) et := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨hO, hE, hzf⟩ := h6_cc_compat j hk
  have key := h6_frame_kc HO HE hj0 (by rw [length_rotate, length_map, size_ring_cpmap, cprsize_h6]) hO hE
  rw [trace_rotate] at key
  have hl : (trace ((cpmap (h6Prog (j + 2))).cpring.map k)).length = j + 11 := by
    rw [length_trace, length_map, size_ring_cpmap, cprsize_h6]
  exact h6_kc_of_good j hl hzf key

/-- **The coclosure field for `cfH6 j`**, every `j`. -/
theorem h6_hco
    (HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et)
    (HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et)
    (j : ℕ) (hj0 : j ≠ 0) : ∀ et : List Color,
    (cfmap (cfH6 j)).map.CcRingTrace (cfcontract (cfH6 j)) (cfring (cfH6 j)).reverse et →
    KempeCoclosure ((cfmap (cfH6 j)).map.RingTrace (cfring (cfH6 j)).reverse) et := by
  intro et ⟨k, hk, het⟩
  change (cpmap (h6Prog (j + 2))).map.CcColoring
    (listMask (cfcontractMask (cfH6 j)) (ctrenum (h6Prog (j + 2)))) k at hk
  change et = trace ((cpmap (h6Prog (j + 2))).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (h6Prog (j + 2))).map.RingTrace
    (cpmap (h6Prog (j + 2))).cpring.reverse.reverse) et
  rw [List.reverse_reverse]
  exact h6_coclosure_cp HO HE j hj0 et ⟨k, hk, het⟩

/-- **H6 with hub degree `j + 9` (every `j ≥ 1`, i.e. every hub ≥ 10) does not embed in a minimal
counter-example**, given the two Kempe statements `HO`, `HE` (proved by the certificate build).  Hub 9 is the
RSST configuration 344 (the class languages of the search need two run letters). -/
theorem not_embed_h6_of
    (HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et)
    (HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0H6.V0) et) (j : ℕ) (hj0 : j ≠ 0)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfH6 j)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfH6 j)).map Gm h
      {z | (cfmap (cfH6 j)).map.Kernel (cfring (cfH6 j)) z}) : False :=
  not_embed_h6_of_coclosure j (h6_hco HO HE j hj0) hmin hpre

end FourColor

