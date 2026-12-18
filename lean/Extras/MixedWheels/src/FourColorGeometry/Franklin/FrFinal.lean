import FourColorGeometry.Franklin.FrCompat

/-! # Franklin's wheel `6^(n-2) 5 5` around a hub of degree `n`, every `n ≥ 5`

One Kempe statement (`Sym.FrK.H`, proved from the class certificate in `FrKempe`) covers every hub
degree; everything else (legality, sparseness, contract colorings, the ring-trace link) is proved
for every `m` in the files this one imports. -/

namespace FourColor

open _root_.List Hypermap Sym.FrLink

theorem kc_of_mapF {P : List Color → Prop} {et : List Color} (g : EdgePerm)
    (h : KempeCoclosure P (et.map g)) : KempeCoclosure P et := by
  intro P₁ hP₁ hP₁et
  exact h P₁ hP₁ ((hP₁ et hP₁et).1 g)

theorem fr_frame_kc {w : List Color} (hw : CompatFr w) :
    KempeCoclosure (Sym.GoodTr Sym.FrK.V0) (trace w) := by
  obtain ⟨a, b, l, hab, rfl⟩ := compatFr_lead hw
  obtain ⟨φ, g, hφ, ha, hb, htr⟩ := normaliseFr (l := l) hab
  have := Sym.FrK.H _ (compatFr_wordTr (compatFr_map hφ hw) ha hb)
  rw [htr] at this
  exact kc_of_mapF g this

theorem fr_hco (m : ℕ) : ∀ et : List Color,
    (cfmap (cfFr m)).map.CcRingTrace (cfcontract (cfFr m)) (cfring (cfFr m)).reverse et →
    KempeCoclosure ((cfmap (cfFr m)).map.RingTrace (cfring (cfFr m)).reverse) et := by
  intro et ⟨k, hk, het⟩
  change (cpmap (frN m)).map.CcColoring
    (listMask (cfcontractMask (cfFr m)) (ctrenum (frN m))) k at hk
  change et = trace ((cpmap (frN m)).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (frN m)).map.RingTrace
    (cpmap (frN m)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨hC, hzf⟩ := fr_cc_compat m hk
  have key := fr_frame_kc hC
  rw [trace_rotate] at key
  have hl : (trace ((cpmap (frN m)).cpring.map k)).length = 2 * m + 8 := by
    rw [length_trace]; erw [length_map, size_ring_cpmap, cprsize_frN]
  exact fr_kc_of_good m hl hzf key

/-- **Franklin's wheel (a hub of degree `m + 5` surrounded by `m + 3` hexagons and two adjacent
pentagons) does not embed in a minimal counterexample**, for every `m`, i.e. every hub degree
`n ≥ 5`. -/
theorem not_embed_fr (m : ℕ)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfFr m)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfFr m)).map Gm h
      {z | (cfmap (cfFr m)).map.Kernel (cfring (cfFr m)) z}) : False :=
  not_embed_fr_of_coclosure m (fr_hco m) hmin hpre

end FourColor
