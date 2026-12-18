import FourColorGeometry.Fan3N.F3Words

/-! # The n − 3 fan, every hub degree `n = m + 6 ≥ 12`, from one Kempe statement per parity

`HE` / `HO` are the statements the certificate build proves (`FanEAll.H`, `FanOAll.H`): every
contract-compatible frame word (normalised, accepted by `VE` resp. `VO`) has its trace in the Kempe
co-closure of the good traces of `G0Fan.V0`.  Everything else is proved here. -/

namespace FourColor

open _root_.List Hypermap Sym.Fan3Link

theorem kc_of_map3 {P : List Color → Prop} {et : List Color} (g : EdgePerm)
    (h : KempeCoclosure P (et.map g)) : KempeCoclosure P et := by
  intro P₁ hP₁ hP₁et
  exact h P₁ hP₁ ((hP₁ et hP₁et).1 g)

theorem f3_frame_kc
    (HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et)
    (HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et)
    {m : ℕ} {w : List Color} (hE : m % 2 = 0 → CompatE w) (hO : m % 2 = 1 → CompatO w) :
    KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) (trace w) := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hw := hE hm
    obtain ⟨a, b, l, hab, rfl⟩ := compatE_lead hw
    obtain ⟨φ, g, hφ, ha, hb, htr⟩ := Sym.H6Link.normalise6 (l := l) hab
    have := HE _ (compatE_wordTr (compatE_map hφ hw) ha hb)
    rw [htr] at this
    exact kc_of_map3 g this
  · have hw := hO hm
    obtain ⟨a, b, l, hab, rfl⟩ := compatO_lead hw
    obtain ⟨φ, g, hφ, ha, hb, htr⟩ := Sym.H6Link.normalise6 (l := l) hab
    have := HO _ (compatO_wordTr (compatO_map hφ hw) ha hb)
    rw [htr] at this
    exact kc_of_map3 g this

theorem f3_coclosure_cp
    (HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et)
    (HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et)
    (m : ℕ) (hm : 6 ≤ m) (et : List Color)
    (h : (cpmap (fan3N (m + 6))).map.CcRingTrace
      (listMask (cfcontractMask (cfFan3N m)) (ctrenum (fan3N (m + 6)))) (cpmap (fan3N (m + 6))).cpring et) :
    KempeCoclosure ((cpmap (fan3N (m + 6))).map.RingTrace (cpmap (fan3N (m + 6))).cpring) et := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨hE, hO, hzf⟩ := f3_cc_compat m hm hk
  have key := f3_frame_kc HE HO hE hO
  rw [trace_rotate] at key
  have hl : (trace ((cpmap (fan3N (m + 6))).cpring.map k)).length = m + 7 := by
    rw [length_trace, length_map, size_ring_cpmap, cprsize_fan3]
  exact f3_kc_of_good m (by omega) hl hzf key

theorem f3_hco
    (HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et)
    (HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et)
    (m : ℕ) (hm : 6 ≤ m) : ∀ et : List Color,
    (cfmap (cfFan3N m)).map.CcRingTrace (cfcontract (cfFan3N m)) (cfring (cfFan3N m)).reverse et →
    KempeCoclosure ((cfmap (cfFan3N m)).map.RingTrace (cfring (cfFan3N m)).reverse) et := by
  intro et ⟨k, hk, het⟩
  change (cpmap (fan3N (m + 6))).map.CcColoring
    (listMask (cfcontractMask (cfFan3N m)) (ctrenum (fan3N (m + 6)))) k at hk
  change et = trace ((cpmap (fan3N (m + 6))).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (fan3N (m + 6))).map.RingTrace
    (cpmap (fan3N (m + 6))).cpring.reverse.reverse) et
  rw [List.reverse_reverse]
  exact f3_coclosure_cp HE HO m hm et ⟨k, hk, het⟩

/-- **The n − 3 fan with hub degree `m + 6 ≥ 12` does not embed in a minimal counter-example**, given
the two Kempe statements `HE`, `HO` (proved by the certificate build). -/
theorem not_embed_fan3_of
    (HE : ∀ et, Sym.WordTr VE et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et)
    (HO : ∀ et, Sym.WordTr VO et → KempeCoclosure (Sym.GoodTr Sym.G0Fan.V0) et) (m : ℕ) (hm : 6 ≤ m)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfFan3N m)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfFan3N m)).map Gm h
      {z | (cfmap (cfFan3N m)).map.Kernel (cfring (cfFan3N m)) z}) : False :=
  not_embed_fan3_of_coclosure m (f3_hco HE HO m hm) hmin hpre

end FourColor

