module

public import Bernhart.Class

@[expose] public section

/-!
# A long run of pentagons can be shortened by two

Suppose that every second ring place along a run of pentagons has the color of the hub. If two neighbors of the hub are deleted from the run,
the trace of the ring loses two equal letters in a row, and every Kempe exchange on the shorter ring is one on the longer ring that keeps the two
letters equal (`ms_twin`). A good coloring of the shorter ring, in which the hub has the color of the ring place at the cut, gives one of the
longer ring (`urun_long`). So `KCp L` gives the same for the longer ring: `kc_long`. `GoodP` and `KCp` are `Good` and `KC` with a *pinned* hub: it has
the color of the first ring place.
-/

namespace Bernhart
open List Fam Fam.Color Fam.Sym

theorem ms_append {v : Shape} : ∀ {w : Shape} {t : List Color}, MS t (v ++ w) → ∃ a b, t = a ++ b ∧ MS a v ∧ MS b w
  | .nil, t, h => ⟨t, [], by simp, h, .nil⟩
  | .skip w, t, h => by
    obtain _ | @⟨et, _, h⟩ | _ := (h : MS t (.skip (v ++ w)))
    obtain ⟨a, b, rfl, h1, h2⟩ := ms_append h
    exact ⟨a, b ++ [c1], by simp, h1, .skip h2⟩
  | .pair w w1 s, t, h => by
    obtain _ | _ | @⟨et, _, et1, _, x, y, _, h, h', hx, hy, hp⟩ := (h : MS t (.pair (v ++ w) w1 s))
    obtain ⟨a, b, rfl, h1, h2⟩ := ms_append h
    exact ⟨a, b ++ x :: et1 ++ [y], by simp, h1, .pair h2 h' hx hy hp⟩

theorem pop_same {x y z : Color} {s t : Bool} (hx : Brk x) (hy : Brk y) (hz : Brk z) (h : PopOK s x y) (h' : PopOK t z y) : PopOK (s ^^ t) x z := by
  have : ∀ (x y z : Color) (s t : Bool), Brk x → Brk y → Brk z → PopOK s x y → PopOK t z y → PopOK (s ^^ t) x z := by
    intro x y z s t; cases s <;> cases t <;> revert x y z <;> unfold Brk PopOK <;> decide
  exact this _ _ _ _ _ hx hy hz h h'
theorem pop_split {x z : Color} {s t : Bool} (hx : Brk x) (hz : Brk z) (h : PopOK (s ^^ t) x z) : ∃ y, Brk y ∧ PopOK s x y ∧ PopOK t z y := by
  have : ∀ (x z : Color) (s t : Bool), Brk x → Brk z → PopOK (s ^^ t) x z → ∃ y, Brk y ∧ PopOK s x y ∧ PopOK t z y := by
    intro x z s t; cases s <;> cases t <;> revert x z <;> unfold Brk PopOK <;> decide
  exact this _ _ _ _ hx hz h
theorem brk_ne0 {x : Color} (h : Brk x) : x ≠ c0 := by revert x; unfold Brk; decide
theorem not_brk : ¬ Brk c1 := by unfold Brk; decide

theorem snoc {a b : List Color} {x y : Color} (h : a ++ [x] = b ++ [y]) : a = b ∧ x = y := by
  obtain ⟨h1, h2⟩ := append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

/-- **Two equal letters in a row stay equal under a suitable exchange**, and the rest of the word sees one exchange of its own. -/
theorem ms_twin {b : List Color} {e : Color} {w : Shape} (h : MS (b ++ [e, e]) w) :
    ∃ w', MS b w' ∧ ∀ b', MS b' w' → ∃ e', e' ≠ c0 ∧ MS (b' ++ [e', e']) w := by
  generalize ht : b ++ [e, e] = t at h
  obtain _ | @⟨et, w, h⟩ | @⟨et, w, et1, w1, x, y, s, h, h', hx, hy, hp⟩ := h
  · simp at ht
  · obtain ⟨h1, rfl⟩ := snoc (a := b ++ [e]) (by simpa using ht)
    generalize hu : et = u at h
    obtain _ | @⟨et2, w, h⟩ | @⟨et2, w, et1, w1, x, y, s, h, h', hx, hy, hp⟩ := h
    · subst hu; simp at h1
    · obtain ⟨rfl, -⟩ := snoc (h1.trans hu)
      exact ⟨w, h, fun b' hb => ⟨c1, by decide, by simpa using hb.skip.skip⟩⟩
    · obtain ⟨-, rfl⟩ := snoc (h1.trans hu)
      exact absurd hy not_brk
  · obtain ⟨h1, rfl⟩ := snoc (a := b ++ [e]) (b := et ++ x :: et1) (by simpa using ht)
    generalize hu : et1 = u at h'
    obtain _ | @⟨et2, w2, h'⟩ | @⟨et2, v1, et3, w2, x2, y2, s2, h', h3, hx2, hy2, hp2⟩ := h'
    · subst hu
      obtain ⟨rfl, rfl⟩ := snoc h1
      refine ⟨w, h, fun b' hb => ⟨e, brk_ne0 hy, by simpa using MS.pair hb .nil hx hx hp⟩⟩
    · subst hu
      obtain ⟨-, rfl⟩ := snoc (b := et ++ x :: et2) (by simpa using h1)
      exact absurd hy not_brk
    · subst hu
      obtain ⟨rfl, rfl⟩ := snoc (b := et ++ x :: (et2 ++ x2 :: et3)) (by simpa using h1)
      refine ⟨.pair w v1 (s ^^ s2) ++ w2, by simpa using (MS.pair h h' hx hx2 (pop_same hx hy hx2 hp hp2)).append h3, fun b' hb => ?_⟩
      obtain ⟨a, d, rfl, ha, hd⟩ := ms_append hb
      obtain _ | _ | @⟨a1, _, a2, _, z, z2, _, i1, i2, hz, hz2, hq⟩ := ha
      obtain ⟨y, hy, q1, q2⟩ := pop_split hz hz2 hq
      exact ⟨y, brk_ne0 hy, by simpa using MS.pair i1 (MS.pair i2 hd hz2 hy q2) hz hy q1⟩

/-- the coloring `z` with the tags `tg` extends to the wheel with the color `0` at the hub -/
def GoodP (tg : List Bool) (z : List Color) : Prop :=
  ∃ L, z = c0 :: L.map Prod.fst ∧ tgs L = tg ∧ Prp c0 L ∧ ∃ f, f ≠ c0 ∧ URun (some ⟨c0, f, c0, f, false⟩) L
/-- the ring coloring `0 L` leads to one of this kind -/
def KCp (L : CL) : Prop := Leads (Traces (GoodP (tgs L))) (trace (c0 :: L.map Prod.fst))

/-- the two deleted places -/
def two (l : Color) : CL := [(c0, false), (l, false)]

theorem trace_two (L : CL) (l : Color) : trace (c0 :: (L ++ two l).map Prod.fst) = trace (c0 :: L.map Prod.fst) ++ [l, l] := by
  have h0 : ∀ l : Color, c0 + l = l ∧ l + c0 = l := by decide
  rw [trace_cons, trace_cons, two, map_append]
  simp only [map_cons, map_nil, append_assoc, cons_append, nil_append]
  rw [steps_append]; simp [steps]

theorem prp_two {l : Color} (hl : l ≠ c0) : ∀ (x : Color) (L : CL), Prp x L → Prp x (L ++ two l)
  | _, [], h => ⟨h, hl.symm, hl⟩
  | _, (_, _) :: L, h => ⟨h.1, prp_two hl _ L h.2⟩

theorem ends : ∀ f f0 e : Color, f ≠ c0 → f0 ≠ c0 → f ≠ f0 → e ≠ c0 →
    ∃ g g' : Color, (g ≠ c0 ∧ g ≠ f ∧ g ≠ e) ∧ (g' ≠ c0 ∧ g' ≠ g ∧ g' ≠ e) ∧ g' ≠ f0 := by decide

theorem urun_long {e : Color} (he : e ≠ c0) : ∀ (L : CL) (s : US), s.h = c0 → s.k0 = c0 → s.f0 ≠ c0 → URun (some s) L → URun (some s) (L ++ two e)
  | [], ⟨_, f0, _, f, np⟩, h1, h2, h3, hr => by
    obtain rfl : _ = c0 := h1
    obtain rfl : _ = c0 := h2
    have hr := of_decide_eq_true hr
    obtain ⟨g, g', a, b, c⟩ := ends f f0 e hr.1 h3 hr.2 he
    exact ⟨some ⟨c0, f0, c0, g, false⟩, decide_eq_true ⟨hr.1, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, a.1, a.2.1, a.1⟩⟩,
      some ⟨c0, f0, c0, g', false⟩, decide_eq_true ⟨a.2.2, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, b.1, b.2.1, b.2.2⟩⟩, decide_eq_true ⟨b.1, c⟩⟩
  | (c, t) :: L, s, h1, h2, h3, ⟨s', hs, hr⟩ => by
    obtain _ | s' := s'
    · simp [ustepB] at hs
    have hs' := hs
    simp only [ustepB, decide_eq_true_eq] at hs'
    exact ⟨_, hs, urun_long he L s' (hs'.2.1.trans h1) (hs'.2.2.2.1.trans h2) (hs'.2.2.1 ▸ h3) hr⟩

theorem good_long {tg : List Bool} {z : List Color} {e : Color} (he : e ≠ c0) (h : GoodP tg z) : GoodP (tg ++ [false, false]) (z ++ [c0, e]) := by
  obtain ⟨L, rfl, rfl, hx, f, hf, hr⟩ := h
  exact ⟨L ++ two e, by simp [two], by simp [two, tgs], prp_two he _ L hx, f, hf, urun_long he L _ rfl rfl hf hr⟩

/-- **The longer ring is won if the shorter one is**, with the hub pinned. -/
theorem kc_long {L : CL} {l : Color} (hl : l ≠ c0) (h : KCp L) : KCp (L ++ two l) := by
  intro Q hQ hq
  rw [trace_two] at hq
  obtain ⟨_, ⟨g, z, hG, rfl⟩, e, he, hq'⟩ := h (fun b => ∃ e, e ≠ c0 ∧ Q (b ++ [e, e])) (by
    rintro b ⟨e, he, hb⟩
    obtain ⟨h1, w, hw, h2⟩ := hQ _ hb
    obtain ⟨w', h3, h4⟩ := ms_twin hw
    refine ⟨fun g => ⟨g e, fun h => he (Ren.apply_injective g (h.trans (Ren.apply_c0 g).symm)), by simpa using h1 g⟩, w', h3, fun b' hb' => ?_⟩
    obtain ⟨e', he', h5⟩ := h4 b' hb'
    exact ⟨e', he', h2 _ h5⟩) ⟨l, hl, hq⟩
  have he2 : g⁻¹ e ≠ c0 := fun h => he (Ren.apply_injective g⁻¹ (h.trans (Ren.apply_c0 _).symm))
  obtain ⟨M, hM, hG'⟩ := hG
  obtain rfl := (cons.inj hM).2
  refine ⟨_, ⟨g, (M ++ two (g⁻¹ e)).map Prod.fst, ?_, rfl⟩, ?_⟩
  · have := good_long he2 ⟨M, rfl, hG'⟩
    simpa [two, tgs] using this
  · rw [trace_two, map_append]
    simpa using hq'

/-- a run of any length -/
def long : List Color → CL
  | [] => []
  | l :: ls => two l ++ long ls
theorem kc_run : ∀ (ls : List Color) {L : CL}, (∀ l ∈ ls, l ≠ c0) → KCp L → KCp (L ++ long ls)
  | [], _, _, h => by simpa [long] using h
  | l :: ls, L, hl, h => by
    have := kc_run ls (fun x hx => hl x (mem_cons_of_mem _ hx)) (kc_long (hl l (mem_cons_self ..)) h)
    simpa [long] using this

/-- a good coloring with a pinned hub is a good coloring -/
theorem kc_free {L : CL} (h : KCp L) : KC L := fun Q hQ hq => by
  obtain ⟨_, ⟨g, z, ⟨M, h1, h2, h3, f, hf, h4⟩, rfl⟩, h5⟩ := h Q hQ hq
  exact ⟨_, ⟨g, z, ⟨M, h1, h2, h3, some ⟨c0, f, c0, f, false⟩, by simp [ustepB]; exact hf, h4⟩, rfl⟩, h5⟩

end Bernhart
