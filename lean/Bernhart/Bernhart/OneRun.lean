module

public import Bernhart.Runs
public import Bernhart.OneRun.Table

@[expose] public section

/-!
# Wheels with three hexagons and one long odd run of pentagons

* `long_one_one`: the wheel `6 5 6 5 6 5 … 5` with an odd last run of any length;
* `long_three_one`: the wheel `6 5 5 5 6 5 6 5 … 5` with an odd last run of any length.

The Kempe table is that of the wheel whose last run is a single pentagon. `kc_run` adds the others in pairs.
-/

namespace Bernhart
open List Fam Fam.Color Fam.Sym Wheels FCT.Map

/-- a trace that a pinned table wins -/
theorem kcp_of_leads {L : CL} (h : Traces.Leads (ExtT true (tgs L)) (trace (c0 :: L.map Prod.fst))) : KCp L := by
  intro Q hQ hq
  obtain ⟨_, ⟨M, h, f, h1, rfl, h2, h3, -, h4, h5⟩, hq⟩ := Traces.leads_iff.1 h Q hQ hq
  obtain rfl := h3 rfl
  exact ⟨_, ⟨1, M.map Prod.fst, ⟨M, rfl, h1, h2, f, h4, h5⟩, by simp⟩, hq⟩

namespace R113
def word (e f a b d : Color) : CL := [(e, true), (f, false), (c0, false), (a, true), (c0, false), (b, false), (c0, true), (d, false)]
theorem need : ∀ e f a b d : Color, e ≠ c0 → f ≠ c0 → e ≠ f → a ≠ c0 → b ≠ c0 → d ≠ c0 →
    lookB gd n N T ws (trace (c0 :: (word e f a b d).map Prod.fst)) = true := by decide +kernel
theorem won {e f a b d : Color} (he : e ≠ c0) (hf : f ≠ c0) (h : e ≠ f) (ha : a ≠ c0) (hb : b ≠ c0) (hd : d ≠ c0) : KCp (word e f a b d) :=
  kcp_of_leads (lookB_sound (P := ExtT true tg) gdB_sound (table_sound gdB_sound (fun _ _ h => h) rows) (need e f a b d he hf h ha hb hd))
end R113

namespace R313
def word (e f l a b d : Color) : CL :=
  [(e, true), (f, false), (c0, false), (l, false), (c0, false), (a, true), (c0, false), (b, false), (c0, true), (d, false)]
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem need : ∀ e f l a b d : Color, e ≠ c0 → f ≠ c0 → e ≠ f → l ≠ c0 → a ≠ c0 → b ≠ c0 → d ≠ c0 →
    lookB gd n N T ws (trace (c0 :: (word e f l a b d).map Prod.fst)) = true := by decide +kernel
theorem won {e f l a b d : Color} (he : e ≠ c0) (hf : f ≠ c0) (h : e ≠ f) (hl : l ≠ c0) (ha : a ≠ c0) (hb : b ≠ c0) (hd : d ≠ c0) : KCp (word e f l a b d) :=
  kcp_of_leads (lookB_sound (P := ExtT true tg) gdB_sound (table_sound gdB_sound (fun _ _ h => h) rows) (need e f l a b d he hf h hl ha hb hd))
end R313

/-- the ring places of a long run -/
theorem fit_long : ∀ (m : ℕ) {L : CL} {x : Color}, Fit (feet (replicate m false)) L → Prp x L →
    x ≠ c0 ∧ ∃ ls : List Color, (∀ l ∈ ls, l ≠ c0) ∧ L = long ls
  | 0, L, x, hL, hx => by cases hL; exact ⟨hx, [], by simp, rfl⟩
  | m + 1, L, x, hL, hx => by
    obtain ⟨c, M, rfl, h1, h2⟩ := fit_cons (show Fit ((false, true) :: (false, false) :: feet (replicate m false)) L from hL)
    obtain ⟨d, M, rfl, -, h3⟩ := fit_cons h2
    obtain rfl := h1 rfl
    obtain ⟨h4, ls, h5, rfl⟩ := fit_long m h3 hx.2.2
    exact ⟨hx.1, d :: ls, by simpa using ⟨h4, h5⟩, rfl⟩

theorem blocks_five (m : ℕ) : blocks (replicate m false) = replicate (2 * m) 5 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [replicate_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by omega, replicate_succ, replicate_succ, ← ih]; rfl
theorem side_five (m : ℕ) : side false (replicate m false) = false := by simp [side_eq, count_eq_zero.2 (show true ∉ replicate m false by simp)]

/-- **The wheel `6 5 6 5 6 5 … 5`** with `2 m + 1` pentagons in the last run -/
theorem long_one_one (m : ℕ) : Reducible (ofSizes ([6, 5, 6, 5, 6, 5] ++ replicate (2 * m) 5)).conf := by
  let B : List Nb := [⟨true, true, true, false⟩, ⟨false, false, false, false⟩, ⟨true, true, true, false⟩, ⟨false, false, true, false⟩,
    ⟨true, true, false, true⟩, ⟨false, false, false, false⟩]
  have e : [6, 5, 6, 5, 6, 5] ++ replicate (2 * m) 5 = sizes (B ++ stretch false (replicate m false)) := by
    rw [sizes_append, sizes_stretch, blocks_five]; rfl
  rw [e]
  refine reducible_of_kc (s := (false, false)) ?_ (by simp) ⟨0, _, rfl, rfl⟩ rfl fun L hL hx => ?_
  · show go _ (B ++ _) = _
    rw [go_append (t := (false, false)) rfl, go_stretch, side_five]
  have e2 : places (B ++ stretch false (replicate m false)) = [(false, true), (true, false), (false, false), (false, true), (true, false), (false, true),
      (false, false), (true, true), (false, false)] ++ feet (replicate m false) := by rw [places_append, places_stretch]; rfl
  obtain ⟨_, _, h, -, w1⟩ := fit_cons (e2 ▸ hL); obtain ⟨-, rfl⟩ := cons.inj h
  obtain ⟨e, _, rfl, -, w2⟩ := fit_cons w1
  obtain ⟨f, _, rfl, -, w3⟩ := fit_cons w2
  obtain ⟨_, _, rfl, r, w4⟩ := fit_cons w3; obtain rfl := r rfl
  obtain ⟨a, _, rfl, -, w5⟩ := fit_cons w4
  obtain ⟨_, _, rfl, r, w6⟩ := fit_cons w5; obtain rfl := r rfl
  obtain ⟨b, _, rfl, -, w7⟩ := fit_cons w6
  obtain ⟨_, _, rfl, r, w8⟩ := fit_cons w7; obtain rfl := r rfl
  obtain ⟨d, _, rfl, -, w9⟩ := fit_cons w8
  obtain ⟨x1, x2, x3, x4, -, x5, -, x6, x7⟩ := hx
  obtain ⟨x8, ls, h2, rfl⟩ := fit_long m w9 x7
  exact kc_free (kc_run ls h2 (R113.won x1.symm x3 x2 x4.symm x5.symm x8))

/-- **The wheel `6 5 5 5 6 5 6 5 … 5`** with `2 m + 1` pentagons in the last run -/
theorem long_three_one (m : ℕ) : Reducible (ofSizes ([6, 5, 5, 5, 6, 5, 6, 5] ++ replicate (2 * m) 5)).conf := by
  let B : List Nb := [⟨true, true, true, false⟩, ⟨false, false, false, false⟩, ⟨false, true, true, false⟩, ⟨false, false, false, false⟩,
    ⟨true, true, true, false⟩, ⟨false, false, true, false⟩, ⟨true, true, false, true⟩, ⟨false, false, false, false⟩]
  have e : [6, 5, 5, 5, 6, 5, 6, 5] ++ replicate (2 * m) 5 = sizes (B ++ stretch false (replicate m false)) := by
    rw [sizes_append, sizes_stretch, blocks_five]; rfl
  rw [e]
  refine reducible_of_kc (s := (false, false)) ?_ (by simp) ⟨0, _, rfl, rfl⟩ rfl fun L hL hx => ?_
  · show go _ (B ++ _) = _
    rw [go_append (t := (false, false)) rfl, go_stretch, side_five]
  have e2 : places (B ++ stretch false (replicate m false)) = [(false, true), (true, false), (false, false), (false, true), (false, false), (false, true),
      (true, false), (false, true), (false, false), (true, true), (false, false)] ++ feet (replicate m false) := by rw [places_append, places_stretch]; rfl
  obtain ⟨_, _, h, -, w1⟩ := fit_cons (e2 ▸ hL); obtain ⟨-, rfl⟩ := cons.inj h
  obtain ⟨e, _, rfl, -, w2⟩ := fit_cons w1
  obtain ⟨f, _, rfl, -, w3⟩ := fit_cons w2
  obtain ⟨_, _, rfl, r, w4⟩ := fit_cons w3; obtain rfl := r rfl
  obtain ⟨l, _, rfl, -, w5⟩ := fit_cons w4
  obtain ⟨_, _, rfl, r, w6⟩ := fit_cons w5; obtain rfl := r rfl
  obtain ⟨a, _, rfl, -, w7⟩ := fit_cons w6
  obtain ⟨_, _, rfl, r, w8⟩ := fit_cons w7; obtain rfl := r rfl
  obtain ⟨b, _, rfl, -, w9⟩ := fit_cons w8
  obtain ⟨_, _, rfl, r, w10⟩ := fit_cons w9; obtain rfl := r rfl
  obtain ⟨d, _, rfl, -, w11⟩ := fit_cons w10
  obtain ⟨x1, x2, x3, x4, -, x5, -, x6, -, x7, x8⟩ := hx
  obtain ⟨x9, ls, h2, rfl⟩ := fit_long m w11 x8
  exact kc_free (kc_run ls h2 (R313.won x1.symm x3 x2 x4.symm x5.symm x6.symm x9))

end Bernhart
