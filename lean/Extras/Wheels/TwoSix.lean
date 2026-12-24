module

public import Wheels.Words

@[expose] public section

/-!
# Two hexagons between two odd runs of pentagons

The hub has two hexagons round it, and an odd number of pentagons on either side between them. The legs are the neighbors with even numbers,
joined to the ring faces with odd numbers that they touch, and the last neighbor, a hexagon, is joined to its two corners: the ring faces
that it shares with its neighbors. Every coloring of the contracted map extends to the wheel at once (`extends_two`), without any
exchange of colors: both neighbors of the last hexagon get the same color, and the pentagons between them and the other hexagon are colored
two by two.
-/

namespace Wheels

open Fam Fam.Color
open FCT.Map (Reducible)

/-- the sizes round the hub -/
def twoSix (a b : ℕ) : List ℕ := List.replicate (2 * a + 1) 5 ++ 6 :: (List.replicate (2 * b + 1) 5 ++ [6])

/-- the word `y₁ 0 y₂ 0 …` -/
def klb (ys : List Color) : List Color := ys.flatMap fun y => [y, c0]

theorem klb_append (a b : List Color) : klb (a ++ b) = klb a ++ klb b := List.flatMap_append

theorem blk_concat : ∀ (ys : List Color) (y : Color), blk (ys ++ [y]) = c0 :: (klb ys ++ [y])
  | [], _ => rfl
  | x :: ys, y => by change c0 :: x :: blk (ys ++ [y]) = _; rw [blk_concat ys y]; rfl

theorem pair_colors : ∀ y a d : Color, y ≠ c0 → a ≠ c0 → d ≠ c0 → a ≠ d → ∃ u v : Color, u ≠ c0 ∧ u ≠ a ∧ u ≠ y ∧ v ≠ c0 ∧ v ≠ u ∧ v ≠ y ∧ v ≠ d := by decide

/-- pentagons colored two by two, from the color `a` to a color that differs from `d` -/
theorem fits_pairs {d q : Color} {ds : List ℕ} {r : List Color} (hd : d ≠ c0) (H : ∀ a, a ≠ c0 → a ≠ d → Fits c0 ds a c0 r q) : ∀ (ys : List Color) (a : Color),
    (∀ y ∈ ys, y ≠ c0) → a ≠ c0 → a ≠ d → Fits c0 (List.replicate (2 * ys.length) 1 ++ ds) a c0 (klb ys ++ r) q
  | [], a, _, h0, h => H a h0 h
  | y :: ys, a, hy, h0, h => by
    obtain ⟨u, v, u0, ua, uy, v0, vu, vy, vd⟩ := pair_colors y a d (hy y (by simp)) h0 hd h
    have := fits_pairs hd H ys v (fun z hz => hy z (by simp [hz])) v0 vd
    rw [show 2 * (y :: ys).length = 2 * ys.length + 1 + 1 by simp; omega, List.replicate_succ, List.replicate_succ]
    exact ⟨u, u0, ua, u0, by simpa [klb] using uy, by simp [klb], v, v0, vu, vy, by simpa [klb] using v0, by simp [klb], by simpa [klb] using this⟩

theorem three_colors : ∀ y p m : Color, y ≠ c0 → p ≠ y → m ≠ c0 → ∃ s q t : Color, s ≠ c0 ∧ s ≠ y ∧ s ≠ p ∧ q ≠ c0 ∧ q ≠ y ∧ q ≠ s ∧ t ≠ c0 ∧ t ≠ m ∧ t ≠ q := by decide

/-- **Every coloring of the contracted map extends.** -/
theorem extends_two {as bs : List Color} {y m p : Color} (ha : ∀ x ∈ as, x ≠ c0) (hb : ∀ x ∈ bs, x ≠ c0) (hy : y ≠ c0) (hm : m ≠ c0) (hp : p ≠ y) :
    Ext (twoSix as.length bs.length) (y :: (blk (as ++ m :: bs ++ [y]) ++ [p])) := by
  obtain ⟨s, q, t, s0, sy, sp, q0, qy, qs, t0, tm, tq⟩ := three_colors y p m hy hp hm
  have e1 : edges (twoSix as.length bs.length) =
      1 :: (List.replicate (2 * as.length) 1 ++ 2 :: (List.replicate (2 * bs.length) 1 ++ [1, 2])) := by
    simp only [twoSix, edges, List.map_append, List.map_cons, List.map_replicate, List.map_nil]
    rw [List.replicate_succ, List.replicate_succ' (n := 2 * bs.length)]; simp
  have e2 : blk (as ++ m :: bs ++ [y]) ++ [p] ++ [y] = c0 :: (klb as ++ (m :: c0 :: (klb bs ++ [y, p, y]))) := by
    rw [blk_concat, klb_append]; simp [klb]
  refine ⟨c0, s, s0, ?_⟩
  rw [e1, e2]
  refine ⟨q, q0, qs, qy, by simpa using q0, by simp, ?_⟩
  refine fits_pairs t0 (fun u _ ut => ?_) as q ha q0 (Ne.symm tq)
  refine ⟨t, t0, Ne.symm ut, t0, by simpa using ⟨tm, t0⟩, by simp, ?_⟩
  refine fits_pairs q0 (fun v _ vq => ?_) bs t hb t0 tq
  exact ⟨q, q0, Ne.symm vq, q0, by simpa using qy, by simp, s, s0, Ne.symm qs, sy, by simpa using ⟨sp, sy⟩, by simp, rfl, rfl⟩

/-- colors that fit stay so when `b` is added to all of them -/
theorem Fits.shift (b : Color) {h : Color} : ∀ {ds : List ℕ} {p c : Color} {z : List Color} {q : Color}, (∀ k ∈ ds, 1 ≤ k) → Fits h ds p c z q →
    Fits (h + b) ds (p + b) (c + b) (z.map (· + b)) (q + b)
  | [], _, _, _, _, _, ⟨h1, h2⟩ => ⟨by rw [h1]; rfl, by rw [h2]⟩
  | k :: ds, p, c, z, q, hk, ⟨s, a1, a2, a3, a4, a5, a6⟩ => by
    have inj : ∀ {x y : Color}, x ≠ y → x + b ≠ y + b := fun h e => h (add_right_cancel e)
    have := Fits.shift b (fun k h => hk k (by simp [h])) a6
    have k1 := hk k (by simp)
    refine ⟨s + b, inj a1, inj a2, inj a3, fun x hx => ?_, by simpa using a5, ?_⟩
    · rw [← List.map_take, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx; exact inj (a4 y hy)
    · rw [← List.map_drop, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, ← List.getD_eq_getElem _ 0 (by omega)]; exact this

theorem traces_of_ext {w : List ℕ} {z : List Color} (hk : ∀ k ∈ edges w, 1 ≤ k) (h : Ext w z) : Traces (Ext w) (trace z) := by
  obtain _ | ⟨c, z⟩ := z
  · exact h.elim
  obtain ⟨h, p, hp, hf⟩ := h
  refine ⟨1, z.map (· + c), ⟨h + c, p + c, fun e => hp (add_right_cancel e), ?_⟩, ?_⟩
  · have := hf.shift c hk
    rw [List.map_append, show c + c = c0 from add_self c] at this
    rwa [show [c0] = List.map (· + c) [c] by rw [List.map_singleton, show c + c = c0 from add_self c]]
  · rw [← trace_shift c (c :: z), List.map_cons, show c + c = c0 from add_self c]; exact (List.map_id _).symm

section
variable (a b : ℕ)

theorem twoSix_length : (twoSix a b).length = 2 * (a + b) + 4 := by simp [twoSix]; omega

theorem twoSix_getD {i : ℕ} (hi : i < 2 * (a + b) + 4) :
    (edges (twoSix a b)).getD i 0 = if i = 2 * a + 1 ∨ i = 2 * (a + b) + 3 then 2 else 1 := by
  simp only [twoSix, edges, List.map_append, List.map_cons, List.map_replicate, List.map_nil]
  by_cases h1 : i < 2 * a + 1
  · rw [List.getD_append _ _ _ _ (by simpa using h1), ite_eq_right (by omega), List.getD_replicate _ (by simpa using h1)]
  rw [List.getD_append_right _ _ _ _ (by simpa using h1), List.length_replicate]
  obtain h2 | ⟨j, h2⟩ : i - (2 * a + 1) = 0 ∨ ∃ j, i - (2 * a + 1) = j + 1 := by
    obtain h | h := Nat.eq_zero_or_pos (i - (2 * a + 1)); exacts [.inl h, .inr ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩]
  · rw [h2, ite_eq_left (by omega)]; rfl
  rw [h2, List.getD_cons_succ]
  by_cases h3 : j < 2 * b + 1
  · rw [List.getD_append _ _ _ _ (by simpa using h3), ite_eq_right (by omega), List.getD_replicate _ (by simpa using h3)]
  · rw [List.getD_append_right _ _ _ _ (by simpa using h3), List.length_replicate, ite_eq_left (by omega), show j - (2 * b + 1) = 0 by omega]; rfl

/-- where the neighbors begin -/
theorem twoSix_st : ∀ i ≤ 2 * (a + b) + 4, (ofSizes (twoSix a b)).st i = if i ≤ 2 * a + 1 then i else if i ≤ 2 * (a + b) + 3 then i + 1 else i + 2
  | 0, _ => by simp [ofSizes]
  | i + 1, h => by
    have ih := twoSix_st i (by omega)
    change ((edges _).take _).sum = _ at ih ⊢
    rw [take_succ_sum _ (by simp only [edges, List.length_map, twoSix_length]; omega), ih, twoSix_getD a b (by omega)]
    split_ifs <;> omega

theorem twoSix_ok : (ofSizes (twoSix a b)).Ok :=
  ok_ofSizes (by rw [twoSix_length]; omega) fun x hx => by simp [twoSix] at hx; omega

theorem twoSix_r : (ofSizes (twoSix a b)).r = 2 * (a + b) + 6 := by
  have := (twoSix_ok a b).stn
  rw [← this]; change (ofSizes _).st (twoSix a b).length = _
  rw [twoSix_length, twoSix_st a b _ le_rfl]; split_ifs <;> omega

/-- the contraction -/
def twoMerge : Wheel.Merge (ofSizes (twoSix a b)) where
  leg i := i % 2 = 0
  M i q := i % 2 = 0 ∧ q % 2 = 1 ∨ i = 2 * (a + b) + 3 ∧ q % 2 = 0
  legs i hi h1 := by
    have hn : (ofSizes (twoSix a b)).n = 2 * (a + b) + 4 := twoSix_length a b
    rw [hn] at hi; unfold Wheel.sc; rw [hn]; generalize a + b = m at *; split_ifs <;> omega
  corner i hi := by
    have hn : (ofSizes (twoSix a b)).n = 2 * (a + b) + 4 := twoSix_length a b
    rw [hn] at hi; unfold Wheel.sc; rw [hn]
    intro h1 h2
    split_ifs at h1 h2
    · rw [(twoSix_ok a b).st0] at h2; simp at h2
    · rw [twoSix_st a b (i + 1) (by omega)] at h1 h2; generalize hm : a + b = m at *; split_ifs at h1 h2 <;> omega
  side q hq := by
    have := twoSix_r a b
    unfold Wheel.wr; intro h1 h2; generalize a + b = m at *; split_ifs at h2 <;> (try simp at h2) <;> omega
  pent i hi := by
    have hn : (ofSizes (twoSix a b)).n = 2 * (a + b) + 4 := twoSix_length a b
    rw [hn] at hi
    unfold Wheel.sc; rw [hn]
    intro h1 h2 h3 h4
    generalize hm : a + b = m at *
    split_ifs at h2 h3 h4 ⊢ <;> (try omega)
    · rw [twoSix_st a b (i + 1) (by omega), hm] at h3; split_ifs at h3 <;> omega

/-- **Two hexagons between two odd runs of pentagons**, for every such hub with 4 or more sides. -/
theorem reducible_twoSix : Reducible (ofSizes (twoSix a b)).conf := by
  have ok := twoSix_ok a b
  have hn : (ofSizes (twoSix a b)).n = 2 * (a + b) + 4 := twoSix_length a b
  have hr := twoSix_r a b
  refine reducible_of_merge (by rw [twoSix_length]; omega) (fun x hx => by simp [twoSix] at hx; omega) (twoMerge a b)
    ⟨0, by rw [twoSix_length]; omega, rfl⟩ fun χ e1 e2 e3 adj => ?_
  rw [twoSix_length] at e1 e3
  -- the ring faces with odd numbers have the color of the hub
  have odd : ∀ q < 2 * (a + b) + 5, q % 2 = 1 → χ q = c0 := fun q hq h2 => by
    obtain ⟨o1, o2, o3⟩ := ok.ow q (by omega)
    rw [hn] at o1
    rw [twoSix_st a b _ (by omega)] at o2 o3
    by_cases l : (ofSizes (twoSix a b)).ow q % 2 = 0
    · rw [e2 q (by omega) (.inl ⟨l, h2⟩)]; exact e1 _ o1 l
    · have hp : (ofSizes (twoSix a b)).sc ((ofSizes (twoSix a b)).ow q - 1) = (ofSizes (twoSix a b)).ow q := by
        unfold Wheel.sc; rw [hn]; split_ifs <;> omega
      have hst : (ofSizes (twoSix a b)).st ((ofSizes (twoSix a b)).ow q) = q := by
        rw [twoSix_st a b _ (by omega)]
        have hj : (ofSizes (twoSix a b)).ow q % 2 = 1 := by omega
        generalize (ofSizes (twoSix a b)).ow q = o at *
        split_ifs at o2 o3 ⊢ <;> omega
      have := e3 ((ofSizes (twoSix a b)).ow q - 1) (by omega) (.inl ⟨by omega, by rw [hp, hst]; exact h2⟩)
      rw [hp, hst] at this
      rw [this]; exact e1 _ (by omega) (show _ % 2 = 0 by omega)
  -- the two corners of the last hexagon have one color
  have corners : χ (2 * (a + b) + 4) = χ 0 := by
    have o : (ofSizes (twoSix a b)).ow (2 * (a + b) + 4) = 2 * (a + b) + 3 := by
      obtain ⟨o1, o2, o3⟩ := ok.ow (2 * (a + b) + 4) (by omega)
      rw [hn] at o1
      rw [twoSix_st a b _ (by omega)] at o2 o3
      generalize (ofSizes (twoSix a b)).ow (2 * (a + b) + 4) = o at *
      split_ifs at o2 o3 <;> omega
    have s : (ofSizes (twoSix a b)).sc (2 * (a + b) + 3) = 0 := by unfold Wheel.sc; rw [hn]; simp
    have h1 := e2 (2 * (a + b) + 4) (by omega) (by rw [o]; exact .inr ⟨rfl, by omega⟩)
    have h2 := e3 (2 * (a + b) + 3) (by omega) (by rw [s, ok.st0]; exact .inr ⟨rfl, rfl⟩)
    rw [s, ok.st0] at h2
    rw [h1, h2, o]
  rw [hr] at adj ⊢
  -- the word of the ring
  set z := (List.range (2 * (a + b) + 4)).map fun i => χ (i + 1) with hz
  have hzl : z.length = 2 * (a + b) + 4 := by simp [hz]
  have gd : ∀ q < 2 * (a + b) + 4, z.getD q 0 = χ (q + 1) := fun q hq => by rw [List.getD_eq_getElem _ _ (by omega)]; simp [hz]
  obtain ⟨ys, t, h1, h2, h3, -⟩ := exists_blk _ z le_rfl (fun q h2 hq => by rw [gd q (by omega)]; exact odd _ (by omega) (by omega)) fun q hq => by
    rw [gd q (by omega), gd (q + 1) (by omega)]
    have := adj (q + 1) (by omega); rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hl := congrArg List.length h1
  rw [hzl, List.length_append, blk_length] at hl
  obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
  rw [List.append_nil] at h1
  simp only [List.length_nil] at hl
  obtain ⟨as, m, bs, y, rfl, ha, hb⟩ : ∃ as m bs y, ys = as ++ m :: bs ++ [y] ∧ as.length = a ∧ bs.length = b := by
    refine ⟨ys.take a, ys[a], (ys.drop (a + 1)).take b, ys[a + 1 + b], ?_, by simp; omega, by simp; omega⟩
    rw [List.append_assoc, List.cons_append, show [ys[a + 1 + b]] = (ys.drop (a + 1)).drop b by
      rw [List.drop_drop, List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)], List.take_append_drop,
      List.cons_getElem_drop_succ, List.take_append_drop]
  have last : y = χ 0 := by
    rw [← corners, ← gd (2 * (a + b) + 3) (by omega), h1, blk_append, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [blk_length]; simp; omega)]
    rw [show 2 * (a + b) + 3 - (blk (as ++ m :: bs)).length = 1 by rw [blk_length]; simp; omega]; rfl
  have word : (List.range (2 * (a + b) + 6)).map χ = y :: (blk (as ++ m :: bs ++ [y]) ++ [χ (2 * (a + b) + 5)]) := by
    rw [← h1, hz, last, List.range_succ, List.map_append, List.range_succ_eq_map]; simp [Function.comp_def]
  rw [word]
  have hy := h2 y (by simp)
  have := extends_two (as := as) (bs := bs) (y := y) (m := m) (p := χ (2 * (a + b) + 5)) (fun x hx => h2 x (by simp [hx]))
    (fun x hx => h2 x (by simp [hx])) hy (h2 m (by simp)) (by
      have := adj (2 * (a + b) + 5) (by omega)
      rwa [show 2 * (a + b) + 5 + 1 = 2 * (a + b) + 6 by omega, Nat.mod_self, ← last] at this)
  rw [ha, hb] at this
  exact fun Q _ hQ => ⟨_, traces_of_ext (by simp [twoSix, edges]) this, hQ⟩
end

end Wheels
