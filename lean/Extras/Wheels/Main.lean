import Wheels.Words
import Wheels.Kinds

/-!
# Hubs with pentagons and hexagons round them

`flat bs` lists the neighbors block by block: `true` stands for a hexagon, `false` for two pentagons.

* `reducible_pair`: at least two neighboring pentagons, and otherwise hexagons and pairs of pentagons in any order;
* `reducible_one`: one more pentagon, so that just one run of pentagons is odd;
* `reducible_six`: hexagons only, an even number.

These are all wheels of pentagons and hexagons in which at most one run of pentagons is odd, except the hubs with an odd number of hexagons
and nothing else.
-/

namespace Wheels

open Fam Fam.Color Fam.Sym
open FCT.Map (Reducible)

def flat : List Bool → List ℕ
  | [] => []
  | true :: bs => 6 :: flat bs
  | false :: bs => 5 :: 5 :: flat bs

/-- the number of blocks `0 y` when every pentagon counts as a hexagon, which is the number of neighbors -/
theorem flat_length_true (bs : List Bool) : (flat (true :: bs)).length = (flat bs).length + 1 := rfl

theorem edges_true (bs : List Bool) (e : List ℕ) : edges (flat (true :: bs) ++ e) = 2 :: edges (flat bs ++ e) := rfl
theorem edges_false (bs : List Bool) (e : List ℕ) : edges (flat (false :: bs) ++ e) = 1 :: 1 :: edges (flat bs ++ e) := rfl
theorem edges_sum (b : Bool) (bs : List Bool) : (edges (flat (b :: bs))).sum = 2 + (edges (flat bs)).sum := by
  cases b
  · simp only [flat, edges, List.map_cons, List.sum_cons]; omega
  · simp [flat, edges]

/-- what has to be shown for the wheel `w` -/
def Spider (w : List ℕ) : Prop := ∀ ys t, (edges w).sum = (blk ys ++ t).length → ys ≠ [] → Zig ys t → Leads (Traces (Ext w)) (trace (blk ys ++ t))

theorem edges_replicate (m : ℕ) : (edges (List.replicate m 6)).sum = 2 * m := by simp [edges, Nat.mul_comm]

/-- **Hexagons in place of all pairs.** -/
theorem spider_flat {e : List ℕ} (he : 1 ≤ (edges e).sum) : ∀ (bs : List Bool) (k : ℕ), Spider (List.replicate (k + (flat bs).length) 6 ++ e) →
    Spider (List.replicate k 6 ++ (flat bs ++ e))
  | [], _, h => h
  | true :: bs, k, h => by
    have := spider_flat he bs (k + 1) (by rwa [flat_length_true, show k + ((flat bs).length + 1) = k + 1 + (flat bs).length by omega] at h)
    rwa [List.replicate_succ', List.append_assoc] at this
  | false :: bs, k, h => by
    have := spider_flat he bs (k + 2) (by
      rwa [show (flat (false :: bs)).length = (flat bs).length + 2 from rfl, show k + ((flat bs).length + 2) = k + 2 + (flat bs).length by omega] at h)
    rw [show List.replicate (k + 2) 6 = List.replicate k 6 ++ [6, 6] by rw [List.replicate_add]; rfl, List.append_assoc] at this
    intro ys t hl hy hz
    -- the letter at the first of the two pentagons
    have hk : k < ys.length := by
      have h2 := hz.2.1
      simp only [edges_append, List.sum_append, edges_replicate, List.length_append, blk_length] at hl
      rw [edges_sum] at hl
      omega
    obtain ⟨a, y, b, rfl, ha⟩ : ∃ a y b, ys = a ++ y :: b ∧ a.length = k :=
      ⟨ys.take k, ys[k], ys.drop (k + 1), by rw [List.cons_getElem_drop_succ, List.take_append_drop], by simp; omega⟩
    have hyc : y ≠ c0 := hz.1 y (by simp)
    have H := this (a ++ y :: y :: b) t (by
      rw [edges_append, List.sum_append, edges_false] at hl
      rw [edges_append, List.sum_append, show edges ([6, 6] ++ (flat bs ++ e)) = 2 :: 2 :: edges (flat bs ++ e) from rfl]
      simp only [List.sum_cons, List.length_append, blk_length, List.length_cons] at hl ⊢
      omega) (by simp) hz.twice
    rw [blk_append, List.append_assoc] at H ⊢
    change Leads _ (trace (blk a ++ c0 :: y :: c0 :: y :: (blk b ++ t))) at H
    change Leads _ (trace (blk a ++ c0 :: y :: (blk b ++ t)))
    have la : (blk a).length = (edges (List.replicate k 6)).sum := by rw [blk_length, edges_replicate, ha]
    obtain _ | ⟨x, a⟩ := a
    · exact leads_swap (za := []) la (Ne.symm hyc) H
    · have e1 : blk (x :: a) = c0 :: x :: blk a := rfl
      have e2 : ∀ r, blk (x :: a) ++ c0 :: r = c0 :: (x :: blk a ++ [c0] ++ r) := fun r => by simp [e1]
      have e3 : (x :: blk a ++ [c0]).getLastD c0 = c0 := by rw [List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
      rw [e2] at H ⊢
      refine leads_swap (za := x :: blk a ++ [c0]) (by rw [← la, e1]; simp) (by rw [e3]; exact Ne.symm hyc) ?_
      rw [e3]; exact H

theorem mem_flat {x : ℕ} : ∀ {bs : List Bool}, x ∈ flat bs → 5 ≤ x
  | [], h => by simp [flat] at h
  | true :: bs, h => by obtain rfl | h := List.mem_cons.1 h; exacts [by omega, mem_flat h]
  | false :: bs, h => by obtain rfl | h := List.mem_cons.1 h; exacts [by omega, by obtain rfl | h := List.mem_cons.1 h; exacts [by omega, mem_flat h]]

/-- a neighbor begins at every ring face with an even number -/
theorem exists_start (e : List ℕ) : ∀ (bs : List Bool) (q : ℕ), q % 2 = 0 → q ≤ (edges (flat bs)).sum → ∃ i ≤ (flat bs).length, ((edges (flat bs ++ e)).take i).sum = q
  | [], q, _, h => ⟨0, le_rfl, by simp [flat, edges] at h ⊢; omega⟩
  | true :: bs, q, h2, h => by
    obtain rfl | hq : q = 0 ∨ 2 ≤ q := by omega
    · exact ⟨0, by omega, by simp⟩
    obtain ⟨i, hi, e⟩ := exists_start e bs (q - 2) (by omega) (by rw [edges_sum] at h; omega)
    exact ⟨i + 1, Nat.succ_le_succ hi, by rw [edges_true, List.take_succ_cons, List.sum_cons]; omega⟩
  | false :: bs, q, h2, h => by
    obtain rfl | hq : q = 0 ∨ 2 ≤ q := by omega
    · exact ⟨0, by omega, by simp⟩
    obtain ⟨i, hi, e⟩ := exists_start e bs (q - 2) (by omega) (by rw [edges_sum] at h; omega)
    exact ⟨i + 2, Nat.succ_le_succ (Nat.succ_le_succ hi), by rw [edges_false, List.take_succ_cons, List.take_succ_cons, List.sum_cons, List.sum_cons]; omega⟩

theorem two_le (e : End) : (edges e.sizes).sum ≤ 2 := by cases e <;> decide

theorem reducible_flat {e : End} {bs : List Bool} (h3 : 3 ≤ (flat bs ++ e.sizes).length) (h6 : e = .six → (flat bs).length % 2 = 1)
    (h : Spider (List.replicate (flat bs).length 6 ++ e.sizes)) : Reducible (ofSizes (flat bs ++ e.sizes)).conf := by
  have h5 : ∀ x ∈ flat bs ++ e.sizes, 5 ≤ x := fun x hx => by
    obtain hx | hx := List.mem_append.1 hx
    · exact mem_flat hx
    · cases e <;> simp [End.sizes] at hx <;> omega
  have ok := ok_ofSizes h3 h5
  have hs := spider_flat (e := e.sizes) (by cases e <;> decide) bs 0 (by rwa [Nat.zero_add])
  have hr : (ofSizes (flat bs ++ e.sizes)).r = (edges (flat bs)).sum + (edges e.sizes).sum := by
    change (edges _).sum = _; rw [edges_append, List.sum_append]
  refine reducible_of_leads h3 h5 (fun q h2 hq => ?_) (fun ho => ?_) fun z hl h0 hp => ?_
  · obtain ⟨i, hi, hiq⟩ := exists_start e.sizes bs q h2 (by have := two_le e; omega)
    have : (ofSizes (flat bs ++ e.sizes)).st i = q := hiq
    rw [← this, Wheel.ow_st ok (show i < (flat bs ++ e.sizes).length by rw [List.length_append]; cases e <;> simp [End.sizes] <;> omega)]
  · have hn := ok.stn
    change (ofSizes _).st (flat bs ++ e.sizes).length = _ at hn
    have last : ∀ a : List ℕ, (ofSizes (a ++ [5])).st ((a ++ [5]).length - 1) + 1 = (ofSizes (a ++ [5])).r := fun a => by
      change ((edges _).take _).sum + 1 = (edges _).sum
      rw [edges_append, List.take_left' (by simp [edges]), List.sum_append]; rfl
    cases e with
    | one => exact last _
    | pair => have := last (flat bs ++ [5]); rwa [List.append_assoc] at this
    | six => have := h6 rfl; simp [End.sizes] at ho; omega
  · obtain ⟨ys, t, rfl, hz, hy⟩ := zig_of (by rw [hl]; have := Wheel.r3 ok; omega) h0 hp
    exact hs ys t hl.symm hy hz

/-! ### The numbers of blocks at which the automata accept -/

/-- count on to `c`, and from there go to `b` -/
def up (c b i : ℕ) : ℕ := if i < c then i + 1 else b

theorem iter_cap : ∀ m, (up 3 3)^[m] 0 = if m < 3 then m else 3
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_cap m]; unfold up; (repeat' split) <;> omega
theorem iter_odd : ∀ m, (up 3 2)^[m] 0 = if m < 3 then m else 3 - (m + 1) % 2
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_odd m]; unfold up; (repeat' split) <;> omega
theorem iter_even : ∀ m, (up 5 4)^[m] 0 = if m < 5 then m else 5 - (m + 1) % 2
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_even m]; unfold up; (repeat' split) <;> omega

/-- after `last` blocks the automaton accepts the end of the word: the last block, or the last letter -/
def endOK (e : End) (V : VA) (last : ℕ) : Bool := [c1, c2, c3].all fun a => V.acc.any fun f =>
  if e = .one then edgeB V.E (2 * last) a f else edgeB V.E (2 * last) c0 (2 * last + 1) && edgeB V.E (2 * last + 1) a f

theorem spider_of {e : End} {V V0 : VA} {lab : List Lab} (hL : labelled e V0 lab = true) (H : ∀ et, WordTr V et → Leads (GoodTr V0) et)
    {cap : ℕ} {next : ℕ → ℕ} (hV : counts V cap next = true) (h0 : 0 ∈ V.st) {m : ℕ} {last : ℕ} (hm : next^[m] 0 = last)
    (hend : endOK e V last = true) : Spider (List.replicate m 6 ++ e.sizes) := by
  intro ys t hl hy hz
  refine leads_ext hL H hl ?_ hy hz
  have hend : ∀ a, a ≠ c0 → ∃ f ∈ V.acc, if e = .one then (2 * last, a, f) ∈ V.E else (2 * last, c0, 2 * last + 1) ∈ V.E ∧ (2 * last + 1, a, f) ∈ V.E := by
    intro a ha
    simp only [endOK, List.all_eq_true, List.any_eq_true] at hend
    obtain ⟨f, hf, h⟩ := hend a (by cases a <;> simp_all)
    refine ⟨f, hf, ?_⟩
    split_ifs at h ⊢
    · exact edgeB_iff.1 h
    · rw [Bool.and_eq_true] at h; exact ⟨edgeB_iff.1 h.1, edgeB_iff.1 h.2⟩
  have h2 := hz.2.1
  have hl' : 2 * m + (edges e.sizes).sum = 2 * ys.length + t.length := by
    rw [edges_append, List.sum_append, edges_replicate] at hl; rw [hl]; simp [blk_length]
  have two : (edges e.sizes).sum = 2 → e ≠ .one → V.Acc (blk ys ++ t) := fun h2' he => by
    simp only [ite_eq_right he] at hend
    obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨ys, y, rfl⟩ : ∃ a y, ys = a ++ [y] := ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
    have hm' : ys.length = m := by simp at hl'; omega
    obtain ⟨f, hf, a, b⟩ := hend y (hz.1 y (by simp))
    refine ⟨0, h0, f, hf, ?_⟩
    rw [List.append_nil, blk_append]
    refine (run_append _ _ _ _).2 ⟨_, run_blocks hV ys 0 (Nat.zero_le _) fun z hz' => hz.1 z (by simp [hz']), ?_⟩
    rw [hm', hm]; exact ⟨_, a, _, b, rfl⟩
  cases e with
  | pair => exact two rfl (by decide)
  | six => exact two rfl (by decide)
  | one =>
    simp only [ite_true] at hend
    change 2 * m + 1 = _ at hl'
    obtain ⟨a, rfl⟩ : ∃ a, t = [a] := List.length_eq_one_iff.1 (by omega)
    have hm' : ys.length = m := by simp at hl'; omega
    obtain ⟨f, hf, h⟩ := hend a (hz.2.2 a (by simp)).1
    refine ⟨0, h0, f, hf, (run_append _ _ _ _).2 ⟨_, run_blocks hV ys 0 (Nat.zero_le _) hz.1, ?_⟩⟩
    rw [hm', hm]; exact ⟨_, h, rfl⟩

theorem spider_pair {m : ℕ} (h : 3 ≤ m) : Spider (List.replicate m 6 ++ End.pair.sizes) :=
  spider_of Pair.lab_ok Pair.leads (cap := 3) (next := up 3 3) (by decide +kernel) (by decide +kernel) (by rw [iter_cap, ite_eq_right (by omega)]) (by decide +kernel)

theorem spider_one {m : ℕ} (h : 3 ≤ m) : Spider (List.replicate m 6 ++ End.one.sizes) := by
  obtain h2 | h2 : m % 2 = 1 ∨ m % 2 = 0 := by omega
  · exact spider_of OneOdd.lab_ok OneOdd.leads (cap := 3) (next := up 3 2) (last := 3) (by decide +kernel) (by decide +kernel)
      (by rw [iter_odd]; split <;> omega) (by decide +kernel)
  · exact spider_of OneEven.lab_ok OneEven.leads (cap := 5) (next := up 5 4) (last := 4) (by decide +kernel) (by decide +kernel)
      (by rw [iter_even]; split <;> omega) (by decide +kernel)

theorem spider_six {m : ℕ} (h : 3 ≤ m) (h2 : m % 2 = 1) : Spider (List.replicate m 6 ++ End.six.sizes) :=
  spider_of Six.lab_ok Six.leads (cap := 3) (next := up 3 2) (last := 3) (by decide +kernel) (by decide +kernel) (by rw [iter_odd]; split <;> omega) (by decide +kernel)

/-! ### The theorems -/

/-- **Hexagons and pairs of pentagons in any order, with at least one pair**, for every hub with 5 or more sides. -/
theorem reducible_pair (bs : List Bool) (h : 3 ≤ (flat bs).length) : Reducible (ofSizes (flat bs ++ [5, 5])).conf :=
  reducible_flat (e := .pair) (by simp [End.sizes]; omega) (by simp) (spider_pair h)

/-- **Just one odd run of pentagons**, for every hub with 4 or more sides. -/
theorem reducible_one (bs : List Bool) (h : 3 ≤ (flat bs).length) : Reducible (ofSizes (flat bs ++ [5])).conf :=
  reducible_flat (e := .one) (by simp [End.sizes]; omega) (by simp) (spider_one h)

/-- **Only hexagons, an even number of them.** -/
theorem reducible_six {n : ℕ} (h : 4 ≤ n) (h2 : n % 2 = 0) : Reducible (ofSizes (List.replicate n 6)).conf := by
  have hf : ∀ m, flat (List.replicate m true) = List.replicate m 6 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, flat, ih, List.replicate_succ]
  have := reducible_flat (e := .six) (bs := List.replicate (n - 1) true) (by rw [hf]; simp [End.sizes]; omega) (fun _ => by rw [hf]; simp; omega)
    (by rw [hf, List.length_replicate]; exact spider_six (by omega) (by omega))
  rwa [hf, show List.replicate (n - 1) 6 ++ End.six.sizes = List.replicate n 6 by
    rw [show End.six.sizes = List.replicate 1 6 from rfl, List.replicate_append_replicate, Nat.sub_add_cancel (by omega)]] at this

end Wheels
