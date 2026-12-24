module

public import Wheels.Swap

@[expose] public section

/-!
# The words of the contracted map

In a coloring of the contracted map the ring words are `0 y₁ 0 y₂ …`, and one more letter when the ring is odd (`Zig`). `run_blocks` is the run
of an automaton that counts the blocks `0 y`; `leads_ext` turns the steps proved for one kind of wheel into a statement about its ring words.
-/

namespace Wheels

open Fam Fam.Color Fam.Sym

/-- the word `0 y₁ 0 y₂ …` -/
def blk (ys : List Color) : List Color := ys.flatMap fun y => [c0, y]

theorem blk_length (ys : List Color) : (blk ys).length = 2 * ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih => change (c0 :: y :: blk ys).length = _; simp [ih]; omega

theorem blk_append (a b : List Color) : blk (a ++ b) = blk a ++ blk b := List.flatMap_append

/-- no letter `y` is `0`, and the last letter `t` of an odd ring differs from its two neighbors -/
def Zig (ys t : List Color) : Prop := (∀ y ∈ ys, y ≠ c0) ∧ t.length ≤ 1 ∧ ∀ a ∈ t, a ≠ c0 ∧ ys.getLast? ≠ some a

theorem Zig.twice {a b t : List Color} {y : Color} (h : Zig (a ++ y :: b) t) : Zig (a ++ y :: y :: b) t :=
  ⟨fun x hx => h.1 x (by simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto), h.2.1, fun x hx => ⟨(h.2.2 x hx).1, by
    have := (h.2.2 x hx).2
    rwa [List.getLast?_append, List.getLast?_cons_cons, ← List.getLast?_append]⟩⟩

theorem chain_blk : ∀ (ys t : List Color) (x : Color), Zig ys t → ys ≠ [] → x ≠ c0 → Chain x (blk ys ++ t) ∧ (blk ys ++ t).getLastD c0 ≠ c0
  | [], _, _, _, h, _ => absurd rfl h
  | [y], t, x, ⟨h1, h2, h3⟩, _, hx => by
    have hy := h1 y (by simp)
    obtain _ | ⟨a, _ | ⟨b, t⟩⟩ := t
    · exact ⟨⟨hx, Ne.symm hy, trivial⟩, hy⟩
    · obtain ⟨a1, a2⟩ := h3 a (by simp)
      exact ⟨⟨hx, Ne.symm hy, fun e => a2 (by simp [e]), trivial⟩, a1⟩
    · simp at h2
  | y :: y' :: ys, t, x, ⟨h1, h2, h3⟩, _, hx => by
    have hy := h1 y (by simp)
    obtain ⟨a, b⟩ := chain_blk (y' :: ys) t y ⟨fun z hz => h1 z (by simp [hz]), h2, by simpa using h3⟩ (by simp) hy
    exact ⟨⟨hx, Ne.symm hy, a⟩, b⟩

/-- the ring words of the spider have this form -/
theorem exists_blk : ∀ (N : ℕ) (z : List Color), z.length ≤ N → (∀ q, q % 2 = 0 → q + 1 < z.length → z.getD q 0 = c0) →
    (∀ q, q + 1 < z.length → z.getD q 0 ≠ z.getD (q + 1) 0) → ∃ ys t : List Color, z = blk ys ++ t ∧ (∀ y ∈ ys, y ≠ c0) ∧ t.length ≤ 1 ∧
      ∀ a ∈ t, ys.getLast? ≠ some a
  | _, [], _, _, _ => ⟨[], [], rfl, by simp, by simp, by simp⟩
  | _, [a], _, _, _ => ⟨[], [a], rfl, by simp, by simp, by simp⟩
  | 0, _ :: _ :: _, h, _, _ => by simp at h
  | N + 1, x :: y :: z, h, h0, hp => by
    obtain rfl : x = c0 := h0 0 rfl (by simp)
    have hy : y ≠ c0 := fun e => hp 0 (by simp) (by simp [e])
    obtain ⟨ys, t, rfl, h1, h2, h3⟩ := exists_blk N z (by simp at h; omega) (fun q hq hl => by simpa using h0 (q + 2) (by omega) (by simp only [List.length_cons]; omega))
      (fun q hl => by simpa using hp (q + 2) (by simp only [List.length_cons]; omega))
    refine ⟨y :: ys, t, rfl, by simpa using ⟨hy, h1⟩, h2, fun a ha => ?_⟩
    obtain _ | ⟨y', ys⟩ := ys
    · obtain _ | ⟨b, t⟩ := t
      · simp at ha
      · obtain rfl : a = b := by
          obtain rfl : t = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ h2))
          simpa using ha
        have := hp 1 (by simp [blk])
        simpa [blk] using this
    · rw [List.getLast?_cons_cons]; exact h3 a ha

theorem zig_of {z : List Color} (h3 : 2 ≤ z.length) (h0 : ∀ q, q % 2 = 0 → q + 1 < z.length → z.getD q 0 = c0)
    (hp : ∀ q < z.length, z.getD q 0 ≠ z.getD ((q + 1) % z.length) 0) : ∃ ys t, z = blk ys ++ t ∧ Zig ys t ∧ ys ≠ [] := by
  obtain ⟨ys, t, rfl, h1, h2, h4⟩ := exists_blk _ z le_rfl h0 fun q hq => by
    have := hp q (by omega); rwa [Nat.mod_eq_of_lt hq] at this
  have hy : ys ≠ [] := by rintro rfl; change 2 ≤ t.length at h3; omega
  refine ⟨ys, t, rfl, ⟨h1, h2, fun a ha => ⟨?_, h4 a ha⟩⟩, hy⟩
  rintro rfl
  obtain _ | ⟨b, t⟩ := t
  · simp at ha
  obtain rfl : t = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 (Nat.le_of_succ_le_succ h2))
  obtain rfl : c0 = b := by simpa using ha
  have := hp (blk ys).length (by simp)
  rw [show (blk ys).length + 1 = (blk ys ++ [c0]).length by simp, Nat.mod_self, h0 0 rfl (by omega)] at this
  exact this (by simp [List.getD_eq_getElem?_getD])

/-! ### Automata that count the blocks -/

/-- state `2 i` stands before a block, `2 i + 1` after its first letter `0`; `next i` counts the block -/
def counts (V : VA) (cap : ℕ) (next : ℕ → ℕ) : Bool :=
  (List.range (cap + 1)).all fun i => edgeB V.E (2 * i) c0 (2 * i + 1) && next i ≤ cap && [c1, c2, c3].all fun y => edgeB V.E (2 * i + 1) y (2 * next i)

theorem run_blocks {V : VA} {cap : ℕ} {next : ℕ → ℕ} (h : counts V cap next = true) : ∀ (ys : List Color) (i : ℕ), i ≤ cap →
    (∀ y ∈ ys, y ≠ c0) → Run V.E (2 * i) (blk ys) (2 * next^[ys.length] i)
  | [], _, _, _ => rfl
  | y :: ys, i, hi, h1 => by
    have h' := h
    simp only [counts, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨a1, a2⟩, a3⟩ := h i (by omega)
    have hy := h1 y (by simp)
    exact ⟨_, edgeB_iff.1 a1, _, edgeB_iff.1 (a3 y (by cases y <;> simp_all)), run_blocks h' ys (next i) a2 fun z hz => h1 z (by simp [hz])⟩

/-- **From the steps of one kind of wheel to the ring words of its spider.** -/
theorem leads_ext {e : End} {V V0 : VA} {lab : List Lab} (hL : labelled e V0 lab = true) (H : ∀ et, WordTr V et → Leads (GoodTr V0) et) {m : ℕ}
    {ys t : List Color} (hm : (edges (List.replicate m 6 ++ e.sizes)).sum = (blk ys ++ t).length) (hz : V.Acc (blk ys ++ t)) (hy : ys ≠ [])
    (hg : Zig ys t) : Leads (Traces (Ext (List.replicate m 6 ++ e.sizes))) (trace (blk ys ++ t)) := by
  obtain ⟨hc, hl⟩ := chain_blk ys t c1 hg hy (by decide)
  obtain ⟨l, hl'⟩ : ∃ l, blk ys ++ t = c0 :: l := by obtain _ | ⟨y, ys⟩ := ys; exacts [absurd rfl hy, ⟨_, rfl⟩]
  rw [hl'] at hm hz hc hl ⊢
  have tl : ∀ (x : Color) (l : List Color), (trace (x :: l)).length = l.length + 1 := fun x l => by rw [trace_cons, steps_length]; simp
  have h := Traces.leads_length (H (trace (c0 :: l)) ⟨l, hz, hc.2, ?_, rfl⟩)
  · intro Q hQ ht
    obtain ⟨u, ⟨⟨g, v, h1, rfl⟩, h2⟩, h3⟩ := h Q hQ ht
    rw [List.length_map, tl, tl] at h2
    exact ⟨_, ⟨g, v, ext_of_acc hL h1 (by rw [hm, List.length_cons, h2]), rfl⟩, h3⟩
  · cases l <;> exact hl

end Wheels
