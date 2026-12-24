import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-! # The ring equations at every ring size, I: planar pieces satisfy them

A closed walk round a plane graph is written as the word of color differences of its edges; the four colors are the elements of
`K = (ℤ/2)²`, so the letters are not `0` and the word has sum `0`. `Pl n f`: `f w` is the number of ways to color some connected plane
graph with outer walk of length `n`, the first corner having color `0`, such that the walk reads `w`. -/

namespace FCT.Riordan

/-- The four colors. -/
abbrev K := ZMod 2 × ZMod 2

/-- Functions on words. -/
abbrev Fn := List K → ℚ

/-- **The ring equation** for the color pair `c`: change one letter other than `0`, `c` by `c`, with alternating signs. -/
def rot (c : K) (f : Fn) : Fn
  | [] => 0
  | y :: w => if y = 0 ∨ y = c then rot c (fun t => f (y :: t)) w else f ((y + c) :: w) - rot c (fun t => f (y :: t)) w

/-- The word has sum `s` and no letter `0`. -/
def cl (s : K) : List K → ℚ
  | [] => if s = 0 then 1 else 0
  | y :: w => if y = 0 then 0 else cl (s + y) w

/-- Glue a cycle with `m` edges to a corner, after `i` letters (`m = 2`: one edge, passed twice). -/
def ins (m : ℕ) : ℕ → Fn → Fn
  | 0, f, t => if (t.take m).length = m then cl 0 (t.take m) * f (t.drop m) else 0
  | _ + 1, _, [] => 0
  | i + 1, f, y :: t => ins m i (fun t => f (y :: t)) t

/-- Sum of `f` over all beginnings with `m` letters and sum `s`. -/
def tot : ℕ → K → Fn → Fn
  | 0, s, f, t => if s = 0 then f t else 0
  | m + 1, s, f, t => ∑ z : K, tot m (s + z) (fun t => f (z :: t)) t

/-- Draw an edge outside, after `i` letters, that covers the next `m` edges of the walk. -/
def chord (m : ℕ) : ℕ → Fn → Fn
  | _, _, [] => 0
  | 0, f, y :: t => if y = 0 then 0 else tot m y f t
  | i + 1, f, y :: t => chord m i (fun t => f (y :: t)) t

/-- Start the walk one corner later. -/
def turn (f : Fn) : Fn
  | [] => f []
  | y :: t => f (t ++ [y])

/-- Counts of connected plane graphs with an outer walk of length `n`. -/
inductive Pl : ℕ → Fn → Prop
  | point : Pl 0 fun w => if w = [] then 1 else 0
  | ins {n f} (m i : ℕ) (hm : 2 ≤ m) (hi : i ≤ n) (h : Pl n f) : Pl (n + m) (ins m i f)
  | chord {n f} (m i : ℕ) (hi : i + m ≤ n) (h : Pl n f) : Pl (n - m + 1) (chord m i f)
  | turn {n f} (h : Pl n f) : Pl n (turn f)

/-! ## Linearity -/

theorem rot_zero (c : K) (w : List K) : rot c (fun _ => 0) w = 0 := by
  induction w with
  | nil => rfl
  | cons y w ih => simp [rot, ih]

theorem rot_add (c : K) (f g : Fn) (w : List K) : rot c (fun t => f t + g t) w = rot c f w + rot c g w := by
  induction w generalizing f g with
  | nil => simp [rot]
  | cons y w ih => simp only [rot]; rw [ih]; split_ifs <;> ring

theorem rot_smul (c : K) (r : ℚ) (f : Fn) (w : List K) : rot c (fun t => r * f t) w = r * rot c f w := by
  induction w generalizing f with
  | nil => simp [rot]
  | cons y w ih => simp only [rot]; rw [ih]; split_ifs <;> ring

theorem rot_sum {ι : Type*} (S : Finset ι) (c : K) (f : ι → Fn) (w : List K) : rot c (fun t => ∑ i ∈ S, f i t) w = ∑ i ∈ S, rot c (f i) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rot_zero]
  | insert a S h ih => simp only [Finset.sum_insert h, rot_add, ih]

theorem rot_sub (c : K) (f g : Fn) (w : List K) : rot c (fun t => f t - g t) w = rot c f w - rot c g w := by
  have h := rot_add c f (fun t => -1 * g t) w
  rw [rot_smul] at h
  rw [show (fun t => f t - g t) = fun t => f t + -1 * g t from funext fun t => by ring, h]; ring

theorem two (x : K) : x + x = 0 := by revert x; decide

/-- Letters that change. -/
theorem sum_same : ∀ y s c : K, (y = 0 ∨ y = c) → ((y + s = 0 ∨ y + s = c) ↔ (s = 0 ∨ s = c)) := by decide
theorem sum_flip : ∀ y s c : K, c ≠ 0 → ¬ (y = 0 ∨ y = c) → ((y + s = 0 ∨ y + s = c) ↔ ¬ (s = 0 ∨ s = c)) := by decide
theorem flip_flip : ∀ y c : K, c ≠ 0 → ¬ (y = 0 ∨ y = c) → ¬ (y + c = 0 ∨ y + c = c) := by decide

/-- The equation on a joined word. -/
theorem rot_append {c : K} (hc : c ≠ 0) (f : Fn) (u w : List K) :
    rot c f (u ++ w) = rot c (fun t => f (t ++ w)) u + (if u.sum = 0 ∨ u.sum = c then 1 else -1) * rot c (fun t => f (u ++ t)) w := by
  induction u generalizing f with
  | nil => simp [rot]
  | cons y u ih =>
    simp only [List.cons_append, rot, List.sum_cons]
    rw [ih]
    by_cases h : y = 0 ∨ y = c
    · rw [ite_eq_left h, ite_eq_left h]; simp only [sum_same y _ c h]
    · rw [ite_eq_right h, ite_eq_right h]; simp only [sum_flip y _ c hc h]
      by_cases h' : u.sum = 0 ∨ u.sum = c
      · rw [ite_eq_left h', ite_eq_right (not_not.2 h')]; ring
      · rw [ite_eq_right h', ite_eq_left h']; ring

theorem rot_cl {c : K} (hc : c ≠ 0) (s : K) (w : List K) : rot c (cl s) w = if w.sum = 0 ∨ w.sum = c then 0 else cl (s + c) w := by
  induction w generalizing s with
  | nil => simp [rot]
  | cons y w ih =>
    by_cases h0 : y = 0
    · subst h0; simp [rot, rot_zero, cl]
    have e : (fun t => cl s (y :: t)) = cl (s + y) := by funext t; simp [cl, h0]
    rw [rot, e, ih, List.sum_cons]
    by_cases h : y = 0 ∨ y = c
    · rw [ite_eq_left h, cl, ite_eq_right h0, add_right_comm]; simp only [sum_same y _ c h]
    · have h2 := flip_flip y c hc h
      rw [ite_eq_right h, cl, cl, ite_eq_right h0, ite_eq_right fun e => h2 (.inl e), show s + c + y = s + y + c by abel, show s + (y + c) = s + y + c by abel]
      simp only [sum_flip y _ c hc h]
      by_cases h' : w.sum = 0 ∨ w.sum = c
      · rw [ite_eq_left h', ite_eq_right (not_not.2 h'), sub_zero]
      · rw [ite_eq_right h', ite_eq_left h', sub_self]

theorem cl_sum {s : K} {w : List K} (h : cl s w ≠ 0) : 0 ∉ w ∧ s = w.sum := by
  induction w generalizing s with
  | nil => simp only [cl, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h; simp [h]
  | cons y w ih =>
    rw [cl] at h
    split_ifs at h with h0
    · exact absurd rfl h
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨fun h => ?_, ?_⟩
    · rcases List.mem_cons.1 h with h | h
      exacts [h0 h.symm, h1 h]
    · rw [List.sum_cons, ← h2, add_left_comm, two, add_zero]

/-! ## The operations -/

theorem tot_congr (m : ℕ) (s : K) (f : Fn) (t : List K) : tot (m + 1) s f t = ∑ z : K, tot m (s + z) (fun t => f (z :: t)) t := rfl

theorem tot_sub (m : ℕ) (s : K) (f g : Fn) (w : List K) : tot m s (fun t => f t - g t) w = tot m s f w - tot m s g w := by
  induction m generalizing s f g with
  | zero => simp only [tot]; split_ifs <;> ring
  | succ m ih => simp only [tot, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun z _ => ih _ _ _

theorem rot_tot {c : K} (hc : c ≠ 0) (m : ℕ) (s : K) (f : Fn) (w : List K) :
    tot m s (rot c f) w = if s = 0 ∨ s = c then rot c (tot m s f) w else tot m (s + c) f w - rot c (tot m s f) w := by
  induction m generalizing s f with
  | zero =>
    have h1 : ∀ s c : K, ¬ (s = 0 ∨ s = c) → s + c ≠ 0 := by decide
    simp only [tot]
    by_cases h : s = 0
    · subst h; simp
    · by_cases h' : s = c
      · subst h'; simp [h, rot_zero]
      · simp [h, h', h1 s c (by tauto), rot_zero]
  | succ m ih =>
    have key : ∀ z, tot m (s + z) (fun t => rot c f (z :: t)) w = 
        if s = 0 ∨ s = c then rot c (tot m (s + z) fun t => f (z :: t)) w + if z = 0 ∨ z = c then 0 else (tot m (s + z) (fun t => f ((z + c) :: t)) w - tot m (s + z + c) (fun t => f (z :: t)) w)
        else (if z = 0 ∨ z = c then tot m (s + z + c) (fun t => f (z :: t)) w else tot m (s + z) (fun t => f ((z + c) :: t)) w) - rot c (tot m (s + z) fun t => f (z :: t)) w := fun z => by
      have h1 := ih (s + z) fun t => f (z :: t)
      by_cases hz : z = 0 ∨ z = c
      · have e : (fun t => rot c f (z :: t)) = rot c fun t => f (z :: t) := by funext t; rw [rot, ite_eq_left hz]
        rw [e, h1, add_comm s z]
        simp only [sum_same z s c hz, ite_eq_left hz, add_zero]
      · have e : (fun t => rot c f (z :: t)) = fun t => f ((z + c) :: t) - rot c (fun t => f (z :: t)) t := by funext t; rw [rot, ite_eq_right hz]
        rw [e, tot_sub, h1, add_comm s z]
        simp only [sum_flip z s c hc hz, ite_eq_right hz]
        by_cases hs : s = 0 ∨ s = c
        · rw [ite_eq_right (not_not.2 hs), ite_eq_left hs]; ring
        · rw [ite_eq_left hs, ite_eq_right hs]
    have re : ∀ g : K → ℚ, ∑ z, g z = ∑ z, g (z + c) := fun g => (Equiv.sum_comp (Equiv.addRight c) g).symm
    have R : rot c (tot (m + 1) s f) w = ∑ z, rot c (tot m (s + z) fun t => f (z :: t)) w := rot_sum _ _ _ _
    rw [R]; simp only [tot_congr, key]
    by_cases hs : s = 0 ∨ s = c
    · simp only [ite_eq_left hs, Finset.sum_add_distrib]
      rw [add_eq_left]
      have e : ∀ z, (if z = 0 ∨ z = c then (0 : ℚ) else (tot m (s + z) (fun t => f ((z + c) :: t)) w - tot m (s + z + c) (fun t => f (z :: t)) w)) =
          (if z = 0 ∨ z = c then 0 else tot m (s + z) (fun t => f ((z + c) :: t)) w) - if z = 0 ∨ z = c then 0 else tot m (s + z + c) (fun t => f (z :: t)) w := fun z => by
        split_ifs <;> simp
      simp only [e, Finset.sum_sub_distrib]
      rw [sub_eq_zero, re]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : ∀ z c : K, z + c + c = z ∧ ((z + c = 0 ∨ z + c = c) ↔ (z = 0 ∨ z = c)) := by decide
      rw [(h1 z c).1, add_assoc]
      simp only [(h1 z c).2]
    · simp only [ite_eq_right hs, Finset.sum_sub_distrib]
      congr 1
      have h1 : ∀ z c : K, z + c + c = z ∧ ((z + c = 0 ∨ z + c = c) ↔ (z = 0 ∨ z = c)) := by decide
      have e : ∀ z, (if z = 0 ∨ z = c then tot m (s + z + c) (fun t => f (z :: t)) w else tot m (s + z) (fun t => f ((z + c) :: t)) w) =
          (if z = 0 ∨ z = c then tot m (s + z + c) (fun t => f (z :: t)) w else 0) + if z = 0 ∨ z = c then 0 else tot m (s + z) (fun t => f ((z + c) :: t)) w := fun z => by
        split_ifs <;> simp
      simp only [e, Finset.sum_add_distrib]
      rw [re fun z => if z = 0 ∨ z = c then 0 else tot m (s + z) (fun t => f ((z + c) :: t)) w, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [(h1 z c).1]
      simp only [(h1 z c).2]
      rw [show s + z + c = s + c + z by abel, show s + (z + c) = s + c + z by abel]
      split_ifs <;> simp

theorem chord_sub (m i : ℕ) (f g : Fn) (w : List K) : chord m i (fun t => f t - g t) w = chord m i f w - chord m i g w := by
  induction i generalizing f g w with
  | zero => 
    cases w with
    | nil => simp [chord]
    | cons y w => simp only [chord, tot_sub]; split_ifs <;> ring
  | succ i ih =>
    cases w with
    | nil => simp [chord]
    | cons y w => simp only [chord]; exact ih _ _ _

theorem rot_chord {c : K} (hc : c ≠ 0) (m i : ℕ) (f : Fn) (w : List K) : rot c (chord m i f) w = chord m i (rot c f) w := by
  induction i generalizing f w with
  | zero =>
    cases w with
    | nil => rfl
    | cons y w =>
      have e : ∀ y, y ≠ 0 → (fun t => chord m 0 f (y :: t)) = tot m y f := fun y h => by funext t; rw [chord, ite_eq_right h]
      by_cases h0 : y = 0
      · subst h0; simp [rot, chord, rot_zero]
      rw [rot, e y h0, show chord m 0 (rot c f) (y :: w) = if y = 0 then 0 else tot m y (rot c f) w from rfl, chord, rot_tot hc]
      by_cases h : y = 0 ∨ y = c
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_right h0]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h0, ite_eq_right fun e => flip_flip y c hc h (.inl e)]
  | succ i ih =>
    cases w with
    | nil => rfl
    | cons y w =>
      simp only [rot, chord]
      rw [ih]
      by_cases h : y = 0 ∨ y = c
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h]; rw [chord_sub]

theorem ins_sub (m i : ℕ) (f g : Fn) (w : List K) : ins m i (fun t => f t - g t) w = ins m i f w - ins m i g w := by
  induction i generalizing f g w with
  | zero => simp only [ins]; split_ifs <;> ring
  | succ i ih =>
    cases w with
    | nil => simp [ins]
    | cons y w => simp only [ins]; exact ih _ _ _

theorem rot_ins {c : K} (hc : c ≠ 0) (m i : ℕ) (f : Fn) (w : List K) : rot c (ins m i f) w = ins m i (rot c f) w := by
  induction i generalizing f w with
  | zero =>
    -- words of the same length behave the same way
    have len : ∀ (g h : Fn) (w : List K), (∀ v, v.length = w.length → g v = h v) → rot c g w = rot c h w := by
      intro g h w
      induction w generalizing g h with
      | nil => intro _; rfl
      | cons y w ih =>
        intro H
        rw [rot, rot, ih (fun t => g (y :: t)) (fun t => h (y :: t)) fun v hv => H _ (by simp [hv]), H ((y + c) :: w) (by simp)]
    by_cases hw : (w.take m).length = m
    · have hm : m ≤ w.length := by rw [List.length_take] at hw; omega
      have e : ∀ u v : List K, u.length = m → ins m 0 f (u ++ v) = cl 0 u * f v := fun u v hu => by simp [ins, ← hu]
      rw [ins, ite_eq_left hw]
      set u := w.take m with hu
      set v := w.drop m with hv
      have huv : w = u ++ v := (List.take_append_drop m w).symm
      rw [huv, rot_append hc, len (fun t => ins m 0 f (t ++ v)) (fun t => f v * cl 0 t) u fun t ht => by rw [e t v (ht.trans hw), mul_comm], rot_smul,
        len (fun t => ins m 0 f (u ++ t)) (fun t => cl 0 u * f t) v fun t _ => e u t hw, rot_smul, rot_cl hc]
      by_cases h0 : cl 0 u = 0
      · rw [h0]
        by_cases h' : u.sum = 0 ∨ u.sum = c
        · rw [ite_eq_left h']; ring
        · by_cases h1 : cl (0 + c) u = 0
          · rw [h1]; simp
          · exact absurd (.inr (by simpa using (cl_sum h1).2.symm)) h'
      · have h' : u.sum = 0 ∨ u.sum = c := .inl (cl_sum h0).2.symm
        rw [ite_eq_left h', ite_eq_left h']; ring
    · rw [ins, ite_eq_right hw, len _ (fun _ => 0) w fun v hv => by rw [ins, ite_eq_right]; rwa [List.length_take, hv, ← List.length_take], rot_zero]
  | succ i ih =>
    cases w with
    | nil => rfl
    | cons y w =>
      simp only [rot, ins]
      rw [ih]
      by_cases h : y = 0 ∨ y = c
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h]; rw [ins_sub]

/-- Nothing but words of length `n` and sum `s` without `0`. -/
def Sup (n : ℕ) (s : K) (f : Fn) : Prop := ∀ w, f w ≠ 0 → w.length = n ∧ 0 ∉ w ∧ w.sum = s

theorem add_iff : ∀ y a s : K, y + a = s ↔ a = s + y := by decide

theorem Sup.at {n : ℕ} {s : K} {f : Fn} (h : Sup (n + 1) s f) (y : K) : Sup n (s + y) fun t => f (y :: t) := fun w hw => by
  obtain ⟨h1, h2, h3⟩ := h _ hw
  rw [List.sum_cons, add_iff] at h3
  exact ⟨by simpa using h1, fun h => h2 (List.mem_cons_of_mem _ h), h3⟩

theorem sup_ins {n m i : ℕ} {s : K} {f : Fn} (hi : i ≤ n) (h : Sup n s f) : Sup (n + m) s (ins m i f) := by
  induction i generalizing n s f with
  | zero =>
    intro w hw
    rw [ins] at hw
    split_ifs at hw with hl
    · obtain ⟨h1, h2, h3⟩ := h _ (right_ne_zero_of_mul hw)
      obtain ⟨h4, h5⟩ := cl_sum (left_ne_zero_of_mul hw)
      have e := (List.take_append_drop m w)
      refine ⟨?_, ?_, ?_⟩
      · rw [← e, List.length_append, h1, hl, add_comm]
      · rw [← e, List.mem_append]; tauto
      · rw [← e, List.sum_append, ← h5, h3, zero_add]
    · exact absurd rfl hw
  | succ i ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons y w =>
      have h0 : y ≠ 0 := by
        rintro rfl
        have : ∀ (i : ℕ) (g : Fn) (w : List K), (∀ t, g t = 0) → ins m i g w = 0 := by
          intro i
          induction i with
          | zero => intro g w hg; simp [ins, hg]
          | succ i ih => intro g w hg; cases w <;> simp [ins, ih _ _ fun t => hg _]
        refine hw (this i _ w fun t => ?_)
        by_contra ht
        exact (h _ ht).2.1 (by simp)
      obtain ⟨h1, h2, h3⟩ := ih (by omega) (h.at y) w hw
      refine ⟨by rw [List.length_cons, h1]; omega, fun h => ?_, by rw [List.sum_cons, h3, add_left_comm, two, add_zero]⟩
      rcases List.mem_cons.1 h with h | h
      exacts [h0 h.symm, h2 h]

theorem sup_tot {n m : ℕ} {s a : K} {f : Fn} (hm : m ≤ n) (h : Sup n s f) : Sup (n - m) (s + a) (tot m a f) := by
  induction m generalizing n s a f with
  | zero =>
    intro w hw
    rw [tot] at hw
    split_ifs at hw with ha
    · subst ha; simpa using h w hw
    · exact absurd rfl hw
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    intro w hw
    rw [tot] at hw
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have := ih (a := a + z) (by omega) (h.at z) w hz
    rwa [show s + z + (a + z) = s + a by rw [add_add_add_comm, two, add_zero], show n - m = n + 1 - (m + 1) by omega] at this

theorem sup_chord {n m i : ℕ} {s : K} {f : Fn} (hi : i + m ≤ n) (h : Sup n s f) : Sup (n - m + 1) s (chord m i f) := by
  induction i generalizing n s f with
  | zero =>
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons y w =>
      rw [chord] at hw
      split_ifs at hw with h0
      · exact absurd rfl hw
      obtain ⟨h1, h2, h3⟩ := sup_tot (by omega) h w hw
      refine ⟨by rw [List.length_cons, h1], fun h => ?_, by rw [List.sum_cons, h3, add_left_comm, two, add_zero]⟩
      rcases List.mem_cons.1 h with h | h
      exacts [h0 h.symm, h2 h]
  | succ i ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons y w =>
      have h0 : y ≠ 0 := by
        rintro rfl
        have t0 : ∀ (k : ℕ) (a : K) (w : List K), tot k a (fun _ => 0) w = 0 := by
          intro k; induction k with
          | zero => intro a w; simp [tot]
          | succ k ih => intro a w; simp [tot, ih]
        have : ∀ (i : ℕ) (w : List K), chord m i (fun _ => 0) w = 0 := by
          intro i
          induction i with
          | zero => intro w; cases w <;> simp [chord, t0]
          | succ i ih => intro w; cases w <;> simp [chord, ih]
        refine hw ?_
        rw [chord, show (fun t => f (0 :: t)) = fun _ => 0 from funext fun t => ?_, this]
        by_contra ht
        exact (h _ ht).2.1 (by simp)
      obtain ⟨h1, h2, h3⟩ := ih (by omega) (h.at y) w hw
      refine ⟨by rw [List.length_cons, h1]; omega, fun h => ?_, by rw [List.sum_cons, h3, add_left_comm, two, add_zero]⟩
      rcases List.mem_cons.1 h with h | h
      exacts [h0 h.symm, h2 h]

theorem Pl.sup {n : ℕ} {f : Fn} (h : Pl n f) : Sup n 0 f := by
  induction h with
  | point => intro w hw; simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hw; simp [hw]
  | ins m i hm hi h ih => exact sup_ins hi ih
  | chord m i hi h ih => exact sup_chord hi ih
  | turn h ih =>
    intro w hw
    cases w with
    | nil => exact ih _ hw
    | cons y w =>
      obtain ⟨h1, h2, h3⟩ := ih _ hw
      exact ⟨by simpa using h1, by simpa [and_comm, or_comm] using h2, by simpa [add_comm] using h3⟩

theorem rot_supp {c s : K} {f : Fn} (h : ∀ w, f w ≠ 0 → w.sum = s) {w : List K} (hw : rot c f w ≠ 0) : w.sum = s + c := by
  induction w generalizing s f with
  | nil => exact absurd rfl hw
  | cons y w ih =>
    have h' : ∀ w, f (y :: w) ≠ 0 → w.sum = s + y := fun w hw => by
      have := h _ hw; rwa [List.sum_cons, add_iff] at this
    by_contra hne
    have h0 : rot c (fun t => f (y :: t)) w = 0 := by
      by_contra h0
      have := ih h' h0
      exact hne (by rw [List.sum_cons, this, add_right_comm, add_comm, add_assoc, two, add_zero])
    have h1 : f ((y + c) :: w) = 0 := by
      by_contra h1
      have := h _ h1
      exact hne (by rw [List.sum_cons, ← this, List.sum_cons, add_right_comm, add_assoc y c c, two, add_zero])
    refine hw ?_
    rw [rot, h0, h1]; simp

theorem ins_zero (m i : ℕ) (w : List K) : ins m i (fun _ => 0) w = 0 := by
  have := ins_sub m i (fun _ => 0) (fun _ => 0) w; simpa using this

theorem chord_zero (m i : ℕ) (w : List K) : chord m i (fun _ => 0) w = 0 := by
  have := chord_sub m i (fun _ => 0) (fun _ => 0) w; simpa using this

/-- **Every plane graph satisfies the ring equations**, at every length. -/
theorem Pl.eqs {n : ℕ} {f : Fn} (h : Pl n f) {c : K} (hc : c ≠ 0) (w : List K) : rot c f w = 0 := by
  induction h generalizing w with
  | point =>
    cases w with
    | nil => rfl
    | cons y w => simp [rot, rot_zero]
  | ins m i hm hi h ih => rw [rot_ins hc, show rot c _ = fun _ => 0 from funext ih, ins_zero]
  | chord m i hi h ih => rw [rot_chord hc, show rot c _ = fun _ => 0 from funext ih, chord_zero]
  | @turn n f h ih =>
    cases w with
    | nil => rfl
    | cons y w =>
      have h1 := ih (w ++ [y])
      rw [rot_append hc] at h1
      have e : (fun t => Riordan.turn f (y :: t)) = fun t => f (t ++ [y]) := rfl
      rw [rot, e]
      by_cases hs : y + w.sum = 0 ∨ y + w.sum = c
      · by_cases hy : y = 0 ∨ y = c
        · rw [ite_eq_left hy]
          simpa [rot, hy] using h1
        · rw [ite_eq_right hy, Riordan.turn]
          rw [ite_eq_right ((sum_flip y _ c hc hy).1 hs)] at h1
          simp only [rot, ite_eq_right hy] at h1
          linarith
      · -- all terms are zero
        by_contra hne
        have h2 := rot_supp (s := 0) (fun w hw => (Pl.sup (Pl.turn h) w hw).2.2) (w := y :: w) (by rwa [rot, e])
        exact hs (.inr (by simpa using h2))

end FCT.Riordan
