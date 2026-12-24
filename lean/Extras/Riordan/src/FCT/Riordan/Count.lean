import FCT.Riordan.Mat

/-! # The ring equations at every ring size, IV: the count -/

namespace FCT.Riordan
open Finset Matrix

/-! ## Cactus graphs -/

/-- The count of the cactus of the path `v`: the sum of each block is `0`. The stack holds the sums of the open blocks. -/
def g : List Step → List K → List K → ℚ
  | [], [], [] => 1
  | 0 :: v, y :: w, st => if y = 0 then 0 else g v w (y :: st)
  | 1 :: v, y :: w, t :: st => if y = 0 then 0 else g v w ((t + y) :: st)
  | 2 :: v, y :: w, t :: st => if y = 0 then 0 else if t + y = 0 then g v w st else 0
  | _, _, _ => 0

theorem g_block (k : ℕ) (q : List Step) (w : List K) (t : K) (st : List K) :
    g (List.replicate k 1 ++ 2 :: q) w (t :: st) = if (w.take (k + 1)).length = k + 1 then cl t (w.take (k + 1)) * g q (w.drop (k + 1)) st else 0 := by
  induction k generalizing w t with
  | zero =>
    cases w with
    | nil => simp [g]
    | cons y w => simp only [List.replicate_zero, List.nil_append, g]; simp [cl]
  | succ k ih =>
    cases w with
    | nil => simp [List.replicate_succ, g]
    | cons y w =>
      rw [List.replicate_succ, List.cons_append, g, ih]
      by_cases h : y = 0
      · simp [h, cl]
      · simp [h, cl]

theorem g_ins (p : List Step) (k : ℕ) (q : List Step) (w st : List K) :
    g (p ++ 0 :: (List.replicate k 1 ++ 2 :: q)) w st = ins (k + 2) p.length (fun t => g (p ++ q) t st) w := by
  induction p generalizing w st with
  | nil =>
    rw [List.nil_append, List.length_nil, ins]
    cases w with
    | nil => simp [g]
    | cons y w =>
      rw [g, g_block]
      by_cases h : y = 0
      · simp [h, cl]
      · simp [h, cl]
  | cons i p ih =>
    rw [List.length_cons]
    cases w with
    | nil => fin_cases i <;> simp [g, ins]
    | cons y w =>
      rw [ins, List.cons_append]
      by_cases h : y = 0
      · subst h
        have e : ∀ (r : List Step) (t : List K), g (i :: r) (0 :: t) st = 0 := fun r t => by
          fin_cases i <;> cases st <;> simp [g]
        rw [e, show (fun t => g (i :: p ++ q) (0 :: t) st) = fun _ => 0 from funext fun t => e _ t, ins_zero]
      · fin_cases i
        · simp only [Fin.zero_eta, g, ite_eq_right h, List.cons_append]; exact ih _ _
        · cases st with
          | nil => simp only [Fin.mk_one, g, List.cons_append]; rw [ins_zero]
          | cons t st => simp only [Fin.mk_one, g, ite_eq_right h, List.cons_append]; exact ih _ _
        · cases st with
          | nil => simp only [Fin.reduceFinMk, g, List.cons_append]; rw [ins_zero]
          | cons t st =>
            simp only [Fin.reduceFinMk, g, ite_eq_right h, List.cons_append]
            by_cases h' : t + y = 0
            · simp only [ite_eq_left h']; exact ih _ _
            · simp only [ite_eq_right h']; rw [ins_zero]

/-- Some block of a path is an interval. -/
theorem ok_block (v : List Step) : ∀ h, ok (h + 1) v → (∃ k q, v = List.replicate k 1 ++ 2 :: q ∧ ok h q) ∨
    ∃ p k q, v = p ++ 0 :: (List.replicate k 1 ++ 2 :: q) ∧ ok (h + 1) (p ++ q) := by
  induction v with
  | nil => intro h h'; simp [ok] at h'
  | cons i v ih =>
    intro h h'
    fin_cases i
    · rcases ih (h + 1) (by simpa [ok] using h') with ⟨k, q, rfl, h1⟩ | ⟨p, k, q, rfl, h1⟩
      · exact .inr ⟨[], k, q, rfl, h1⟩
      · exact .inr ⟨0 :: p, k, q, rfl, by simpa [ok] using h1⟩
    · rcases ih h (by simpa [ok] using h') with ⟨k, q, rfl, h1⟩ | ⟨p, k, q, rfl, h1⟩
      · exact .inl ⟨k + 1, q, by simp [List.replicate_succ], h1⟩
      · exact .inr ⟨1 :: p, k, q, rfl, by simpa [ok] using h1⟩
    · exact .inl ⟨0, v, rfl, by simpa [ok] using h'⟩

/-- **The cactus graphs are plane graphs.** -/
theorem g_pl (n : ℕ) : ∀ v : List Step, v.length = n → ok 0 v → Pl n fun w => g v w [] := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn hv
    cases v with
    | nil =>
      obtain rfl : n = 0 := by simpa using hn.symm
      convert Pl.point using 2 with w
      cases w <;> simp [g]
    | cons i v =>
      have : ∃ p k q, i :: v = p ++ 0 :: (List.replicate k 1 ++ 2 :: q) ∧ ok 0 (p ++ q) := by
        fin_cases i
        · rcases ok_block v 0 (by simpa [ok] using hv) with ⟨k, q, rfl, h1⟩ | ⟨p, k, q, rfl, h1⟩
          · exact ⟨[], k, q, rfl, h1⟩
          · exact ⟨0 :: p, k, q, rfl, by simpa [ok] using h1⟩
        · simp [ok] at hv
        · simp [ok] at hv
      obtain ⟨p, k, q, e, h1⟩ := this
      rw [e] at hn ⊢
      have hl : p.length + (k + 2 + q.length) = n := by rw [← hn]; simp; omega
      have h2 := Pl.ins (k + 2) p.length (by omega) (by rw [List.length_append]; omega) (ih (p ++ q).length (by rw [List.length_append]; omega) (p ++ q) rfl h1)
      rw [show (p ++ q).length + (k + 2) = n by rw [List.length_append]; omega] at h2
      convert h2 using 2 with w
      exact g_ins p k q w []

/-! ## Block traces -/

/-- The product of half the traces of the blocks. -/
def T : List Step → List (M2 ℚ) → List (M2 ℚ) → ℚ
  | [], [], [] => 1
  | 0 :: v, Y :: w, st => T v w (Y :: st)
  | 1 :: v, Y :: w, A :: st => T v w (A * Y :: st)
  | 2 :: v, Y :: w, A :: st => (A * Y).trace / 2 * T v w st
  | _, _, _ => 0

/-- `T` is linear in every matrix on the stack. -/
theorem T_lin (v : List Step) : ∀ (w s1 st : List (M2 ℚ)), ∃ φ : M2 ℚ →ₗ[ℚ] ℚ, ∀ A, T v w (s1 ++ A :: st) = φ A := by
  induction v with
  | nil => intro w s1 st; exact ⟨0, fun A => by cases w <;> cases s1 <;> simp [T]⟩
  | cons i v ih =>
    intro w s1 st
    cases w with
    | nil => exact ⟨0, fun A => by fin_cases i <;> cases s1 <;> simp [T]⟩
    | cons Y w =>
      fin_cases i
      · obtain ⟨φ, h⟩ := ih w (Y :: s1) st
        exact ⟨φ, fun A => by simpa [T] using h A⟩
      · cases s1 with
        | nil =>
          obtain ⟨φ, h⟩ := ih w [] st
          exact ⟨φ ∘ₗ LinearMap.mulRight ℚ Y, fun A => by simpa [T] using h (A * Y)⟩
        | cons B s1 =>
          obtain ⟨φ, h⟩ := ih w (B * Y :: s1) st
          exact ⟨φ, fun A => by simpa [T] using h A⟩
      · cases s1 with
        | nil =>
          exact ⟨(T v w st / 2) • (Matrix.traceLinearMap (Fin 2) ℚ ℚ ∘ₗ LinearMap.mulRight ℚ Y), fun A => by simp [T]; ring⟩
        | cons B s1 =>
          obtain ⟨φ, h⟩ := ih w s1 st
          exact ⟨((B * Y).trace / 2) • φ, fun A => by simp [T, h A]⟩

/-- Colors as rational matrices. -/
def mq (y : K) : M2 ℚ := (mz y).map (Int.castRingHom ℚ)

/-- `cE` turns the colors into these matrices. -/
def ma (i : Step) : M2 ℚ := ∑ y, cE i y • mq y

theorem ma_ap (i : Step) (a b : Fin 2) : ma i a b = ∑ y, cE i y * ((mz y a b : ℤ) : ℚ) := by
  rw [ma, Matrix.sum_apply]; rfl

theorem ma0 : ma 0 = !![0, 1; 0, 0] := by
  ext a b; rw [ma_ap, sumK]; fin_cases a <;> fin_cases b <;> (simp [cE, mz]; try norm_num)
theorem ma1 : ma 1 = !![1, 0; 0, -1] := by
  ext a b; rw [ma_ap, sumK]; fin_cases a <;> fin_cases b <;> simp [cE, mz]
theorem ma2 : ma 2 = !![0, 0; 1, 0] := by
  ext a b; rw [ma_ap, sumK]; fin_cases a <;> fin_cases b <;> simp [cE, mz] <;> norm_num

theorem bc_T (v : List Step) : ∀ (u : List Step) (st : List (M2 ℚ)), bc cE (fun w => T v (w.map mq) st) u = T v (u.map ma) st := by
  induction v with
  | nil =>
    intro u st
    cases u with
    | nil => rfl
    | cons i u =>
      rw [bc, sum_eq_zero]; · simp [T]
      intro y _
      rw [show (fun t => T [] (List.map mq (y :: t)) st) = fun _ => 0 * (0 : ℚ) from funext fun t => by simp [T], bc_smul]; ring
  | cons i v ih =>
    intro u st
    cases u with
    | nil => rfl
    | cons j u =>
      rw [bc, List.map_cons]
      simp only [List.map_cons]
      fin_cases i
      · obtain ⟨φ, h⟩ := T_lin v (u.map ma) [] st
        simp only [List.nil_append] at h
        simp only [Fin.zero_eta, T, ih, h]
        rw [ma, map_sum]; exact sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
      · cases st with
        | nil => simp only [Fin.mk_one, T]; exact sum_eq_zero fun y _ => by have := bc_smul cE 0 (fun _ => 0) u; simp only [zero_mul] at this; rw [this, mul_zero]
        | cons A st =>
          obtain ⟨φ, h⟩ := T_lin v (u.map ma) [] st
          simp only [List.nil_append] at h
          simp only [Fin.mk_one, T, ih, h]
          rw [ma, Finset.mul_sum, map_sum]; exact sum_congr rfl fun y _ => by rw [Matrix.mul_smul, map_smul, smul_eq_mul]
      · cases st with
        | nil => simp only [Fin.reduceFinMk, T]; exact sum_eq_zero fun y _ => by have := bc_smul cE 0 (fun _ => 0) u; simp only [zero_mul] at this; rw [this, mul_zero]
        | cons A st =>
          simp only [Fin.reduceFinMk, T, bc_smul, ih]
          rw [ma, Finset.mul_sum, Matrix.trace_sum, sum_div, sum_mul]
          exact sum_congr rfl fun y _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

/-! ## The trace of a word of colors -/

theorem mq_mul (x y : K) : mq x * mq y = (om x y : ℚ) • mq (x + y) := by
  rw [mq, mq, ← Matrix.map_mul, mz_mul]; ext i j
  show (((om x y • mz (x + y)) i j : ℤ) : ℚ) = (om x y : ℚ) * ((mz (x + y) i j : ℤ) : ℚ)
  rw [Matrix.smul_apply, smul_eq_mul]; push_cast; rfl

theorem tr_mz : ∀ y : K, (mz y).trace = if y = 0 then 2 else 0 := by decide

theorem tr_mq (y : K) : (mq y).trace / 2 = if y = 0 then 1 else 0 := by
  have h := congrArg (fun x : ℤ => (x : ℚ)) (tr_mz y)
  have e : (mq y).trace = ((mz y).trace : ℚ) := by simp [mq, Matrix.trace, Fin.sum_univ_two]
  rw [e, tr_mz]; split_ifs <;> simp

/-- A stack of colors with signs, as matrices. -/
def sm (st : List (ℚ × K)) : List (M2 ℚ) := st.map fun a => a.1 • mq a.2

theorem prq (y : K) (w : List K) : (pr (y :: w)).map (Int.castRingHom ℚ) = mq y * (pr w).map (Int.castRingHom ℚ) := by
  rw [mq, ← Matrix.map_mul]; simp [pr]

theorem T_g (v : List Step) : ∀ (w : List K) (st : List (ℚ × K)), (0 : K) ∉ w →
    (if g v w (st.map (·.2)) = 0 then T v (w.map mq) (sm st) = 0 else
      g v w (st.map (·.2)) = 1 ∧ T v (w.map mq) (sm st) • (1 : M2 ℚ) = (sm st).reverse.prod * (pr w).map (Int.castRingHom ℚ)) := by
  induction v with
  | nil =>
    intro w st _
    cases w with
    | nil => cases st with
      | nil => simp [g, T, sm, pr]
      | cons a st => simp [g, T, sm]
    | cons y w => simp [g, T]
  | cons i v ih =>
    intro w st hw
    cases w with
    | nil => fin_cases i <;> simp [g, T]
    | cons y w =>
      have hy : y ≠ 0 := fun e => hw (by simp [e])
      have hw' : (0 : K) ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
      rw [prq]
      fin_cases i
      · have := ih w ((1, y) :: st) hw'
        simp only [Fin.zero_eta, g, ite_eq_right hy, List.map_cons, T]
        simpa [sm, Matrix.mul_assoc] using this
      · cases st with
        | nil => simp [g, T, sm]
        | cons a st =>
          have := ih w ((a.1 * om a.2 y, a.2 + y) :: st) hw'
          simp only [Fin.mk_one, g, ite_eq_right hy, List.map_cons, T, sm]
          rw [Matrix.smul_mul, mq_mul, smul_smul]
          simp only [sm, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton] at this ⊢
          rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (a.1 • mq a.2), Matrix.smul_mul, mq_mul, smul_smul]
          exact this
      · cases st with
        | nil => simp [g, T, sm]
        | cons a st =>
          have := ih w st hw'
          simp only [Fin.reduceFinMk, g, ite_eq_right hy, List.map_cons, T, sm]
          simp only [sm, List.reverse_cons, List.prod_append, List.prod_singleton] at this ⊢
          rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (a.1 • mq a.2), Matrix.smul_mul, mq_mul, smul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, tr_mq]
          by_cases h : a.2 + y = 0
          · have e1 : mq 0 = 1 := by rw [mq, mz_zero]; simp
            simp only [ite_eq_left h, mul_one]
            rw [h, e1]
            split_ifs at this ⊢ with h1
            · rw [this, mul_zero]
            · refine ⟨this.1, ?_⟩
              rw [mul_smul, this.2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          · simp [h]

/-- The trace is the count with a sign. -/
theorem T_sg {v : List Step} {w : List K} (hw : (0 : K) ∉ w) : T v (w.map mq) [] = sg w * g v w [] := by
  have := T_g v w [] hw
  simp only [List.map_nil, sm, List.reverse_nil, List.prod_nil, Matrix.one_mul] at this
  split_ifs at this with h
  · rw [this, h, mul_zero]
  · rw [this.1, mul_one]
    have h2 := congrFun (congrFun this.2 0) 0
    simpa [sg] using h2

/-! ## Independence -/

/-- Matrices that are nonzero multiples of `E`. -/
def aE (st : List (M2 ℚ)) : Prop := ∀ A ∈ st, ∃ r : ℚ, r ≠ 0 ∧ A = r • !![0, 1; 0, 0]

theorem T_zero (v : List Step) (w st : List (M2 ℚ)) : T v w (0 :: st) = 0 := by
  obtain ⟨φ, h⟩ := T_lin v w [] st
  simpa using h 0

theorem T_low (v : List Step) : ∀ (u : List Step) (st : List (M2 ℚ)), aE st → T v (u.map ma) st ≠ 0 → v ≤ u := by
  induction v with
  | nil =>
    intro u st _ h
    cases u with
    | nil => exact le_rfl
    | cons i u => simp [T] at h
  | cons i v ih =>
    intro u st hs h
    cases u with
    | nil => fin_cases i <;> simp [T] at h
    | cons j u =>
      rcases lt_or_ge i j with hij | hij
      · exact le_of_lt (List.cons_lt_cons_iff.2 (.inl hij))
      have keep : i = j → v ≤ u → i :: v ≤ j :: u := by
        rintro rfl h'
        rcases h'.lt_or_eq with h' | rfl
        · exact le_of_lt (List.cons_lt_cons_iff.2 (.inr ⟨rfl, h'⟩))
        · exact le_rfl
      fin_cases i
      · obtain rfl : j = 0 := by apply le_antisymm hij; exact Fin.zero_le _
        refine keep rfl (ih u (ma 0 :: st) ?_ (by simpa [T] using h))
        intro A hA
        rcases List.mem_cons.1 hA with rfl | hA
        exacts [⟨1, one_ne_zero, by rw [ma0, one_smul]⟩, hs A hA]
      · cases st with
        | nil => simp [T] at h
        | cons A st =>
          obtain ⟨r, hr, rfl⟩ := hs A (by simp)
          have hs' : aE st := fun B hB => hs B (by simp [hB])
          simp only [Fin.mk_one, List.map_cons, T] at h
          fin_cases j
          · refine absurd ?_ h
            rw [show (r • !![0, 1; 0, 0] : M2 ℚ) * ma ((fun i => i) ⟨0, by decide⟩) = 0 by
              show _ * ma 0 = 0
              rw [ma0]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]]
            exact T_zero _ _ _
          · refine keep rfl (ih u _ ?_ h)
            intro B hB
            rcases List.mem_cons.1 hB with rfl | hB
            · refine ⟨-r, neg_ne_zero.2 hr, ?_⟩
              show _ * ma 1 = _
              rw [ma1]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
            · exact hs' B hB
          · exact absurd hij (by decide)
      · cases st with
        | nil => simp [T] at h
        | cons A st =>
          obtain ⟨r, hr, rfl⟩ := hs A (by simp)
          have hs' : aE st := fun B hB => hs B (by simp [hB])
          simp only [Fin.reduceFinMk, List.map_cons, T] at h
          fin_cases j
          · refine absurd ?_ (left_ne_zero_of_mul h)
            show (_ * ma 0).trace / 2 = 0
            rw [ma0]; simp [Matrix.trace, Fin.sum_univ_two]
          · refine absurd ?_ (left_ne_zero_of_mul h)
            show (_ * ma 1).trace / 2 = 0
            rw [ma1]; simp [Matrix.trace, Fin.sum_univ_two]
          · exact keep rfl (ih u st hs' (right_ne_zero_of_mul h))

theorem T_diag (v : List Step) : ∀ st : List (M2 ℚ), aE st → ok st.length v → T v (v.map ma) st ≠ 0 := by
  induction v with
  | nil =>
    intro st _ h
    obtain rfl : st = [] := List.length_eq_zero_iff.1 (by simpa [ok] using h)
    simp [T]
  | cons i v ih =>
    intro st hs h
    fin_cases i
    · simp only [Fin.zero_eta, List.map_cons, T]
      refine ih _ (fun A hA => ?_) (by simpa [ok] using h)
      rcases List.mem_cons.1 hA with rfl | hA
      exacts [⟨1, one_ne_zero, by rw [ma0, one_smul]⟩, hs A hA]
    · cases st with
      | nil => simp [ok] at h
      | cons A st =>
        obtain ⟨r, hr, rfl⟩ := hs A (by simp)
        simp only [Fin.mk_one, List.map_cons, T]
        refine ih _ (fun B hB => ?_) (by simpa [ok] using h)
        rcases List.mem_cons.1 hB with rfl | hB
        · refine ⟨-r, neg_ne_zero.2 hr, ?_⟩
          rw [ma1]; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]
        · exact hs B (by simp [hB])
    · cases st with
      | nil => simp [ok] at h
      | cons A st =>
        obtain ⟨r, hr, rfl⟩ := hs A (by simp)
        simp only [Fin.reduceFinMk, List.map_cons, T]
        refine mul_ne_zero ?_ (ih _ (fun B hB => hs B (by simp [hB])) (by simpa [ok] using h))
        rw [ma2]; simpa [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using hr

/-! ## The count -/

/-- Paths of length `n` from height `h`. -/
def paths : ℕ → ℕ → Finset (List Step)
  | 0, h => if h = 0 then {[]} else ∅
  | n + 1, 0 => (paths n 1).image (List.cons 0)
  | n + 1, h + 1 => (paths n (h + 2)).image (List.cons 0) ∪ ((paths n (h + 1)).image (List.cons 1) ∪ (paths n h).image (List.cons 2))

/-- Their number. -/
def ways : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | n + 1, 0 => ways n 1
  | n + 1, h + 1 => ways n (h + 2) + (ways n (h + 1) + ways n h)

/-- **The Riordan numbers** `1, 0, 1, 1, 3, 6, 15, 36, 91, …`: paths of `n` steps up, level or down from height `0` to height `0`, never below,
with no level step at height `0`. -/
def riordan (n : ℕ) : ℕ := ways n 0

theorem riordan_values : (List.range 14).map riordan = [1, 0, 1, 1, 3, 6, 15, 36, 91, 232, 603, 1585, 4213, 11298] := by decide +kernel

theorem mem_paths (n : ℕ) : ∀ (h : ℕ) (v : List Step), v ∈ paths n h ↔ v.length = n ∧ ok h v := by
  induction n with
  | zero =>
    intro h v
    rw [paths, List.length_eq_zero_iff]
    split_ifs with hh
    · subst hh; rw [mem_singleton]; exact ⟨fun e => ⟨e, by rw [e]; rfl⟩, fun e => e.1⟩
    · simp only [notMem_empty, false_iff]; rintro ⟨rfl, h'⟩; exact hh h'
  | succ n ih =>
    intro h v
    cases v with
    | nil => cases h <;> simp [paths]
    | cons i v => cases h <;> fin_cases i <;> simp [paths, ih, ok]

theorem card_paths (n : ℕ) : ∀ h, (paths n h).card = ways n h := by
  induction n with
  | zero => intro h; rw [paths, ways]; split_ifs <;> rfl
  | succ n ih =>
    have ci : ∀ (i : Step) (S : Finset (List Step)), (S.image (List.cons i)).card = S.card := fun i S =>
      card_image_of_injective _ List.cons_injective
    intro h
    cases h with
    | zero => rw [paths, ways, ci, ih]
    | succ h =>
      rw [paths, ways, card_union_of_disjoint, card_union_of_disjoint, ci, ci, ci, ih, ih, ih]
      · rw [disjoint_left]; intro v; simp only [mem_image]; rintro ⟨a, -, rfl⟩ ⟨b, -, h⟩; simp at h
      · rw [disjoint_left]; intro v; simp only [mem_union, mem_image]; rintro ⟨a, -, rfl⟩ (⟨b, -, h⟩ | ⟨b, -, h⟩) <;> simp at h

theorem pl_sol {n : ℕ} {f : Fn} (h : Pl n f) : f ∈ Sol n := ⟨h.sup, fun _ hc w => h.eqs hc w⟩

/-- The cactus of a path, as a solution. -/
def cac (n : ℕ) (v : paths n 0) : Sol n := ⟨fun w => g v.1 w [], pl_sol (g_pl n v.1 ((mem_paths n 0 _).1 v.2).1 ((mem_paths n 0 _).1 v.2).2)⟩

theorem bc_ext {f f' : Fn} (h : ∀ w, (0 : K) ∉ w → f w = f' w) (v : List Step) : bc cE f v = bc cE f' v := by
  induction v generalizing f f' with
  | nil => exact h [] (by simp)
  | cons i v ih =>
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y = 0
    · have : cE i y = 0 := by
        have e : ∀ i, cEz i 0 = 0 := by decide
        rw [hy, cE_eq, e]; simp
      rw [this, zero_mul, zero_mul]
    · rw [ih fun w hw => h _ (by simp [hw, Ne.symm hy])]

theorem rd_cac {n : ℕ} (v : paths n 0) (u : List Step) : rd (cac n v).1 u = T v.1 (u.map ma) [] := by
  rw [← bc_T, rd]
  exact bc_ext (fun w hw => (T_sg hw).symm) u

/-- Values on the paths. -/
def ev (n : ℕ) : Sol n →ₗ[ℚ] (paths n 0 → ℚ) where
  toFun f v := rd f.1 v.1
  map_add' f h := by
    funext v
    show bc cE (fun t => sg t * (f.1 t + h.1 t)) v.1 = _
    simp only [mul_add]; exact bc_add _ _ _ _
  map_smul' r f := by
    funext v
    show bc cE (fun t => sg t * (r * f.1 t)) v.1 = _
    simp only [mul_left_comm _ r]; exact bc_smul _ _ _ _

theorem ev_inj (n : ℕ) : Function.Injective (ev n) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  exact Subtype.ext (sol_inj f.2 fun v h1 h2 => congrFun hf ⟨v, (mem_paths n 0 v).2 ⟨h2, h1⟩⟩)

instance (n : ℕ) : FiniteDimensional ℚ (Sol n) := FiniteDimensional.of_injective (ev n) (ev_inj n)

theorem cac_ind (n : ℕ) : LinearIndependent ℚ (cac n) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr
  by_contra hne
  push Not at hne
  obtain ⟨a, ha⟩ := hne
  obtain ⟨v, hv, hmin⟩ := (univ.filter fun v : paths n 0 => r v ≠ 0).exists_min_image (fun v => v.1) ⟨a, by simpa using ha⟩
  have h1 := congrFun (congrArg (ev n) hr) v
  rw [map_sum, map_zero, Finset.sum_apply, sum_eq_single v] at h1
  · rw [map_smul] at h1
    rcases mul_eq_zero.1 (show r v * rd (cac n v).1 v.1 = 0 from h1) with h | h
    · exact (mem_filter.1 hv).2 h
    · rw [rd_cac] at h
      exact T_diag v.1 [] (fun A hA => by simp at hA) ((mem_paths n 0 _).1 v.2).2 h
  · intro u _ huv
    rw [map_smul]
    show r u * rd (cac n u).1 v.1 = 0
    by_cases hu : r u = 0
    · rw [hu, zero_mul]
    rw [rd_cac]
    by_contra hT
    have h2 := T_low u.1 v.1 [] (fun A hA => by simp at hA) (right_ne_zero_of_mul hT)
    exact huv (Subtype.ext (le_antisymm h2 (hmin u (by simpa using hu))))
  · intro h; exact absurd (mem_univ _) h

/-- **At every ring size `n` the ring equations leave exactly the `n`-th Riordan number of free values.** -/
theorem finrank_sol (n : ℕ) : Module.finrank ℚ (Sol n) = riordan n := by
  have hc : Fintype.card (paths n 0) = riordan n := by rw [Fintype.card_coe, card_paths]; rfl
  refine le_antisymm ?_ ?_
  · have := LinearMap.finrank_le_finrank_of_injective (ev_inj n)
    rwa [Module.finrank_fintype_fun_eq_card, hc] at this
  · rw [← hc]; exact (cac_ind n).fintype_card_le_finrank

/-- **The plane graphs satisfy no other linear equation**: their counts span the solutions, already the cactus graphs do. -/
theorem span_pl (n : ℕ) : Submodule.span ℚ {f | Pl n f} = Sol n := by
  refine le_antisymm (Submodule.span_le.2 fun f hf => pl_sol hf) fun f hf => ?_
  have hc : Fintype.card (paths n 0) = Module.finrank ℚ (Sol n) := by rw [finrank_sol, Fintype.card_coe, card_paths]; rfl
  have h1 : (⟨f, hf⟩ : Sol n) ∈ Submodule.span ℚ (Set.range (cac n)) := by
    rw [(cac_ind n).span_eq_top_of_card_eq_finrank' hc]; trivial
  have h2 := Submodule.mem_map_of_mem (f := (Sol n).subtype) h1
  rw [Submodule.map_span] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact g_pl n v.1 ((mem_paths n 0 _).1 v.2).1 ((mem_paths n 0 _).1 v.2).2

end FCT.Riordan
