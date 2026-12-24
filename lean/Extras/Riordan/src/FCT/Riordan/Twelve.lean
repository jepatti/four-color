import FCT.Riordan.Four

/-! # The four-point equations are not enough at ring 12: conclusion -/

namespace FCT.Riordan
open Finset

variable {c u : K}

theorem fam_take : ∀ (w : List K), ∀ v ∈ fam c w, ∀ i, (v.take i).sum = (w.take i).sum ∨ (v.take i).sum = (w.take i).sum + c := by
  intro w
  induction w with
  | nil => intro v hv i; obtain rfl : v = [] := by simpa [fam] using hv
           exact .inl rfl
  | cons y w ih =>
    intro v hv i
    cases i with
    | zero => exact .inl (by simp)
    | succ i =>
      have key : ∀ v ∈ fam c w, ((y :: v).take (i + 1)).sum = ((y :: w).take (i + 1)).sum ∨ ((y :: v).take (i + 1)).sum = ((y :: w).take (i + 1)).sum + c := fun v hv => by
        simp only [List.take_succ_cons, List.sum_cons]
        rcases ih v hv i with h | h <;> rw [h]
        · exact .inl rfl
        · exact .inr (by abel)
      rw [fam] at hv
      split_ifs at hv
      · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv; exact key v hv'
      · rcases List.mem_append.1 hv with hv | hv
        · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv; exact key v hv'
        · obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
          have cc : ∀ x c y : K, x = y ∨ x = y + c → x + c = y ∨ x + c = y + c := by decide
          have := cc _ _ _ (key v hv')
          simp only [List.take_succ_cons, List.sum_cons] at this ⊢
          rwa [add_right_comm]

theorem self_fam (w : List K) : w ∈ fam c w := by
  induction w with
  | nil => simp [fam]
  | cons y w ih => rw [fam]; split_ifs <;> simp [ih]

theorem filter_succ (m : ℕ → Bool) (n : ℕ) : (List.range (n + 1)).filter m = (if m 0 then [0] else []) ++ ((List.range n).filter fun i => m (i + 1)).map (· + 1) := by
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  split_ifs <;> rfl

theorem Th_eq (v : List K) : ∀ m : ℕ → Bool, Th u m v = (((List.range v.length).filter m).map fun i => th u (v.drop i).sum).prod := by
  induction v with
  | nil => intro m; rfl
  | cons y v ih =>
    intro m
    rw [List.length_cons, filter_succ, Th, ih, List.map_append, List.prod_append, List.map_map]
    congr 1
    split_ifs <;> simp

theorem ty_pt : ∀ c u : K, c ≠ 0 → u ≠ 0 → u ≠ c → ∀ p < 2, ∀ q < 2, (q == 0) = decide (pt c u p q = 0 ∨ pt c u p q = c) := by decide

theorem ts_eq (hc : c ≠ 0) (hu : u ≠ 0) (huc : u ≠ c) (w : List K) : ∀ m : ℕ → Bool, 0 ∉ w →
    (run c u m w).ts = ((List.range w.length).filter m).map fun i => decide ((w.drop i).sum = 0 ∨ (w.drop i).sum = c) := by
  induction w with
  | nil => intro m _; rfl
  | cons y w ih =>
    intro m h0
    have s1 := ((run_spec hc hu huc (y :: w) m h0).1 _ (self_fam _)).1
    have s2 := ih (fun i => m (i + 1)) fun h => h0 (by simp [h])
    have e : ((run c u m (y :: w)).q % 2 == 0) = decide ((y :: w).sum = 0 ∨ (y :: w).sum = c) := by
      rw [s1, ty_pt c u hc hu huc (pc c u (y :: w) % 2) (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega))]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; simp [pt]
    rw [List.length_cons, filter_succ, List.map_append, List.map_map]
    have t : (run c u m (y :: w)).ts = if m 0 then ((run c u m (y :: w)).q % 2 == 0) :: (run c u (fun i => m (i + 1)) w).ts else (run c u (fun i => m (i + 1)) w).ts := by
      rw [run, next]
    rw [t, s2, e]
    split_ifs
    · simp only [List.map_cons, List.map_nil, List.drop_zero, Function.comp_def, List.drop_succ_cons, List.singleton_append]
    · simp only [List.map_nil, Function.comp_def, List.drop_succ_cons, List.nil_append]

theorem pick : ∀ e < 12, ∀ d < e, ∀ b < d, ∀ a < b, (List.range 12).filter (fun i => decide (i = a ∨ i = b ∨ i = d ∨ i = e)) = [a, b, d, e] := by decide +kernel

theorem mm_sym (x y z : ℕ) : mm x y z = (fun s t => if s = 0 then (if t = 0 then 16 else if t = 20 then -8 else if t = 32 then 6 else if t = 36 then -5 else 0)
    else if s = 32 then 2 else if s = 48 then -1 else if s = 64 then 2 else 0 : ℕ → ℕ → ℤ) (x * y * z) (x * y + y * z + z * x) := rfl
theorem mm_12 (x y z : ℕ) : mm x y z = mm y x z := by rw [mm_sym, mm_sym, mul_comm x y, show y * x + y * z + z * x = y * x + x * z + z * y by ring]
theorem mm_23 (x y z : ℕ) : mm x y z = mm x z y := by rw [mm_sym, mm_sym, show x * y * z = x * z * y by ring, show x * y + y * z + z * x = x * z + z * y + y * x by ring]
theorem mm_odd : ∀ x < 13, ∀ y < 13, x + y ≤ 12 → ¬ (x % 2 = 0 ∧ y % 2 = 0) → mm x y (12 - x - y) = 0 := by decide +kernel

theorem sum4 : ∀ c u : K, c ≠ 0 → u ≠ 0 → u ≠ c → ∀ x y : K, x + y = 0 ∨ x + y = c → th u x * th u y = if x = y then 1 else -1 := by decide

theorem four_main {T : List ℤ} (hT : Tab c u T) (ck : (states T 12).all okSt = true) (hc : c ≠ 0) (hu : u ≠ 0) (huc : u ≠ c)
    (hm : ∀ v : List K, mm (v.count (1, 0)) (v.count (0, 1)) (v.count (1, 1)) = mm (v.count c) (v.count (u + c)) (v.count u))
    {w : List K} (hw : w.length = 12) (h0 : 0 ∉ w) {a b d e : ℕ} (h1 : a < b) (h2 : b < d) (h3 : d < e) (h4 : e < 12)
    (t1 : (w.take a).sum + (w.take d).sum = 0 ∨ (w.take a).sum + (w.take d).sum = c) (t2 : (w.take b).sum + (w.take e).sum = 0 ∨ (w.take b).sum + (w.take e).sum = c)
    (t3 : ¬ ((w.take a).sum + (w.take b).sum = 0 ∨ (w.take a).sum + (w.take b).sum = c)) : fourPoint c bad w a b d e = 0 := by
  let m : ℕ → Bool := fun i => decide (i = a ∨ i = b ∨ i = d ∨ i = e)
  have pk := pick e h4 d h3 b h2 a h1
  obtain ⟨S1, S2⟩ := run_spec hc hu huc w m h0
  have len : ∀ v ∈ fam c w, v.length = 12 := fun v hv => (S1 v hv).2.1.trans hw
  have tot : ∀ (v : List K) i, (v.take i).sum + (v.drop i).sum = v.sum := fun v i => by rw [← List.sum_append, List.take_append_drop]
  have zero : ∀ v ∈ fam c w, v.sum ≠ 0 → bad v = 0 := by
    intro v hv hs
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := S1 v hv
    rw [bad]
    split_ifs with h
    · have all : v.count c + v.count (u + c) + v.count u = 12 := by
        rw [← len v hv]
        have : ∀ v : List K, 0 ∉ v → v.count c + v.count (u + c) + v.count u = v.length := by
          intro v
          induction v with
          | nil => intro _; rfl
          | cons y v ih =>
            intro h
            have := ih fun h' => h (by simp [h'])
            have ucc : u + c ≠ c ∧ u + c ≠ u := by have : ∀ c u : K, c ≠ 0 → u ≠ 0 → u + c ≠ c ∧ u + c ≠ u := by decide
                                                   exact this c u hc hu
            rcases k_cases hc hu huc y (fun h' => h (by simp [h'])) with rfl | rfl | rfl
            · rw [List.count_cons_self, List.count_cons_of_ne ucc.1.symm, List.count_cons_of_ne huc.symm, List.length_cons]; omega
            · rw [List.count_cons_self, List.count_cons_of_ne ucc.2.symm, List.count_cons_of_ne huc, List.length_cons]; omega
            · rw [List.count_cons_self, List.count_cons_of_ne ucc.1, List.count_cons_of_ne ucc.2, List.length_cons]; omega
        exact this v s3
      have := mm_odd (v.count c) (by omega) (v.count (u + c)) (by omega) (by omega) fun ⟨p1, p2⟩ => hs (by
        rw [s1, ← s6, s5, pt, ite_eq_right (by omega), ite_eq_right (by omega), add_zero])
      rw [show 12 - v.count c - v.count (u + c) = v.count u by omega] at this
      rw [hm, this, mul_zero]
    · rfl
  -- the signs agree with the product over the chosen vertices
  have term : ∀ v ∈ fam c w, (if ((v.take a).sum = (v.take d).sum ↔ (v.take b).sum = (v.take e).sum) then 1 else -1) * bad v =
      Th u m v * qs v * (fun p => mm (run c u m w).k (p - (run c u m w).k) ((run c u m w).q + (run c u m w).k - p)) (pc c u v) := by
    intro v hv
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := S1 v hv
    have mv : mm (v.count (1, 0)) (v.count (0, 1)) (v.count (1, 1)) = mm (run c u m w).k (pc c u v - (run c u m w).k) ((run c u m w).q + (run c u m w).k - pc c u v) := by
      rw [hm, s4, show pc c u v - (run c u m w).k = v.count (u + c) by omega, show (run c u m w).q + (run c u m w).k - pc c u v = v.count u by omega]
    have bv : bad v = qs v * mm (run c u m w).k (pc c u v - (run c u m w).k) ((run c u m w).q + (run c u m w).k - pc c u v) := by
      rw [bad, ite_eq_left (show v.length = 12 ∧ 0 ∉ v from ⟨len v hv, s3⟩), mv]
    by_cases hs : v.sum = 0
    · have td : ∀ i, (v.drop i).sum = (v.take i).sum := fun i => by
        have := tot v i; rw [hs] at this
        have q : ∀ x y : K, x + y = 0 → y = x := by decide
        exact q _ _ this
      have al : ∀ i j, (w.take i).sum + (w.take j).sum = 0 ∨ (w.take i).sum + (w.take j).sum = c → (v.take i).sum + (v.take j).sum = 0 ∨ (v.take i).sum + (v.take j).sum = c := fun i j h => by
        have q : ∀ c x y : K, x + y = 0 ∨ x + y = c → (x + c) + y = 0 ∨ (x + c) + y = c := by decide
        have q' : ∀ c x y : K, x + y = 0 ∨ x + y = c → x + (y + c) = 0 ∨ x + (y + c) = c := by decide
        rcases fam_take w v hv i with h1 | h1 <;> rcases fam_take w v hv j with h2 | h2 <;> rw [h1, h2]
        exacts [h, q' _ _ _ h, q _ _ _ h, q _ _ _ (q' _ _ _ h)]
      have : Th u m v = if ((v.take a).sum = (v.take d).sum ↔ (v.take b).sum = (v.take e).sum) then 1 else -1 := by
        rw [Th_eq, len v hv]
        show (((List.range 12).filter fun i => decide (i = a ∨ i = b ∨ i = d ∨ i = e)).map _).prod = _
        rw [pk]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, td]
        have r1 := sum4 c u hc hu huc _ _ (al a d t1)
        have r2 := sum4 c u hc hu huc _ _ (al b e t2)
        calc _ = (th u (v.take a).sum * th u (v.take d).sum) * (th u (v.take b).sum * th u (v.take e).sum) := by ring
          _ = _ := by
            rw [r1, r2]
            by_cases x1 : (v.take a).sum = (v.take d).sum <;> by_cases x2 : (v.take b).sum = (v.take e).sum <;> simp [x1, x2]
      rw [← this, bv]; ring
    · have z := zero v hv hs
      rw [z, mul_zero]
      rw [bv] at z
      beta_reduce
      rw [mul_assoc, z, mul_zero]
  by_cases hs : w.sum = 0 ∨ w.sum = c
  · rw [fourPoint, List.map_congr_left term]
    refine (S2 fun p => mm (run c u m w).k (p - (run c u m w).k) ((run c u m w).q + (run c u m w).k - p)).trans ?_
    have hts : (run c u m w).ts = [a, b, d, e].map fun i => decide ((w.drop i).sum = 0 ∨ (w.drop i).sum = c) := by
      rw [ts_eq hc hu huc w m h0, hw]
      show ((List.range 12).filter fun i => decide (i = a ∨ i = b ∨ i = d ∨ i = e)).map _ = _
      rw [pk]
    have alt : okb (run c u m w).ts = true := by
      rw [hts]
      have ne : ∀ i j, ¬ ((w.take i).sum + (w.take j).sum = 0 ∨ (w.take i).sum + (w.take j).sum = c) →
          (decide ((w.drop i).sum = 0 ∨ (w.drop i).sum = c) != decide ((w.drop j).sum = 0 ∨ (w.drop j).sum = c)) = true := fun i j h => by
        have q : ∀ c s x x' y y' : K, c ≠ 0 → s = 0 ∨ s = c → x + x' = s → y + y' = s → ¬ (x + y = 0 ∨ x + y = c) → (decide (x' = 0 ∨ x' = c) != decide (y' = 0 ∨ y' = c)) = true := by
          intro c s x x' y y' h0 h1 h2 h3
          have e1 : x' = x + s := by rw [← h2, ← add_assoc, two, zero_add]
          have e2 : y' = y + s := by rw [← h3, ← add_assoc, two, zero_add]
          subst e1 e2
          clear h2 h3
          revert c s x y; decide +kernel
        exact q c _ _ _ _ _ hc hs (tot w i) (tot w j) h
      have q2 : ∀ c a b d e : K, a + d = 0 ∨ a + d = c → b + e = 0 ∨ b + e = c → ¬ (a + b = 0 ∨ a + b = c) → ¬ (b + d = 0 ∨ b + d = c) ∧ ¬ (d + e = 0 ∨ d + e = c) := by
        have r : ∀ c x y z : K, (x + y = 0 ∨ x + y = c) ∧ ¬ (x + z = 0 ∨ x + z = c) → ¬ (z + y = 0 ∨ z + y = c) := by decide
        intro c a b d e h1 h2 h3
        have h4 := r c a d b ⟨h1, h3⟩
        exact ⟨h4, r c b e d ⟨h2, h4⟩⟩
      obtain ⟨n2, n3⟩ := q2 c _ _ _ _ t1 t2 t3
      simp only [okb, altb, List.map_cons, List.map_nil, ne a b t3, ne b d n2, ne d e n3]; rfl
    have mem := run_mem hT w m alt
    rw [hw] at mem
    have := List.all_eq_true.1 ck _ mem
    unfold okSt at this
    rw [show (run c u m w).ts.length = 4 by rw [hts]; rfl] at this
    simpa using this
  · rw [fourPoint]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    rw [zero v hv, mul_zero]
    intro hv0
    have := fam_take w v hv 12
    rw [List.take_of_length_le (len v hv).le, List.take_of_length_le hw.le, hv0] at this
    have q : ∀ c s : K, 0 = s ∨ 0 = s + c → s = 0 ∨ s = c := by decide
    exact hs (q c _ this)

/-- `bad` satisfies every four-point equation at ring 12. -/
theorem bad_fourPoint : FourPoint 12 bad := by
  intro c hc w hw h0 a b d e h1 h2 h3 h4 t1 t2 t3
  have : ∀ c : K, c ≠ 0 → c = (1, 0) ∨ c = (0, 1) ∨ c = (1, 1) := by decide
  rcases this c hc with rfl | rfl | rfl
  · refine four_main tab1 check (by decide) (by decide) (by decide) (fun v => ?_) hw h0 h1 h2 h3 h4 t1 t2 t3
    rw [show ((0, 1) + (1, 0) : K) = (1, 1) from rfl]; exact mm_23 _ _ _
  · refine four_main tab2 check (by decide) (by decide) (by decide) (fun v => ?_) hw h0 h1 h2 h3 h4 t1 t2 t3
    rw [show ((1, 1) + (0, 1) : K) = (1, 0) from by decide]; exact mm_12 _ _ _
  · refine four_main tab3 check (by decide) (by decide) (by decide) (fun v => ?_) hw h0 h1 h2 h3 h4 t1 t2 t3
    rw [show ((1, 0) + (1, 1) : K) = (0, 1) from by decide, mm_23, mm_12, mm_23]

theorem bad_rot : rotZ (1, 0) bad [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1)] = -104 := by decide +kernel

/-! ## The counterexample does not depend on the names of the colors -/

/-- Exchange two of the three differences: `(1,0)` and `(0,1)`, or `(0,1)` and `(1,1)`. -/
def ex1 (x : K) : K := (x.2, x.1)
def ex2 (x : K) : K := (x.1 + x.2, x.2)

theorem count_ex {s : K → K} (hs : ∀ x, s (s x) = x) (w : List K) (x : K) : (w.map s).count x = w.count (s x) := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    have : (s y == x) = (y == s x) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨fun h => by rw [← h, hs], fun h => by rw [h, hs]⟩
    rw [this]

theorem qs_ex {s : K → K} {k : K} (ha : ∀ x y, s (x + y) = s x + s y) (h0 : s 0 = 0)
    (h : ∀ x y, oq (s x) (s y) = oq x y * ((if x = k then -1 else 1) * (if y = k then -1 else 1) * if x + y = k then -1 else 1)) (hk : k ≠ 0) (w : List K) :
    qs (w.map s) = qs w * ((-1) ^ w.count k * if w.sum = k then -1 else 1) := by
  have hsum : ∀ w : List K, (w.map s).sum = s w.sum := fun w => by
    induction w with
    | nil => exact h0.symm
    | cons y w ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, ha]
  induction w with
  | nil => simp [qs, hk.symm]
  | cons y w ih =>
    rw [List.map_cons, qs, qs, ih, hsum, h, List.sum_cons, List.count_cons]
    simp only [beq_iff_eq]
    split_ifs <;> ring

theorem bad_ex {s : K → K} {k : K} (hs : ∀ x, s (s x) = x) (ha : ∀ x y, s (x + y) = s x + s y) (h0 : s 0 = 0)
    (h : ∀ x y, oq (s x) (s y) = oq x y * ((if x = k then -1 else 1) * (if y = k then -1 else 1) * if x + y = k then -1 else 1)) (hk : k ≠ 0)
    (hm : ∀ v : List K, mm (v.count (s (1, 0))) (v.count (s (0, 1))) (v.count (s (1, 1))) = mm (v.count (1, 0)) (v.count (0, 1)) (v.count (1, 1))) (w : List K) : bad (w.map s) = bad w := by
  have z : 0 ∈ w.map s ↔ 0 ∈ w := by
    rw [List.mem_map]; exact ⟨fun ⟨x, h1, h2⟩ => by rw [← hs x, h2, h0] at h1; exact h1, fun h => ⟨0, h, h0⟩⟩
  unfold bad
  simp only [List.length_map, z]
  split_ifs with hw
  swap
  · rfl
  rw [count_ex hs, count_ex hs, count_ex hs, hm, qs_ex ha h0 h hk]
  by_cases hz : mm (w.count (1, 0)) (w.count (0, 1)) (w.count (1, 1)) = 0
  · rw [hz, mul_zero, mul_zero]
  -- all three numbers are even
  have tot : ∀ v : List K, 0 ∉ v → v.count (1, 0) + v.count (0, 1) + v.count (1, 1) = v.length ∧
      v.sum = (if v.count (1, 0) % 2 = 1 then (1, 0) else 0) + (if v.count (0, 1) % 2 = 1 then (0, 1) else 0) + if v.count (1, 1) % 2 = 1 then (1, 1) else 0 := by
    intro v
    induction v with
    | nil => intro _; simp
    | cons y v ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun h' => h (by simp [h'])
      have hy : y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1) := by
        have : ∀ y : K, y ≠ 0 → y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1) := by decide
        exact this y fun h' => h (by simp [h'])
      have pm : ∀ (n : ℕ) (x : K), (if (n + 1) % 2 = 1 then x else 0) = x + if n % 2 = 1 then x else 0 := fun n x => by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · rw [ite_eq_left (show (n + 1) % 2 = 1 by omega), ite_eq_right (show ¬ n % 2 = 1 by omega), add_zero]
        · rw [ite_eq_right (show ¬ (n + 1) % 2 = 1 by omega), ite_eq_left h, two]
      rw [List.sum_cons, i2]
      rcases hy with rfl | rfl | rfl
      · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide), pm]
        exact ⟨by rw [List.length_cons]; omega, by abel⟩
      · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide), pm]
        exact ⟨by rw [List.length_cons]; omega, by abel⟩
      · rw [List.count_cons_self, List.count_cons_of_ne (by decide), List.count_cons_of_ne (by decide), pm]
        exact ⟨by rw [List.length_cons]; omega, by abel⟩
  obtain ⟨t1, t2⟩ := tot w hw.2
  rw [hw.1] at t1
  have ev2 : w.count (1, 0) % 2 = 0 ∧ w.count (0, 1) % 2 = 0 := by
    by_contra hn
    have := mm_odd _ (by omega) _ (by omega) (by omega) hn
    rw [show 12 - w.count (1, 0) - w.count (0, 1) = w.count (1, 1) by omega] at this
    exact hz this
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero] at t2
  have ke : w.count k % 2 = 0 := by
    have : ∀ y : K, y ≠ 0 → y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1) := by decide
    rcases this k hk with rfl | rfl | rfl <;> omega
  rw [t2, ite_eq_right hk.symm, Even.neg_one_pow (Nat.even_iff.2 ke)]; ring

theorem bad_ex1 (w : List K) : bad (w.map ex1) = bad w :=
  bad_ex (k := (1, 1)) (by decide) (by decide) (by decide) (by decide) (by decide) (fun v => mm_12 _ _ _) w
theorem bad_ex2 (w : List K) : bad (w.map ex2) = bad w :=
  bad_ex (k := (1, 0)) (by decide) (by decide) (by decide) (by decide) (by decide) (fun v => mm_23 _ _ _) w

/-- **The four-point equations are not enough**: at ring 12 some function satisfies all of them but not the ring equations. It does not depend on the names of the colors. -/
theorem four_not_enough : FourPoint 12 bad ∧ (∀ w, bad (w.map ex1) = bad w ∧ bad (w.map ex2) = bad w) ∧ (fun w => (bad w : ℚ)) ∉ Sol 12 := by
  refine ⟨bad_fourPoint, fun w => ⟨bad_ex1 w, bad_ex2 w⟩, fun h => ?_⟩
  have := h.2 (1, 0) (by decide) [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1)]
  rw [rot_cast, bad_rot] at this
  norm_num at this

end FCT.Riordan
