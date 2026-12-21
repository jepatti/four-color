import FourColor.Count.Closed

/-!
# The block-count certificate

`cert_core`: let `N` be a count function (a sum of chromogram match indicators, invariant under
edge permutations).  If every trace of length `r` in the support of `N` is in a set `U`, the
weights `wt` sum to `≥ 0` on every chromogram match set inside `U`, and every class sum
`classSum wt x` (over the six edge permutations) is `≤ 0` on `U`, then every trace of length `r`
in the support of `N` has class sum exactly `0`.

Proof: `S = Σ_x N x * wt x` (over all traces of length `r`) is `≥ 0` orbit by orbit and
`6 S = Σ_x N x * classSum x ≤ 0` term by term.
-/

namespace FourColor
namespace Count

open Color

/-! ### Finite enumerations -/

/-- All lists of colors of length `n`. -/
def allLists : ℕ → List (List Color)
  | 0 => [[]]
  | n + 1 => (allLists n).flatMap fun l => [c0 :: l, c1 :: l, c2 :: l, c3 :: l]

/-- All lists of length `n` over `c1, c2, c3`. -/
def allT : ℕ → List (List Color)
  | 0 => [[]]
  | n + 1 => (allT n).flatMap fun l => [c1 :: l, c2 :: l, c3 :: l]

theorem mem_allLists : ∀ (n : ℕ) (x : List Color), x ∈ allLists n ↔ x.length = n := by
  intro n
  induction n with
  | zero => intro x; cases x <;> simp [allLists]
  | succ n ih =>
    intro x
    simp only [allLists, List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, hx⟩
      have := (ih l).mp hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [this]
    · intro hx
      cases x with
      | nil => simp at hx
      | cons a l =>
        refine ⟨l, (ih l).mpr (by simpa using hx), ?_⟩
        cases a <;> simp

theorem mem_allT : ∀ (n : ℕ) (x : List Color), x.length = n → (∀ c ∈ x, c ≠ c0) → x ∈ allT n := by
  intro n
  induction n with
  | zero => intro x hx _; cases x <;> simp_all [allT]
  | succ n ih =>
    intro x hx hz
    cases x with
    | nil => simp at hx
    | cons a l =>
      simp only [allT, List.mem_flatMap]
      refine ⟨l, ih l (by simpa using hx) (fun c hc => hz c (List.mem_cons_of_mem _ hc)), ?_⟩
      have ha := hz a List.mem_cons_self
      cases a <;> simp_all

theorem nodup_allLists : ∀ n, (allLists n).Nodup := by
  intro n
  induction n with
  | zero => simp [allLists]
  | succ n ih =>
    simp only [allLists]
    refine List.nodup_flatMap.mpr ⟨fun l _ => by simp, ?_⟩
    refine ih.imp fun {a b} hab => ?_
    simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) <;> simp [hab]

/-- The traces matched by a chromogram, as a list. -/
def matchListAux : List Bool → Chromogram → List (List Color)
  | lb, [] => if lb.isEmpty then [[]] else []
  | lb, s :: w => [c1, c2, c3].flatMap fun e =>
      match matchStep e s lb with
      | some lb' => (matchListAux lb' w).map (e :: ·)
      | none => []

def matchList (w : Chromogram) : List (List Color) := matchListAux [] w

theorem matchStep_c0 (s : GramSymbol) (lb : List Bool) : matchStep c0 s lb = none := by
  cases s <;> rfl

theorem mem_matchListAux : ∀ (w : Chromogram) (lb : List Bool) (x : List Color),
    x ∈ matchListAux lb w ↔ matchg lb x w = true := by
  intro w
  induction w with
  | nil =>
    intro lb x
    cases x <;> cases lb <;> simp [matchListAux, matchg]
  | cons s w ih =>
    intro lb x
    simp only [matchListAux, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨e, he, hx⟩
      rcases h : matchStep e s lb with _ | lb'
      · rw [h] at hx; simp at hx
      · rw [h] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        simp only [matchg, h, Option.elim]
        exact (ih lb' y).mp hy
    · intro hm
      cases x with
      | nil => simp [matchg] at hm
      | cons e y =>
        simp only [matchg] at hm
        rcases h : matchStep e s lb with _ | lb'
        · rw [h] at hm; simp at hm
        · rw [h] at hm
          refine ⟨e, ?_, ?_⟩
          · cases e
            · rw [matchStep_c0] at h; simp at h
            all_goals simp
          · rw [h]; exact List.mem_map.mpr ⟨y, (ih lb' y).mpr hm, rfl⟩

theorem mem_matchList (w : Chromogram) (x : List Color) : x ∈ matchList w ↔ matchg [] x w = true :=
  mem_matchListAux w [] x

theorem nodup_matchListAux : ∀ (w : Chromogram) (lb : List Bool), (matchListAux lb w).Nodup := by
  intro w
  induction w with
  | nil => intro lb; unfold matchListAux; split_ifs <;> simp
  | cons s w ih =>
    intro lb
    simp only [matchListAux]
    have hhead : ∀ (e : Color) (x : List Color), x ∈ (match matchStep e s lb with
        | some lb' => (matchListAux lb' w).map (e :: ·)
        | none => []) → x.head? = some e := by
      intro e x hx
      split at hx
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; rfl
      · simp at hx
    refine List.nodup_flatMap.mpr ⟨fun e _ => ?_, ?_⟩
    · split
      · exact (ih _).map (fun a b h => List.cons_injective h)
      · simp
    · refine List.Nodup.pairwise_of_forall_ne (by decide) fun a _ b _ hab => ?_
      refine List.disjoint_left.mpr fun x hx1 hx2 => ?_
      have h1 := hhead a x hx1
      have h2 := hhead b x hx2
      rw [h1] at h2
      exact hab (Option.some.inj h2)

theorem nodup_matchList (w : Chromogram) : (matchList w).Nodup := nodup_matchListAux w []

/-- All chromograms of length `k` that can close `d` open chords. -/
def allGramsAux : ℕ → ℕ → List Chromogram
  | 0, d => if d = 0 then [[]] else []
  | k + 1, d => (allGramsAux k d).map (.skip :: ·) ++ (allGramsAux k (d + 1)).map (.push :: ·) ++
      (match d with
        | 0 => []
        | d' + 1 => (allGramsAux k d').map (.pop0 :: ·) ++ (allGramsAux k d').map (.pop1 :: ·))

def allGrams (k : ℕ) : List Chromogram := allGramsAux k 0

theorem mem_allGramsAux : ∀ (x : List Color) (lb : List Bool) (w : Chromogram),
    matchg lb x w = true → w ∈ allGramsAux x.length lb.length := by
  intro x
  induction x with
  | nil =>
    intro lb w h
    cases w with
    | nil => cases lb <;> simp_all [matchg, allGramsAux]
    | cons s w => simp [matchg] at h
  | cons e x ih =>
    intro lb w h
    cases w with
    | nil => simp [matchg] at h
    | cons s w =>
      simp only [matchg] at h
      rcases hs : matchStep e s lb with _ | lb'
      · rw [hs] at h; simp at h
      · rw [hs] at h
        have hw := ih lb' w h
        simp only [List.length_cons, allGramsAux]
        cases e <;> cases s <;> (rcases lb with _ | ⟨b, lb⟩) <;> (try cases b) <;>
          simp [matchStep] at hs <;> subst hs <;> simp_all

theorem mem_allGrams {x : List Color} {w : Chromogram} (h : matchg [] x w = true) :
    w ∈ allGrams x.length := mem_allGramsAux x [] w h

/-! ### Class sums -/

def allPerms : List EdgePerm := [.e123, .e132, .e213, .e231, .e312, .e321]

theorem mem_allPerms (g : EdgePerm) : g ∈ allPerms := by cases g <;> decide

def classSum (wt : List Color → ℤ) (x : List Color) : ℤ :=
  (allPerms.map fun g : EdgePerm => wt (x.map g.apply)).sum

/-! ### The core lemma -/

theorem sum_map_add' {α : Type*} (l : List α) (f g : α → ℤ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

theorem sum_comm_list {α β : Type*} (l : List α) (m : List β) (f : α → β → ℤ) :
    (l.map fun a => (m.map fun b => f a b).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_map_add']

theorem sum_nonpos' {α : Type*} (l : List α) (f : α → ℤ) (h : ∀ a ∈ l, f a ≤ 0) :
    (l.map f).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem sum_nonneg' {α : Type*} (l : List α) (f : α → ℤ) (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem eq_zero_of_sum_nonpos_eq_zero {α : Type*} (l : List α) (f : α → ℤ) (h : ∀ a ∈ l, f a ≤ 0)
    (hs : (l.map f).sum = 0) : ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    have hb := h b List.mem_cons_self
    have hl := sum_nonpos' l f fun a ha => h a (List.mem_cons_of_mem _ ha)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (by omega) a ha

/-- Reindexing a sum over all lists of length `n` along an edge permutation. -/
theorem sum_allLists_map (n : ℕ) (g : EdgePerm) (F : List Color → ℤ) :
    ((allLists n).map fun x => F (x.map g)).sum = ((allLists n).map F).sum := by
  obtain ⟨h, hh⟩ := edgePerm_inv g
  have hperm : ((allLists n).map fun x => x.map g).Perm (allLists n) := by
    refine (List.perm_ext_iff_of_nodup ?_ (nodup_allLists n)).mpr fun y => ?_
    · refine (nodup_allLists n).map fun a b hab => ?_
      have := congrArg (List.map h) hab
      simpa [List.map_map, Function.comp_def, (hh _).1] using this
    · simp only [List.mem_map, mem_allLists]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy
        exact ⟨y.map h, by simpa using hy, by simp [List.map_map, Function.comp_def, (hh _).2]⟩
  have := hperm.map F |>.sum_eq
  simpa [List.map_map, Function.comp_def] using this

theorem sum_ind_filter (l : List (List Color)) (p : List Color → Bool) (wt : List Color → ℤ) :
    (l.map fun x => (ind (p x) : ℤ) * wt x).sum = ((l.filter p).map wt).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases ha : p a = true
    · rw [if_pos ha]; simp [ind, ha]
    · rw [if_neg ha]; simp [ind, ha]

theorem cert_core (N : List Color → ℕ) (ws : List Chromogram)
    (hN : ∀ x, N x = (ws.map fun w => ind (matchg [] x w)).sum)
    (hsym : ∀ (g : EdgePerm) x, N (x.map g) = N x)
    (r : ℕ) (inU : List Color → Bool) (wt : List Color → ℤ)
    (hbal : ∀ w ∈ ws, balanced 0 false w = true)
    (hA : ∀ x, x.length = r → 0 < N x → inU x = true)
    (horb : ∀ w ∈ allGrams r, balanced 0 false w = true → (matchList w).all inU = true →
      0 ≤ ((matchList w).map wt).sum)
    (hcls : ∀ x, x.length = r → inU x = true → classSum wt x ≤ 0) :
    ∀ x, x.length = r → 0 < N x → classSum wt x = 0 := by
  set L := allLists r
  set S : ℤ := (L.map fun x => (N x : ℤ) * wt x).sum
  -- S ≥ 0, orbit by orbit
  have hS0 : 0 ≤ S := by
    have e1 : S = (ws.map fun w => (L.map fun x => (ind (matchg [] x w) : ℤ) * wt x).sum).sum := by
      simp only [S]
      rw [← sum_comm_list]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      rw [hN x, Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
      rfl
    rw [e1]
    refine sum_nonneg' _ _ fun w hw => ?_
    by_cases hex : ∃ x ∈ L, matchg [] x w = true
    · obtain ⟨x0, hx0L, hx0⟩ := hex
      have hlen0 : x0.length = r := (mem_allLists r x0).mp hx0L
      have hwG : w ∈ allGrams r := hlen0 ▸ mem_allGrams hx0
      -- every match of `w` has length `r` and positive count
      have hall : (matchList w).all inU = true := by
        refine List.all_eq_true.mpr fun y hy => ?_
        have hm := (mem_matchList w y).mp hy
        have hly : y.length = r := by
          have h1 := matchg_length _ _ _ hm
          have h2 := matchg_length _ _ _ hx0
          omega
        refine hA y hly ?_
        rw [hN y]
        have := le_sum_of_mem' (fun w => ind (matchg [] y w)) hw
        simp only [hm, ind, if_true] at this
        unfold ind; omega
      have hpos := horb w hwG (hbal w hw) hall
      -- the sum over `L` is the sum over the match list
      have hperm : (L.filter fun x => matchg [] x w).Perm (matchList w) := by
        refine (List.perm_ext_iff_of_nodup ((nodup_allLists r).filter _) (nodup_matchList w)).mpr
          fun y => ?_
        rw [List.mem_filter, mem_matchList, mem_allLists]
        constructor
        · exact fun h => h.2
        · intro hm
          refine ⟨?_, hm⟩
          have h1 := matchg_length _ _ _ hm
          have h2 := matchg_length _ _ _ hx0
          omega
      have e2 := sum_ind_filter L (fun x => matchg [] x w) wt
      rw [e2, hperm.map wt |>.sum_eq]
      exact hpos
    · push_neg at hex
      refine le_of_eq (Eq.symm (List.sum_eq_zero fun t ht => ?_))
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      have := hex x hx
      simp [ind, this]
  -- 6 S ≤ 0, term by term
  have h6 : 6 * S = (L.map fun x => (N x : ℤ) * classSum wt x).sum := by
    have hg : ∀ g : EdgePerm, S = (L.map fun x => (N x : ℤ) * wt (x.map g.apply)).sum := by
      intro g
      have := sum_allLists_map r g (fun x => (N x : ℤ) * wt x)
      simp only [hsym] at this
      exact this.symm
    have : (L.map fun x => (N x : ℤ) * classSum wt x).sum
        = (allPerms.map fun g : EdgePerm => (L.map fun x => (N x : ℤ) * wt (x.map g.apply)).sum).sum := by
      rw [← sum_comm_list]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      unfold classSum
      rw [← List.sum_map_mul_left]
    rw [this, List.map_congr_left (fun g _ => (hg g).symm)]
    simp [allPerms]
    ring
  have hterm : ∀ x ∈ L, (N x : ℤ) * classSum wt x ≤ 0 := by
    intro x hx
    by_cases hN0 : 0 < N x
    · have hl := (mem_allLists r x).mp hx
      have := hcls x hl (hA x hl hN0)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
    · have : N x = 0 := by omega
      simp [this]
  have hle := sum_nonpos' L _ hterm
  have hzero : (L.map fun x => (N x : ℤ) * classSum wt x).sum = 0 := by omega
  intro x hl hpos
  have := eq_zero_of_sum_nonpos_eq_zero L _ hterm hzero x ((mem_allLists r x).mpr hl)
  rcases mul_eq_zero.mp this with h | h
  · omega
  · exact h

end Count
end FourColor
