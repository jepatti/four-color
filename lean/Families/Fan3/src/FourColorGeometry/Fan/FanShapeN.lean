import FourColorGeometry.Shape.Link
import FourColorGeometry.Fan.FanAdj
import FourColorGeometry.Fan.FanAllN

/-! # The n − 2 fan has the drawn shape at every hub size (kernel-checked, all n)

`fan_shape_allN`: for every `n ≥ 6`, the map of `fanProg n` has ring size `n + 1`, `n − 1` kernel faces, and a
kernel face with `n` sides (the hub, face `kf m 1`, `m = n − 6`) whose neighbours going round are two ring faces
then `n − 2` pentagons, with no chord (`Shape.HubLink`). Proved in closed form in `m` from the edge list
`fanE m` (`adjE_fan`) and the kernel arities (`karity_fan` below). `FanShape.shape` checks the same shape by
`decide` at hubs 6..20. -/

set_option maxHeartbeats 1000000

/-- Prove a disjunction by trying its disjuncts left to right, each by `omega` (calling `omega` on the whole
disjunction makes it split on every negated disjunct). -/
syntax "orpick" : tactic
macro_rules
  | `(tactic| orpick) => `(tactic| first | (apply Or.inl; orpick) | (apply Or.inr; orpick) | omega)

namespace FourColor.FanShapeN

open _root_.List Shape

/-! ### Kernel arities -/

theorem karity_H (cp : CProg) : karity (.H :: cp) = ((ringAr cp).getD 1 0 + 1) :: karity cp := rfl
theorem karity_R (n : ℕ) (cp : CProg) : karity (.R n :: cp) = karity cp := rfl
theorem karity_Y (cp : CProg) : karity (.Y :: cp) = karity cp := rfl

theorem karity_Ys (k : ℕ) : karity (replicate k CpStep.Y) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [replicate_succ, karity_Y, ih]

theorem karity_rest (m : ℕ) : karity (fanRest m) = [] := by
  rw [fanRest, karity_Y, karity_R, karity_Ys]

theorem ringAr_rest (m : ℕ) : ringAr (fanRest m) = [4, 2, 3, m + 3, 2] ++ replicate m 3 := by
  have e : fanRest m = [.Y, .R (m + 2)] ++ replicate (m + 1 + 1) CpStep.Y := rfl
  rw [e, ringAr_append, ringAr_replicate_Y, replicate_succ']
  simp only [foldr_cons, foldr_nil]
  rw [show (m + 1 + 2) :: 2 :: (replicate m 3 ++ [3] ++ [2]) =
      ((m + 3) :: 2 :: replicate m 3) ++ [3, 2] by simp, ringArStep, rotR (by simp)]
  rfl

/-- The ring-arity state between blocks (as in `block_mid`). -/
def st (i r : ℕ) : List ℕ := [4, 3] ++ replicate i 4 ++ [3, 3, i + r + 4, 2] ++ replicate r 3

theorem iter_st (M : ℕ) : ∀ a i r, i + r = M → a ≤ r →
    (fun t => ringArStep .H (t.rotate (M + 5)))^[a] (st i r) = st (i + a) (r - a) := by
  intro a
  induction a with
  | zero => intro i r _ _; rfl
  | succ a ih =>
    intro i r hM ha
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have h1 := block_mid i r
    rw [show i + 1 + (r + 1) + 4 = M + 5 by omega, show i + r + 5 = i + (r + 1) + 4 by omega] at h1
    rw [show (st i (r + 1)) = [4, 3] ++ replicate i 4 ++ [3, 3, i + (r + 1) + 4, 2] ++ replicate (r + 1) 3 from rfl,
      h1, show [4, 3] ++ replicate (i + 1) 4 ++ [3, 3, i + 1 + r + 4, 2] ++ replicate r 3 = st (i + 1) r by
        simp [st], ih (i + 1) r (by omega) (by omega)]
    congr 1 <;> omega

theorem getD_rot (k a : ℕ) (u : List ℕ) (hu : u.length = k) (hk : 1 ≤ k) :
    ((a :: u).rotate k).getD 1 0 = a := by
  rcases eq_nil_or_concat u with rfl | ⟨u', z, rfl⟩
  · simp at hu; omega
  · rw [concat_eq_append, ← cons_append, rotR (by simp at hu ⊢; omega)]; rfl

theorem head_iter (m j : ℕ) (hj : j ≤ m) :
    (((fun t => ringArStep .H (t.rotate (m + 4)))^[j] (ringAr (fanRest m))).rotate (m + 4)).getD 1 0 = 4 := by
  rw [ringAr_rest]
  rcases j with _ | j
  · exact getD_rot _ 4 _ (by simp <;> omega) (by omega)
  · obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have h1 : ringArStep .H (([4, 2, 3, M + 1 + 3, 2] ++ replicate (M + 1) 3).rotate (M + 1 + 4)) = st 0 M := by
      rw [replicate_succ', ← append_assoc, rotR (by simp <;> omega)]
      simp [ringArStep, st, show M + 1 + 3 = M + 4 by omega]
    rw [h1, show M + 1 + 4 = M + 5 by omega, iter_st M j 0 M (by omega) (by omega)]
    exact getD_rot _ 4 _ (by simp [st] <;> omega) (by omega)

theorem karity_blocks (m : ℕ) : ∀ j, j ≤ m + 1 → karity (fanBlocks m j ++ fanRest m) = replicate j 5 := by
  intro j
  induction j with
  | zero => intro _; simp [fanBlocks, karity_rest]
  | succ j ih =>
    intro hj
    rw [fanBlocks_succ, karity_H, karity_R, ih (by omega), replicate_succ]
    congr 1
    show ((ringAr (fanBlocks m j ++ fanRest m)).rotate (m + 4)).getD 1 0 + 1 = 5
    rw [ringAr_append, fanBlocks, foldr_blocks, head_iter m j (by omega)]

/-- **Kernel arities of the fan**: the hub (second kernel face) has `m + 6` sides, every other kernel face 5. -/
theorem karity_fan (m : ℕ) : karity (fanProg (m + 6)) = [5, m + 6] ++ replicate (m + 3) 5 := by
  have hQ : ringAr (fanBlocks m (m + 1) ++ fanRest m) = [3, 3] ++ replicate m 4 ++ [3, 3, m + 3] := by
    rw [ringAr_append, fanBlocks, foldr_blocks, ringAr_rest, blocks_all]
  generalize hQQ : fanBlocks m (m + 1) ++ fanRest m = Q at hQ
  have hK : karity Q = replicate (m + 1) 5 := by rw [← hQQ, karity_blocks m (m + 1) le_rfl]
  have r1 : ringAr (.R (m + 4) :: Q) = (m + 3) :: ([3, 3] ++ replicate m 4 ++ [3, 3]) := by
    show (ringAr Q).rotate _ = _
    rw [hQ, show [3, 3] ++ replicate m 4 ++ [3, 3, m + 3] = ([3, 3] ++ replicate m 4 ++ [3, 3]) ++
      [m + 3] by simp, rotR (by simp <;> omega)]
    rfl
  have r2 : ringAr (.Y :: .R (m + 4) :: Q) = (m + 4) :: 2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3]) := by
    show ringArStep _ (ringAr _) = _
    rw [r1]; simp [ringArStep]
  have r3 : ringAr (.R 1 :: .Y :: .R (m + 4) :: Q) = 2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3, m + 4]) := by
    show ringArStep _ (ringAr _) = _
    rw [r2]; simp only [ringArStep]; simp [rotate_cons_succ]
  have r4 : ringAr (.H :: .R 1 :: .Y :: .R (m + 4) :: Q) = ([3, 3, 4] ++ replicate m 4 ++ [3]) ++ [3, m + 4] := by
    show ringArStep _ (ringAr _) = _
    rw [r3]; simp [ringArStep]
  have r5 : ringAr (.R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      3 :: (m + 4) :: ([3, 3, 4] ++ replicate m 4 ++ [3]) := by
    show (ringAr _).rotate _ = _
    rw [r4, rotR (by simp <;> omega)]; rfl
  have r6 : ringAr (.Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ([4, 2, m + 5, 3, 3, 4] ++ replicate m 4) ++ [3] := by
    show ringArStep _ (ringAr _) = _
    rw [r5]; simp [ringArStep]
  have r7 : ringAr (.R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      3 :: 4 :: 2 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4 := by
    show (ringAr _).rotate _ = _
    rw [r6, rotR (by simp <;> omega)]; rfl
  have r8 : ringAr (.H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      4 :: 3 :: 3 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4 := by
    show ringArStep _ (ringAr _) = _
    rw [r7]; simp [ringArStep]
  have r9 : ringAr (.R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      3 :: (m + 5) :: 3 :: 3 :: 4 :: (replicate m 4 ++ [4, 3]) := by
    show ringArStep _ (ringAr _) = _
    rw [r8]; simp only [ringArStep]; simp [rotate_cons_succ]
  have r10 : ringAr (.H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      4 :: 3 :: 4 :: 3 :: 4 :: (replicate m 4 ++ [4, 3]) := by
    show ringArStep _ (ringAr _) = _
    rw [r9]; simp [ringArStep]
  have r11 : ringAr (.R 1 :: .H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y ::
      .R (m + 4) :: Q) = 3 :: 4 :: 3 :: 4 :: (replicate m 4 ++ [4, 3, 4]) := by
    show ringArStep _ (ringAr _) = _
    rw [r10]; simp only [ringArStep]; simp [rotate_cons_succ]
  rw [fanProg_eq, hQQ]
  simp only [karity_H, karity_R, karity_Y, r11, r9, r7, r3, hK]
  simp [replicate_succ]

/-! ### The hub's neighbours, in order -/

/-- The `i`-th neighbour of the hub going round: ring `m + 6`, ring `0`, then the pentagons
`kf m 0, kf m 3, …, kf m (m + 4), kf m 2`. -/
def nb (m i : ℕ) : ℕ :=
  if i = 0 then m + 6 else if i = 1 then 0 else if i = 2 then m + 7 else if i ≤ m + 4 then m + 7 + i else m + 9

theorem nb_spec (m i : ℕ) (hi : i < m + 6) :
    (i = 0 ∧ nb m i = m + 6) ∨ (i = 1 ∧ nb m i = 0) ∨ (i = 2 ∧ nb m i = m + 7) ∨
      (3 ≤ i ∧ i ≤ m + 4 ∧ nb m i = m + 7 + i) ∨ (i = m + 5 ∧ nb m i = m + 9) := by
  unfold nb; split_ifs <;> omega

/-- The hub's neighbours going round. -/
def fanL (m : ℕ) : List ℕ := (range (m + 6)).map (nb m)

theorem fanL_getD (m i : ℕ) (hi : i < m + 6) : (fanL m).getD i 0 = nb m i := by
  simp [fanL, getD_eq_getElem?_getD, hi]

/-- `FEP` without existentials (so that `omega` can use it both ways). -/
def FE (m u v : ℕ) : Prop :=
  ((u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = m + 7) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = m + 6) ∨ (u = 0 ∧ v = m + 8) ∨
   (u = 0 ∧ v = m + 7) ∨ (u = m + 5 ∧ v = m + 4) ∨ (u = m + 5 ∧ v = m + 9) ∨ (u = m + 5 ∧ v = m + 6) ∨
   (u = m + 6 ∧ v = m + 9) ∨ (u = m + 6 ∧ v = m + 8) ∨ (u = 2 ∧ v = m + 7) ∨ (u = 2 ∧ v = m + 10) ∨
   (u = 2 ∧ v = 3) ∨ (u = m + 7 ∧ v = m + 8) ∨ (u = m + 7 ∧ v = m + 10)) ∨
  (3 ≤ u ∧ u ≤ m + 3 ∧ (v = m + 7 + u ∨ v = m + 8 + u ∨ v = u + 1)) ∨
  (u = m + 4 ∧ (v = 2 * m + 11 ∨ v = m + 9)) ∨
  (m + 10 ≤ u ∧ u ≤ 2 * m + 11 ∧ v = m + 8) ∨
  (m + 10 ≤ u ∧ u < 2 * m + 11 ∧ v = u + 1) ∨
  (u = 2 * m + 11 ∧ v = m + 9) ∨ (u = m + 8 ∧ v = m + 9)

theorem fe_of_fep {m u v : ℕ} (h : FEP m u v) : FE m u v := by
  unfold FEP at h; unfold FE
  rcases h with h | ⟨t, ht, h1, h2⟩ | h | ⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

theorem ychainE_step (a z : ℕ) : ∀ i s t, t < i → (s + t, s + t + 1) ∈ ychainE a s i z
  | 0, _, _, h => by omega
  | i + 1, s, 0, _ => by simp [ychainE]
  | i + 1, s, t + 1, h => by
    have := ychainE_step a z i (s + 1) t (by omega)
    simp only [ychainE, mem_cons]
    exact Or.inr (Or.inr (by convert this using 2 <;> omega))

theorem ychainE_end (a z : ℕ) : ∀ i s, (s + i, z) ∈ ychainE a s i z
  | 0, s => by simp [ychainE]
  | i + 1, s => by
    have := ychainE_end a z i (s + 1)
    simp only [ychainE, mem_cons]
    exact Or.inr (Or.inr (by convert this using 2; omega))

theorem blocksE_mem3 (m : ℕ) : ∀ i j t, t < i → (3 + j + t, 4 + j + t) ∈ blocksE m j i
  | 0, _, _, h => by omega
  | i + 1, j, 0, _ => by simp [blocksE]
  | i + 1, j, t + 1, h => by
    have := blocksE_mem3 m i (j + 1) t (by omega)
    simp only [blocksE, mem_cons]
    exact Or.inr (Or.inr (Or.inr (by convert this using 2 <;> omega)))

theorem adj_of_fe {m u v : ℕ} (h : FE m u v) : Adj m u v := by
  apply adj_of_mem
  have hb : ∀ t, t ≤ m → (3 + t, kf m (3 + t)) ∈ blocksE m 0 (m + 1) ∧
      (3 + t, kf m (4 + t)) ∈ blocksE m 0 (m + 1) ∧ (3 + t, 4 + t) ∈ blocksE m 0 (m + 1) := fun t ht => by
    have h12 := blocksE_mem m (m + 1) 0 t (by omega)
    have h3 := blocksE_mem3 m (m + 1) 0 t (by omega)
    simp only [add_zero] at h12 h3
    exact ⟨h12.1, h12.2, h3⟩
  have hy : ∀ t, t ≤ m + 1 → (kf m 3 + t, kf m 1) ∈ ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2) := fun t ht =>
    (ychainE_mem _ _ _ _ t ht).1
  have hz : (kf m 1, kf m 2) ∈ ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2) :=
    (ychainE_mem _ _ _ _ 0 (by omega)).2
  have hs : ∀ t, t < m + 1 → (kf m 3 + t, kf m 3 + t + 1) ∈ ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2) :=
    fun t ht => ychainE_step _ _ _ _ t ht
  have he : (kf m 3 + (m + 1), kf m 2) ∈ ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2) := ychainE_end _ _ _ _
  simp only [fanE, headE, mem_append, mem_cons, not_mem_nil, or_false]
  unfold FE at h
  rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; left
    rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
      ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp [kf]
  · left; right
    obtain ⟨b1, b2, b3⟩ := hb (u - 3) (by omega)
    rcases h3 with rfl | rfl | rfl
    · convert b1 using 2 <;> (try simp only [kf]) <;> omega
    · convert b2 using 2 <;> (try simp only [kf]) <;> omega
    · convert b3 using 2 <;> omega
  · subst h1; right
    rcases h2 with rfl | rfl
    · left; simp [kf]; omega
    · right; left; simp [kf]
  · subst h3; right; right; right
    convert hy (u - (m + 10)) (by omega) using 2; simp [kf]; omega
  · subst h3; right; right; right
    convert hs (u - (m + 10)) (by omega) using 2 <;> simp [kf] <;> omega
  · subst h1 h2; right; right; right
    convert he using 2 <;> simp [kf]; omega
  · subst h1 h2; right; right; right
    convert hz using 2

theorem adj_fe_iff {m x y : ℕ} : Adj m x y ↔ FE m x y ∨ FE m y x :=
  ⟨fun h => (fep_of_adj h).imp fe_of_fep fe_of_fep,
   fun h => h.elim adj_of_fe (fun h => adj_symm (adj_of_fe h))⟩

theorem faceEdges_fan (m : ℕ) : faceEdges (fanProg (m + 6)) = fanE m := by
  rw [faceEdges, cprsize_fan, cpksize_fan, adjE_fan]

theorem adj_fan_iff {m x y : ℕ} : adj (faceEdges (fanProg (m + 6))) x y = true ↔ FE m x y ∨ FE m y x := by
  rw [faceEdges_fan, ← adj_fe_iff, adj_iff]
  simp only [adj, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;> rintro ⟨e, he, h⟩ <;> exact ⟨e, he, by tauto⟩

theorem label_fan (m x : ℕ) :
    label (fanProg (m + 6)) x = if x < m + 7 then 0 else if x = m + 8 then m + 6 else
      (if x < 2 * m + 12 then 5 else 0) := by
  unfold label
  rw [cprsize_fan, karity_fan]
  simp only [cons_append, nil_append]
  split_ifs with h1 h2 h3
  · rfl
  · subst h2; simp
  · obtain ⟨k, hk⟩ : ∃ k, x - (m + 7) = k := ⟨_, rfl⟩
    rw [hk]
    rcases k with _ | _ | k
    · rfl
    · omega
    · simp only [getD_eq_getElem?_getD, getElem?_cons_succ, getElem?_replicate]
      split <;> simp <;> omega
  · obtain ⟨k, hk⟩ : ∃ k, x - (m + 7) = k := ⟨_, rfl⟩
    rw [hk]
    rcases k with _ | _ | k
    · omega
    · omega
    · simp only [getD_eq_getElem?_getD, getElem?_cons_succ, getElem?_replicate]
      split <;> simp <;> omega

/-- Two neighbours of the hub are adjacent only if they are next to each other round the hub. -/
theorem cyc_of_fe (m i j : ℕ) (hi : i < m + 6) (hj : j < m + 6)
    (hh : FE m (nb m i) (nb m j) ∨ FE m (nb m j) (nb m i)) : CycNbr (m + 6) i j := by
  unfold CycNbr
  generalize hx : nb m i = x at hh
  generalize hy : nb m j = y at hh
  have h1 := nb_spec m i hi; have h2 := nb_spec m j hj
  rw [hx] at h1; rw [hy] at h2
  unfold FE at hh
  omega

theorem hub_adj_nb (m i : ℕ) (hi : i < m + 6) : FE m (m + 8) (nb m i) ∨ FE m (nb m i) (m + 8) := by
  unfold FE
  rcases nb_spec m i hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> orpick

/-- Neighbours of the hub next to each other round it are adjacent. -/
theorem fe_next (m i : ℕ) (hi : i < m + 6) :
    FE m (nb m i) (nb m ((i + 1) % (m + 6))) ∨ FE m (nb m ((i + 1) % (m + 6))) (nb m i) := by
  have hmod : (i + 1) % (m + 6) = if i = m + 5 then 0 else i + 1 := by
    split_ifs with h
    · subst h; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt (by omega)
  have h2 := nb_spec m ((i + 1) % (m + 6)) (Nat.mod_lt _ (by omega))
  rw [hmod] at h2 ⊢
  unfold FE
  by_cases hl : i = m + 5
  · simp only [hl, ite_true] at h2 ⊢
    rcases h2 with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ <;> try (exfalso; omega)
    rw [h']
    rcases nb_spec m (m + 5) (by omega) with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> try (exfalso; omega)
    rw [h]; orpick
  · simp only [hl, ite_false] at h2 ⊢
    rcases nb_spec m i hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> try (exfalso; omega)
    all_goals rcases h2 with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ <;> try (exfalso; omega)
    all_goals rw [h, h']; orpick

theorem fe_of_cyc (m i j : ℕ) (hi : i < m + 6) (hj : j < m + 6) (h : CycNbr (m + 6) i j) :
    FE m (nb m i) (nb m j) ∨ FE m (nb m j) (nb m i) := by
  unfold CycNbr at h
  rcases h with rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have := fe_next m i hi; rwa [Nat.mod_eq_of_lt hj] at this
  · have := fe_next m j hj; rw [Nat.mod_eq_of_lt hi] at this; exact this.symm
  · have := fe_next m j hj; rw [show j + 1 = m + 6 by omega, Nat.mod_self] at this; exact this.symm
  · have := fe_next m i hi; rwa [show i + 1 = m + 6 by omega, Nat.mod_self] at this

theorem label_nb (m i : ℕ) (hi : i < m + 6) :
    label (fanProg (m + 6)) (nb m i) = if i < 2 then 0 else 5 := by
  rw [label_fan]
  rcases nb_spec m i hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> split_ifs <;> omega

/-- **The hub link of the n − 2 fan, every `n = m + 6`.** -/
theorem fan_link (m : ℕ) :
    HubLink (fanProg (m + 6)) (kf m 1) (m + 6) (fanL m) ([0, 0] ++ replicate (m + 4) 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cprsize_fan]; simp [kf]
  · rw [cprsize_fan, cpksize_fan]; simp [kf] <;> omega
  · rw [label_fan]; simp [kf]
  · simp [fanL]
  · rw [fanL, nodup_map_iff_inj_on nodup_range]
    intro a ha b hb hab
    simp only [mem_range] at ha hb
    have := nb_spec m a ha; have := nb_spec m b hb; omega
  · intro x
    rw [adj_fan_iff, fanL, mem_map]
    simp only [mem_range]
    constructor
    · intro h
      unfold FE at h; simp only [kf] at h
      have hx : x = m + 6 ∨ x = 0 ∨ x = m + 7 ∨ (m + 10 ≤ x ∧ x ≤ 2 * m + 11) ∨ x = m + 9 := by omega
      rcases hx with rfl | rfl | rfl | hx | rfl
      · exact ⟨0, by omega, by simp [nb]⟩
      · exact ⟨1, by omega, by simp [nb]⟩
      · exact ⟨2, by omega, by simp [nb]⟩
      · exact ⟨x - (m + 7), by omega, by have := nb_spec m (x - (m + 7)) (by omega); omega⟩
      · exact ⟨m + 5, by omega, by simp [nb]⟩
    · rintro ⟨i, hi, rfl⟩
      exact hub_adj_nb m i hi
  · intro i j hi hj
    rw [fanL_getD m i hi, fanL_getD m j hj, adj_fan_iff]
    exact ⟨cyc_of_fe m i j hi hj, fe_of_cyc m i j hi hj⟩
  · have hr : range (m + 6) = [0, 1] ++ range' 2 (m + 4) := by
      rw [range_eq_range', show m + 6 = 2 + (m + 4) by omega, ← range'_append_1]; rfl
    rw [fanL, map_map, hr, map_append, map_congr_left (l := range' 2 (m + 4)) (g := fun _ => 5)
        (fun i hi => by
          rw [mem_range'_1] at hi
          rw [Function.comp_apply, label_nb m i (by omega), if_neg (by omega)]),
      map_const', length_range']
    simp only [map_cons, map_nil, Function.comp_apply, label_nb m 0 (by omega), label_nb m 1 (by omega)]
    rfl

/-- **Every member of the n − 2 fan has the drawn shape** (`n ≥ 6`): ring size `n + 1`, `n − 1` kernel faces, and
the hub link `HubLink` (hub with `n` sides; neighbours going round: two ring faces, then `n − 2` pentagons). -/
theorem fan_shape_allN (n : ℕ) (hn : 6 ≤ n) :
    cprsize (fanProg n) = n + 1 ∧ cpksize (fanProg n) = n - 1 ∧
      ∃ h L, HubLink (fanProg n) h n L ([0, 0] ++ replicate (n - 2) 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  refine ⟨by rw [cprsize_fan], by rw [cpksize_fan]; omega, kf m 1, fanL m, ?_⟩
  rw [show m + 6 - 2 = m + 4 by omega]
  exact fan_link m

/-! ### Negative controls: the statement is not vacuous -/

/-- A wrong run (three ring faces round the hub) is refuted, at every size. -/
theorem ctl_run (m : ℕ) :
    ¬ HubLink (fanProg (m + 6)) (kf m 1) (m + 6) (fanL m) ([0, 0, 0] ++ replicate (m + 3) 5) := by
  intro h
  have e := congrArg (·[2]?) (h.2.2.2.2.2.2.2.symm.trans (fan_link m).2.2.2.2.2.2.2)
  simp at e

/-- A wrong hub degree is refuted, at every size. -/
theorem ctl_deg (m : ℕ) :
    ¬ HubLink (fanProg (m + 6)) (kf m 1) (m + 7) (fanL m) ([0, 0] ++ replicate (m + 5) 5) := by
  intro h
  have e := h.2.2.1.symm.trans (fan_link m).2.2.1
  omega

/-- A chord is refuted: the two ring faces round the hub are adjacent, but the first pentagon is not adjacent
to the last one. -/
theorem ctl_chord (m : ℕ) :
    adj (faceEdges (fanProg (m + 6))) ((fanL m).getD 2 0) ((fanL m).getD (m + 5) 0) = false := by
  have := ((fan_link m).2.2.2.2.2.2.1 2 (m + 5) (by omega) (by omega)).not
  unfold CycNbr at this
  simpa using this.mpr (by omega)

end FourColor.FanShapeN

