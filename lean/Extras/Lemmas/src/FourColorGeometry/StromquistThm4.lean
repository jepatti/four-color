import FourColorGeometry.StromquistGameCert2

/-!
# Stromquist's Theorem 4 for the original rotation scripts

`StromquistGame2` + `StromquistGameCert2` prove completeness for indexed scripts run on a
rotated ring (`rl r`).  Here: every rotation script (`runD`, Stromquist's AB-diagrams with
rotations) is such a script on a rotated ring (`runD_runI`), and every A-side script with
rotations (`runA`) is a rotation script on traces (`runA_runD`).  Result: `WComplete m` with the
original definitions, hence Theorem 4 with `CStarIrred` as defined in `StromquistC`.
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-! ### Rotation scripts are indexed scripts on a rotated ring -/

def stepD (k : Bool) : DStep := if k then .chord else .merge

theorem color_add_eq_zero : ∀ a b : Color, a + b = 0 ↔ a = b := by decide

theorem runD_step {k : Bool} {ss : List DStep} {κ : List Color} (h : 4 ≤ κ.length) :
    runD (stepD k :: ss) κ = match stepI k 0 κ with
      | some y => runD ss y
      | none => false := by
  obtain ⟨e0, e1, t, rfl⟩ : ∃ e0 e1 t, κ = e0 :: e1 :: t := by
    match κ, h with
    | e0 :: e1 :: t, _ => exact ⟨e0, e1, t, rfl⟩
  simp only [List.length_cons] at h
  have h4 : 4 ≤ t.length + 2 := by omega
  cases k
  · simp only [stepD, Bool.false_eq_true, ↓reduceIte, runD, stepI, color_add_eq_zero]
    by_cases he : e0 = e1 <;> simp [he, h4]
  · simp only [stepD, ↓reduceIte, runD, stepI]
    by_cases he : e0 + e1 = 0 <;> simp [he, h4]

theorem runD_rots (ss : List DStep) : ∀ (r : ℕ) (κ : List Color), 4 ≤ κ.length →
    runD (List.replicate r .rot ++ ss) κ = runD ss (κ.rotate r)
  | 0, κ, _ => by simp
  | r + 1, κ, h => by
    rw [List.replicate_succ, List.cons_append, runD, runD_rots ss r (κ.rotate 1) (by simpa using h),
      List.rotate_rotate, Nat.add_comm 1 r]
    simp [h]

theorem runD_small : ∀ (sc : List DStep) (κ : List Color), κ.length ≤ 3 → runD sc κ = decide (sc = [])
  | [], κ, h => by simp [runD, h]
  | .rot :: ss, κ, h => by
    have : ¬ 4 ≤ κ.length := by omega
    simp [runD, this]
  | .chord :: ss, κ, h => by
    match κ with
    | e0 :: e1 :: t =>
      have : ¬ 4 ≤ t.length + 2 := by simp at h; omega
      simp [runD, this]
    | [] => simp [runD]
    | [_] => simp [runD]
  | .merge :: ss, κ, h => by
    match κ with
    | e0 :: e1 :: t =>
      have : ¬ 4 ≤ t.length + 2 := by simp at h; omega
      simp [runD, this]
    | [] => simp [runD]
    | [_] => simp [runD]

theorem stepI_none_of_le {k : Bool} {i : ℕ} {κ : List Color} (h : κ.length ≤ i + 1) :
    stepI k i κ = none := by
  cases hs : stepI k i κ with
  | none => rfl
  | some y => have := (stepI_some_lt k i κ y hs).1; omega

theorem survivor_step (k : Bool) (ss : List DStep) (L : ℕ) (hL : 4 ≤ L)
    (ih : ∃ p scI, ∀ κ : List Color, κ.length = L - dl k → runD ss κ = runI scI (κ.rotate p)) :
    ∃ p scI, ∀ κ : List Color, κ.length = L → runD (stepD k :: ss) κ = runI scI (κ.rotate p) := by
  obtain ⟨p', scI, h⟩ := ih
  have hdl : dl k = 1 ∨ dl k = 2 := by cases k <;> simp [dl]
  have hp0 : p' % (L - dl k) < L - dl k := Nat.mod_lt _ (by omega)
  have h' : ∀ κ : List Color, κ.length = L - dl k → runD ss κ = runI scI (κ.rotate (p' % (L - dl k))) := by
    intro κ hl; rw [h κ hl, ← hl, List.rotate_mod]
  generalize p' % (L - dl k) = p0 at hp0 h'
  rcases Nat.eq_zero_or_pos p0 with h0 | h0
  · subst h0
    refine ⟨0, (k, 0) :: scI, fun κ hl => ?_⟩
    rw [runD_step (by omega), List.rotate_zero]
    simp only [runI]
    cases hs : stepI k 0 κ with
    | none => rfl
    | some y =>
      obtain ⟨_, hy⟩ := stepI_some_lt k 0 κ y hs
      simp only
      rw [h' y (by omega), List.rotate_zero]
  · refine ⟨(p0 + dl k - 2) + 2, (k, L - 2 - (p0 + dl k - 2)) :: scI, fun κ hl => ?_⟩
    generalize hs : p0 + dl k - 2 = s
    obtain ⟨e0, e1, t, rfl⟩ : ∃ e0 e1 t, κ = e0 :: e1 :: t := by
      match κ, hl with
      | e0 :: e1 :: t, _ => exact ⟨e0, e1, t, rfl⟩
      | [], h => simp at h; omega
      | [_], h => simp at h; omega
    simp only [List.length_cons] at hl
    have hst : s < t.length := by omega
    have hrot : (e0 :: e1 :: t).rotate (s + 2) = t.drop s ++ ([e0, e1] ++ t.take s) := by
      rw [List.rotate_eq_drop_append_take (by simp; omega)]
      simp
    rw [runD_step (by simp; omega), hrot]
    simp only [runI]
    have hsuf := stepI_suffix k 0 (t.drop s) ([e0, e1] ++ t.take s)
    simp only [Nat.add_zero, List.length_drop] at hsuf
    rw [show L - 2 - s = t.length - s by omega, hsuf, stepI_prefix k 0 [e0, e1] _ (by simp),
      show e0 :: e1 :: t = [e0, e1] ++ t from rfl, stepI_prefix k 0 [e0, e1] t (by simp)]
    cases hx : stepI k 0 [e0, e1] with
    | none => rfl
    | some x =>
      obtain ⟨_, hxl⟩ := stepI_some_lt k 0 _ x hx
      simp only [List.length_cons, List.length_nil] at hxl
      simp only [Option.map_some]
      rw [h' (x ++ t) (by simp; omega)]
      congr 1
      rw [List.rotate_eq_drop_append_take (by simp; omega), show p0 = x.length + s by omega,
        List.drop_append, List.take_append]
      have e1 : x.take (x.length + s) = x := List.take_of_length_le (by omega)
      have e2 : x.drop (x.length + s) = [] := List.drop_eq_nil_of_le (by omega)
      simp [e1, e2]

theorem runD_runI : ∀ (sc : List DStep) (L : ℕ), ∃ p scI, ∀ κ : List Color, κ.length = L →
    runD sc κ = runI scI (κ.rotate p)
  | [], L => ⟨0, [], fun κ _ => by simp [runD, runI]⟩
  | d :: ss, L => by
    by_cases hL : 4 ≤ L
    swap
    · refine ⟨0, [(true, L)], fun κ hl => ?_⟩
      rw [runD_small _ κ (by omega), List.rotate_zero]
      simp [runI, stepI_none_of_le (show κ.length ≤ L + 1 by omega)]
    cases d with
    | rot =>
      obtain ⟨p, scI, h⟩ := runD_runI ss L
      refine ⟨1 + p, scI, fun κ hl => ?_⟩
      rw [runD, h (κ.rotate 1) (by simp [hl]), List.rotate_rotate]
      simp [hl, hL]
    | chord => exact survivor_step true ss L hL (runD_runI ss (L - dl true))
    | merge => exact survivor_step false ss L hL (runD_runI ss (L - dl false))

/-! ### A-side scripts are rotation scripts -/

theorem stepI_small_isSome : ∀ k : Bool, ∀ i < 2, ∀ κ ∈ wl 0 ++ wl 1 ++ wl 2 ++ wl 3,
    ∀ κ' ∈ wl 0 ++ wl 1 ++ wl 2 ++ wl 3, κ.length = κ'.length → κ.sum = 0 → κ'.sum = 0 →
    (stepI k i κ).isSome = (stepI k i κ').isSome := by decide +kernel

theorem mem_small {x : List Color} (hx : Tr x) (h3 : x.length ≤ 3) :
    x ∈ wl 0 ++ wl 1 ++ wl 2 ++ wl 3 := by
  have := mem_wl x.length x rfl hx.1
  simp only [List.mem_append]
  rcases (by omega : x.length = 0 ∨ x.length = 1 ∨ x.length = 2 ∨ x.length = 3) with h | h | h | h <;>
    rw [h] at this <;> simp [this]

theorem stepI_small {k : Bool} {i : ℕ} {κ κ' : List Color} (h : Tr κ) (h' : Tr κ')
    (hl : κ.length = κ'.length) (h3 : κ.length ≤ 3) :
    (stepI k i κ).isSome = (stepI k i κ').isSome := by
  rcases Nat.lt_or_ge i 2 with hi | hi
  · exact stepI_small_isSome k i hi κ (mem_small h h3) κ' (mem_small h' (by omega)) hl h.2 h'.2
  · rw [stepI_none_of_le (by omega), stepI_none_of_le (by omega)]

theorem runA_small : ∀ (sc : List ((Bool × ℕ) ⊕ ℕ)) (κ κ' : List Color), Tr κ → Tr κ' →
    κ.length = κ'.length → κ.length ≤ 3 → runA sc κ = runA sc κ'
  | [], κ, κ', _, _, hl, _ => by simp [runA, hl]
  | .inr r :: sc, κ, κ', h, h', hl, h3 => by
    simp only [runA]
    exact runA_small sc _ _ (tr_rotate r h) (tr_rotate r h') (by simp [hl]) (by simp; omega)
  | .inl (k, i) :: sc, κ, κ', h, h', hl, h3 => by
    simp only [runA]
    have hs := stepI_small (k := k) (i := i) h h' hl h3
    cases e1 : stepI k i κ with
    | none =>
      rw [e1] at hs
      cases e2 : stepI k i κ' with
      | none => rfl
      | some _ => rw [e2] at hs; simp at hs
    | some y =>
      rw [e1] at hs
      cases e2 : stepI k i κ' with
      | none => rw [e2] at hs; simp at hs
      | some y' =>
        have l1 := (stepI_some_lt k i κ y e1).2
        have l2 := (stepI_some_lt k i κ' y' e2).2
        exact runA_small sc y y' (stepI_tr e1 h) (stepI_tr e2 h') (by omega) (by omega)

theorem stepI_rot {k : Bool} {i : ℕ} {κ : List Color} (h : i + 1 < κ.length) :
    stepI k i κ = (stepI k 0 (κ.rotate i)).map (fun y => y.rotate (κ.length - dl k - i)) := by
  obtain ⟨A, C, rfl, hA, _⟩ := split_at κ i (κ.length - i) (by omega)
  obtain ⟨e0, e1, B, rfl⟩ : ∃ e0 e1 B, C = e0 :: e1 :: B := by
    match C, h with
    | e0 :: e1 :: B, _ => exact ⟨e0, e1, B, rfl⟩
    | [], h => simp at h; omega
    | [_], h => simp at h; omega
  subst hA
  have hrot : (A ++ e0 :: e1 :: B).rotate A.length = [e0, e1] ++ (B ++ A) := by
    rw [List.rotate_append_length_eq]; simp
  have hsuf := stepI_suffix k 0 A (e0 :: e1 :: B)
  simp only [Nat.add_zero] at hsuf
  rw [hrot, hsuf, show e0 :: e1 :: B = [e0, e1] ++ B from rfl, stepI_prefix k 0 [e0, e1] B (by simp),
    stepI_prefix k 0 [e0, e1] (B ++ A) (by simp)]
  cases hx : stepI k 0 [e0, e1] with
  | none => rfl
  | some x =>
    obtain ⟨_, hxl⟩ := stepI_some_lt k 0 _ x hx
    simp only [List.length_cons, List.length_nil] at hxl
    simp only [Option.map_some, Option.some.injEq]
    rw [show (A ++ ([e0, e1] ++ B)).length - dl k - A.length = (x ++ B).length by simp; omega,
      show x ++ (B ++ A) = (x ++ B) ++ A by simp, List.rotate_append_length_eq]

theorem runA_runD (sc : List ((Bool × ℕ) ⊕ ℕ)) : ∀ L : ℕ, ∃ scD : List DStep,
    ∀ κ, κ.length = L → Tr κ → runA sc κ = runD scD κ := by
  induction sc with
  | nil => intro L; exact ⟨[], fun κ _ _ => by simp [runA, runD]⟩
  | cons st sc ih =>
    intro L
    by_cases hL : 4 ≤ L
    swap
    · by_cases hex : ∃ κ0, κ0.length = L ∧ Tr κ0 ∧ runA (st :: sc) κ0 = true
      · obtain ⟨κ0, hl0, htr0, hrun0⟩ := hex
        refine ⟨[], fun κ hl htr => ?_⟩
        rw [runA_small _ κ κ0 htr htr0 (by omega) (by omega), hrun0]
        simp [runD]; omega
      · refine ⟨[.rot], fun κ hl htr => ?_⟩
        have : runA (st :: sc) κ = false := by
          by_contra hc; exact hex ⟨κ, hl, htr, by simpa using hc⟩
        rw [this]; simp [runD]; omega
    cases st with
    | inr r =>
      obtain ⟨scD, h⟩ := ih L
      refine ⟨List.replicate r .rot ++ scD, fun κ hl htr => ?_⟩
      rw [runD_rots scD r κ (by omega)]
      simp only [runA]
      exact h _ (by simp [hl]) (tr_rotate r htr)
    | inl ki =>
      obtain ⟨k, i⟩ := ki
      by_cases hi : i + 1 < L
      swap
      · refine ⟨[.rot], fun κ hl htr => ?_⟩
        simp only [runA]
        rw [stepI_none_of_le (by omega)]
        simp [runD]; omega
      obtain ⟨scD, h⟩ := ih (L - dl k)
      have hdl : dl k = 1 ∨ dl k = 2 := by cases k <;> simp [dl]
      refine ⟨List.replicate i .rot ++ stepD k ::
        ((if 4 ≤ L - dl k then List.replicate (L - dl k - i) .rot else []) ++ scD),
        fun κ hl htr => ?_⟩
      rw [runD_rots _ i κ (by omega), runD_step (by simp; omega)]
      simp only [runA]
      rw [stepI_rot (by omega)]
      cases hs : stepI k 0 (κ.rotate i) with
      | none => rfl
      | some y =>
        obtain ⟨_, hy⟩ := stepI_some_lt k 0 _ y hs
        simp only [List.length_rotate] at hy
        have hytr : Tr y := stepI_tr hs (tr_rotate i htr)
        simp only [Option.map_some]
        rw [h _ (by simp; omega) (tr_rotate _ hytr)]
        split
        · rw [runD_rots scD _ y (by omega), hl]
        · simp only [List.nil_append]
          rw [runD_small scD _ (by simp; omega), runD_small scD y (by omega)]

/-! ### Theorem 4 with the original definitions -/

def c7s0 : GSt := cert7[0]'(by decide)

theorem c7s0_shape : c7s0.kA = 2 ∧ c7s0.kB = 4 := by decide

theorem c7s0_w1 : c7s0.P.all (fun w => nzs.any (fun a => nzs.any (fun b =>
    h1B (w ++ [b, a]) && decide (a + b = w.sum)))) = true := by decide +kernel

theorem c7s0_w2 : (wl 2).all (fun a => match a with
    | [a0, a1] => !(Gf c7s0 a).isEmpty && (Gf c7s0 a).all (fun gl => gl.all (fun w => hexB (w ++ [a1, a0])))
    | _ => false) = true := by decide +kernel

/-- **Completeness half of Stromquist's Theorem 4**, for every AB-diagram (rotation scripts
`runD`, any ring vertex may be removed): `W = W1 ∪ W2` is C*-complete on the ring of `B`
whenever `W_A` is C*-complete on the ring of `A`. -/
theorem wcomplete (m : ℕ) : WComplete m := by
  intro WA hWA hcomp sc ⟨κ, ⟨hl, h0, hs⟩, hrun⟩
  obtain ⟨p, scI, hsc⟩ := runD_runI sc (m + 5)
  have hmod := Nat.mod_lt p (show 0 < m + 5 by omega)
  have back : ∀ w g, w.length = 4 → g.length = m + 1 →
      runI scI (rl (p % (m + 5)) w g) = true → runD sc (w ++ g) = true := by
    intro w g hw hg h
    have hlen : (w ++ g).length = m + 5 := by simp [hw, hg]; omega
    rw [hsc (w ++ g) hlen, ← List.rotate_mod, hlen]; exact h
  have hgood := cert2_sound cert7 cert7_ok scI c7s0 (List.getElem_mem _) (m + 1) (p % (m + 5))
    (by rw [c7s0_shape.2]; omega)
    ⟨κ.rotate p, by simp [hl, c7s0_shape.2]; omega, tr_rotate p ⟨fun h => h0 0 h rfl, hs⟩,
      by rw [← hsc κ hl]; exact hrun⟩
  rw [c7s0_shape.1, c7s0_shape.2] at hgood
  rcases hgood with ⟨w, f, hw, hwl, hfl, htr, hwrun⟩ | ⟨scA, ⟨κA, hκAl, hκAtr, hκArun⟩, hA⟩
  · -- W1
    have := List.all_eq_true.mp c7s0_w1 w hw
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨a, ha, b, hb, hh1, hab⟩ := this
    refine ⟨w ++ f, Or.inl ?_, back w f hwl hfl hwrun⟩
    refine splice_mk w f a b hwl hfl hh1 ⟨⟨?_, ?_⟩, by simp [hfl]⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨fun h => ne_of_mem_nzs ha h.symm, fun h => ne_of_mem_nzs hb h.symm, tr_right htr⟩
    · have h2 := htr.2
      simp only [List.sum_append] at h2
      simp only [List.sum_cons]
      rw [← add_assoc, hab]; exact h2
  · -- W2
    obtain ⟨scD, hD⟩ := runA_runD scA (m + 3)
    obtain ⟨α, hα, hαrun⟩ := hcomp scD ⟨κA, ⟨by omega, fun c hc h => hκAtr.1 (h ▸ hc), hκAtr.2⟩,
      by rw [← hD κA (by omega) hκAtr]; exact hκArun⟩
    obtain ⟨hαl, hα0, hαs⟩ := hWA α hα
    have hαA : runA scA α = true := by
      rw [hD α hαl ⟨fun h => hα0 0 h rfl, hαs⟩]; exact hαrun
    have hsplit := List.take_append_drop 2 α
    set a := α.take 2
    set f := α.drop 2
    have hal : a.length = 2 := by simp [a]; omega
    have htrα : Tr (a ++ f) := by rw [hsplit]; exact ⟨fun h => hα0 0 h rfl, hαs⟩
    have hamem := mem_wl 2 a hal (tr_left htrα)
    have hw2 := List.all_eq_true.mp c7s0_w2 a hamem
    obtain ⟨a0, a1, ha⟩ : ∃ a0 a1, a = [a0, a1] := by
      match a, hal with
      | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
    rw [ha] at hw2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at hw2
    obtain ⟨hne, hhex⟩ := hw2
    obtain ⟨gl, hgl⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨w, hw, hwl, hwtr, hwrun⟩ :=
      hA a f hal (by simp [f]; omega) htrα (by rw [hsplit]; exact hαA) gl (by rw [ha]; exact hgl)
    refine ⟨w ++ f, Or.inr ?_, back w f hwl (by simp [f]; omega) hwrun⟩
    refine splice_mk w f a0 a1 hwl (by simp [f]; omega) (hhex gl hgl w hw) ?_
    have : a0 :: a1 :: f = α := by rw [← hsplit, ha]; rfl
    rw [this]; exact hα

/-- **Stromquist's Theorem 4** (1975 thesis, Ch. III), trace layer, repaired proof, for the
original definitions (`CStarIrred` over all AB-diagrams): a 3-extension of a C*-irreducible
configuration is C*-irreducible. -/
theorem stromquist_thm4_all (m : ℕ) (PA : List Color → Prop) (h : CStarIrred PA (m + 3)) :
    CStarIrred (ext3 PA) (m + 5) :=
  thm4_of_complete m (wcomplete m) PA h

end Stromquist
end FourColor
