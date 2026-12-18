import FourColorGeometry.StromquistImage

/-!
# The Triad (Stromquist 1975): D-irreducible, 1-irreducible, and everything built from it

The 5-5-5 Triad: three mutually adjacent interior vertices `x y z`, ring of six
(`p_x, s_xy, p_y, s_yz, p_z, s_zx`); `x` sees ring positions 0, 1, 5, `y` sees 1, 2, 3, `z` sees
3, 4, 5.  Stromquist's open set `W_T` (81 traces; computed by an independent script,
agreeing with the census engine) is Kempe-closed (`wtCheck`, kernel decide on a chromogram table),
avoids the extending traces, and is 1-complete.

* `triad_not_dred`, `triad_oneIrred`.
* `interior_triad`: any configuration containing an interior image of the Triad is not
  D-reducible (Stromquist's interior triad theorem; `interior_image` with `A` = Triad).
* `chainT_not_dred`, `chainT_oneIrred`: every 2-extension chain grown from the Triad.
* `Constructible`: configurations built from the Pentagon and the Triad by 2-extensions,
  rotations, interior images and shrinking the extending set; `constructible_not_dred`.
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-- Vertex colors of a 6-ring trace (first vertex colored 0). -/
def offs6 (e1 e2 e3 e4 e5 : Color) : List Color :=
  [0, e1, e1 + e2, e1 + e2 + e3, e1 + e2 + e3 + e4, e1 + e2 + e3 + e4 + e5]

/-- The Triad's three vertices can be colored against the ring colors `r0 … r5`. -/
def triadFree (r0 r1 r2 r3 r4 r5 : Color) : Bool :=
  [(0 : Color), .c1, .c2, .c3].any fun x => [(0 : Color), .c1, .c2, .c3].any fun y =>
    [(0 : Color), .c1, .c2, .c3].any fun z =>
      decide (x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x ≠ r0 ∧ x ≠ r1 ∧ x ≠ r5 ∧ y ≠ r1 ∧ y ≠ r2 ∧ y ≠ r3 ∧
        z ≠ r3 ∧ z ≠ r4 ∧ z ≠ r5)

/-- Ring traces of the Triad that extend. -/
def triadB : List Color → Bool
  | [e1, e2, e3, e4, e5, e6] =>
    decide (e1 ≠ 0 ∧ e2 ≠ 0 ∧ e3 ≠ 0 ∧ e4 ≠ 0 ∧ e5 ≠ 0 ∧ e6 ≠ 0 ∧
      e1 + e2 + e3 + e4 + e5 + e6 = 0) &&
      (match offs6 e1 e2 e3 e4 e5 with
       | [r0, r1, r2, r3, r4, r5] => triadFree r0 r1 r2 r3 r4 r5
       | _ => false)
  | _ => false

def triad (κ : List Color) : Prop := triadB κ = true

/-- Stromquist's `W_T` with one chromogram per trace whose matches stay in `W_T`. -/
def wtTable : List (List Color × Chromogram) :=
  Gen.wtTable

def wtB (κ : List Color) : Bool := wtTable.any fun r => decide (r.1 = κ)

def wtCheck : Bool :=
  (words 6).all (fun κ => !wtB κ || ((match wtTable.lookup κ with
    | none => false
    | some w => matchg [] κ w && (words 6).all (fun κ' => !matchg [] κ' w || wtB κ')) &&
    allPerms.all (fun g => wtB (κ.map g))))

theorem wtCheck_true : wtCheck = true := by decide +kernel

theorem wtB_words (κ : List Color) (h : wtB κ = true) : κ ∈ words 6 := by
  have hc : ∀ r ∈ wtTable, r.1 ∈ words 6 := by decide +kernel
  simp only [wtB, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨r, hr, rfl⟩ := h
  exact hc r hr

theorem mem_words_iff (k : ℕ) (κ : List Color) :
    κ ∈ words k ↔ κ.length = k ∧ ∀ c ∈ κ, c ≠ 0 := by
  constructor
  · intro h
    induction k generalizing κ with
    | zero => simp [words] at h; subst h; simp
    | succ k ih =>
      simp only [words, List.mem_flatMap, List.mem_map] at h
      obtain ⟨c, hc, κ', hκ', rfl⟩ := h
      have := ih κ' hκ'
      refine ⟨by simp [this.1], ?_⟩
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · revert hc; cases d <;> simp [nzColors]
      · exact this.2 d hd
  · rintro ⟨h1, h2⟩; exact mem_words k κ h1 h2

theorem allPerms_mem (g : EdgePerm) : g ∈ allPerms := by cases g <;> simp [allPerms]

theorem wt_closed : KempeClosed (fun κ => wtB κ = true) := by
  intro κ hκ
  have hw := wtB_words κ hκ
  have hc := wtCheck_true
  simp only [wtCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true] at hc
  rcases hc κ hw with h | ⟨h, hperm⟩
  · rw [hκ] at h; simp at h
  refine ⟨fun g => hperm g (allPerms_mem g), ?_⟩
  cases hl : wtTable.lookup κ with
  | none => rw [hl] at h; simp at h
  | some w =>
    rw [hl] at h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hm, hall⟩ := h
    refine ⟨w, hm, fun κ' hκ' => ?_⟩
    have hlen : κ'.length = 6 := by
      rw [length_of_matchg _ _ _ hκ', ← length_of_matchg _ _ _ hm]
      exact ((mem_words_iff 6 κ).mp hw).1
    rcases hall κ' (mem_words 6 κ' hlen
      (fun c hc h0 => matchg_notMem_zero κ' [] w hκ' (h0 ▸ hc))) with h' | h'
    · rw [hκ'] at h'; simp at h'
    · exact h'

theorem wt_disjoint : ∀ κ ∈ words 6, wtB κ = true → triadB κ = false := by decide +kernel

theorem wt_allTr : ∀ κ ∈ words 6, wtB κ = true → κ.sum = 0 := by decide +kernel

/-- **The Triad is not D-reducible** (Stromquist: `W_T` is a complementary open set). -/
theorem triad_not_dred : ¬ DRed 6 triad := by
  intro h
  obtain ⟨κ, hκ⟩ : ∃ κ, wtB κ = true := ⟨_, (by decide : wtB (wtTable.head!).1 = true)⟩
  have hw := wtB_words κ hκ
  obtain ⟨hl, hnz⟩ := (mem_words_iff 6 κ).mp hw
  obtain ⟨κ', hp, hw'⟩ := h κ ⟨hl, hnz, wt_allTr κ hw hκ⟩ _ wt_closed hκ
  have := wt_disjoint κ' (wtB_words κ' hw') hw'
  unfold triad at hp
  rw [hp] at this; exact absurd this (by decide)

def triadOneCheck : Bool :=
  (allQ 6).all (fun Q => !noAdj (Q ++ Q.take 1) || !Q.contains true ||
    wtTable.any (fun r => [c0, c1, c2, c3].any (fun X => classB X (vcs 0 r.1) Q)))

theorem triadOneCheck_true : triadOneCheck = true := by decide +kernel

/-- **The Triad is 1-irreducible** (`W_T` is 1-complete). -/
theorem triad_oneIrred : OneIrred triad 6 := by
  refine ⟨fun κ => wtB κ = true, wt_closed, ?_, ?_⟩
  · intro α hα
    have hw := wtB_words α hα
    obtain ⟨hl, hnz⟩ := (mem_words_iff 6 α).mp hw
    refine ⟨⟨hl, hnz, wt_allTr α hw hα⟩, fun hp => ?_⟩
    have := wt_disjoint α hw hα
    unfold triad at hp; rw [hp] at this; exact absurd this (by decide)
  · intro Q hQl hQi hQne
    have h := List.all_eq_true.mp triadOneCheck_true Q (mem_allQ 6 Q hQl)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | h
    · unfold Indep at hQi; rw [hQi] at h; simp at h
    · simp [hQne] at h
    · obtain ⟨r, hr, hX⟩ := List.any_eq_true.mp h
      simp only [List.any_eq_true] at hX
      obtain ⟨X, -, hX⟩ := hX
      exact ⟨r.1, X, by simp only [wtB, List.any_eq_true, decide_eq_true_eq]; exact ⟨r, hr, rfl⟩,
        (classB_iff X _ _).mp hX⟩

/-! ### The interior triad theorem -/

def legsCheck (s1 s2 s3 s4 s5 s6 : Color) : Bool :=
  !(s1 != 0 && s2 != 0 && s3 != 0 && s4 != 0 && s5 != 0 && s6 != 0 &&
    s1 + (s2 + (s3 + (s4 + (s5 + s6)))) == 0 &&
    triadFree 0 s1 (s1 + s2) (s1 + (s2 + s3)) (s1 + (s2 + (s3 + s4)))
      (s1 + (s2 + (s3 + (s4 + s5))))) || triadB [s1, s2, s3, s4, s5, s6]

theorem triad_of_legs : ∀ s1 s2 s3 s4 s5 s6 : Color, s1 ≠ 0 → s2 ≠ 0 → s3 ≠ 0 → s4 ≠ 0 →
    s5 ≠ 0 → s6 ≠ 0 → s1 + (s2 + (s3 + (s4 + (s5 + s6)))) = 0 →
    triadFree 0 s1 (s1 + s2) (s1 + (s2 + s3)) (s1 + (s2 + (s3 + s4)))
      (s1 + (s2 + (s3 + (s4 + s5)))) = true →
    triadB [s1, s2, s3, s4, s5, s6] = true := by
  intro s1 s2 s3 s4 s5 s6
  have key : ∀ s1 s2 s3 s4 s5 s6 : Color, legsCheck s1 s2 s3 s4 s5 s6 = true := by
    decide +kernel
  have k := key s1 s2 s3 s4 s5 s6
  unfold legsCheck at k
  intro h1 h2 h3 h4 h5 h6 hs ht
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at k
  rcases k with k | k
  · simp at k
    rw [k h1 h2 h3 h4 h5 h6 hs] at ht
    exact absurd ht (by decide)
  · exact k

/-- **Stromquist's interior triad theorem**, trace layer.  Six ring vertices of `B` (gaps
`g1 … g6 ≥ 1`) play the Triad's ring: an extending coloring of `B` colors three interior
vertices `x y z` (mutually adjacent) against them as in the Triad.  Then `B` is not
D-reducible. -/
theorem interior_triad (g1 g2 g3 g4 g5 g6 : ℕ) (h1 : 1 ≤ g1) (h2 : 1 ≤ g2) (h3 : 1 ≤ g3)
    (h4 : 1 ≤ g4) (h5 : 1 ≤ g5) (h6 : 1 ≤ g6) (PB : List Color → Prop)
    (hPB : ∀ β, AllTr (g1 + g2 + g3 + g4 + g5 + g6) β → PB β →
      triadFree (β.take 0).sum (β.take g1).sum (β.take (g1 + g2)).sum
        (β.take (g1 + g2 + g3)).sum (β.take (g1 + g2 + g3 + g4)).sum
        (β.take (g1 + g2 + g3 + g4 + g5)).sum = true) :
    ¬ DRed (g1 + g2 + g3 + g4 + g5 + g6) PB := by
  have e : g1 + g2 + g3 + g4 + g5 + g6 = [g1, g2, g3, g4, g5, g6].sum := by simp; omega
  rw [e]
  refine interior_image [g1, g2, g3, g4, g5, g6] (by simp; omega) triad PB ?_ (by
    simpa using triad_not_dred)
  intro β hβ hP hnz
  have hc := hPB β (by rw [e]; exact hβ) hP
  have hsum : (comp [g1, g2, g3, g4, g5, g6] β).sum = 0 := by
    rw [comp_sum _ _ hβ.1]; exact hβ.2.2
  have t1 := take_sum_comp [g1, g2, g3, g4, g5, g6] β 1
  have t2 := take_sum_comp [g1, g2, g3, g4, g5, g6] β 2
  have t3 := take_sum_comp [g1, g2, g3, g4, g5, g6] β 3
  have t4 := take_sum_comp [g1, g2, g3, g4, g5, g6] β 4
  have t5 := take_sum_comp [g1, g2, g3, g4, g5, g6] β 5
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
    at t1 t2 t3 t4 t5
  simp only [Nat.add_assoc] at hc
  rw [t1, t2, t3, t4, t5] at hc
  have hlen := comp_length [g1, g2, g3, g4, g5, g6] β
  generalize comp [g1, g2, g3, g4, g5, g6] β = cs at *
  rcases cs with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, _ | ⟨s7, cs⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
    List.take_zero] at hc hsum
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hnz
  exact triad_of_legs s1 s2 s3 s4 s5 s6 hnz.1 hnz.2.1 hnz.2.2.1 hnz.2.2.2.1 hnz.2.2.2.2.1
    hnz.2.2.2.2.2 hsum hc

/-! ### Chains grown from the Triad -/

def chainT : List ℕ → (List Color → Prop)
  | [] => triad
  | j :: js => ext2 (rotSet j (chainT js))

/-- **Every 2-extension chain grown from the Triad is not D-reducible.** -/
theorem chainT_not_dred : ∀ js : List ℕ, ¬ DRed (js.length + 6) (chainT js)
  | [] => triad_not_dred
  | j :: js => by
    intro h
    have e : (j :: js).length + 6 = js.length + 4 + 3 := by simp
    rw [e] at h
    exact chainT_not_dred js
      (dred_of_rotSet j ((stromquist_two_extension' (rotSet j (chainT js)) (js.length + 4)).mpr h))

/-- **Every 2-extension chain grown from the Triad is 1-irreducible.** -/
theorem chainT_oneIrred : ∀ js : List ℕ, OneIrred (chainT js) (js.length + 6)
  | [] => triad_oneIrred
  | j :: js => by
    have h := oneIrred_rotSet j _ _ (chainT_oneIrred js)
    rw [show js.length + 6 = js.length + 3 + 3 by omega] at h
    have h2 := one_irred_ext2 _ _ h
    show OneIrred (ext2 (rotSet j (chainT js))) (js.length + 1 + 6)
    rw [show js.length + 1 + 6 = js.length + 3 + 4 by omega]
    exact h2

/-! ### Constructible configurations -/

/-- Shrinking the set of extending traces (on candidate traces) keeps D-irreducibility. -/
theorem not_dred_mono {m : ℕ} {P Q : List Color → Prop} (hQP : ∀ β, AllTr m β → Q β → P β)
    (hP : ¬ DRed m P) : ¬ DRed m Q := by
  intro hQ; apply hP
  intro κ hκ P' hP' hκ'
  obtain ⟨t, hQt, hP't, hAt⟩ := hQ κ hκ (fun x => P' x ∧ AllTr m x) (allTr_closed hP') ⟨hκ', hκ⟩
  exact ⟨t, hQP t hAt hQt, hP't⟩

/-- Stromquist's constructible configurations (thesis Ch. IV, after Bernhart), trace layer. -/
inductive Constructible : ℕ → (List Color → Prop) → Prop
  | pent : Constructible 5 pent
  | triad : Constructible 6 triad
  | rot {m : ℕ} {P : List Color → Prop} (j : ℕ) : Constructible m P → Constructible m (rotSet j P)
  | ext2 {n : ℕ} {P : List Color → Prop} : Constructible (n + 2) P → Constructible (n + 3) (ext2 P)
  | image {P Q : List Color → Prop} (gs : List ℕ) (hpos : ∀ g ∈ gs, 1 ≤ g) :
      Constructible gs.length P →
      (∀ β, AllTr gs.sum β → Q β → (∀ c ∈ comp gs β, c ≠ 0) → P (comp gs β)) →
      Constructible gs.sum Q
  | shrink {m : ℕ} {P Q : List Color → Prop} : Constructible m P →
      (∀ β, AllTr m β → Q β → P β) → Constructible m Q

/-- **Constructible configurations are not D-reducible.** -/
theorem constructible_not_dred {m : ℕ} {P : List Color → Prop} (h : Constructible m P) :
    ¬ DRed m P := by
  induction h with
  | pent => exact pent_not_dred
  | triad => exact triad_not_dred
  | rot j _ ih => exact fun hr => ih (dred_of_rotSet j hr)
  | @ext2 n P _ ih => exact fun he => ih ((stromquist_two_extension' P n).mpr he)
  | image gs hpos _ hcomp ih => exact interior_image gs hpos _ _ hcomp ih
  | shrink _ hQP ih => exact not_dred_mono hQP ih

end Stromquist
end FourColor
