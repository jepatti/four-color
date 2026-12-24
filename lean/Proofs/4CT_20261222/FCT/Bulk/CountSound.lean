module

public import FCT.Bulk.Count
public import FCT.Bulk.KitSound

@[expose] public section

/-!
# The counting step is sound
-/

namespace FCT.Bulk

open Dred Finset

/-! ### Numbers in bit planes -/

/-- The number that the planes hold at `b` -/
def valP : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: P, b => (p.testBit b).toNat + 2 * valP P b

theorem valP_map {f : ℕ → ℕ} {b b' : ℕ} (h : ∀ X, (f X).testBit b = X.testBit b') : ∀ P, valP (P.map f) b = valP P b'
  | [] => rfl
  | p :: P => by simp only [List.map_cons, valP, h, valP_map h P]

theorem length_addP : ∀ {P Q : List ℕ} {c : ℕ}, P.length = Q.length → (addP P Q c).length = P.length + 1
  | [], [], _, _ => rfl
  | _ :: P, _ :: Q, _, h => by simp only [addP, List.length_cons, length_addP (P := P) (Q := Q) (by simpa using h)]

theorem bit_add : ∀ p q c : Bool, (p ^^ q ^^ c).toNat + 2 * (p && q || c && (p ^^ q)).toNat = p.toNat + q.toNat + c.toNat := by decide

theorem valP_addP (b : ℕ) : ∀ {P Q : List ℕ} {c : ℕ}, P.length = Q.length → valP (addP P Q c) b = valP P b + valP Q b + (c.testBit b).toNat
  | [], [], _, _ => by simp [addP, valP]
  | p :: P, q :: Q, c, h => by
    have ih := valP_addP b (P := P) (Q := Q) (c := (p &&& q) ||| (c &&& (p ^^^ q))) (by simpa using h)
    have e := bit_add (p.testBit b) (q.testBit b) (c.testBit b)
    change ((p ^^^ q ^^^ c).testBit b).toNat + 2 * valP (addP P Q ((p &&& q) ||| (c &&& (p ^^^ q)))) b = _
    rw [ih]
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, valP] at *
    omega

/-- The highest plane tells whether the number is at least half of the range. -/
theorem testBit_topP (b : ℕ) : ∀ {P : List ℕ}, P ≠ [] → ((topP P).testBit b = true ↔ 2 ^ (P.length - 1) ≤ valP P b)
  | [p], _ => by cases h : p.testBit b <;> simp [topP, valP, h]
  | p :: q :: P, _ => by
    have ih := testBit_topP b (P := q :: P) (by simp)
    have := Bool.toNat_lt (p.testBit b)
    simp only [topP, ih, valP, List.length_cons, Nat.add_sub_cancel, pow_succ] at *
    omega

theorem sub_topP {S : ℕ} {P : List ℕ} (h : Nat.beq (diff S (topP P)) 0 = true) (hP : P ≠ []) {b : ℕ} (hb : S.testBit b = true) :
    2 ^ (P.length - 1) ≤ valP P b := by
  rw [← testBit_topP b hP]
  have := congrArg (fun x => x.testBit b) (Nat.eq_of_beq_eq_true h)
  simp only [testBit_diff, hb, Bool.true_and, Nat.zero_testBit, Bool.not_eq_false'] at this
  exact this

/-! ### Sums over chains -/

/-- The sum of `p` over the words reached from `i` by toggling some of the lists `G` -/
def sumW (n j : ℕ) : List (List ℕ) → (ℕ → ℕ) → ℕ → ℕ
  | [], p, i => p i
  | T :: G, p, i => sumW n j G p i + sumW n j G p (gW n j T i)

theorem sumW_step {n j : ℕ} (T : List ℕ) : ∀ (G : List (List ℕ)) (p : ℕ → ℕ) {i : ℕ}, i < 3 ^ n →
    sumW n j G (fun i => p i + p (gW n j T i)) i = sumW n j (T :: G) p i
  | [], _, _, _ => rfl
  | U :: G, p, i, hi => by
    have e1 := sumW_step (j := j) T G p hi
    have e2 := sumW_step (j := j) T G p (gW_lt (j := j) U hi)
    simp only [sumW] at *
    rw [e1, e2, gW_comm T U hi]; omega

theorem sumW_congr {n j : ℕ} {p p' : ℕ → ℕ} (h : ∀ i < 3 ^ n, cnt i n = j → p i = p' i) : ∀ (G : List (List ℕ)) {i : ℕ}, i < 3 ^ n →
    cnt i n = j → sumW n j G p i = sumW n j G p' i
  | [], _, hi, hj => h _ hi hj
  | T :: G, i, hi, hj => by
    simp only [sumW]
    rw [sumW_congr h G hi hj, sumW_congr h G (gW_lt T hi) ((cnt_gW T i).trans hj)]

section layout

variable {n : ℕ} (hn : n ≤ 40) {B : List (ℕ × ℕ)} (hB : NetWF B) {Q : ℕ → ℕ → ℕ} {Qall : ℕ}
  (hQ : ∀ q < n, ∀ c < 3, net B (plane n q c) = Q q c) (hA : net B (ones (3 ^ n)) = Qall)
include hn hB hQ hA

/-- What the check of a block says about each path of the tree -/
theorem chk_mkTr {j : ℕ} (hok : BlockOK Q Qall n j) : ∀ {t : Pt}, t.ok j = true → ∀ {S : ℕ} {P : List ℕ}, P ≠ [] → (mkTr n j t).chk S P = true →
    ∀ G ∈ t.paths, ∀ i < 3 ^ n, cnt i n = j → (∀ i', RW n j G i i' → S.testBit (loc B n j i') = true) →
      2 ^ (P.length - 1 + G.length) ≤ sumW n j G (fun i => valP P (loc B n j i)) i
  | .nil, _, _, _, _, _, G, hG => by simp [Pt.paths] at hG
  | .leaf, _, S, P, hP, h, G, hG => by
    simp only [Pt.paths, List.mem_singleton] at hG
    subst hG
    intro i _ _ hS
    exact sub_topP h hP (hS i rfl)
  | .node a b c s, ht, S, P, hP, h, G, hG => by
    simp only [Pt.ok, Bool.and_eq_true, Nat.ble_eq] at ht
    obtain ⟨⟨⟨⟨h1, ha⟩, h2⟩, hc⟩, hs⟩ := ht
    have ha' : Nat.ble a j = true := by rw [Nat.ble_eq]; exact ha
    -- both kinds of nodes check the same
    have key : (match Nat.beq (S &&& gapp n j [a, b] S) 0 with
        | true => true
        | false => (mkTr n j c).chk (S &&& gapp n j [a, b] S) (addP P (P.map (gapp n j [a, b])) 0)) = true ∧ (mkTr n j s).chk S P = true := by
      simp only [mkTr] at h
      split at h
      · rename_i hb
        rw [show gapp n j [a, b] = fun X => dswap (dswap X (ch n j * 2 ^ (a - 1)) (ymask n j a)) (ch n j * 2 ^ (b - 1)) (ymask n j b) from funext fun X => by simp only [gapp, tog, ha', hb]]
        exact Bool.and_eq_true_iff.1 h
      · rename_i hb
        rw [show gapp n j [a, b] = fun X => dswap X (ch n j * 2 ^ (a - 1)) (ymask n j a) from funext fun X => by simp only [gapp, tog, ha', hb]]
        exact Bool.and_eq_true_iff.1 h
    simp only [Pt.paths, List.mem_append, List.mem_map] at hG
    rcases hG with ⟨G, hG, rfl⟩ | hG
    · intro i hi hj hS
      have hT : ∀ s ∈ [a, b], 1 ≤ s := by simp [h1, h2]
      have hg : ∀ i < 3 ^ n, cnt i n = j → ∀ X, (gapp n j [a, b] X).testBit (loc B n j i) = X.testBit (loc B n j (gW n j [a, b] i)) :=
        fun i hi hj X => testBit_gapp_loc hn hB hQ hA hok _ hT hi hj X
      have hS' : ∀ i', RW n j G i i' → (S &&& gapp n j [a, b] S).testBit (loc B n j i') = true := fun i' hr => by
        rw [Nat.testBit_and, hg i' (RW_lt G hi hr) ((cnt_RW G hr).trans hj), hS i' (Or.inl hr),
          hS _ (Or.inr ((RW_gW [a, b] G hi).2 ⟨i', hr, rfl⟩))]; rfl
      have h0 : Nat.beq (S &&& gapp n j [a, b] S) 0 = false := by
        rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
        intro e
        have := hS' i (RW_refl i G)
        rw [e, Nat.zero_testBit] at this; exact absurd this (by simp)
      have hc' := key.1
      rw [h0] at hc'
      have hl : (addP P (P.map (gapp n j [a, b])) 0).length = P.length + 1 := length_addP (by simp)
      have := chk_mkTr hok hc (by rw [← List.length_pos_iff, hl]; omega) hc' G hG i hi hj hS'
      rw [hl] at this
      have hpos : 0 < P.length := List.length_pos_iff.2 hP
      rw [← sumW_step [a, b] G _ hi, List.length_cons, show P.length - 1 + (G.length + 1) = P.length + 1 - 1 + G.length by omega]
      refine this.trans_eq (sumW_congr (fun i hi hj => ?_) G hi hj)
      rw [valP_addP _ (by simp), valP_map (hg i hi hj)]
      simp
    · exact chk_mkTr hok hs hP key.2 G hG

/-- What the checks of all blocks say, in terms of words -/
theorem chk_paths {pt : ℕ → Pt} (hp : ∀ m, (pt m).ok (2 * m - 1) = true) (hok : ∀ j, 1 ≤ j → j ≤ n → BlockOK Q Qall n j) {S : ℕ} {P : List ℕ}
    (hP : P ≠ []) (h0 : Nat.beq (diff (Nat.land S 1) (topP P)) 0 = true) : ∀ J, chkBlks (net B S) (P.map (net B)) (mkBlks n pt J) = true →
    ∀ i < 3 ^ n, cnt i n ≤ J → cnt i n ≤ n → ∀ G ∈ (pt (mOf (cnt i n))).paths, (∀ i', RW n (cnt i n) G i i' → S.testBit i' = true) →
      (1 ≤ cnt i n ∨ G = []) → 2 ^ (P.length - 1 + G.length) ≤ sumW n (cnt i n) G (valP P) i
  | 0, _, i, hi, hJ, _, G, _, hS, hG => by
    obtain rfl : G = [] := hG.resolve_left (by omega)
    have hz : i = 0 := by
      apply eq_of_digits n _ _ hi (by positivity)
      intro q hq
      have h1 : cnt i (q + 1) ≤ cnt i n := cnt_mono i hq
      have : digit 0 q = 0 := by simp [digit]
      rw [this]
      by_contra h
      simp only [cnt, ite_eq_right h] at h1
      omega
    subst hz
    refine sub_topP h0 hP ?_
    change (S &&& 1).testBit 0 = true
    rw [Nat.testBit_and, hS 0 rfl]; rfl
  | J + 1, h, i, hi, hJ, hjn, G, hG, hS, hG0 => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    rcases Nat.lt_or_ge (cnt i n) (J + 1) with hj | hj
    · exact chk_paths hp hok hP h0 J h2 i hi (by omega) hjn G hG hS hG0
    · have hj : cnt i n = J + 1 := by omega
      rw [hj] at hG hS ⊢
      have hb : ∀ i' < 3 ^ n, cnt i' n = J + 1 → ∀ X, (getBlk n (J + 1) (net B X)).testBit (loc B n (J + 1) i') = X.testBit i' :=
        fun i' hi' hj' X => xb_bit hn hB hQ hA (hok (J + 1) (by omega) (by omega)).1 X hi' hj'
      have := chk_mkTr hn hB hQ hA (hok (J + 1) (by omega) (by omega)) (Pt.ok_mono (by unfold mOf; omega) (hp (mOf (J + 1))))
        (by simpa using hP) h1 G hG i hi hj fun i' hr => by
          rw [← hS i' hr]
          exact hb i' (RW_lt G hi hr) ((cnt_RW G hr).trans hj) S
      simp only [List.length_map] at this
      refine this.trans_eq (sumW_congr (fun i' hi' hj' => ?_) G hi hj)
      rw [List.map_map]
      exact valP_map (hb i' hi' hj') P

end layout

/-! ### Sums over all switches -/

theorem paths_zero : ∀ {t : Pt}, t.ok 0 = true → ∀ G ∈ t.paths, G = []
  | .nil, _, G, hG => by simp [Pt.paths] at hG
  | .leaf, _, G, hG => by simpa [Pt.paths] using hG
  | .node a b c s, h, _, _ => by
    simp only [Pt.ok, Bool.and_eq_true, Nat.ble_eq] at h; omega

theorem ext_union {n : ℕ} {v : List ℕ} (hk : v.length = n + 1) {R : ℕ → ℕ → Prop} {S : Fin (n + 1) → Bool} (hS : S ∈ unions (n + 1) R) :
    IsUnion v R (ext S) := fun a b ha hb hab => by
  rw [hk] at ha hb
  rw [ext_lt S ha, ext_lt S hb]; exact mem_unions.1 hS _ _ hab

theorem flipL_congr {v : List ℕ} {S S' : ℕ → Bool} (h : ∀ i < v.length, S i = S' i) : flipL v 1 S = flipL v 1 S' := by
  unfold flipL
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.1 hi)]

/-- Toggling lists of edges only runs over the same switches again. -/
theorem sum_flips {n : ℕ} {v : List ℕ} (hk : v.length = n + 1) {R : ℕ → ℕ → Prop} (p : ℕ → ℕ) : ∀ {G : List (List ℕ)}, (∀ T ∈ G, Flips n v R T) →
    ∑ S ∈ unions (n + 1) R, sumW n (cnt (dI v n) n) G p (dI (flipL v 1 (ext S)) n) =
      2 ^ G.length * ∑ S ∈ unions (n + 1) R, p (dI (flipL v 1 (ext S)) n)
  | [], _ => by simp [sumW]
  | T :: G, hG => by
    have ih := sum_flips hk p fun T hT => hG T (List.mem_cons_of_mem _ hT)
    obtain ⟨F, hF, e⟩ := hG T List.mem_cons_self
    have e2 : ∑ S ∈ unions (n + 1) R, sumW n (cnt (dI v n) n) G p (gW n (cnt (dI v n) n) T (dI (flipL v 1 (ext S)) n)) =
        ∑ S ∈ unions (n + 1) R, sumW n (cnt (dI v n) n) G p (dI (flipL v 1 (ext S)) n) := by
      let f : (Fin (n + 1) → Bool) → Fin (n + 1) → Bool := fun S i => S i ^^ F i
      have hf : ∀ S ∈ unions (n + 1) R, f S ∈ unions (n + 1) R := fun S hS => mem_unions.2 fun i j hij => by
        simp only [f, mem_unions.1 hS i j hij, hF i j (by omega) (by omega) hij]
      have hff : ∀ S ∈ unions (n + 1) R, f (f S) = S := fun S _ => funext fun i => by simp only [f, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      refine sum_nbij' f f hf hf hff hff fun S hS => ?_
      rw [e _ (ext_union hk hS)]
      congr 2
      apply flipL_congr
      intro i hi
      rw [hk] at hi
      rw [ext_lt _ hi, ext_lt _ hi]
    simp only [sumW, sum_add_distrib, e2, ih, List.length_cons, pow_succ]
    ring

/-! ### Relabelings -/

/-- `π` permutes the digit codes. -/
def IsRl (π : ℕ → ℕ) : Prop := (∀ c < 3, π c < 3) ∧ ∀ c < 3, ∀ c' < 3, π c = π c' → c = c'

theorem isRl_swp {a b : ℕ} (ha : a < 3) (hb : b < 3) : IsRl (swp a b) :=
  ⟨fun _ hc => swp_lt ha hb hc, fun c _ c' _ h => by have := congrArg (swp a b) h; rwa [swp_swp, swp_swp] at this⟩

theorem IsRl.comp {π ρ : ℕ → ℕ} (h : IsRl π) (h' : IsRl ρ) : IsRl fun c => π (ρ c) :=
  ⟨fun c hc => h.1 _ (h'.1 c hc), fun c hc c' hc' e => h'.2 c hc c' hc' (h.2 _ (h'.1 c hc) _ (h'.1 c' hc') e)⟩

theorem rl_rl {n : ℕ} {π ρ : ℕ → ℕ} (h : IsRl ρ) (i : ℕ) : rl n π (rl n ρ i) = rl n (fun c => π (ρ c)) i :=
  fromDigits_congr _ _ n fun q hq => by rw [rl, digit_fromDigits _ (fun q => h.1 _ (digit_lt _ _)) n q hq]

theorem rl_lt {n : ℕ} {π : ℕ → ℕ} (h : IsRl π) (i : ℕ) : rl n π i < 3 ^ n := fromDigits_lt _ (fun _ => h.1 _ (digit_lt _ _)) n

/-- `Kit.six` adds up the weights of six relabelings. -/
theorem six_spec {n : ℕ} (hn : n ≤ 40) (hcl : closOK n = true) (B : List (ℕ × ℕ)) (pt : ℕ → Pt) (P : List ℕ) :
    ((mkKit n B pt).six P).length = P.length + 3 ∧ ∃ l : List (ℕ → ℕ), l.length = 6 ∧ (∀ π ∈ l, IsRl π) ∧
      ∀ i < 3 ^ n, valP ((mkKit n B pt).six P) i = (l.map fun π => valP P (rl n π i)).sum := by
  simp only [closOK, Bool.and_eq_true] at hcl
  obtain ⟨⟨h12, h01⟩, h02⟩ := hcl
  have r12 := isRl_swp (a := 1) (b := 2) (by norm_num) (by norm_num)
  have r01 := isRl_swp (a := 0) (b := 1) (by norm_num) (by norm_num)
  have r02 := isRl_swp (a := 0) (b := 2) (by norm_num) (by norm_num)
  have hb {a b : ℕ} (ha : a < 3) (hb : b < 3) (h : trOK n a b = true) : ∀ i < 3 ^ n, ∀ X, (net (trNet n a b n) X).testBit i = X.testBit (rl n (swp a b) i) :=
    fun i hi X => by rw [net_trNet]; exact trAll_spec hn ha hb h X i hi
  have t12 := hb (by norm_num) (by norm_num) h12
  have t01 := hb (by norm_num) (by norm_num) h01
  have t02 := hb (by norm_num) (by norm_num) h02
  set A := addP P (P.map (net (trNet n 1 2 n))) 0 with hA
  have lA : A.length = P.length + 1 := length_addP (by simp)
  have vA : ∀ i < 3 ^ n, valP A i = valP P i + valP P (rl n (swp 1 2) i) := fun i hi => by
    rw [hA, valP_addP _ (by simp), valP_map (t12 i hi)]; simp
  have l2 : (addP A (A.map (net (trNet n 0 1 n))) 0).length = P.length + 2 := by rw [length_addP (by simp), lA]
  have hz : ∀ (Q : List ℕ) (i : ℕ), valP (Q ++ [0]) i = valP Q i := by
    intro Q i; induction Q with
    | nil => simp [valP]
    | cons q Q ih => simp only [List.cons_append, valP, ih]
  change (addP (addP A (A.map (net (trNet n 0 1 n))) 0) (A.map (net (trNet n 0 2 n)) ++ [0]) 0).length = _ ∧ _
  have hl : (addP A (A.map (net (trNet n 0 1 n))) 0).length = (A.map (net (trNet n 0 2 n)) ++ [0]).length := by simp [l2, lA]
  refine ⟨by rw [length_addP hl, l2], [id, swp 1 2, swp 0 1, fun c => swp 1 2 (swp 0 1 c), swp 0 2, fun c => swp 1 2 (swp 0 2 c)], rfl, ?_, fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro π (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨fun _ h => h, fun _ _ _ _ h => h⟩, r12, r01, r12.comp r01, r02, r12.comp r02]
  · change valP (addP (addP A (A.map (net (trNet n 0 1 n))) 0) (A.map (net (trNet n 0 2 n)) ++ [0]) 0) i = _
    have hid : rl n id i = i := eq_of_digits n _ _ (rl_lt ⟨fun _ h => h, fun _ _ _ _ h => h⟩ i) hi fun q hq =>
      digit_fromDigits (fun q => id (digit i q)) (fun q => digit_lt i q) n q hq
    rw [valP_addP _ hl, valP_addP _ (by simp), hz, valP_map (t01 i hi), valP_map (t02 i hi), vA i hi, vA _ (rl_lt r01 i), vA _ (rl_lt r02 i),
      rl_rl r01, rl_rl r02]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hid, Nat.zero_testBit, Bool.toNat_false]
    omega

theorem valP_append (b : ℕ) (Q : List ℕ) : ∀ P, valP (P ++ Q) b = valP P b + 2 ^ P.length * valP Q b
  | [] => by simp [valP]
  | p :: P => by simp only [List.cons_append, valP, valP_append b Q P, List.length_cons, pow_succ]; ring

theorem valP_const (b a : ℕ) : ∀ P : List ℕ, valP (P.map fun _ => a) b + (a.testBit b).toNat = 2 ^ P.length * (a.testBit b).toNat
  | [] => by simp [valP]
  | p :: P => by
    have := valP_const b a P
    simp only [List.map_cons, valP, List.length_cons, pow_succ]
    cases h : a.testBit b <;> simp [h] at * <;> omega

theorem sum_nonpos' {s : Multiset ℤ} : (∀ x ∈ s, x ≤ 0) → s.sum ≤ 0 :=
  Multiset.induction_on s (fun _ => le_rfl) fun a s ih h => by
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons]; omega

/-- **The counting step is sound**, whatever the weight. -/
theorem KitOK.count {n : ℕ} {K : Kit} {B : List (ℕ × ℕ)} {Q : ℕ → ℕ → ℕ} {Qall : ℕ} {pt : ℕ → Pt} (h : KitOK n K B Q Qall pt) {P : List ℕ} (hP : P ≠ []) :
    Sound n (K.count n P) := by
  obtain ⟨hn, hB, hQ, hA, hpt, hp, hok, hcl, hK⟩ := h
  intro Λ hR L hL v₀ hv₀
  have hΛ := hR.ringVec
  have hlt : ∀ v, Λ v → dI v n < 3 ^ n := fun v hv => dI_lt (hΛ v hv).2.1 (hΛ v hv).2.2.1
  obtain ⟨l6, l, hl, hπ, h6⟩ := six_spec hn hcl B pt P
  rw [← hK] at l6 h6
  unfold Kit.count
  extract_lets a X
  split
  swap
  · exact hL v₀ hv₀
  rename_i h
  obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨W, hW, hσ, havg⟩ := hR.counted
  change X.length = _ at l6
  change ∀ i < 3 ^ n, valP X i = _ at h6
  have ha : ∀ v, Λ v → a.testBit (dI v n) = true := fun v hv => by rw [testBit_ones]; exact decide_eq_true (hlt v hv)
  clear_value X a
  obtain ⟨E, hE⟩ : ∃ E, P.length = E + 1 := ⟨P.length - 1, by have := List.length_pos_iff.2 hP; omega⟩
  -- the sum over all colorings
  have hy : 0 ≤ (W.map fun v => (valP P (dI v n) : ℤ) - 2 ^ E).sum := by
    refine havg _ fun v hv R hAd hcls => ?_
    have hr := hΛ v hv
    obtain ⟨G, hG, hf⟩ := pairs_flip hpt hr hAd
    have hG0 : 1 ≤ cnt (dI v n) n ∨ G = [] := by
      rcases Nat.eq_zero_or_pos (cnt (dI v n) n) with h | h
      · rw [h] at hG; exact Or.inr (paths_zero (hp 0) G hG)
      · exact Or.inl h
    have each : ∀ S ∈ unions (n + 1) R, 2 ^ (E + G.length) ≤ sumW n (cnt (dI v n) n) G (valP P) (dI (flipL v 1 (ext S)) n) := by
      intro S hS
      have hu := ext_union hr.1 hS
      have hc : cnt (dI (flipL v 1 (ext S)) n) n = cnt (dI v n) n :=
        cnt_flip hr.1 hr.2.1 hr.2.2.1 _ (fun q hq hx => hu _ _ (by rw [hr.1]; omega) (by rw [hr.1]; omega) (hAd.edge q (by rw [hr.1]; omega) hx)) le_rfl
      have := chk_paths hn (netWF_of_b _ hB) hQ hA hp hok hP h0 n (by rw [hK] at h1; exact h1) _ (dI_flip_lt hr (ext S)) (cnt_le _ _) (cnt_le _ _) G
        (by rw [hc]; exact hG) (fun i' hi' => by
          rw [hc] at hi'
          obtain ⟨S', hS', rfl⟩ := RW_flips hf hu hi'
          exact hL _ (hcls S' hS')) (by rw [hc]; exact hG0)
      rwa [hc, hE, Nat.add_sub_cancel] at this
    have key := sum_le_sum each
    rw [sum_flips hr.1 _ hf, sum_const, nsmul_eq_mul, Nat.cast_id, pow_add, mul_comm (2 ^ E), mul_left_comm] at key
    have key := Nat.le_of_mul_le_mul_left key (by positivity)
    rw [switchSum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have : ((#(unions (n + 1) R) * 2 ^ E : ℕ) : ℤ) ≤ ((∑ S ∈ unions (n + 1) R, valP P (dI (flipL v 1 (ext S)) n) : ℕ) : ℤ) := by exact_mod_cast key
    push_cast at this
    linarith
  -- and over their relabelings
  have hy6 : 0 ≤ (W.map fun v => (valP (X) (dI v n) : ℤ) - 6 * 2 ^ E).sum := by
    have e : ∀ π, IsRl π → (W.map fun v => (valP P (rl n π (dI v n)) : ℤ) - 2 ^ E).sum = (W.map fun v => (valP P (dI v n) : ℤ) - 2 ^ E).sum := by
      intro π hπ
      obtain ⟨A, a1, a2, a3⟩ := rl_perm (n := n) hπ.1 hπ.2
      conv_rhs => rw [← hσ A a1 a2, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun v hv => by rw [Function.comp, a3 v (hΛ v ((hW v).1 hv))])
    have e' : ∀ l : List (ℕ → ℕ), (∀ π ∈ l, IsRl π) → (W.map fun v => (((l.map fun π => valP P (rl n π (dI v n))).sum : ℕ) : ℤ) - l.length * 2 ^ E).sum =
        l.length * (W.map fun v => (valP P (dI v n) : ℤ) - 2 ^ E).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons π l ih =>
        have := ih fun π hπ => hl π (List.mem_cons_of_mem _ hπ)
        rw [List.length_cons, Nat.cast_succ]
        refine Eq.trans ?_ (add_mul _ _ _).symm
        rw [← this, one_mul, ← e π (hl π List.mem_cons_self), ← Multiset.sum_map_add]
        exact congrArg _ (Multiset.map_congr rfl fun v _ => by simp only [List.map_cons, List.sum_cons]; push_cast; ring)
    have := e' l hπ
    rw [hl] at this
    have hc : (W.map fun v => (valP (X) (dI v n) : ℤ) - 6 * 2 ^ E) =
        W.map fun v => (((l.map fun π => valP P (rl n π (dI v n))).sum : ℕ) : ℤ) - ((6 : ℕ) : ℤ) * 2 ^ E :=
      Multiset.map_congr rfl fun v hv => by rw [h6 _ (hlt v ((hW v).1 hv))]; rfl
    rw [hc, this]
    exact mul_nonneg (by norm_num) hy
  -- so no term is negative
  have hle : ∀ v, Λ v → (valP (X) (dI v n) : ℤ) - 6 * 2 ^ E ≤ 0 := by
    intro v hv
    have := congrArg (fun x => x.testBit (dI v n)) (Nat.eq_of_beq_eq_true h2)
    change (L &&& topP _).testBit (dI v n) = (0 : ℕ).testBit _ at this
    rw [Nat.testBit_and, hL v hv, Bool.true_and, Nat.zero_testBit, ← Bool.not_eq_true, testBit_topP _ (by
      rw [← List.length_pos_iff, length_addP (by simp [l6])]; omega), length_addP (by simp [l6]), valP_addP _ (by simp [l6]), valP_append, l6, hE] at this
    have hc := valP_const (dI v n) a P
    rw [ha v hv] at hc
    simp only [valP, ha v hv, Nat.zero_testBit, Bool.toNat_false, Bool.toNat_true, hE, List.length_map, Nat.add_sub_cancel,
      pow_succ, not_le] at this hc
    have hp2 : 0 < 2 ^ E := by positivity
    have : valP (X) (dI v n) ≤ 6 * 2 ^ E := by omega
    have : (valP (X) (dI v n) : ℤ) ≤ 6 * 2 ^ E := by exact_mod_cast this
    linarith
  have h₀ : 6 * 2 ^ E ≤ valP (X) (dI v₀ n) := by
    by_contra hc
    obtain ⟨W', rfl⟩ := Multiset.exists_cons_of_mem ((hW v₀).2 hv₀)
    have hW' : (W'.map fun v => (valP (X) (dI v n) : ℤ) - 6 * 2 ^ E).sum ≤ 0 := by
      apply sum_nonpos'
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hx
      exact hle v ((hW v).1 (Multiset.mem_cons_of_mem hv))
    rw [Multiset.map_cons, Multiset.sum_cons] at hy6
    have : (valP (X) (dI v₀ n) : ℤ) < 6 * 2 ^ E := by exact_mod_cast not_le.1 hc
    linarith
  change (L &&& topP _).testBit (dI v₀ n) = true
  rw [Nat.testBit_and, hL v₀ hv₀, Bool.true_and, testBit_topP _ (by
    rw [← List.length_pos_iff, length_addP (by simp [l6])]; omega), length_addP (by simp [l6]), valP_addP _ (by simp [l6]), valP_append, l6, hE]
  have hc := valP_const (dI v₀ n) 0 P
  simp only [valP, ha v₀ hv₀, Nat.zero_testBit, Bool.toNat_false, Bool.toNat_true, hE, List.length_map, Nat.add_sub_cancel,
    pow_succ] at hc ⊢
  omega

/-- A sound step may take any weight -/
theorem KitOK.counts {n : ℕ} {K : Kit} {B : List (ℕ × ℕ)} {Q : ℕ → ℕ → ℕ} {Qall : ℕ} {pt : ℕ → Pt} (h : KitOK n K B Q Qall pt) (p : ℕ) (P : List ℕ) :
    Sound n (K.count n (p :: P)) := h.count (List.cons_ne_nil p P)

end FCT.Bulk
