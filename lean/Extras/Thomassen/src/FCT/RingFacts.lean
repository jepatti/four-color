import FCT.NodeTrace

/-!
# Small ring facts for the Birkhoff lemma

* `kclosed_reverse`: Kempe closedness survives reversing the ring order.
* `meet2`, `meet3`: two nonempty closed sets of proper ring vectors of length 2 or 3 meet.
* `meet4`: for length 4 they meet once each contains a vector with `v0 ≠ v2` and one with
  `v1 ≠ v3` (in our Kempe closure alone they need not: {0101,0102} vs {0121,0123}).
Ours; nothing here comes from the Lean port.
-/

namespace FCT

open FCT.Dred

theorem get_reverse {v : List ℕ} {i : ℕ} (hi : i < v.length) :
    Dred.get v.reverse i = Dred.get v (v.length - 1 - i) := by
  simp only [Dred.get, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

theorem kclosed_reverse {Λ : List ℕ → Prop} (hK : KClosed Λ) : KClosed (fun v => Λ v.reverse) := by
  classical
  intro w hw c hc1 hc3
  set L := w.length
  obtain ⟨B, hB, hfl⟩ := hK _ hw c hc1 hc3
  have hlen : w.reverse.length = L := List.length_reverse
  have gw : ∀ i, i < L → Dred.get w i = Dred.get w.reverse (L - 1 - i) := by
    intro i hi
    rw [get_reverse (show L - 1 - i < w.length by omega)]
    congr 1; omega
  have grw : ∀ i, i < L → Dred.get w.reverse i = Dred.get w (L - 1 - i) := by
    intro i hi; rw [gw (L - 1 - i) (by omega)]; congr 1; omega
  let B' : ℕ → ℕ → Prop := fun i j => B (L - 1 - i) (L - 1 - j)
  refine ⟨B', ⟨⟨fun i => hB.equiv.refl _, fun h => hB.equiv.symm h,
    fun h1 h2 => hB.equiv.trans h1 h2⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi h
    have hi' : i + 1 < L := hi
    show B (L - 1 - (i + 1)) (L - 1 - i)
    have := hB.edge (L - 1 - (i + 1)) (by rw [hlen]; omega)
    rw [show L - 1 - (i + 1) + 1 = L - 1 - i by omega, grw _ (by omega), grw _ (by omega),
      show L - 1 - (L - 1 - i) = i by omega, show L - 1 - (L - 1 - (i + 1)) = i + 1 by omega,
      Nat.xor_comm] at this
    exact hB.equiv.symm (this h)
  · intro h0 h
    have h0' : 0 < L := h0
    show B (L - 1 - 0) (L - 1 - (L - 1))
    rw [Nat.sub_zero, show L - 1 - (L - 1) = 0 by omega]
    have := hB.wrap (by rw [hlen]; exact h0')
    rw [hlen, grw 0 h0', grw (L - 1) (by omega), Nat.sub_zero,
      show L - 1 - (L - 1) = 0 by omega, Nat.xor_comm] at this
    exact hB.equiv.symm (this h)
  · intro i j hi hj h
    have hi' : i < L := hi
    have hj' : j < L := hj
    have := hB.cls _ _ (by rw [hlen]; omega) (by rw [hlen]; omega) h
    rwa [← gw i hi', ← gw j hj'] at this
  · intro i j l m h1 h2 h3 hm hil hjm
    have hm' : m < L := hm
    have hn := hB.noncross (L - 1 - m) (L - 1 - l) (L - 1 - j) (L - 1 - i) (by omega) (by omega)
      (by omega) (by rw [hlen]; omega) (hB.equiv.symm hjm) (hB.equiv.symm hil)
    exact hB.equiv.trans (hB.equiv.trans hil (hB.equiv.symm hn)) (hB.equiv.symm hjm)
  · intro S hS
    let S' : ℕ → Bool := fun i => S (L - 1 - i)
    have hS' : ∀ i j, i < w.reverse.length → j < w.reverse.length → B i j → S' i = S' j := by
      intro i j hi hj h
      rw [hlen] at hi hj
      apply hS (L - 1 - i) (L - 1 - j) (by omega) (by omega)
      show B (L - 1 - (L - 1 - i)) (L - 1 - (L - 1 - j))
      rw [show L - 1 - (L - 1 - i) = i by omega, show L - 1 - (L - 1 - j) = j by omega]
      exact h
    have key := hfl S' hS'
    have e : flipL w.reverse c S' = (flipL w c S).reverse := by
      apply List.ext_getElem
      · simp [flipL]
      · intro i h1 h2
        have hi : i < L := by simpa [flipL] using h1
        have hiL : L - 1 - i < L := by omega
        simp only [List.getElem_reverse, flipL, List.getElem_map, List.getElem_range,
          List.length_map, List.length_range]
        simp only [S', grw i hi, show w.length - 1 - i = L - 1 - i from rfl]
    show Λ (flipL w c S).reverse
    rw [← e]; exact key

theorem permClosed_reverse {Λ : List ℕ → Prop} (hP : FCT.Bulk.PermClosed Λ) :
    FCT.Bulk.PermClosed (fun v => Λ v.reverse) := by
  intro v hv σ h1 h2
  have := hP _ hv σ h1 h2
  simpa [List.map_reverse] using this

/-! ### Relabelling to a canonical form -/

/-- Colors in order of first occurrence in `v`, then the unused ones of `0..3`. -/
def firstOcc : List ℕ → List ℕ → List ℕ
  | acc, [] => acc
  | acc, x :: v => firstOcc (if x ∈ acc then acc else acc ++ [x]) v

/-- The relabelling that names colors by order of first occurrence. -/
def relab (v : List ℕ) (x : ℕ) : ℕ := (firstOcc [] (v ++ [0, 1, 2, 3])).idxOf x

/-- Canonical length-4 ring vectors by the pattern `(v0 = v2, v1 = v3)`. -/
def canon4 : Bool → Bool → List ℕ
  | true, true => [0, 1, 0, 1]
  | true, false => [0, 1, 0, 2]
  | false, true => [0, 1, 2, 1]
  | false, false => [0, 1, 2, 3]

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem relab4F : ∀ a b c d : Fin 4, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
    (∀ x : Fin 4, relab [a, b, c, d] x < 4) ∧
    (∀ x y : Fin 4, relab [a, b, c, d] x = relab [a, b, c, d] y → x = y) ∧
    [a.val, b, c, d].map (relab [a, b, c, d]) = canon4 (decide (a = c)) (decide (b = d)) := by
  decide

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem relab3F : ∀ a b c : Fin 4, a ≠ b → b ≠ c → c ≠ a →
    (∀ x : Fin 4, relab [a, b, c] x < 4) ∧
    (∀ x y : Fin 4, relab [a, b, c] x = relab [a, b, c] y → x = y) ∧
    [a.val, b, c].map (relab [a, b, c]) = [0, 1, 2] := by
  decide

theorem relab2F : ∀ a b : Fin 4, a ≠ b →
    (∀ x : Fin 4, relab [a, b] x < 4) ∧
    (∀ x y : Fin 4, relab [a, b] x = relab [a, b] y → x = y) ∧
    [a.val, b].map (relab [a, b]) = [0, 1] := by
  decide

theorem fin_ne {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin 4) ≠ ⟨b, hb⟩ := fun e => h (congrArg Fin.val e)

theorem relab4 {a b c d : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4) (h1 : a ≠ b)
    (h2 : b ≠ c) (h3 : c ≠ d) (h4 : d ≠ a) :
    (∀ x < 4, relab [a, b, c, d] x < 4) ∧
    (∀ x < 4, ∀ y < 4, relab [a, b, c, d] x = relab [a, b, c, d] y → x = y) ∧
    [a, b, c, d].map (relab [a, b, c, d]) = canon4 (decide (a = c)) (decide (b = d)) := by
  obtain ⟨s1, s2, s3⟩ := relab4F ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ (fin_ne ha hb h1) (fin_ne hb hc h2)
    (fin_ne hc hd h3) (fin_ne hd ha h4)
  refine ⟨fun x hx => s1 ⟨x, hx⟩, fun x hx y hy e => congrArg Fin.val (s2 ⟨x, hx⟩ ⟨y, hy⟩ e), ?_⟩
  simpa [Fin.ext_iff] using s3

theorem relab3 {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) (h1 : a ≠ b)
    (h2 : b ≠ c) (h3 : c ≠ a) :
    (∀ x < 4, relab [a, b, c] x < 4) ∧
    (∀ x < 4, ∀ y < 4, relab [a, b, c] x = relab [a, b, c] y → x = y) ∧
    [a, b, c].map (relab [a, b, c]) = [0, 1, 2] := by
  obtain ⟨s1, s2, s3⟩ := relab3F ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ (fin_ne ha hb h1) (fin_ne hb hc h2)
    (fin_ne hc ha h3)
  exact ⟨fun x hx => s1 ⟨x, hx⟩, fun x hx y hy e => congrArg Fin.val (s2 ⟨x, hx⟩ ⟨y, hy⟩ e), s3⟩

theorem relab2 {a b : ℕ} (ha : a < 4) (hb : b < 4) (h1 : a ≠ b) :
    (∀ x < 4, relab [a, b] x < 4) ∧
    (∀ x < 4, ∀ y < 4, relab [a, b] x = relab [a, b] y → x = y) ∧
    [a, b].map (relab [a, b]) = [0, 1] := by
  obtain ⟨s1, s2, s3⟩ := relab2F ⟨a, ha⟩ ⟨b, hb⟩ (fin_ne ha hb h1)
  exact ⟨fun x hx => s1 ⟨x, hx⟩, fun x hx y hy e => congrArg Fin.val (s2 ⟨x, hx⟩ ⟨y, hy⟩ e), s3⟩

open FCT.Bulk in
theorem ne_of_xor {x y : ℕ} (h : x ^^^ y ≠ 0) : x ≠ y := by
  rintro rfl; exact h (Nat.xor_self x)

open FCT.Bulk in
theorem ringVec3_shape {v : List ℕ} (h : RingVec 3 v) : ∃ a b c d, v = [a, b, c, d] ∧ a < 4 ∧
    b < 4 ∧ c < 4 ∧ d < 4 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  match v, hl with
  | [a, b, c, d], _ =>
    refine ⟨a, b, c, d, rfl, hd a (by simp), hd b (by simp), hd c (by simp), hd d (by simp), ?_, ?_, ?_, ?_⟩
    · exact (ne_of_xor (hp 1 le_rfl (by norm_num))).symm
    · exact (ne_of_xor (hp 2 (by norm_num) (by norm_num))).symm
    · exact (ne_of_xor (hp 3 (by norm_num) le_rfl)).symm
    · exact (ne_of_xor hw).symm

open FCT.Bulk in
theorem ringVec2_shape {v : List ℕ} (h : RingVec 2 v) : ∃ a b c, v = [a, b, c] ∧ a < 4 ∧
    b < 4 ∧ c < 4 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  match v, hl with
  | [a, b, c], _ =>
    refine ⟨a, b, c, rfl, hd a (by simp), hd b (by simp), hd c (by simp), ?_, ?_, ?_⟩
    · exact (ne_of_xor (hp 1 le_rfl (by norm_num))).symm
    · exact (ne_of_xor (hp 2 (by norm_num) le_rfl)).symm
    · exact (ne_of_xor hw).symm

open FCT.Bulk in
theorem ringVec1_shape {v : List ℕ} (h : RingVec 1 v) : ∃ a b, v = [a, b] ∧ a < 4 ∧
    b < 4 ∧ a ≠ b := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  match v, hl with
  | [a, b], _ =>
    exact ⟨a, b, rfl, hd a (by simp), hd b (by simp), (ne_of_xor (hp 1 le_rfl le_rfl)).symm⟩

/-! ### Two closed sets of ring vectors meet (ring sizes 2, 3) -/

open FCT.Bulk in
theorem meet2 {Λ1 Λ2 : List ℕ → Prop} (hP1 : PermClosed Λ1) (hP2 : PermClosed Λ2)
    (hR1 : ∀ v, Λ1 v → RingVec 1 v) (hR2 : ∀ v, Λ2 v → RingVec 1 v)
    (h1 : ∃ v, Λ1 v) (h2 : ∃ v, Λ2 v) : ∃ v, Λ1 v ∧ Λ2 v := by
  obtain ⟨v, hv⟩ := h1; obtain ⟨w, hw⟩ := h2
  obtain ⟨a, b, rfl, ha, hb, hab⟩ := ringVec1_shape (hR1 _ hv)
  obtain ⟨a', b', rfl, ha', hb', hab'⟩ := ringVec1_shape (hR2 _ hw)
  obtain ⟨s1, s2, s3⟩ := relab2 ha hb hab
  obtain ⟨t1, t2, t3⟩ := relab2 ha' hb' hab'
  have := hP1 _ hv _ s1 s2; have := hP2 _ hw _ t1 t2
  exact ⟨[0, 1], s3 ▸ ‹Λ1 _›, t3 ▸ ‹Λ2 _›⟩

open FCT.Bulk in
theorem meet3 {Λ1 Λ2 : List ℕ → Prop} (hP1 : PermClosed Λ1) (hP2 : PermClosed Λ2)
    (hR1 : ∀ v, Λ1 v → RingVec 2 v) (hR2 : ∀ v, Λ2 v → RingVec 2 v)
    (h1 : ∃ v, Λ1 v) (h2 : ∃ v, Λ2 v) : ∃ v, Λ1 v ∧ Λ2 v := by
  obtain ⟨v, hv⟩ := h1; obtain ⟨w, hw⟩ := h2
  obtain ⟨a, b, c, rfl, ha, hb, hc, h1, h2, h3⟩ := ringVec2_shape (hR1 _ hv)
  obtain ⟨a', b', c', rfl, ha', hb', hc', h1', h2', h3'⟩ := ringVec2_shape (hR2 _ hw)
  obtain ⟨s1, s2, s3⟩ := relab3 ha hb hc h1 h2 h3
  obtain ⟨t1, t2, t3⟩ := relab3 ha' hb' hc' h1' h2' h3'
  have := hP1 _ hv _ s1 s2; have := hP2 _ hw _ t1 t2
  exact ⟨[0, 1, 2], s3 ▸ ‹Λ1 _›, t3 ▸ ‹Λ2 _›⟩

/-! ### Ring size 4 -/

open FCT.Bulk in
/-- A closed set holds the canonical form of each of its vectors. -/
theorem canon4_mem {Λ : List ℕ → Prop} (hP : PermClosed Λ) (hR : ∀ v, Λ v → RingVec 3 v)
    {v : List ℕ} (hv : Λ v) :
    Λ (canon4 (decide (get v 0 = get v 2)) (decide (get v 1 = get v 3))) := by
  obtain ⟨a, b, c, d, rfl, ha, hb, hc, hd, h1, h2, h3, h4⟩ := ringVec3_shape (hR _ hv)
  obtain ⟨s1, s2, s3⟩ := relab4 ha hb hc hd h1 h2 h3 h4
  have := hP _ hv _ s1 s2
  rw [s3] at this
  simpa [Dred.get] using this

/-- `I3`: a closed set holding `0123` holds `0102` or `0121`. -/
theorem kclosed_I3 {Λ : List ℕ → Prop} (hK : KClosed Λ) (h : Λ [0, 1, 2, 3]) :
    Λ [2, 1, 2, 3] ∨ Λ [0, 3, 2, 3] := by
  classical
  obtain ⟨B, hB, hfl⟩ := hK _ h 2 (by norm_num) (by norm_num)
  have cl : ∀ i j, i < 4 → j < 4 → B i j → get [0, 1, 2, 3] i ^^^ get [0, 1, 2, 3] j = 0 ∨
      get [0, 1, 2, 3] i ^^^ get [0, 1, 2, 3] j = 2 := fun i j hi hj => hB.cls i j hi hj
  have n13 : B 0 2 → ¬ B 1 3 := by
    intro h02 h13
    have := hB.noncross 0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by simp) h02 h13
    have := cl 0 1 (by norm_num) (by norm_num) this
    simp [Dred.get] at this
  by_cases h02 : B 0 2
  · right
    have := hfl (fun i => i == 1) (by
      intro i j hi hj hij
      simp only [List.length_cons, List.length_nil] at hi hj
      have hji := hB.equiv.symm hij
      interval_cases i <;> interval_cases j <;> simp_all [Dred.get] <;>
        first | exact absurd (cl _ _ (by norm_num) (by norm_num) hij) (by simp [Dred.get])
              | exact absurd hij (n13 h02)
              | exact absurd hji (n13 h02))
    rwa [show flipL [0, 1, 2, 3] 2 (fun i => i == 1) = [0, 3, 2, 3] by decide] at this
  · left
    have := hfl (fun i => i == 0) (by
      intro i j hi hj hij
      simp only [List.length_cons, List.length_nil] at hi hj
      have hji := hB.equiv.symm hij
      interval_cases i <;> interval_cases j <;> simp_all [Dred.get] <;>
        first | exact absurd (cl _ _ (by norm_num) (by norm_num) hij) (by simp [Dred.get])
              | exact absurd hij h02
              | exact absurd hji h02)
    rwa [show flipL [0, 1, 2, 3] 2 (fun i => i == 0) = [2, 1, 2, 3] by decide] at this

open FCT.Bulk in
/-- The patterns a closed set of length-4 ring vectors holds, when it has a vector with
`v0 ≠ v2` and one with `v1 ≠ v3`: `0123` with `0102` or `0121`, or both of `0102`, `0121`. -/
theorem pat4 {Λ : List ℕ → Prop} (hK : KClosed Λ) (hP : PermClosed Λ)
    (hR : ∀ v, Λ v → RingVec 3 v) (ha : ∃ v, Λ v ∧ get v 0 ≠ get v 2)
    (hb : ∃ v, Λ v ∧ get v 1 ≠ get v 3) :
    (Λ [0, 1, 2, 3] ∧ (Λ [0, 1, 0, 2] ∨ Λ [0, 1, 2, 1])) ∨ (Λ [0, 1, 0, 2] ∧ Λ [0, 1, 2, 1]) := by
  have c3 : Λ [0, 1, 2, 3] → Λ [0, 1, 0, 2] ∨ Λ [0, 1, 2, 1] := by
    intro h
    rcases kclosed_I3 hK h with h' | h'
    · left; simpa [canon4, Dred.get] using canon4_mem hP hR h'
    · right; simpa [canon4, Dred.get] using canon4_mem hP hR h'
  obtain ⟨v, hv, hv02⟩ := ha
  obtain ⟨w, hw, hw13⟩ := hb
  have cv := canon4_mem hP hR hv
  have cw := canon4_mem hP hR hw
  rw [decide_eq_false hv02] at cv
  rw [decide_eq_false hw13] at cw
  by_cases hD : Λ [0, 1, 2, 3]
  · exact Or.inl ⟨hD, c3 hD⟩
  · cases h1 : decide (get v 1 = get v 3) <;> cases h2 : decide (get w 0 = get w 2) <;>
      simp only [h1, h2, canon4] at cv cw
    · exact absurd cv hD
    · exact absurd cv hD
    · exact absurd cw hD
    · exact Or.inr ⟨cw, cv⟩

open FCT.Bulk in
/-- Two closed sets of length-4 ring vectors meet, once each has a vector with `v0 ≠ v2` and
one with `v1 ≠ v3`. -/
theorem meet4 {Λ1 Λ2 : List ℕ → Prop} (hK1 : KClosed Λ1) (hP1 : PermClosed Λ1)
    (hR1 : ∀ v, Λ1 v → RingVec 3 v) (hK2 : KClosed Λ2) (hP2 : PermClosed Λ2)
    (hR2 : ∀ v, Λ2 v → RingVec 3 v)
    (h1a : ∃ v, Λ1 v ∧ get v 0 ≠ get v 2) (h1b : ∃ v, Λ1 v ∧ get v 1 ≠ get v 3)
    (h2a : ∃ v, Λ2 v ∧ get v 0 ≠ get v 2) (h2b : ∃ v, Λ2 v ∧ get v 1 ≠ get v 3) :
    ∃ v, Λ1 v ∧ Λ2 v := by
  rcases pat4 hK1 hP1 hR1 h1a h1b with ⟨d1, e1 | e1⟩ | ⟨e1, f1⟩ <;>
  rcases pat4 hK2 hP2 hR2 h2a h2b with ⟨d2, e2 | e2⟩ | ⟨e2, f2⟩ <;>
  first | exact ⟨_, d1, d2⟩ | exact ⟨_, e1, e2⟩ | exact ⟨_, e1, f2⟩ | exact ⟨_, f1, e2⟩ | exact ⟨_, f1, f2⟩

end FCT
