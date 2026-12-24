module

public import FCT.Rules
public import FCT.Charge

@[expose] public section

/-!
# From the charge of a face to the charge of its hub word

Letters of the standard hub atlas rotate with the hub dart (`letter_rot`). The rule transfers
`out` sum to zero over all darts, and the charge of a face of degree `n` is at most the word charge
computed from outlet patterns (`hub_le_word`).
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function FCT.Dred

universe u

variable {D : Type u} [Finite D] {G : Map D}

theorem get_stdA_par {n p : ℕ} (hp : p < 1 + 5 * n) : get (stdA n).par p = stdPar n p := by
  simp [stdA, Dred.get, List.getD_eq_getElem?_getD, hp]

theorem get_stdA_poff {n p : ℕ} (hp : p < 1 + 5 * n) : zget (stdA n).poff p = stdOff n p := by
  simp [stdA, zget, List.getD_eq_getElem?_getD, hp]

theorem door_spoke {n i : ℕ} (hi : i < n) (y : D) :
    door G y (stdA n) (1 + i) = G.e ((G.f ^ (i : ℤ)) y) := by
  have hp : 1 + i < 1 + 5 * n := by omega
  have h1 : get (stdA n).par (1 + i) = 0 := by
    rw [get_stdA_par hp]; simp [stdPar]; omega
  have h2 : zget (stdA n).poff (1 + i) = i := by
    rw [get_stdA_poff hp]; simp [stdOff]; omega
  rw [show 1 + i = i + 1 by omega, door_succ G y (stdA n) (by rw [show i + 1 = 1 + i by omega, h1]; omega)]
  rw [show i + 1 = 1 + i by omega, h1, h2]; simp [door]

theorem door_hat {n i : ℕ} (hi : i < n) (y : D) :
    door G y (stdA n) (1 + n + i) = G.e ((G.f ^ (2 : ℤ)) (door G y (stdA n) (1 + (i + 1) % n))) := by
  have hp : 1 + n + i < 1 + 5 * n := by omega
  have h1 : get (stdA n).par (1 + n + i) = 1 + (i + 1) % n := by
    rw [get_stdA_par hp]; simp only [stdPar]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 2; omega
  have h2 : zget (stdA n).poff (1 + n + i) = 2 := by
    rw [get_stdA_poff hp]; simp only [stdOff]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hlt : get (stdA n).par (1 + n + i) < 1 + n + i := by
    rw [h1]; have := Nat.mod_lt (i + 1) (show 0 < n by omega); omega
  obtain ⟨q, hq⟩ : ∃ q, 1 + n + i = q + 1 := ⟨n + i, by omega⟩
  rw [hq] at hlt ⊢; rw [door_succ G y (stdA n) hlt, ← hq, h1, h2]

theorem door_fan {n i jj : ℕ} (hi : i < n) (hj : jj < 3) (y : D) :
    door G y (stdA n) (1 + 2 * n + 3 * i + jj) =
      G.e ((G.f ^ ((3 + jj : ℕ) : ℤ)) (door G y (stdA n) (1 + i))) := by
  have hp : 1 + 2 * n + 3 * i + jj < 1 + 5 * n := by omega
  have e1 : (1 + 2 * n + 3 * i + jj - 1 - 2 * n) = 3 * i + jj := by omega
  have h1 : get (stdA n).par (1 + 2 * n + 3 * i + jj) = 1 + i := by
    rw [get_stdA_par hp]; simp only [stdPar]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), e1]; congr 1; omega
  have h2 : zget (stdA n).poff (1 + 2 * n + 3 * i + jj) = ((3 + jj : ℕ) : ℤ) := by
    rw [get_stdA_poff hp]; simp only [stdOff]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), e1]
    have : (3 * i + jj) % 3 = jj := by omega
    rw [this]; push_cast; ring
  have hlt : get (stdA n).par (1 + 2 * n + 3 * i + jj) < 1 + 2 * n + 3 * i + jj := by rw [h1]; omega
  obtain ⟨q, hq⟩ : ∃ q, 1 + 2 * n + 3 * i + jj = q + 1 := ⟨2 * n + 3 * i + jj, by omega⟩
  rw [hq] at hlt ⊢; rw [door_succ G y (stdA n) hlt, ← hq, h1, h2]

theorem zpow_mod_per {z : D} {n : ℕ} (hn : minimalPeriod G.f z = n) (k : ℤ) :
    (G.f ^ (k % (n : ℤ))) z = (G.f ^ k) z := by
  have h := MulAction.zpow_smul_mod_minimalPeriod (a := G.f) (b := z) k
  have e : minimalPeriod (fun x => G.f • x) z = n := hn
  rw [e] at h; exact h

/-- Rotating the hub dart by `j` renames the standard positions. -/
def rotP (n j p : ℕ) : ℕ :=
  if p = 0 then 0 else if p ≤ n then 1 + (p - 1 + j) % n
  else if p ≤ 2 * n then 1 + n + (p - 1 - n + j) % n
  else 1 + 2 * n + 3 * (((p - 1 - 2 * n) / 3 + j) % n) + (p - 1 - 2 * n) % 3

theorem iter_zpow (y : D) (j : ℕ) : (G.f^[j]) y = (G.f ^ (j : ℤ)) y := by
  rw [zpow_natCast, ← Perm.iterate_eq_pow]

theorem spoke_rot {z : D} {n : ℕ} (hn : minimalPeriod G.f z = n) (hpos : 0 < n) {i : ℕ} (hi : i < n)
    (j : ℕ) : door G ((G.f^[j]) z) (stdA n) (1 + i) = door G z (stdA n) (1 + (i + j) % n) := by
  rw [door_spoke hi, door_spoke (Nat.mod_lt _ hpos), iter_zpow]
  congr 1
  rw [← Perm.mul_apply, ← zpow_add, ← zpow_mod_per hn]
  congr 2

theorem letter_rot {z : D} {n : ℕ} (hn : minimalPeriod G.f z = n) (hpos : 0 < n) (j : ℕ)
    {p : ℕ} (hp : p < 1 + 5 * n) :
    letter G ((G.f^[j]) z) (stdA n) p = letter G z (stdA n) (rotP n j p) := by
  unfold rotP
  by_cases h0 : p = 0
  · subst h0; simp only [letter, door, ite_true]
    have hz : z ∈ periodicPts G.f :=
      mk_mem_periodicPts (n := n) hpos (by rw [← hn]; exact isPeriodicPt_minimalPeriod _ _)
    rw [minimalPeriod_apply_iterate hz]
  rw [ite_eq_right h0]
  by_cases h1 : p ≤ n
  · rw [ite_eq_left h1]
    obtain ⟨i, rfl⟩ : ∃ i, p = 1 + i := ⟨p - 1, by omega⟩
    unfold letter; rw [spoke_rot hn hpos (by omega) j, show 1 + i - 1 + j = i + j by omega]
  rw [ite_eq_right h1]
  by_cases h2 : p ≤ 2 * n
  · rw [ite_eq_left h2]
    obtain ⟨i, rfl⟩ : ∃ i, p = 1 + n + i := ⟨p - 1 - n, by omega⟩
    have hi : i < n := by omega
    unfold letter
    rw [door_hat hi, door_hat (Nat.mod_lt _ hpos), spoke_rot hn hpos (Nat.mod_lt _ hpos)]
    have : (1 + n + i - 1 - n + j) = i + j := by omega
    rw [this]
    congr 6
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  rw [ite_eq_right h2]
  obtain ⟨i, jj, hj, rfl⟩ : ∃ i jj, jj < 3 ∧ p = 1 + 2 * n + 3 * i + jj :=
    ⟨(p - 1 - 2 * n) / 3, (p - 1 - 2 * n) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hi : i < n := by omega
  have e1 : (1 + 2 * n + 3 * i + jj - 1 - 2 * n) = 3 * i + jj := by omega
  rw [e1, show (3 * i + jj) / 3 = i by omega, show (3 * i + jj) % 3 = jj by omega]
  unfold letter
  rw [door_fan hi hj, door_fan (Nat.mod_lt _ hpos) hj, spoke_rot hn hpos hi]

open Classical in
/-- Transfer through the dart `y`: rules received across `y` minus rules sent across `y`. -/
noncomputable def out (G : Map D) (rules : List Rule) (y : D) : ℤ :=
  ∑ k : Fin rules.length, ((if ruleFits G rules[k] (G.e y) then 1 else 0) -
    (if ruleFits G rules[k] y then 1 else 0))

open Classical in
theorem sum_out [Fintype D] (rules : List Rule) : ∑ y, out G rules y = 0 := by
  unfold out
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp G.e (fun y => if ruleFits G rules[k] y then (1 : ℤ) else 0)

abbrev Cons := List (ℕ × ℕ × ℕ)

def patB (O : Cons) (w : ℕ → ℕ) : Bool := O.all (fun o => inR (w o.1) o)

def optB (o : Option Cons) (w : ℕ → ℕ) : ℤ := match o with
  | none => 0
  | some O => if patB O w then 1 else 0

/-- The charge of a hub word: outlets `(oA, oB)` per rule (received, sent), all rotations. -/
def wordCharge (n : ℕ) (tab : List (Option Cons × Option Cons)) (w : ℕ → ℕ) : ℤ :=
  10 * (6 - (n : ℤ)) + ∑ j ∈ Finset.range n, ∑ k : Fin tab.length,
    (optB tab[k].1 (fun p => w (rotP n j p)) - optB tab[k].2 (fun p => w (rotP n j p)))

def ValidA (D : Type u) [Finite D] (n : ℕ) (R : Rule) (oA : Option Cons) : Prop :=
  ∀ (G : Map D), G.Plain → G.Cubic → ∀ w, minimalPeriod G.f (G.e w) = n → ruleFits G R w →
    match oA with
    | none => False
    | some O => ∀ o ∈ O, InRange (letter G (G.e w) (stdA n) o.1) o

def ValidB (D : Type u) [Finite D] (n : ℕ) (R : Rule) (oB : Option Cons) : Prop :=
  match oB with
  | none => True
  | some O => ∀ (G : Map D), G.Plain → G.Cubic → ∀ z, minimalPeriod G.f z = n →
      (∀ o ∈ O, InRange (letter G z (stdA n) o.1) o) → ruleFits G R z

def posOK (n : ℕ) (tab : List (Option Cons × Option Cons)) : Bool :=
  tab.all (fun t => (match t.1 with | none => true | some O => O.all (fun o => decide (o.1 < 1 + 5 * n))) &&
    (match t.2 with | none => true | some O => O.all (fun o => decide (o.1 < 1 + 5 * n))))

/-- Exclusion certificate: the rule's receiver range excludes degree `n`. -/
def exA (n : ℕ) (R : Rule) : Bool :=
  decide (1 < R.A.par.length) && get R.A.par 1 == 0 && zget R.A.poff 1 == 0 &&
    R.cons.any (fun c => c.1 == 1 && !inR (cap n) c)

theorem exA_sound {n : ℕ} {R : Rule} (h : exA n R = true) {w : D}
    (hn : minimalPeriod G.f (G.e w) = n) : ¬ ruleFits G R w := by
  simp only [exA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨_, hpar1⟩, hoff1⟩, c, hcR, hc1, hcn⟩ := h
  intro hR
  have h1 : door G w R.A 1 = G.e w := by
    rw [door_succ G w R.A (by rw [hpar1]; omega), hpar1, hoff1]; simp [door]
  have := hR c hcR
  rw [hc1, letter, h1, hn] at this
  simp [inR, InRange] at hcn this
  omega

theorem validA_none {n : ℕ} {R : Rule} (h : exA n R = true) : ValidA D n R none :=
  fun _ _ _ _ hn hR => exA_sound h hn hR

/-- Validity of a whole outlet table, rule by rule. -/
def AllValid (D : Type u) [Finite D] (n : ℕ) : List Rule → List (Option Cons × Option Cons) → Prop
  | [], [] => True
  | R :: rs, t :: ts => (ValidA D n R t.1 ∧ ValidB D n R t.2) ∧ AllValid D n rs ts
  | _, _ => False

theorem allValid_len {n : ℕ} : ∀ {rs : List Rule} {ts : List (Option Cons × Option Cons)},
    AllValid D n rs ts → ts.length = rs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.length_cons]; rw [allValid_len h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem allValid_get {n : ℕ} : ∀ {rs : List Rule} {ts : List (Option Cons × Option Cons)},
    AllValid D n rs ts → ∀ k (h1 : k < rs.length) (h2 : k < ts.length),
      ValidA D n rs[k] ts[k].1 ∧ ValidB D n rs[k] ts[k].2
  | [], [], _, k, h1, _ => by simp at h1
  | _ :: _, _ :: _, h, 0, _, _ => h.1
  | _ :: _, _ :: _, h, k + 1, h1, h2 => by
      simp only [List.getElem_cons_succ]
      exact allValid_get h.2 k (by simp at h1; omega) (by simp at h2; omega)
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem patB_iff {O : Cons} {w : ℕ → ℕ} : patB O w = true ↔ ∀ o ∈ O, InRange (w o.1) o := by
  simp [patB, inR, InRange]

open Classical in
theorem hub_le_word [Fintype D] {rules : List Rule} {n : ℕ} {tab : List (Option Cons × Option Cons)}
    (hlen : tab.length = rules.length) (hpos : posOK n tab = true)
    (hval : ∀ k (h1 : k < rules.length) (h2 : k < tab.length), ValidA D n rules[k] tab[k].1 ∧
      ValidB D n rules[k] tab[k].2)
    (hp : G.Plain) (hc : G.Cubic) {z : D} (hn : minimalPeriod G.f z = n) (hn0 : 0 < n) :
    hubCharge G (out G rules) z ≤ wordCharge n tab (fun p => letter G z (stdA n) p) := by
  unfold hubCharge wordCharge
  rw [hn]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j hj
  unfold out
  rw [← Equiv.sum_comp (finCongr hlen)]
  apply Finset.sum_le_sum
  intro k _
  have hk1 : k.1 < rules.length := hlen ▸ k.2
  show (if ruleFits G rules[k.1] (G.e ((G.f^[j]) z)) then (1:ℤ) else 0) -
      (if ruleFits G rules[k.1] ((G.f^[j]) z) then 1 else 0) ≤
    optB tab[k].1 (fun p => letter G z (stdA n) (rotP n j p)) -
      optB tab[k].2 (fun p => letter G z (stdA n) (rotP n j p))
  obtain ⟨hA, hB⟩ := hval k.1 hk1 k.2
  have hposk : (match tab[k].1 with | none => true | some O => O.all (fun o => decide (o.1 < 1 + 5 * n))) = true ∧
      (match tab[k].2 with | none => true | some O => O.all (fun o => decide (o.1 < 1 + 5 * n))) = true := by
    simp only [posOK, List.all_eq_true, Bool.and_eq_true] at hpos
    exact hpos _ (List.getElem_mem _)
  set y := (G.f^[j]) z
  have hy : minimalPeriod G.f y = n := by rw [per_iter]; exact hn
  have hrot : ∀ q, q < 1 + 5 * n → letter G y (stdA n) q = letter G z (stdA n) (rotP n j q) :=
    fun q hq => letter_rot hn hn0 j hq
  apply sub_le_sub
  · -- received
    by_cases hf : ruleFits G rules[k.1] (G.e y)
    · rw [ite_eq_left hf]
      have hey : G.e (G.e y) = y := (hp y).1
      have := hA G hp hc (G.e y) (by rw [hey]; exact hy) hf
      revert this hposk
      rcases tab[k].1 with _ | O
      · intro _ h; exact h.elim
      · intro hposk h
        simp only [optB]
        rw [ite_eq_left]
        rw [patB_iff]
        intro o ho
        have h1 := h o ho
        rw [hey] at h1
        have hq : o.1 < 1 + 5 * n := by
          simp only [List.all_eq_true, decide_eq_true_eq] at hposk; exact hposk.1 o ho
        rw [hrot _ hq] at h1; exact h1
    · rw [ite_eq_right hf]
      rcases tab[k].1 with _ | O
      · simp [optB]
      · simp only [optB]; split_ifs <;> norm_num
  · -- sent
    revert hB hposk
    rcases tab[k].2 with _ | O
    · intro _ _; simp only [optB]; split_ifs <;> norm_num
    · intro hB hposk
      simp only [optB]
      split_ifs with h1 h2
      · exact le_refl _
      · exfalso; apply h2
        apply hB G hp hc y hy
        intro o ho
        rw [patB_iff] at h1
        have hq : o.1 < 1 + 5 * n := by
          simp only [List.all_eq_true, decide_eq_true_eq] at hposk; exact hposk.2 o ho
        rw [hrot _ hq]; exact h1 o ho
      · norm_num
      · exact le_refl _

end FCT.Map
