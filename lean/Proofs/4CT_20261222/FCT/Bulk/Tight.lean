module

public import FCT.Bulk.Planes
public import FCT.Bulk.GluePend

@[expose] public section

/-!
# Gluing with short numbers

While the last slots are unused, a set of words is a number of `3 ^ w` bits with `w` smaller than the number `W` of slots, and the
masks can be as short. `runT`, `swapsT`, `pendsT` are `run`, `swaps`, `pends` with a width for every step; a width that is too small
is not used, so that the results always agree.
-/
namespace FCT.Bulk.Glue

/-- may `w` slots stand for all `W` slots when `S` is changed in the slots `p` and `q`? -/
def fits (W w p q S : ℕ) : Bool :=
  Nat.ble W 40 && (Nat.ble w W && (Nat.blt p w && (Nat.blt q w && Nat.blt S (Nat.pow 2 (Nat.pow 3 w)))))

def width (W w p q S : ℕ) : ℕ := bif fits W w p q S then w else W

theorem land_plane {W w q c S : ℕ} (hW : W ≤ 40) (hw : w ≤ W) (hq : q < w) (hc : c < 3) (hS : S < 2 ^ 3 ^ w) :
    Nat.land S (plane w q c) = Nat.land S (plane W q c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (S &&& _).testBit i = (S &&& _).testBit i
  rw [Nat.testBit_land, Nat.testBit_land, testBit_plane (by omega) hq hc, testBit_plane hW (by omega) hc]
  rcases Nat.lt_or_ge i (3 ^ w) with h | h
  · have : i < 3 ^ W := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hw)
    simp [h, this]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) h))]; rfl

theorem land_lt {S T m : ℕ} (h : S < 2 ^ m) : Nat.land S T < 2 ^ m := lt_of_le_of_lt Nat.and_le_left h

theorem gmv_eq {W w p a q b a' b' S : ℕ} (hW : W ≤ 40) (hw : w ≤ W) (hp : p < w) (hq : q < w) (ha : a < 3) (hb : b < 3)
    (hS : S < 2 ^ 3 ^ w) : gmv w p a q b a' b' S = gmv W p a q b a' b' S := by
  unfold gmv
  rw [land_plane hW hw hp ha hS, land_plane hW hw hq hb (land_lt hS)]

theorem width_cases (W w p q S : ℕ) (P : ℕ → Prop) (h0 : P W)
    (h1 : W ≤ 40 → w ≤ W → p < w → q < w → S < 2 ^ 3 ^ w → P w) : P (width W w p q S) := by
  unfold width
  cases h : fits W w p q S with
  | false => exact h0
  | true =>
    simp only [fits, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    exact h1 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem stepY_w (W w p q S : ℕ) : stepY (width W w p q S) p q S = stepY W p q S :=
  width_cases W w p q S (fun v => stepY v p q S = stepY W p q S) rfl fun hW hw hp hq hS => by
    simp only [stepY, pairs, List.foldl]
    repeat rw [gmv_eq hW hw hp hq (by decide) (by decide) hS]

theorem stepH_w (W w p q S : ℕ) : stepH (width W w p q S) p q S = stepH W p q S :=
  width_cases W w p q S (fun v => stepH v p q S = stepH W p q S) rfl fun hW hw hp hq hS => by
    simp only [stepH, pairs, List.foldl]
    repeat rw [gmv_eq hW hw hp hq (by decide) (by decide) hS]

theorem stepX_w (W w p q S : ℕ) : stepX (width W w p q S) p q S = stepX W p q S :=
  width_cases W w p q S (fun v => stepX v p q S = stepX W p q S) rfl fun hW hw hp hq hS => by
    simp only [stepX, corners, List.foldl]
    repeat rw [gmv_eq hW hw hp hq (by decide) (by decide) hS]

theorem swapS_w (W w p q S : ℕ) : swapS (width W w p q S) p q S = swapS W p q S :=
  width_cases W w p q S (fun v => swapS v p q S = swapS W p q S) rfl fun hW hw hp hq hS => by
    simp only [swapS, codes9, List.foldl]
    repeat rw [gmv_eq hW hw hp hq (by decide) (by decide) hS]

theorem stepP_w (W w p q S : ℕ) : stepP (width W w p q S) p q S = stepP W p q S :=
  width_cases W w p q S (fun v => stepP v p q S = stepP W p q S) rfl fun hW hw hp hq hS => by
    simp only [stepP, List.foldl]
    repeat rw [gmv_eq hW hw hp hq (by decide) (by decide) hS]

/-- `run` with widths -/
def runT (W : ℕ) : List ℕ → List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | w :: ws, (t, p, q) :: L, S => runT W ws L (match t with
    | 0 => stepY (width W w p q S) p q S
    | 1 => stepH (width W w p q S) p q S
    | _ => stepX (width W w p q S) p q S)
  | _, L, S => run W L S

theorem runT_eq (W : ℕ) : ∀ (ws : List ℕ) (L : List (ℕ × ℕ × ℕ)) (S : ℕ), runT W ws L S = run W L S
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | w :: ws, (0, p, q) :: L, S => by rw [runT, runT_eq W ws L, run]; simp only [stepY_w]
  | w :: ws, (1, p, q) :: L, S => by rw [runT, runT_eq W ws L, run]; simp only [stepH_w]
  | w :: ws, (t + 2, p, q) :: L, S => by rw [runT, runT_eq W ws L, run] <;> simp [stepX_w]

/-- `swaps` with widths -/
def swapsT (W : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → ℕ
  | w :: ws, (p, q) :: L, S => swapsT W ws L (swapS (width W w p q S) p q S)
  | _, L, S => swaps W L S

theorem swapsT_eq (W : ℕ) : ∀ (ws : List ℕ) (L : List (ℕ × ℕ)) (S : ℕ), swapsT W ws L S = swaps W L S
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | w :: ws, (p, q) :: L, S => by rw [swapsT, swapsT_eq W ws L, swaps, swapS_w]

/-- `pends` with widths -/
def pendsT (W : ℕ) : List ℕ → List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | w :: ws, (p, q, _, _) :: L, S => pendsT W ws L (stepP (width W w p q S) p q S)
  | _, L, S => pends W L S

theorem pendsT_eq (W : ℕ) : ∀ (ws : List ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) (S : ℕ), pendsT W ws L S = pends W L S
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | w :: ws, (p, q, _, _) :: L, S => by rw [pendsT, pendsT_eq W ws L, pends, stepP_w]

theorem init_all : (List.range 14).all (fun i => Nat.beq (init (i + 3)) (init 3)) = true := by decide +kernel

theorem init_tri {W : ℕ} (h : (Nat.ble 3 W && Nat.ble W 16) = true) : init W = init 3 := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have := List.all_eq_true.mp init_all (W - 3) (List.mem_range.mpr (by omega))
  rw [show W - 3 + 3 = W by omega] at this
  exact Nat.eq_of_beq_eq_true this
end FCT.Bulk.Glue
