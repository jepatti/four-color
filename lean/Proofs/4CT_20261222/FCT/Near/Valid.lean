module

public import FCT.Near.Dev
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The structural facts of a configuration, checked fast

`validP C` implies `C.valid`. It reads the tables as packed numbers, and leaves out what follows from the rest: a cut dart is
found from its face, and different ring faces have different cut darts.
-/
namespace FCT.Near
open FCT.Dred

/-! ### The packed tables are the tables -/

theorem rd_pk : ∀ {l : List ℕ}, (∀ a ∈ l, a < 256) → ∀ y, rd (pk l) y = get l y := by
  have hr : ∀ T y, rd T y = T / 2 ^ (8 * y) % 256 := fun T y => by
    show (T >>> (8 * y)) &&& (2 ^ 8 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  intro l
  induction l with
  | nil => intro _ y; rw [hr]; simp [pk, Dred.get]
  | cons a l ih =>
    intro h y
    have ha := h a (by simp)
    rw [hr]
    show (a + 256 * pk l) / 2 ^ (8 * y) % 256 = _
    cases y with
    | zero => simp [Dred.get]; omega
    | succ y =>
      have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) y
      rw [hr] at this
      rw [show 8 * (y + 1) = 8 + 8 * y by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul,
        show (a + 256 * pk l) / 2 ^ 8 = pk l by omega, this]
      simp [Dred.get]

/-! ### The checks, for tables given as functions -/

section
variable (n ni e F R : ℕ → ℕ)

/-- the walk along a face to its cut dart -/
def walkF : ℕ → ℕ → ℕ
  | 0, z => z
  | f + 1, z => bif Nat.beq (e z) z then z else walkF f (ni (e z))

/-- the facts at one dart -/
def dartF (m k nF y : ℕ) : Bool :=
  Nat.blt (n y) m && Nat.blt (ni y) m && Nat.beq (n (ni y)) y && Nat.beq (ni (n y)) y && Nat.blt (e y) m &&
  Nat.beq (e (e y)) y && Nat.blt (F y) nF &&
  bif Nat.beq (e y) y then Nat.blt (F y) k && Nat.beq (R (F y)) y else Nat.beq (F (ni (e y))) (F y)

/-- the facts at one ring face, and the next one -/
def ringF (m i j : ℕ) : Bool :=
  Nat.blt (R i) m && Nat.beq (e (R i)) (R i) && Nat.beq (F (R i)) i && Nat.beq (walkF ni e m (ni (R j))) (R i)

def validF (m k nF : ℕ) : Bool :=
  Nat.ble k nF && Nat.blt 0 k && (List.range m).all (dartF n ni e F R m k nF) &&
  (List.range k).all (fun i => ringF ni e F R m i (Nat.mod (Nat.succ i) k)) && (List.range m).any (fun y => !Nat.beq (e y) y)
end

def validP (C : Conf) : Bool :=
  C.nL.all (fun a => Nat.blt a 256) && C.niL.all (fun a => Nat.blt a 256) && C.eL.all (fun a => Nat.blt a 256) &&
  C.faceL.all (fun a => Nat.blt a 256) && C.ringL.all (fun a => Nat.blt a 256) &&
  validF (rd (pk C.nL)) (rd (pk C.niL)) (rd (pk C.eL)) (rd (pk C.faceL)) (rd (pk C.ringL)) C.m C.ringL.length C.nF

theorem inner_eq (C : Conf) (y : ℕ) : C.inner y = !Nat.beq (get C.eL y) y := by
  rw [Bool.eq_iff_iff]; simp [Conf.inner, Conf.eC, ← Bool.not_eq_true]

theorem walkF_eq (C : Conf) : ∀ f z, walkF (get C.niL) (get C.eL) f z = C.walk f z
  | 0, _ => rfl
  | f + 1, z => by
    rw [walkF, Conf.walk, walkF_eq C f]
    rw [inner_eq]; cases h : Nat.beq (get C.eL z) z <;> simp [Conf.fC, Conf.ni, Conf.eC]

theorem valid_of_validP {C : Conf} (h : validP C = true) : C.valid = true := by
  simp only [validP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h⟩ := h
  rw [funext (rd_pk h1), funext (rd_pk h2), funext (rd_pk h3), funext (rd_pk h4), funext (rd_pk h5)] at h
  simp only [validF, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, y0, hy0, a5⟩ := h
  have hin : ∀ y, C.inner y = !Nat.beq (get C.eL y) y := inner_eq C
  have hR : ∀ i < C.k, C.ring i < C.m ∧ C.inner (C.ring i) = false ∧ C.face (C.ring i) = i ∧
      C.walk C.m (C.ni (C.ring ((i + 1) % C.k))) = C.ring i := fun i hi => by
    have := a4 i hi
    simp only [ringF, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, walkF_eq] at this
    obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := this
    exact ⟨b1, by rw [hin, Bool.not_eq_false']; exact Nat.beq_eq.mpr b2, b3, b4⟩
  simp only [Conf.valid, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨fun y hy => ?_, a1⟩, a2⟩, fun i hi => ?_⟩, fun i hi j hj => ?_⟩, y0, hy0, by rw [hin]; exact a5⟩
  · have := a3 y hy
    simp only [dartF, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩ := this
    refine ⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, ?_⟩, b7⟩, ?_⟩
    · rw [hin]
      cases he : Nat.beq (get C.eL y) y
      · rw [he] at b8; simp only [Bool.not_false, Bool.not_true, Bool.false_or, beq_iff_eq]; exact Nat.beq_eq.mp b8
      · rfl
    · rw [hin]
      cases he : Nat.beq (get C.eL y) y
      · rfl
      · rw [he] at b8
        simp only [Bool.cond_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at b8
        simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, beq_iff_eq]
        exact ⟨_, b8.1, b8.2⟩
  · obtain ⟨c1, c2, c3, c4⟩ := hR i hi
    exact ⟨⟨⟨c1, by rw [c2]; rfl⟩, c3⟩, c4⟩
  · by_cases hij : C.ring i = C.ring j
    · have := (hR i hi).2.2.1; rw [hij, (hR j hj).2.2.1] at this
      simp [this]
    · simp [hij]

/-- the pairs of faces that share an edge -/
def pairsF (e F : ℕ → ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | y :: l => bif Nat.beq (e y) y then pairsF e F l else (Nat.min (F y) (F (e y)), Nat.max (F y) (F (e y))) :: pairsF e F l

def pairsP (C : Conf) : List (ℕ × ℕ) := pairsF (rd (pk C.eL)) (rd (pk C.faceL)) (List.range C.m)

theorem pairs_eq {C : Conf} (h : validP C = true) : C.pairs = pairsP C := by
  simp only [validP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, -⟩, -⟩ := h
  rw [pairsP, funext (rd_pk h3), funext (rd_pk h4), Conf.pairs]
  induction List.range C.m with
  | nil => rfl
  | cons y l ih =>
    rw [pairsF, List.filter_cons, inner_eq]
    cases Nat.beq (get C.eL y) y
    · simp only [Bool.not_false, ite_true, List.map_cons, ih, Bool.cond_false]; rfl
    · simpa using ih

end FCT.Near
