module

public import FCT.Near.Valid
public import FCT.MultiRed

@[expose] public section

/-!
# The side conditions of a contraction, checked fast

The checks `mcW` and `mc9F` of `FCT.MultiRed`, reading the tables of the configuration as packed numbers.
-/
namespace FCT.Near
open FCT.Dred

section
variable (m : ℕ) (ni e F : ℕ → ℕ)

def fpathF : ℕ → ℕ → ℕ → Bool
  | 0, y, z => Nat.beq y z
  | i + 1, y, z => bif Nat.beq y z then true else bif Nat.beq (e y) y then false else fpathF i (ni (e y)) z

def sameFF (y z : ℕ) : Bool :=
  bif Nat.beq (F y) (F z) then Nat.blt y m && (Nat.blt z m && (fpathF ni e m y z || fpathF ni e m z y)) else false

/-- are the faces of the darts `x` and `r` one face after the contraction? `rp` with labels `lab`: the faces that are merged -/
def sideF (rp : List (ℕ × ℕ)) (x r : ℕ) : Bool :=
  sameFF m ni e F r x || rp.any (fun a => sameFF m ni e F x a.1 && rp.any (fun b => sameFF m ni e F r b.1 && Nat.beq a.2 b.2))

def keptF (xs xs' : List ℕ) (x : ℕ) : Bool := xs.all (fun a => !Nat.beq a x) && xs'.all (fun a => !Nat.beq a x)

def pairF (fd : ℕ → ℕ) (l : ℕ) (xs xs' : List ℕ) (rp : List (ℕ × ℕ)) (w : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt w.1 l && (Nat.blt w.2.1 l && (Nat.blt w.2.2 m && (!Nat.beq (e w.2.2) w.2.2 && (keptF xs xs' w.2.2 && (keptF xs xs' (e w.2.2) &&
    (sideF m ni e F rp w.2.2 (fd w.1) && sideF m ni e F rp (e w.2.2) (fd w.2.1)))))))
end

/-- the darts `rp` with the labels of their faces -/
def labels (al be rp : List ℕ) (n : ℕ) : List (ℕ × ℕ) := (List.range rp.length).map (fun t => (get rp t, labC al be n t))

/-- `mcW`, fast; `L` is `labels al be rp` -/
def mcWP (C : Conf) (xs xs' : List ℕ) (L : List (ℕ × ℕ)) (fd : List ℕ) (W : List (ℕ × ℕ × ℕ)) : Bool :=
  W.all (pairF C.m (rd (pk C.niL)) (rd (pk C.eL)) (rd (pk C.faceL)) (get fd) fd.length xs xs' L)

/-- `mc9F`, fast -/
def mc9P (C : Conf) (L : List (ℕ × ℕ)) (mu fd : List ℕ) : Bool :=
  (List.range C.ringL.length).all (fun i => Nat.blt (get mu i) fd.length &&
    sideF C.m (rd (pk C.niL)) (rd (pk C.eL)) (rd (pk C.faceL)) L (rd (pk C.ringL) i) (get fd (get mu i)))

theorem beq_nat (a b : ℕ) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

theorem fpathF_eq (C : Conf) : ∀ i y z, fpathF (get C.niL) (get C.eL) i y z = C.fpath i y z
  | 0, y, z => by rw [fpathF, Conf.fpath, beq_nat]
  | i + 1, y, z => by
    rw [fpathF, Conf.fpath, fpathF_eq C i, inner_eq, ← beq_nat y z]
    cases Nat.beq y z <;> cases Nat.beq (get C.eL y) y <;> simp [Conf.fC, Conf.ni, Conf.eC]

theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp

theorem sameFF_eq (C : Conf) (y z : ℕ) : sameFF C.m (get C.niL) (get C.eL) (get C.faceL) y z = C.sameF y z := by
  rw [sameFF, Conf.sameF, fpathF_eq, fpathF_eq, blt_dec, blt_dec]
  change (bif Nat.beq (C.face y) (C.face z) then _ else _) = _
  cases Nat.beq (C.face y) (C.face z) <;> simp [Bool.and_assoc]

theorem sideF_eq (C : Conf) (al be rp : List ℕ) (n x r : ℕ) :
    sideF C.m (get C.niL) (get C.eL) (get C.faceL) (labels al be rp n) x r = C.sideD rp (labC al be n) x r := by
  simp only [sideF, Conf.sideD, labels, sameFF_eq, List.any_map, Function.comp_def, beq_nat]

theorem keptF_eq (C : Conf) (xs : List ℕ) (x : ℕ) : keptF xs (xs.map C.eC) x = C.kept xs x := by
  have h : ∀ l : List ℕ, l.all (fun a => !Nat.beq a x) = !l.contains x := fun l => by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨fun h hx => by have := h x hx; simp at this, fun h a ha => by
      rw [← Bool.not_eq_true]; intro h'; exact h (Nat.eq_of_beq_eq_true h' ▸ ha)⟩
  rw [keptF, Conf.kept, h, h]

/-- the byte bounds inside `validP` -/
theorem tables {C : Conf} (h : validP C = true) : rd (pk C.niL) = get C.niL ∧ rd (pk C.eL) = get C.eL ∧ rd (pk C.faceL) = get C.faceL ∧
    rd (pk C.ringL) = get C.ringL := by
  simp only [validP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩, -⟩ := h
  exact ⟨funext (rd_pk h2), funext (rd_pk h3), funext (rd_pk h4), funext (rd_pk h5)⟩

theorem mcW_of {C : Conf} (hv : validP C = true) {xs xs' rp al be fd : List ℕ} {L : List (ℕ × ℕ)} {W : List (ℕ × ℕ × ℕ)}
    (hx : xs.map C.eC = xs') (hL : labels al be rp xs.length = L) (h : mcWP C xs xs' L fd W = true) : C.mcW xs rp al be fd W = true := by
  subst hx; subst hL
  obtain ⟨h1, h2, h3, -⟩ := tables hv
  rw [mcWP, h1, h2, h3] at h
  rw [Conf.mcW, List.all_eq_true]
  intro w hw
  have := List.all_eq_true.mp h w hw
  simp only [pairF, sideF_eq, keptF_eq, ← inner_eq, Bool.and_eq_true, Nat.blt_eq] at this
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := this
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨a1, a2⟩, a3⟩, ⟨⟨⟨a4, a5⟩, a6⟩, a7⟩, a8⟩

theorem mc9F_of {C : Conf} (hv : validP C = true) {xs rp al be mu fd : List ℕ} {L : List (ℕ × ℕ)} 
    (hL : labels al be rp xs.length = L) (h : mc9P C L mu fd = true) : C.mc9F xs rp al be mu fd = true := by
  subst hL
  obtain ⟨h1, h2, h3, h4⟩ := tables hv
  rw [mc9P, h1, h2, h3, h4] at h
  simp only [sideF_eq, blt_dec] at h
  exact h
end FCT.Near
