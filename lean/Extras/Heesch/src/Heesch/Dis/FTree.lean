import Heesch.Dis.FUB
import Heesch.Dis.Canon
import Mathlib.Tactic.Linarith

/-!
# The case tree on fast patches (stage 5)

A certificate is a tree: `B w a5 a7 c5 c7` branches on the arity (5 or 7) of the face at the dart
reached by `w`, building each wheel with the listed deductions; `P` is a leaf where the final charge
of the root 5-face is `≤ 0` (`c5ub`); `R i w mir` a leaf where reducible configuration `i` fits;
`I w` a leaf whose patch is contradictory (witness `w`); `E k` a leaf whose patch is the table `k`
of a list of tables refuted elsewhere (so the tree can be split over modules).
-/

namespace FourColor.WinnMayer.Heesch.Dis.F

open FourColor FourColor.Hypermap FourColor.WinnMayer.Heesch FourColor.WinnMayer.Heesch.Dis

inductive FCert where
  | B (w : List L3) (a5 a7 : List FAct) (c5 c7 : FCert)
  | P
  | R (i : ℕ) (w : List L3) (mir : Bool)
  | I (w : Wit)
  | X
  | E (k : ℕ)
  | K
  deriving Repr

/-- Arity of the edge neighbour of the `k`-th dart of the root face, if the table knows it. -/
def nbA (t : FT) (k : ℕ) : Option ℕ := (walkD t 0 (List.replicate k .f ++ [.e])).bind (farOf t)

/-- The root is visibly not canonical: some rotation of its neighbour arities has a larger code. -/
def kOK (t : FT) : Bool :=
  match nbA t 0, nbA t 1, nbA t 2, nbA t 3, nbA t 4 with
  | some a, some b, some c, some d, some e =>
    (List.range 5).any fun j => codeL [a, b, c, d, e] < codeL ([a, b, c, d, e].rotate j)
  | _, _, _, _, _ => false

def checkF (ext : List FT) : FCert → FT → Bool
  | .P, t => match c5ub t 0 with
    | some v => decide (v ≤ 0)
    | none => false
  | .R i w mir, t => decide (i < 19) && match walkD t 0 w with
    | some d => fitP t d mir (quizAt i)
    | none => false
  | .I w, t => wit t w
  | .B w a5 a7 c5 c7, t => match walkD t 0 w with
    | some d =>
      (match fclose t d 5 a5 with
        | some t' => checkF ext c5 t'
        | none => true) &&
      (match fclose t d 7 a7 with
        | some t' => checkF ext c7 t'
        | none => true)
    | none => false
  | .X, _ => false
  | .E k, t => ext[k]? == some t
  | .K, t => kOK t

def checkFRoot (ext : List FT) (a0 : List FAct) (c : FCert) : Bool :=
  match fclose finit 0 5 a0 with
  | some t => checkF ext c t
  | none => false

section
variable {D : Type} [Finite D] {G : Hypermap D}

theorem nbA_sound (hp : G.Plain) {x0 : D} {t : FT} {φ : ℕ → D} (h : FInv G x0 t φ) {k a : ℕ}
    (hs : nbA t k = some a) : G.arity (G.edge (G.face^[k] x0)) = a := by
  obtain ⟨z, hz, ha⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨hw, hzn⟩ := walkD_sound hp h h.pos hz
  rw [permW_append, permW_face, h.root] at hw
  have := farOf_sound h hzn ha
  rw [← hw] at this
  exact this

theorem kOK_false (hp : G.Plain) {x0 : D} {t : FT} {φ : ℕ → D} (h : FInv G x0 t φ)
    (hcan : ∀ j < 5, codeL ((nbrs G x0).rotate j) ≤ codeL (nbrs G x0)) : kOK t = false := by
  unfold kOK
  split
  · rename_i a b c d e ha hb hc hd he
    have hl : nbrs G x0 = [a, b, c, d, e] := by
      rw [← nbA_sound hp h ha, ← nbA_sound hp h hb, ← nbA_sound hp h hc, ← nbA_sound hp h hd,
        ← nbA_sound hp h he]
      rfl
    rw [hl] at hcan
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨j, hj, hlt⟩ := List.any_eq_true.mp hany
    have := hcan j (List.mem_range.mp hj)
    have := of_decide_eq_true hlt
    omega
  · rfl

theorem checkF_sound (hmin : G.MinimalCounterExample) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {x0 : D} (h5 : G.arity x0 = 5) (hpos : 0 < c5 G x0)
    (hcan : ∀ j < 5, codeL ((nbrs G x0).rotate j) ≤ codeL (nbrs G x0)) (ext : List FT)
    (hext : ∀ T ∈ ext, ∀ φ, FInv G x0 T φ → False) :
    ∀ (c : FCert) (t : FT) (φ : ℕ → D), FInv G x0 t φ → checkF ext c t = true → False := by
  have hp := hmin.plain
  have hc := hmin.cubic
  intro c
  induction c with
  | P =>
    intro t φ h hc'
    simp only [checkF] at hc'
    split at hc'
    · rename_i v hv
      have h0 : φ 0 = x0 := h.root
      have := c5ub_sound hp h h57 h.pos (by rw [h0]; exact h5) hv
      rw [h0] at this
      have := of_decide_eq_true hc'
      linarith
    · cases hc'
  | R i w mir =>
    intro t φ h hc'
    simp only [checkF, Bool.and_eq_true, decide_eq_true_eq] at hc'
    obtain ⟨hi, hc'⟩ := hc'
    split at hc'
    · rename_i d hd
      obtain ⟨-, hdn⟩ := walkD_sound hp h h.pos hd
      exact fitP_false hmin h hdn hi mir hc'
    · cases hc'
  | I w =>
    intro t φ h hc'
    exact wit_sound hp h w hc'
  | B w a5 a7 c5 c7 ih5 ih7 =>
    intro t φ h hc'
    simp only [checkF] at hc'
    split at hc'
    · rename_i d hd
      obtain ⟨-, hdn⟩ := walkD_sound hp h h.pos hd
      rw [Bool.and_eq_true] at hc'
      rcases h57 (φ d) with ha | ha
      · have hg := fclose_sound hp hc h ha a5
        have hc1 := hc'.1
        generalize fclose t d 5 a5 = r at hg hc1
        cases r with
        | none => exact hg
        | some t' => obtain ⟨φ', h'⟩ := hg; exact ih5 t' φ' h' hc1
      · have hg := fclose_sound hp hc h ha a7
        have hc1 := hc'.2
        generalize fclose t d 7 a7 = r at hg hc1
        cases r with
        | none => exact hg
        | some t' => obtain ⟨φ', h'⟩ := hg; exact ih7 t' φ' h' hc1
    · cases hc'
  | X => intro t φ h hc'; cases hc'
  | E k =>
    intro t φ h hc'
    simp only [checkF, beq_iff_eq] at hc'
    exact hext t (List.mem_of_getElem? hc') φ h
  | K =>
    intro t φ h hc'
    simp only [checkF] at hc'
    rw [kOK_false hp h hcan] at hc'
    cases hc'

/-- A table is *refuted* when a certificate checks on it, every external leaf naming a refuted
table.  (Lets the case tree be split over many modules.) -/
inductive Refuted : FT → Prop where
  | mk (T : FT) (ext : List FT) (c : FCert) (h : ∀ T' ∈ ext, Refuted T')
      (hc : checkF ext c T = true) : Refuted T

theorem Refuted.sound (hmin : G.MinimalCounterExample) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {x0 : D} (h5 : G.arity x0 = 5) (hpos : 0 < c5 G x0)
    (hcan : ∀ j < 5, codeL ((nbrs G x0).rotate j) ≤ codeL (nbrs G x0)) :
    ∀ {T : FT}, Refuted T → ∀ φ, FInv G x0 T φ → False := by
  intro T hT
  induction hT with
  | mk T ext c _ hc ih =>
    intro φ h
    exact checkF_sound hmin h57 h5 hpos hcan ext (fun T' hT' φ' h' => ih T' hT' φ' h') c T φ h hc

/-- **Heesch's no-6s theorem, from a split certificate.** -/
theorem not_all57_of_fcert (ext : List FT) (hext : ∀ T ∈ ext, Refuted T) (a0 : List FAct)
    (c : FCert) (hcert : checkFRoot ext a0 c = true) (hmin : G.MinimalCounterExample) :
    ¬ ∀ y, G.arity y = 5 ∨ G.arity y = 7 := by
  intro h57
  obtain ⟨x0, h5, hpos, hcan⟩ := exists_five_pos_canon hmin h57
  have hsub : ∀ T ∈ ext, ∀ φ, FInv G x0 T φ → False :=
    fun T hT φ h => Refuted.sound hmin h57 h5 hpos hcan (hext T hT) φ h
  have hg := fclose_sound hmin.plain hmin.cubic (finit_inv (G := G) (x0 := x0)) (x := 0) h5 a0
  unfold checkFRoot at hcert
  generalize fclose finit 0 5 a0 = r at hg hcert
  cases r with
  | none => exact hg
  | some t =>
    obtain ⟨φ, h⟩ := hg
    exact checkF_sound hmin h57 h5 hpos hcan ext hsub c t φ h hcert

/-- Helper for generated modules: membership facts for a literal list of refuted tables. -/
theorem refuted_list {l : List FT} (h : List.Forall Refuted l) : ∀ T ∈ l, Refuted T :=
  List.forall_iff_forall_mem.mp h

end

end FourColor.WinnMayer.Heesch.Dis.F
