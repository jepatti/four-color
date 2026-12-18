-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import Mathlib.Tactic.Linarith
import FourColor.Orbit
import FourColor.Part
import FourColor.Discharge
import WinnMayer.Mayer.Rules

/-!
# Discharging: moving charge between the faces of a pentagonal map

This is the port's discharging core (`FourColor.Discharge`) with the rule list replaced by
`mayerDrules` of `WinnMayer.Mayer.Rules`; the definitions and lemmas carry the prefix `M`.
Every face `F` of a plain cubic pentagonal map starts with the charge `10 * (6 - #F)`, and the
rules move one unit of charge at a time from a face to a neighbor.  Euler's
formula says that the total charge is `120`, so some face ends up positively
charged, and the local configuration around such a face is then shown to be
reducible.

Each rule is a `Part`: it describes the second neighborhood of a dart, and
whenever it fits at a dart `x` one unit of charge moves from the face of `x` to
the face of `edge (face^2 x)`.  The two-face shift is what makes the converse
of a rule expressible as a part again.

## Main definitions

* `MtheDrules` — the rules completed with their mirror images across the third spoke.
* `Hypermap.invFace2` — `face⁻²`, the dart whose second neighborhood a rule
  is tested against.
* `Hypermap.Mdscore1`, `Hypermap.Mdscore2`, `Hypermap.Mdscore` — the charge
  transferred across a dart, the net transfer across an edge, and the total
  charge of a face.
* `MpickSourceDrules`, `MpickTargetDrules`, `MDruleFork` — the rules specialised
  to a given hub arity, and `MsortDrules`, `MSortDrulesResult` — the rules
  sorted against a part, used to bound scores during the enumeration of parts.
* `Hypermap.Mdbound1`, `Hypermap.Mdbound2`, `MdboundK` — the bounds themselves.

## Main results

* `Hypermap.Mdscore_cface` — the charge only depends on the face.
* `Hypermap.Msum_dscore_transversal` — the total charge of a planar plain cubic
  connected map is `120`; this is Euler's formula in disguise.
* `Hypermap.Mposz_dscore` — some dart of such a map is positively charged.
* `Hypermap.Mdbound1_eq`, `Hypermap.Mdbound2_le`, `Hypermap.MdboundK_eq`,
  `Hypermap.Msort_dbound1_eq` — the bounds are correct.
* `Hypermap.Mdscore_cap1`, `Hypermap.Mdscore_cap2` — the two consequences of a
  positive charge that the unavoidability computation uses.

## Implementation notes

`Hypermap.arity` is noncomputable, so the fitting predicates are `Prop`-valued
and not decidable; the counts `Mdscore1` and `Mdbound1` are therefore
`List.countP` of a classically decided predicate and are noncomputable.

The reference states the total charge as a sum over the canonical roots of the
face orbits.  Here it is stated for an arbitrary *transversal* of the faces, a
list `r` that is face-simple (`Hypermap.Simple`) and meets every face
(`Hypermap.Fband`); `Hypermap.Mexists_face_transversal` produces one.

`converse_part` and `fitp_converse` are not part of the `Part` port, so the
target rules of a `MDruleFork` and the bound `Mdbound2_le` take the converse
operation and its correctness as parameters.  For the same reason
`dscore_mirror` is not ported: it rests on `fitp_mirror`.

## References

Georges Gonthier, *Formal Proof — The Four-Color Theorem*; this file
corresponds to `theories/proof/discharge.v` of the Coq development.
-/

namespace FourColor

open Equiv Equiv.Perm

/-- The discharge rules of the Mayer proof (`MayerRules.lean`). -/
abbrev MtheDrules : List Part := WinnMayer.Mayer.mayerDrules

/-! ### Counting the rules that fit

`Hypermap.arity` is noncomputable, so the fitting predicates are `Prop`-valued
and undecidable; the counts below are therefore taken classically. -/

/-- The number of parts of `rs` that satisfy `P`, counted with multiplicity. -/
noncomputable def Mdcount (P : Part → Prop) (rs : List Part) : ℕ :=
  rs.countP fun p => @decide _ (Classical.propDecidable (P p))

@[simp] theorem Mdcount_nil (P : Part → Prop) : Mdcount P [] = 0 := rfl

/-- Counting through a cons whose head satisfies the predicate. -/
theorem Mdcount_cons_pos {P : Part → Prop} {p : Part} (hp : P p) (rs : List Part) :
    Mdcount P (p :: rs) = Mdcount P rs + 1 := by
  have h : (@decide _ (Classical.propDecidable (P p))) = true := by simpa using hp
  simp [Mdcount, h]

/-- Counting through a cons whose head fails the predicate. -/
theorem Mdcount_cons_neg {P : Part → Prop} {p : Part} (hp : ¬ P p) (rs : List Part) :
    Mdcount P (p :: rs) = Mdcount P rs := by
  have h : (@decide _ (Classical.propDecidable (P p))) = false := by simpa using hp
  simp [Mdcount, h]

/-- Two pointwise equivalent predicates have the same count. -/
theorem Mdcount_congr {P Q : Part → Prop} (h : ∀ p, P p ↔ Q p) (rs : List Part) :
    Mdcount P rs = Mdcount Q rs := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    by_cases hp : P p
    · rw [Mdcount_cons_pos hp, Mdcount_cons_pos ((h p).mp hp), ih]
    · rw [Mdcount_cons_neg hp, Mdcount_cons_neg (fun hq => hp ((h p).mpr hq)), ih]

/-- A count only gets bigger when the predicate gets weaker. -/
theorem Mdcount_mono {P Q : Part → Prop} {rs : List Part} (h : ∀ p ∈ rs, P p → Q p) :
    Mdcount P rs ≤ Mdcount Q rs := by
  induction rs with
  | nil => exact le_rfl
  | cons p rs ih =>
    have hrs := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    by_cases hp : P p
    · rw [Mdcount_cons_pos hp, Mdcount_cons_pos (h p (List.mem_cons_self) hp)]
      omega
    · rw [Mdcount_cons_neg hp]
      by_cases hq : Q p
      · rw [Mdcount_cons_pos hq]; omega
      · rw [Mdcount_cons_neg hq]; omega

/-- The count of a conjunction whose first half is a decision procedure is the
count of the second half over the filtered list. -/
theorem Mdcount_filter (q : Part → Bool) (P : Part → Prop) (rs : List Part) :
    Mdcount (fun p => q p = true ∧ P p) rs = Mdcount P (rs.filter q) := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    by_cases hq : q p = true
    · rw [List.filter_cons_of_pos hq]
      by_cases hp : P p
      · rw [Mdcount_cons_pos (show q p = true ∧ P p from ⟨hq, hp⟩), Mdcount_cons_pos hp, ih]
      · rw [Mdcount_cons_neg (show ¬ (q p = true ∧ P p) from fun h => hp h.2),
          Mdcount_cons_neg hp, ih]
    · rw [List.filter_cons_of_neg hq,
        Mdcount_cons_neg (show ¬ (q p = true ∧ P p) from fun h => hq h.1), ih]

/-- A count grows when a part is prepended to the list. -/
theorem Mdcount_le_cons (P : Part → Prop) (p : Part) (rs : List Part) :
    Mdcount P rs ≤ Mdcount P (p :: rs) := by
  by_cases hp : P p
  · rw [Mdcount_cons_pos hp]; omega
  · rw [Mdcount_cons_neg hp]

/-! ### List helpers for the sums over a face -/

/-- The sum of a flattened list of lists. -/
private theorem Msum_flatten (L : List (List ℤ)) : L.flatten.sum = (L.map List.sum).sum := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [ih]

/-- A pointwise bound on a sum over a list. -/
private theorem Msum_map_le {α : Type*} {l : List α} {f g : α → ℤ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- A uniform bound on a sum over a list. -/
private theorem Msum_map_le_const {α : Type*} {l : List α} {f : α → ℤ} {c : ℤ}
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    linarith

namespace Hypermap

variable {D : Type*} (G : Hypermap D)

/-! ### The dart two faces back

`Hypermap.invFace2` itself is defined in `FourColor.Part`; a discharge rule is
tested at `invFace2 x` to decide whether charge crosses the edge at `x`. -/

@[simp] theorem MinvFace2_face_face (x : D) : G.invFace2 (G.face (G.face x)) = x := by
  simp [invFace2]

@[simp] theorem Mface_face_invFace2 (x : D) : G.face (G.face (G.invFace2 x)) = x := by
  simp [invFace2]

/-! ### Charges -/

variable [Finite D]

/-- The charge transferred from the face of `x` to the face of `edge x`: the
number of discharge rules that fit exactly at `invFace2 x`. -/
noncomputable def Mdscore1 (x : D) : ℕ := Mdcount (G.ExactFitp (G.invFace2 x)) MtheDrules

/-- The net charge transferred into the face of `x` across the edge at `x`. -/
noncomputable def Mdscore2 (x : D) : ℤ := (G.Mdscore1 (G.edge x) : ℤ) - G.Mdscore1 x

/-- The charge of the face of `x`: the initial charge `10 * (6 - #F)` of that
face, plus the adjustments the discharge rules make at each of its darts. -/
noncomputable def Mdscore (x : D) : ℤ :=
  60 - 10 * (G.arity x : ℤ) + ((orbitList G.face x).map G.Mdscore2).sum

/-- Darts on the same face have the same orbit list, up to rotation. -/
theorem Mperm_orbitList {x y : D} (h : G.CFace x y) :
    (orbitList G.face x).Perm (orbitList G.face y) :=
  (List.perm_ext_iff_of_nodup (nodup_orbitList _ _) (nodup_orbitList _ _)).mpr fun _ => by
    simp only [mem_orbitList]
    exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

/-- The charge is a property of the face, not of the dart. -/
theorem Mdscore_cface {x y : D} (h : G.CFace x y) : G.Mdscore x = G.Mdscore y := by
  rw [Mdscore, Mdscore, G.arity_cface h, ((G.Mperm_orbitList h).map G.Mdscore2).sum_eq]

/-- Turning around a face permutes its orbit list. -/
theorem Mperm_map_face (x : D) :
    ((orbitList G.face x).map G.face).Perm (orbitList G.face x) := by
  refine (List.perm_ext_iff_of_nodup ((nodup_orbitList G.face x).map G.face.injective)
    (nodup_orbitList G.face x)).mpr fun a => ?_
  simp only [List.mem_map, mem_orbitList]
  refine ⟨?_, fun ha => ⟨G.face.symm a, ?_, Equiv.apply_symm_apply _ _⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact sameCycle_apply_right.mpr hb
  · exact sameCycle_apply_right.mp (by rwa [Equiv.apply_symm_apply])

/-- A sum over a face is unchanged by shifting the darts two faces on. -/
theorem Msum_map_face_face (x : D) (f : D → ℤ) :
    ((orbitList G.face x).map fun y => f (G.face (G.face y))).sum
      = ((orbitList G.face x).map f).sum :=
  calc ((orbitList G.face x).map fun y => f (G.face (G.face y))).sum
      = (((orbitList G.face x).map G.face).map fun y => f (G.face y)).sum := by
        rw [List.map_map]; rfl
    _ = ((orbitList G.face x).map fun y => f (G.face y)).sum :=
        ((G.Mperm_map_face x).map _).sum_eq
    _ = (((orbitList G.face x).map G.face).map f).sum := by rw [List.map_map]; rfl
    _ = ((orbitList G.face x).map f).sum := ((G.Mperm_map_face x).map f).sum_eq

/-! ### The total charge of a planar map

The reference sums the charges over the canonical roots of the face orbits.
Here the sum is taken over an arbitrary *transversal* of the faces: a list that
is face-simple and meets every face. -/

section Planar

omit [Finite D] in
/-- The face orbit of a dart has the arity of that dart as its length. -/
@[simp] theorem Mlength_orbitList_face (x : D) : (orbitList G.face x).length = G.arity x :=
  length_orbitList _ _

omit [Finite D] in
/-- The charges of a list of darts, split into the initial charges and the
adjustments made along the faces of those darts. -/
private theorem Msum_map_dscore (l : List D) :
    (l.map G.Mdscore).sum
      = 60 * (l.length : ℤ) - 10 * (((l.map fun x => orbitList G.face x).flatten).length : ℤ)
        + (((l.map fun x => orbitList G.face x).flatten).map G.Mdscore2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Mdscore, List.flatten_cons, List.length_append,
      List.map_append, List.sum_append, List.length_cons, Mlength_orbitList_face]
    push_cast
    ring

/-- Every finite hypermap has a transversal of its faces. -/
theorem Mexists_face_transversal : ∃ r : List D, G.Simple r ∧ ∀ x : D, G.Fband r x := by
  classical
  have : Fintype (Quotient (SameCycle.setoid G.face)) := Fintype.ofFinite _
  refine ⟨(Finset.univ : Finset (Quotient (SameCycle.setoid G.face))).toList.map Quotient.out,
    ?_, fun x => ?_⟩
  · rw [G.simple_iff_nodup_map, List.map_map]
    simpa [Function.comp_def, Quotient.out_eq] using Finset.nodup_toList
      (Finset.univ : Finset (Quotient (SameCycle.setoid G.face)))
  · refine ⟨(Quotient.mk (SameCycle.setoid G.face) x).out, ?_, ?_⟩
    · exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _))
    · have h := Quotient.exact (Quotient.out_eq (Quotient.mk (SameCycle.setoid G.face) x))
      exact (h : G.face.SameCycle _ _).symm

/-- **The total charge is 120**: the sum of the charges of the faces of a
planar plain cubic connected hypermap, which is Euler's formula in disguise. -/
theorem Msum_dscore_transversal (hG : G.PlanarPlainCubicConnected) {r : List D}
    (hs : G.Simple r) (hc : ∀ x : D, G.Fband r x) : (r.map G.Mdscore).sum = 120 := by
  classical
  have : Fintype D := Fintype.ofFinite D
  set L : List D := (r.map fun x => orbitList G.face x).flatten with hLdef
  have hnodup : L.Nodup := by
    rw [hLdef, List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
      exact nodup_orbitList _ _
    · have hs' : r.Pairwise fun x y => ¬ G.CFace x y := hs
      have hdisj : ∀ {a b : D}, ¬ G.CFace a b →
          (orbitList G.face a).Disjoint (orbitList G.face b) := by
        intro a b hab c hc1 hc2
        exact hab ((mem_orbitList.mp hc1).trans (mem_orbitList.mp hc2).symm)
      rw [List.pairwise_map]
      exact hs'.imp hdisj
  have hmem : ∀ x : D, x ∈ L := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hc x
    exact List.mem_flatten.mpr ⟨orbitList G.face y, List.mem_map_of_mem hy,
      mem_orbitList.mpr hxy.symm⟩
  have htf : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (hmem x)
  have hlen : L.length = Nat.card D := by
    rw [← List.toFinset_card_of_nodup hnodup, htf, Finset.card_univ, Nat.card_eq_fintype_card]
  have hsum2 : (L.map G.Mdscore2).sum = 0 := by
    have hz : ∑ x : D, G.Mdscore2 x = 0 := by
      simp only [Mdscore2, Finset.sum_sub_distrib,
        Equiv.sum_comp G.edge fun y => (G.Mdscore1 y : ℤ), sub_self]
    rw [← List.sum_toFinset _ hnodup, htf]
    exact hz
  have hrlen : r.length = cycleCount G.face := by
    have : Fintype (Quotient (SameCycle.setoid G.face)) := Fintype.ofFinite _
    have hq : (r.map (Quotient.mk (SameCycle.setoid G.face))).Nodup :=
      G.simple_iff_nodup_map.mp hs
    have hall : ∀ c : Quotient (SameCycle.setoid G.face),
        c ∈ r.map (Quotient.mk (SameCycle.setoid G.face)) := by
      intro c
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      obtain ⟨y, hy, hxy⟩ := hc x
      exact List.mem_map.mpr ⟨y, hy, Quotient.sound hxy.symm⟩
    have : (r.map (Quotient.mk (SameCycle.setoid G.face))).length
        = Nat.card (Quotient (SameCycle.setoid G.face)) := by
      rw [← List.toFinset_card_of_nodup hq,
        Finset.eq_univ_of_forall fun c => List.mem_toFinset.mpr (hall c), Finset.card_univ,
        Nat.card_eq_fintype_card]
    simpa [cycleCount] using this
  have heuler : 6 * cycleCount G.face = Nat.card D + 12 :=
    (cubic_Euler hG.base.base.plain hG.base.base.cubic hG.base.connected).mp hG.planar
  rw [G.Msum_map_dscore r, ← hLdef, hlen, hrlen, hsum2]
  omega

/-- **Some face is positively charged** in a planar plain cubic connected
hypermap. -/
theorem Mposz_dscore (hG : G.PlanarPlainCubicConnected) : ∃ x : D, 0 < G.Mdscore x := by
  refine Classical.byContradiction fun h => ?_
  have h' : ∀ x : D, G.Mdscore x ≤ 0 := fun x => not_lt.mp fun hx => h ⟨x, hx⟩
  obtain ⟨r, hs, hc⟩ := G.Mexists_face_transversal
  have hle : (r.map G.Mdscore).sum ≤ (r.map fun _ => (0 : ℤ)).sum :=
    Msum_map_le fun a _ => h' a
  rw [G.Msum_dscore_transversal hG hs hc] at hle
  simp at hle

end Planar

end Hypermap



/-! ### Specialising the rules to a hub arity -/

/-- The rules that take charge away from a hub of arity `n`: those whose part
has exactly `n` subparts. -/
def MpickSourceDrules (n : ℕ) (rs : List Part) : List Part :=
  rs.filter fun p => decide (p.size = n)

/-- The converses of the rules that bring charge to a hub of arity `n`.

The reference's `converse_part` is not part of the `Part` port, so the
operation is a parameter `conv` here: `conv p = (u, p')` where `p'` is the
converse part and `u` the range of hub arities it applies to. -/
def MpickTargetDrules (conv : Part → PRange × Part) (n : ℕ) : List Part → List Part
  | [] => []
  | p :: rs =>
      let tr := MpickTargetDrules conv n rs
      if (conv p).1.Mem n then (conv p).2 :: tr else tr

/-- Selecting a rule whose converse applies to the hub arity. -/
theorem MpickTargetDrules_cons_pos {conv : Part → PRange × Part} {n : ℕ} {p : Part}
    (h : (conv p).1.Mem n) (rs : List Part) :
    MpickTargetDrules conv n (p :: rs) = (conv p).2 :: MpickTargetDrules conv n rs := by
  simp [MpickTargetDrules, h]

/-- Discarding a rule whose converse does not apply to the hub arity. -/
theorem MpickTargetDrules_cons_neg {conv : Part → PRange × Part} {n : ℕ} {p : Part}
    (h : ¬ (conv p).1.Mem n) (rs : List Part) :
    MpickTargetDrules conv n (p :: rs) = MpickTargetDrules conv n rs := by
  simp [MpickTargetDrules, h]

/-- The discharge rules specialised to a hub of arity `n`: the source and
target rules, together with the witness that they are the ones selected from
`MtheDrules`.  Computing them once avoids repeating the selection. -/
structure MDruleFork (conv : Part → PRange × Part) (n : ℕ) where
  /-- The rules taking charge away from the hub. -/
  source : List Part
  /-- The converses of the rules bringing charge to the hub. -/
  target : List Part
  /-- The source rules are exactly the rules of size `n`. -/
  source_eq : source = MpickSourceDrules n MtheDrules
  /-- The target rules are exactly the converses admitting the hub arity. -/
  target_eq : target = MpickTargetDrules conv n MtheDrules

/-- The discharge rules of a hub arity, computed from `MtheDrules`. -/
def MdruleFork (conv : Part → PRange × Part) (n : ℕ) : MDruleFork conv n :=
  ⟨MpickSourceDrules n MtheDrules, MpickTargetDrules conv n MtheDrules, rfl, rfl⟩

/-! #### Sorting the rules against a part -/

/-- The rules of a list, sorted against a part: those the part forces are only
counted, those it excludes are dropped, and the rest are kept. -/
structure MSortDrulesResult where
  /-- The number of rules of the list that the part forces. -/
  nbForced : ℕ
  /-- The rules that the part neither forces nor excludes. -/
  straddling : List Part

/-- The accumulating recursion behind `MsortDrules`. -/
def MsortDrulesRec (p : Part) : ℕ → List Part → List Part → MSortDrulesResult
  | n, rs, [] => ⟨n, rs⟩
  | n, rs, p' :: r' =>
      match p.cmp p' with
      | .subset => MsortDrulesRec p (n + 1) rs r'
      | .straddle => MsortDrulesRec p n (p' :: rs) r'
      | .disjoint => MsortDrulesRec p n rs r'

/-- Sort the rules `rs` against the part `p`. -/
def MsortDrules (p : Part) (rs : List Part) : MSortDrulesResult := MsortDrulesRec p 0 [] rs

/-- The initial charge of a face of arity `n`, as an integer.

The reference writes this with a truncated subtraction on `ℕ`, which clamps the
value to `10` for `n < 5`; the two agree on the only arities that occur, namely
`n ≥ 5` in a pentagonal map. -/
def MdboundK (n : ℕ) : ℤ := 60 - 10 * n

/-! #### The sizes of the discharge rules -/

/-- Every discharge rule describes a hub of arity between `5` and `8`. -/
theorem Msize_mem_theDrules {p : Part} (hp : p ∈ MtheDrules) : 5 ≤ p.size ∧ p.size ≤ 8 := by
  have h : MtheDrules.all (fun q => 5 ≤ q.size && q.size ≤ 8) = true := by decide
  have := List.all_eq_true.mp h p hp
  simpa using this

/-- No rule takes charge from a hub whose arity is outside `[5, 8]`. -/
theorem MpickSourceDrules_eq_nil {n : ℕ} (hn : ¬ (5 ≤ n ∧ n ≤ 8)) :
    MpickSourceDrules n MtheDrules = [] := by
  rw [MpickSourceDrules, List.filter_eq_nil_iff]
  intro p hp h
  exact hn (by rw [← of_decide_eq_true h]; exact Msize_mem_theDrules hp)

namespace Hypermap

variable {D : Type*} [Finite D] (G : Hypermap D)

/-! ### Bounds on the charges

The bounds are stated for a hub `x` of a fixed arity `n`; they are what the
enumeration of parts uses to prune its search. -/

/-- The number of parts of `rs` that fit at `x`. -/
noncomputable def Mdbound1 (rs : List Part) (x : D) : ℕ := Mdcount (G.Fitp x) rs

/-- The net charge that the rules `rt` bring to, and the rules `rs` take from,
the hub `x`. -/
noncomputable def Mdbound2 (rt rs : List Part) (x : D) : ℤ :=
  (G.Mdbound1 rt x : ℤ) - G.Mdbound1 rs x

omit [Finite D] in
/-- The charge leaving the face of `x` across the edge at `face² x` is the
number of source rules that fit at `x`. -/
theorem Mdbound1_eq {x : D} {n : ℕ} (hx : G.arity x = n) :
    G.Mdscore1 (G.face (G.face x)) = G.Mdbound1 (MpickSourceDrules n MtheDrules) x := by
  rw [Mdscore1, G.MinvFace2_face_face, Mdbound1, MpickSourceDrules,
    ← Mdcount_filter (fun p => decide (p.size = n)) (G.Fitp x) MtheDrules]
  refine Mdcount_congr (fun p => ?_) MtheDrules
  simp only [ExactFitp, hx, decide_eq_true_eq]
  exact and_congr_left' eq_comm

omit [Finite D] in
/-- Counting through a rule that fits. -/
theorem Mdbound1_cons_pos {x : D} {p : Part} (hp : G.Fitp x p) (rs : List Part) :
    G.Mdbound1 (p :: rs) x = G.Mdbound1 rs x + 1 := Mdcount_cons_pos hp rs

omit [Finite D] in
/-- Counting through a rule that does not fit. -/
theorem Mdbound1_cons_neg {x : D} {p : Part} (hp : ¬ G.Fitp x p) (rs : List Part) :
    G.Mdbound1 (p :: rs) x = G.Mdbound1 rs x := Mdcount_cons_neg hp rs

omit [Finite D] in
/-- Sorting the rules against a part that `x` fits does not change how many of
them fit at `x`. -/
theorem MsortDrulesRec_dbound1 {x : D} {p : Part} (hp : G.Fitp x p) :
    ∀ (ru : List Part) (n : ℕ) (rs : List Part),
      (MsortDrulesRec p n rs ru).nbForced + G.Mdbound1 (MsortDrulesRec p n rs ru).straddling x
        = n + G.Mdbound1 rs x + G.Mdbound1 ru x := by
  intro ru
  induction ru with
  | nil => intro n rs; simp [MsortDrulesRec, Mdbound1]
  | cons p' ru ih =>
    intro n rs
    have hcmp := G.fitp_cmp hp p'
    simp only [MsortDrulesRec]
    rcases hc : p.cmp p' with _ | _ | _
    · have hf : ¬ G.Fitp x p' := by
        rw [hc] at hcmp
        exact fun h => hcmp.mp h
      rw [ih, G.Mdbound1_cons_neg hf]
    · by_cases hf : G.Fitp x p'
      · rw [ih, G.Mdbound1_cons_pos hf, G.Mdbound1_cons_pos hf]
        omega
      · rw [ih, G.Mdbound1_cons_neg hf, G.Mdbound1_cons_neg hf]
    · have hf : G.Fitp x p' := by
        rw [hc] at hcmp
        exact hcmp.mpr trivial
      rw [ih, G.Mdbound1_cons_pos hf]
      omega

omit [Finite D] in
/-- The rules that fit at a hub `x` fitting `p` are the rules forced by `p`
together with the straddling rules that fit. -/
theorem Msort_dbound1_eq {x : D} {p : Part} (hp : G.Fitp x p) (ru : List Part) :
    G.Mdbound1 ru x
      = (MsortDrules p ru).nbForced + G.Mdbound1 (MsortDrules p ru).straddling x := by
  have h := G.MsortDrulesRec_dbound1 hp ru 0 []
  simpa [MsortDrules, Mdbound1] using h.symm

/-! #### The converse of a rule

`converse_part` and `fitp_converse` are not part of the `Part` port, so the
converse operation and its correctness are parameters of the statements
below. -/

/-- The specification of the reference's `converse_part` operation: a dart
fitting `p` exactly makes the converse part fit two faces across the edge. -/
def MConverseSpec (conv : Part → PRange × Part) : Prop :=
  ∀ (p : Part) (y : D), G.ExactFitp y p →
    (conv p).1.Mem (G.arity (G.invFace2 (G.edge (G.face (G.face y))))) ∧
      G.Fitp (G.invFace2 (G.edge (G.face (G.face y)))) (conv p).2

variable {conv : Part → PRange × Part}

omit [Finite D] in
/-- The charge entering the face of `x` across the edge at `face² x` is at most
the number of target rules that fit at `x`. -/
theorem Mdscore1_le_dbound1_target (hplain : G.Plain) (hconv : G.MConverseSpec conv)
    {x : D} {n : ℕ} (hx : G.arity x = n) :
    G.Mdscore1 (G.edge (G.face (G.face x)))
      ≤ G.Mdbound1 (MpickTargetDrules conv n MtheDrules) x := by
  set y := G.invFace2 (G.edge (G.face (G.face x))) with hy
  have hkey : G.invFace2 (G.edge (G.face (G.face y))) = x := by
    rw [hy, G.Mface_face_invFace2, hplain.edge_edge, G.MinvFace2_face_face]
  have key : ∀ rs : List Part,
      Mdcount (G.ExactFitp y) rs ≤ G.Mdbound1 (MpickTargetDrules conv n rs) x := by
    intro rs
    induction rs with
    | nil => simp [MpickTargetDrules, Mdbound1]
    | cons r rs ih =>
      by_cases hr : G.ExactFitp y r
      · obtain ⟨hu, hfit⟩ := hconv r y hr
        rw [hkey, hx] at hu
        rw [hkey] at hfit
        rw [Mdcount_cons_pos hr, MpickTargetDrules_cons_pos hu, Mdbound1,
          Mdcount_cons_pos hfit, ← Mdbound1]
        omega
      · rw [Mdcount_cons_neg hr]
        refine ih.trans ?_
        by_cases hu : (conv r).1.Mem n
        · rw [MpickTargetDrules_cons_pos hu, Mdbound1, Mdbound1]
          exact Mdcount_le_cons _ _ _
        · rw [MpickTargetDrules_cons_neg hu]
  exact key MtheDrules

omit [Finite D] in
/-- The net charge crossing the edge at `face² x` is bounded by the difference
of the target and source rules fitting at `x`. -/
theorem Mdbound2_le (hplain : G.Plain) (hconv : G.MConverseSpec conv) {x : D} {n : ℕ}
    (hx : G.arity x = n) :
    G.Mdscore2 (G.face (G.face x))
      ≤ G.Mdbound2 (MpickTargetDrules conv n MtheDrules) (MpickSourceDrules n MtheDrules) x := by
  rw [Mdscore2, Mdbound2, ← G.Mdbound1_eq hx]
  have h := G.Mdscore1_le_dbound1_target hplain hconv hx
  omega

omit [Finite D] in
/-- The initial charge of a face of arity `n` is `60 - 10 * n`. -/
theorem MdboundK_eq {x : D} {n : ℕ} (hx : G.arity x = n) :
    MdboundK n = 60 - 10 * (G.arity x : ℤ) := by
  rw [hx, MdboundK]

/-! #### The two consequences of a positive charge -/

omit [Finite D] in
/-- A uniform bound on the charge leaving a dart bounds the arity of a
positively charged face. -/
theorem Mdscore_cap1 {m : ℕ} (hm : ∀ y : D, G.Mdscore1 y ≤ m) {x : D} (hx : 0 < G.Mdscore x)
    {d : ℕ} (hd : 59 < (10 - (m : ℤ)) * d) : G.arity x < d := by
  rcases Nat.lt_or_ge (G.arity x) d with h | h
  · exact h
  exfalso
  have h10 : (0 : ℤ) < 10 - m := by
    rcases lt_or_ge (0 : ℤ) (10 - m) with h10 | h10
    · exact h10
    · exact absurd hd (not_lt.mpr (le_trans
        (mul_nonpos_of_nonpos_of_nonneg h10 (Int.natCast_nonneg d)) (by norm_num)))
  have hsum : ((orbitList G.face x).map G.Mdscore2).sum ≤ (G.arity x : ℤ) * m := by
    have hb : ∀ a ∈ orbitList G.face x, G.Mdscore2 a ≤ (m : ℤ) := by
      intro a _
      have h1 : (G.Mdscore1 (G.edge a) : ℤ) ≤ m := Int.ofNat_le.mpr (hm _)
      have h2 : (0 : ℤ) ≤ (G.Mdscore1 a : ℤ) := Int.natCast_nonneg _
      rw [Mdscore2]
      omega
    have hlen := Msum_map_le_const hb
    rwa [G.Mlength_orbitList_face] at hlen
  have hmul : (10 - (m : ℤ)) * d ≤ (10 - (m : ℤ)) * (G.arity x : ℤ) :=
    mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) h10.le
  have hexp : (10 - (m : ℤ)) * (G.arity x : ℤ)
      = 10 * (G.arity x : ℤ) - (G.arity x : ℤ) * m := by ring
  rw [Mdscore] at hx
  linarith

/-- A positive charge stays positive when the transfers are replaced by their
bounds. -/
theorem Mdscore_cap2 (hplain : G.Plain) (hconv : G.MConverseSpec conv) {x : D} {n : ℕ}
    (hx : G.arity x = n) (hpos : 0 < G.Mdscore x) :
    0 < MdboundK n + ((orbitList G.face x).map
      (G.Mdbound2 (MpickTargetDrules conv n MtheDrules) (MpickSourceDrules n MtheDrules))).sum := by
  have hstep : ((orbitList G.face x).map G.Mdscore2).sum
      ≤ ((orbitList G.face x).map
        (G.Mdbound2 (MpickTargetDrules conv n MtheDrules)
          (MpickSourceDrules n MtheDrules))).sum := by
    rw [← G.Msum_map_face_face x G.Mdscore2]
    refine Msum_map_le fun z hz => ?_
    exact G.Mdbound2_le hplain hconv (by rw [← G.arity_cface (mem_orbitList.mp hz)]; exact hx)
  rw [Mdscore] at hpos
  rw [G.MdboundK_eq hx]
  linarith

end Hypermap

end FourColor
