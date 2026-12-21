import FourColor.Count.Piece186
-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.KeptTree
import FourColor.Kept
import FourColor.Present
import FourColor.RedpartSound
import FourColor.Lean632.CertP315
import FourColor.RealPlane

/-! # Anti-vacuity audit

The port's `scripts/check.sh` shows the development has no `sorry`, no compiled-evaluation escape
hatch and no non-standard assumptions.  That is necessary and not sufficient: a proof can be
perfectly sound and still worthless if the *checkers* it relies on accept
everything, or if the statement is weaker than it looks.

So this file is a set of **negative controls**, kernel-verified.  Each says that
some decision procedure the proof depends on says `false` somewhere.  If any
becomes unprovable, a checker has degenerated into a tautology and the
corresponding part of the proof is vacuous.

Not part of the proof; nothing imports it.
-/

namespace FourColor

/-! ## The reducibility oracle is not constantly `true`

`succeed_by_reducibility` closes a case whenever `theRedpart p = true`.  If
`theRedpart` were constantly `true`, every presentation would succeed for free.
A free part carries no information, so it must not be accepted. -/

example : theRedpart (Part.free 5) = false := by decide +kernel
example : theRedpart (Part.free 6) = false := by decide +kernel
example : theRedpart (Part.free 11) = false := by decide +kernel

/-! ## The quiz tree is the real one

`keptQuizTree` (the 600 list's tree, behind `theRedpart`) is a literal proved equal to the
computed tree.  Its size is an independent check that the data is the configurations' and not,
say, an empty tree that trivially answers every query. -/

example : QuizTree.size keptQuizTree = 3174 := by decide +kernel

/-! ## `ExactFitp` is not vacuous

If no dart ever fitted any part, `RedpartSound` would hold trivially and the
presentations would prove nothing.  The free part of arity `n` fits every dart
of arity `n` in a pentagonal map — `exact_fitp_free` — so fitting is inhabited
as a matter of proof, not of computation. -/

#check @Hypermap.exact_fitp_free

/-! ## Configuration data is present and of the expected size -/

example : keptConfigs.length = 600 := by decide +kernel

/-! ## The discharging check discriminates

`succeed_by_hubcap` closes a case whenever `hubcapFit` accepts the hubcap.  If
`hubcapFit` accepted everything, every `Hubcap` step of every presentation would
succeed for free, and the presentations would prove nothing about discharging.

The two controls below are a pair: the same checker, on the same unconstrained
part, says `false` for a bound it cannot justify and `true` for one it can.  So
it is neither constantly `true` (which would make the steps vacuous) nor
constantly `false` (which would make these controls vacuous instead).

A bound of `-1` on the net charge transferred to a dart of a free part asserts
that charge always flows *away* from it, which nothing in the rules gives; a
bound of `9` is the trivially true one, since the scores are bounded. -/

example :
    hubcapFit theRedpart (druleFork Part.conversePart 5) (Part.free 5)
      (Hubcap.one 0 (-1) <| Hubcap.nil) = false := by decide +kernel

example :
    hubcapFit theRedpart (druleFork Part.conversePart 5) (Part.free 5)
      (Hubcap.one 0 9 <| Hubcap.nil) = true := by decide +kernel

/-- The dual bounds discriminate too, at the arity the presentations work
hardest at. -/
example :
    hubcapFit theRedpart (druleFork Part.conversePart 6) (Part.free 6)
      (Hubcap.two 2 4 4 <| Hubcap.nil) = false := by decide +kernel

example :
    hubcapFit theRedpart (druleFork Part.conversePart 6) (Part.free 6)
      (Hubcap.two 2 6 6 <| Hubcap.nil) = true := by decide +kernel

/-- The port's original control, at arity 10: the dual bound `6, 6` that holds at arity 6 is
refused at arity 10. -/
example :
    hubcapFit theRedpart (druleFork Part.conversePart 10) (Part.free 10)
      (Hubcap.two 2 6 6 <| Hubcap.nil) = false := by decide +kernel

/-! ## The reducibility checker refuses corrupted data

Every bulk reducibility theorem rests on `goodCheck` accepting the certificate's rank planes for
the configuration's program.  Configuration P315 (one of the 600 list's bulk certificates) passes
with its real planes, which is what its module proves (`CfgP315.hgood`).  With the planes
removed the check is refused, and so is a single corrupted plane: the same checker is neither
constantly `true` nor ignoring its data. -/

open Bulk in
example : goodCheck CfgP315.m [] CfgP315.cf.prog = false := by decide +kernel

open Bulk in
example : goodCheck CfgP315.m (0 :: CfgP315.R.tail) CfgP315.cf.prog = false := by decide +kernel

open Bulk in
example : goodCheck CfgP315.m CfgP315.R CfgP315.cf.prog = true := CfgP315.hgood

/-! ## The statement is not trivially satisfiable

A coloring must be a map at least as coarse as the one colored and must
separate adjacent regions, and `ColorableWith n` asks for at most `n` of its
regions.  The control here is about the counting, which is where a vacuous
reading would hide: `AtMostRegions` really bounds the number of regions.  The
map with two one-point regions has at most two regions and not at most one. -/

/-- Two one-point regions, at the origin and at `(1, 0)`. -/
def twoPoints : PlaneMap := fun z => if z = (0, 0) ∨ z = (1, 0) then {z} else ∅

theorem twoPoints_atMost2 : AtMostRegions 2 twoPoints := by
  refine ⟨fun i => if i = 0 then (0, 0) else (1, 0), ?_⟩
  intro z hz
  simp only [cover, twoPoints, Set.mem_ofPred_eq] at hz
  split at hz
  · next h =>
    rcases h with rfl | rfl
    · exact ⟨0, by norm_num, by simp [twoPoints]⟩
    · exact ⟨1, by norm_num, by simp [twoPoints]⟩
  · simp at hz

theorem twoPoints_not_atMost1 : ¬ AtMostRegions 1 twoPoints := by
  rintro ⟨f, hf⟩
  have h0 := hf (0, 0) (by simp [cover, twoPoints])
  have h1 := hf (1, 0) (by simp [cover, twoPoints])
  obtain ⟨i, hi, hi0⟩ := h0
  obtain ⟨j, hj, hj1⟩ := h1
  have hi' : i = 0 := by omega
  have hj' : j = 0 := by omega
  subst hi' hj'
  -- both points lie in the one-point region of `f 0`
  simp only [twoPoints] at hi0 hj1
  by_cases hc : f 0 = (0, 0) ∨ f 0 = (1, 0)
  · rw [ite_eq_left hc, Set.mem_singleton_iff] at hi0 hj1
    rw [← hi0] at hj1
    have := congrArg Prod.fst hj1
    norm_num at this
  · rw [ite_eq_right hc] at hi0
    simp at hi0

end FourColor

/-! ## The block-count pieces' checks are not vacuous

The four pieces (hub 7 piece, idx 186, 553, 465) are argued by block counts.  Their certificates are stored weights, and
their Kempe part comes from the port's bulk rank planes through a coverage check.  Each control below is a
chunk of one of those checks, run on deliberately damaged data, and must evaluate to `false`. -/

namespace FourColor.Count

set_option maxRecDepth 100000 in
/-- Dropping the first weight of idx 553 breaks an orbit check. -/
example : Piece553.gblk57.all (fun p => (gramsFrom 11 p).all (orbPred 11 Piece553.ktP
    (WTree.ofData 11 (unpackW 22 Piece553.wbits Piece553.wcount Piece553.wpacked).tail).get)) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Dropping the first weight of the hub 7 piece breaks a class check. -/
example : Piece1014.tblk2.all (fun p => (tracesFrom 9 p).all (clsPred Piece1014.ktP Piece1014.cctP
    (WTree.ofData 10 (unpackW 20 Piece1014.wbits Piece1014.wcount Piece1014.wpacked).tail).get)) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Dropping the first weight of idx 465 breaks a class check. -/
example : Piece465.tblk48.all (fun p => (tracesFrom 11 p).all (clsPred Piece465.ktP Piece465.cctP
    (WTree.ofData 12 (unpackW 24 Piece465.wbits Piece465.wcount Piece465.wpacked).tail).get)) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The bulk known mask alone does not cover every trace: the tree of open traces matters. -/
example : Piece553.tblk0.all (fun p => (tracesFrom 10 p).all (covPred Piece553.bm .empty Piece553.bKM)) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The bulk known mask of P186 alone does not cover every trace. -/
example : Piece186.tblk0.all (fun p => (tracesFrom 11 p).all (covPred Piece186.bm .empty Piece186.bKM)) = false := by
  decide +kernel

end FourColor.Count
