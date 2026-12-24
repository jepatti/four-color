import Around.Charge
import WinnMayer.Configs
import FCT.Native
import FCT.RulesData
import WinnMayer.Red
import Around.Cmd

/-!
# Mayer's sevens

A minimal counterexample has a face with at least 8 sides, or two faces with 7 sides that touch (Mayer 1975). Suppose not. Two rules move charge
from a pentagon to a face with 7 sides: ten units if the two faces that touch both have 6 sides and the next two have 5 or 6, five units if one of
the next two has 6 and the other 7. Then no face ends with a positive charge, unless one of the configurations of `WinnMayer.Table` lies there.
-/

set_option maxRecDepth 1000000
set_option Elab.async false
namespace WinnMayer.Mayer

open FCT FCT.Map FCT.Cap FCT.Wheel FCT.Near FCT.LD FCT.RulesData Around Function

def ten : List (ℕ × ℤ × ℕ × ℕ) := [(0, 0, 5, 5), (0, 0, 7, 7), (0, 1, 6, 6), (0, -1, 6, 6), (0, 2, 5, 6), (0, -2, 5, 6)]
def five : List (ℕ × ℤ × ℕ × ℕ) := [(0, 0, 5, 5), (0, 0, 7, 7), (0, 1, 6, 6), (0, -1, 6, 6), (0, 2, 6, 6), (0, -2, 7, 7)]

/-- every rule moves one unit, so they are listed `a` and `b` times: ten and five, except for the search round a face with 7 sides (`seven`) -/
def rules (a b : ℕ) : List Rule := List.replicate a (rule ten) ++ (List.replicate b (rule five) ++ List.replicate b (rule (mirror five)))

/-- no face has more than 7 sides, and no two with 7 touch -/
abbrev apart (n : ℕ) : List Pat := limit n 7 ++ sevens n

namespace Five
abbrev tab := charges 5 (rules 10 5)
abbrev ext := apart 5
around_data 5 tab ext cfgs
end Five

namespace Six
abbrev tab := charges 6 (rules 10 5)
abbrev ext := apart 6
around_data 6 tab ext cfgs
end Six

namespace Seven
abbrev tab := charges 7 (rules 7 4)
abbrev ext := apart 7 ++ limitNear 6
around_data 7 tab ext cfgs
end Seven

variable {D : Type} {G : Map D}

theorem sent_replicate [Finite D] (k : ℕ) (R : Rule) (y : D) : sent G (fun _ => True) (List.replicate k R) y = k * sent G (fun _ => True) [R] y := by
  simp [sent]

/-- a face with 7 sides sends nothing -/
theorem sent_seven [Finite D] {y : D} (h : G.faceSize y = 7) : ∀ R ∈ [rule ten, rule five, rule (mirror five)], sent G (fun _ => True) [R] y = 0 := by
  have key : ∀ R : Rule, (0, 5, 5) ∈ R.cons → R.A.par.getD 0 0 = 0 → sent G (fun _ => True) [R] y = 0 := fun R h1 _ => sent_none fun R' hR hf => by
    obtain rfl := List.mem_singleton.1 hR
    have := hf _ h1
    simp only [InRange, letter, FCT.Map.cap, door] at this
    unfold faceSize at h
    omega
  intro R hR
  fin_cases hR <;> exact key _ (by decide) (by decide)

/-- **The weights 7 and 4 are enough at a face with 7 sides**: both kinds of weights allow it one rule of the first kind or two of the second. -/
theorem seven [DecidableEq D] [Fintype D] {z : D} (hz : G.faceSize z = 7) (h : hubCharge G (out G (rules 7 4)) z ≤ 0) :
    hubCharge G (out G (rules 10 5)) z ≤ 0 := by
  have e : ∀ a b : ℕ, hubCharge G (out G (rules a b)) z = -10 + (a * ∑ j ∈ Finset.range 7, sent G (fun _ => True) [rule ten] (G.e ((G.f^[j]) z)) +
      b * ∑ j ∈ Finset.range 7, (sent G (fun _ => True) [rule five] (G.e ((G.f^[j]) z)) + sent G (fun _ => True) [rule (mirror five)] (G.e ((G.f^[j]) z)))) := by
    intro a b
    have hz' : minimalPeriod G.f z = 7 := hz
    rw [hubCharge, hz', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have s := sent_seven (G := G) (y := (G.f^[j]) z) (by rw [size_iter, hz])
    simp only [out_eq, rules, sent_append, sent_replicate, s _ (by simp : rule ten ∈ _), s _ (by simp : rule five ∈ _), s _ (by simp : rule (mirror five) ∈ _)]
    ring
  rw [e] at h ⊢
  have p1 : 0 ≤ ∑ j ∈ Finset.range 7, sent G (fun _ => True) [rule ten] (G.e ((G.f^[j]) z)) := Finset.sum_nonneg fun j _ => sent_nonneg _ _ _
  have p2 : 0 ≤ ∑ j ∈ Finset.range 7, (sent G (fun _ => True) [rule five] (G.e ((G.f^[j]) z)) + sent G (fun _ => True) [rule (mirror five)] (G.e ((G.f^[j]) z))) :=
    Finset.sum_nonneg fun j _ => add_nonneg (sent_nonneg _ _ _) (sent_nonneg _ _ _)
  push_cast at h ⊢
  omega

/-- **Mayer's sevens**: a minimal counterexample has a face with at least 8 sides, or two faces with 7 sides that touch. -/
theorem big_or_adjacent_sevens [DecidableEq D] [Finite D] (hG : Good G) :
    (∃ x, 8 ≤ G.faceSize x) ∨ ∃ y, G.faceSize y = 7 ∧ G.faceSize (G.e y) = 7 := by
  have := Fintype.ofFinite D
  by_contra h
  push Not at h
  obtain ⟨h8, h7⟩ := h
  have h8 : ∀ x, G.faceSize x ≤ 7 := fun x => Nat.lt_succ_iff.mp (h8 x)
  have h7 : ∀ x, ¬ (G.faceSize x = 7 ∧ G.faceSize (G.e x) = 7) := fun x hx => h7 x hx.1 hx.2
  have ext : ∀ {n}, 5 ≤ n → ∀ z, ∀ P ∈ apart n, Avoids G n z P := fun hn z P hP =>
    (List.mem_append.1 hP).elim (limit_avoids h8 P) (sevens_avoids hG.hp hG.hc hn h7 P)
  obtain ⟨z, hz⟩ := exists_pos_charge hG (rules 10 5)
  have h5 : 5 ≤ G.faceSize z := face_ge5 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc z
  refine absurd hz (not_lt.2 ?_)
  rcases (show G.faceSize z = 5 ∨ G.faceSize z = 6 ∨ G.faceSize z = 7 by have := h8 z; omega) with e | e | e
  · exact bound Five.data Five.range (noFit_use usable Five.used) hG e (by norm_num) (by decide +kernel) (by decide) (ext (by norm_num) z)
  · exact bound Six.data Six.range (noFit_use usable Six.used) hG e (by norm_num) (by decide +kernel) (by decide) (ext (by norm_num) z)
  · refine seven e (bound Seven.data Seven.range (noFit_use usable Seven.used) hG e (by norm_num) (by decide +kernel) (by decide) fun P hP => ?_)
    refine (List.mem_append.1 hP).elim (ext (by norm_num) z P) (limitNear_avoids (by norm_num) (fun r => ?_) P)
    have a := h8 (G.e ((G.f^[r]) z)); have b := h7 ((G.f^[r]) z)
    rw [size_iter] at b
    omega

end WinnMayer.Mayer
