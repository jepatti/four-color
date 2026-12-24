module

public import Around.Basic
public import FCT.Assembly

@[expose] public section

/-!
# Charge in a minimal counterexample

`rs` is a list of rules, each of which moves one unit of charge. By Euler's formula some face ends with a positive charge (`exists_pos_charge`).
A search round a hub, with or without the help of what is known about the faces near it, shows that the hub's charge is not positive (`bound`).
-/

namespace Around

open FCT FCT.Map FCT.Cap FCT.Near FCT.LD FCT.Wheel Function

variable {D : Type} {G : Map D} {rs : List Rule}

/-- the charge that goes through the sides of a hub with `n` sides -/
abbrev charges (n : ℕ) (rs : List Rule) : List (Option Cons × Option Cons) := tabOf n rs ++ neutral n

theorem bound [DecidableEq D] [Fintype D] {n : ℕ} {E : List (ℕ × List Ent)} {ext : List Pat} (H : Checked n (charges n rs) (patsOf E ++ ext))
    (hw : H.Range 0 (5 ^ H.K.p)) (h : ∀ P ∈ patsOf E, NoFitR n P) (hG : Good G) {z : D} (hz : minimalPeriod G.f z = n) (h12 : n ≤ 12)
    (hpos : posOK n (tabOf n rs) = true) (he : ext.all (fun P => P.2.all fun c => decide (c.1 < 1 + 5 * n)) = true)
    (hext : ∀ P ∈ ext, Avoids G n z P) : hubCharge G (out G rs) z ≤ 0 := by
  have := H.hn
  have hc := word_le H hw h hG hz h12 he hext
  rw [word_neutral] at hc
  exact hub_le_zero (tabOf_valid (by omega) _) hpos hG hz (by omega) hc

theorem exists_pos_charge [DecidableEq D] [Fintype D] (hG : Good G) (rs : List Rule) : ∃ z, 0 < hubCharge G (out G rs) z := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact (hG.hnc ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩).elim
  · exact exists_pos G hG.hP hG.hp hG.hc hG.hn (out G rs) (sum_out (G := G) rs).ge

/-- the faces that the search looks at -/
def places (n : ℕ) : List ℕ := [1, 1 + n, 1 + 2 * n, 2 + 2 * n, 3 + 2 * n]

/-- no face near the hub has a number of sides from `a` to `b` -/
def never (n a b : ℕ) : List Pat := (places n).map fun p => (0, [(p, a, b)])

theorem never_avoids [Finite D] {n a b : ℕ} (hb : b < 12) (h : ∀ x, ¬ (a ≤ G.faceSize x ∧ G.faceSize x ≤ b)) (z : D) :
    ∀ P ∈ never n a b, Avoids G n z P := by
  intro P hP r
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hP
  have := h (door G ((G.f^[r]) z) (stdA n) p)
  simp only [Pat.fits, List.all_cons, List.all_nil, Bool.and_true, cfits, Bool.and_eq_false_iff, decide_eq_false_iff_not, letter, FCT.Map.cap]
  unfold faceSize at this
  omega

end Around
