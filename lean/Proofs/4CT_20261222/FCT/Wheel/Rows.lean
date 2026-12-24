module

public import FCT.Wheel.Hub
public import FCT.Near.Outlet

@[expose] public section

/-!
# The rule table of a hub, in pieces

A share rule has thousands of lines, too many for one kernel computation. `ruleCodes n rs` holds the codes of the receivers and of
the senders of `rs` around hubs of degree `n`; `row_step` puts pieces of `k` rules together.
-/
namespace FCT.Wheel
open FCT.LD FCT.Cap FCT.Map FCT.Near

/-- codes of the receiving and sending patterns, and are all letters in range? -/
def ruleCodes (n : ℕ) (rs : List Rule) : List ℕ × List ℕ × Bool :=
  ((recvs n (tabOf n rs)).map (code 0), (sends n (tabOf n rs)).map (code 0),
    (recvs n (tabOf n rs)).all (goodP n) && ((sends n (tabOf n rs)).all (goodP n) && posOK n (tabOf n rs)))

theorem tabPats_append : ∀ a b : List (Option Cons × Option Cons), tabPats (a ++ b) = tabPats a ++ tabPats b
  | [], _ => rfl
  | t :: a, b => by simp only [List.cons_append, tabPats, tabPats_append a b, List.append_assoc]

theorem row_append {n : ℕ} {a b : List Rule} {p g p' g' : List ℕ} (h : ruleCodes n a = (p, g, true)) (h' : ruleCodes n b = (p', g', true)) :
    ruleCodes n (a ++ b) = (p ++ p', g ++ g', true) := by
  simp only [ruleCodes, Prod.mk.injEq, Bool.and_eq_true] at h h' ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h1', h2', h3', h4', h5'⟩ := h'
  have ht : tabOf n (a ++ b) = tabOf n a ++ tabOf n b := List.map_append
  have e1 : recvs n (tabOf n (a ++ b)) = recvs n (tabOf n a) ++ recvs n (tabOf n b) := by
    simp only [recvs, ht, tabPats_append, List.filter_append, List.map_append]
  have e2 : sends n (tabOf n (a ++ b)) = sends n (tabOf n a) ++ sends n (tabOf n b) := by
    simp only [sends, ht, tabPats_append, List.filter_append, List.map_append]
  refine ⟨by rw [e1, List.map_append, h1, h1'], by rw [e2, List.map_append, h2, h2'], ?_, ?_, ?_⟩
  · rw [e1, List.all_append, h3, h3']; rfl
  · rw [e2, List.all_append, h4, h4']; rfl
  · rw [ht]; unfold posOK at h5 h5' ⊢; rw [List.all_append, h5, h5']; rfl

theorem row_end {n k i : ℕ} {rs : List Rule} (h : Nat.ble rs.length (k * i) = true) : ruleCodes n (rs.drop (k * i)) = ([], [], true) := by
  rw [List.drop_eq_nil_of_le (Nat.le_of_ble_eq_true h)]; rfl

theorem row_step {n k i : ℕ} {rs : List Rule} {p g p' g' : List ℕ} (h : ruleCodes n ((rs.drop (k * i)).take k) = (p, g, true))
    (h' : ruleCodes n (rs.drop (k * (i + 1))) = (p', g', true)) : ruleCodes n (rs.drop (k * i)) = (p ++ p', g ++ g', true) := by
  rw [← List.take_append_drop k (rs.drop (k * i)), List.drop_drop]
  exact row_append h h'

theorem codes_of_row {n k : ℕ} {rs : List Rule} {PL : List Pat} {p g P G C : List ℕ} (h : ruleCodes n (rs.drop (k * 0)) = (p, g, true))
    (hp : p = P) (hg : g = G) (hC : (decide (PL.map (code 0) = C) && PL.all (goodP n)) = true) :
    Codes n (tabOf n rs) PL P G C = true ∧ posOK n (tabOf n rs) = true := by
  subst hp; subst hg
  simp only [Nat.mul_zero, List.drop_zero, ruleCodes, Prod.mk.injEq, Bool.and_eq_true] at h
  simp only [Bool.and_eq_true] at hC
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by simp only [Codes, h1, h2, h3, h4, hC.1, hC.2, decide_true, Bool.and_self], h5⟩
end FCT.Wheel
