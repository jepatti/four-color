module

public import FCT.Wheel.HubOK
public import FCT.Wheel.BigHub
public import FCT.Near.Outlet

public section

/-!
# The bound of one hub degree, for a list of rules and a list of configurations

From the checks at hubs of one degree to the statement that faces of that degree end with charge at most zero.
-/
namespace FCT.Wheel
open FCT.LD FCT.Cap FCT.Map FCT.Near FCT.Dred

theorem bound_std {n : ℕ} {rules : List Rule} {E : List (ℕ × List Ent)} (H : Checked n (tabOf n rules) (patsOf E)) (hpos : posOK n (tabOf n rules) = true)
    (h12 : Nat.ble n 12 = true) (hw : H.Range 0 (5 ^ H.K.p)) (h : ∀ P ∈ patsOf E, NoFitR n P) : (Scheme.ofRules rules).Bound (· = n) :=
  hub_ok (fun _ _ => tabOf_valid (by have := H.hn; omega) rules) hpos (Nat.le_of_ble_eq_true h12) H hw h

theorem bound_big {k : ℕ} {rules : List Rule} {cfgs : List Conf} (hc : ∀ C ∈ cfgs, Usable C) {E : List (ℕ × List Ent)} {us B : List ℕ}
    (hB : bigCodes (rules.drop (k * 0)) = (B, true)) (h : bigOK us 5 B (patsBig E) = true) (hu : E.all (useBig cfgs) = true) : (Scheme.ofRules rules).Bound (12 ≤ ·) := by
  intro D _ _ G hG z hz
  refine big_hub (tabBig_valid rules) (fun y hy => ?_) hG.hp hG.hc hz
  exact big_recv hB h (noFit_big hc hu) hG hy
end FCT.Wheel
