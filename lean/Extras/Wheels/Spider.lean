module

public import Wheels.Colors
public import Fam.Member

@[expose] public section

/-!
# The spider

The legs are the neighbors with even numbers, except the last neighbor of an odd hub, and each leg is joined to the ring faces with even
numbers that it touches, except the last ring face of an odd ring. In a coloring of the contracted map all these ring faces have the color of the
hub. `reducible_of_leads` reduces the reducibility of a wheel to the ring colors of this kind.
-/

namespace Wheels

open Fam Fam.Color Fam.Sym
open FCT.Dred (Conf RingSet get)
open FCT.Map (Reducible)

namespace Wheel

variable {W : Wheel}

/-- the spider of a wheel -/
def spider (h : W.Ok) : Merge W where
  leg i := i % 2 = 0 ∧ i + 1 < W.n
  M i q := (i % 2 = 0 ∧ i + 1 < W.n) ∧ q % 2 = 0 ∧ q + 1 < W.r
  legs i _ h1 h2 := by unfold sc at h2; have := h.n3; split_ifs at h2 <;> omega
  corner i _ h1 h2 := by have := h1.1; have := h2.1; unfold sc at *; split_ifs at * <;> omega
  side q _ h1 h2 := by have := h1.2; have := h2.2; unfold wr at *; split_ifs at * <;> omega
  pent i hi _ _ m m' e := by
    rw [← wr_st h (sc_lt h hi), e] at m'
    have := m.2; have := m'.2; unfold wr at *; split_ifs at * <;> omega

end Wheel

/-- the ring words that extend to the wheel with neighbors `w` -/
def Ext (w : List ℕ) (z : List Color) : Prop := Extends (edges w) z

/-- **Reducibility from the ring words of a contraction**, in colors for which the hub has the color `0`. -/
theorem reducible_of_merge {w : List ℕ} (h3 : 3 ≤ w.length) (h5 : ∀ x ∈ w, 5 ≤ x) (g : Wheel.Merge (ofSizes w)) (hne : ∃ i < w.length, g.leg i)
    (H : ∀ χ : ℕ → Color, (∀ i < w.length, g.leg i → χ ((ofSizes w).r + i) = c0) →
      (∀ q < (ofSizes w).r, g.M ((ofSizes w).ow q) q → χ q = χ ((ofSizes w).r + (ofSizes w).ow q)) →
      (∀ i < w.length, g.M i ((ofSizes w).st ((ofSizes w).sc i)) → χ ((ofSizes w).st ((ofSizes w).sc i)) = χ ((ofSizes w).r + i)) →
      (∀ q < (ofSizes w).r, χ q ≠ χ ((q + 1) % (ofSizes w).r)) → Leads (Traces (Ext w)) (trace ((List.range (ofSizes w).r).map χ))) :
    Reducible (ofSizes w).conf := by
  have ok := ok_ofSizes h3 h5
  have hr := Wheel.r3 ok
  refine Wheel.reducible ok g hne fun Λ hR ψ h4 e1 e2 e3 hΛ => ?_
  generalize hrr : (ofSizes w).r = r at *
  have hprop := (hR.proper _ hΛ).2.2
  have adj : ∀ i < r, ψ i ≠ ψ ((i + 1) % r) := by
    intro i hi
    simp only [FCT.Dred.properV, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hprop
    have hj : (i + 1) % r < r := Nat.mod_lt _ (by omega)
    have hji : ((i + 1) % r + r - 1) % r = i := by
      by_cases h : i + 1 = r
      · rw [h, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 < r), show i + 1 + r - 1 = i + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have := hprop _ hj
    rw [hji, FCT.Dred.get_map_range _ hi, FCT.Dred.get_map_range _ hj] at this
    exact Ne.symm this
  set B := ψ (r + (ofSizes w).n)
  have L := H (fun x => of (ψ x) + of B) (fun i hi l => by rw [e1 i hi l]; exact add_self _) (fun q hq l => by rw [e2 q hq l])
    (fun i hi l => by rw [e3 i hi l]) fun q hq e => adj q hq (of_inj (h4 _) (h4 _) (add_right_cancel e))
  rw [show ((List.range r).map fun x => of (ψ x) + of B) = (((List.range r).map ψ).map of).map (· + of B) by simp, trace_shift] at L
  obtain ⟨l, hl, hΛ'⟩ := exists_word hR (by omega) hΛ L
  exact ⟨_, hΛ', good_of_extends h3 h5 hl⟩

/-- **Reducibility from the ring words of the spider.** -/
theorem reducible_of_leads {w : List ℕ} (h3 : 3 ≤ w.length) (h5 : ∀ x ∈ w, 5 ≤ x)
    (hc : ∀ q, q % 2 = 0 → q + 1 < (ofSizes w).r → (ofSizes w).st ((ofSizes w).ow q) = q)
    (he : w.length % 2 = 1 → (ofSizes w).st (w.length - 1) + 1 = (ofSizes w).r)
    (H : ∀ z : List Color, z.length = (ofSizes w).r → (∀ q, q % 2 = 0 → q + 1 < z.length → z.getD q 0 = c0) →
      (∀ q < z.length, z.getD q 0 ≠ z.getD ((q + 1) % z.length) 0) → Leads (Traces (Ext w)) (trace z)) : Reducible (ofSizes w).conf := by
  have ok := ok_ofSizes h3 h5
  have hr := Wheel.r3 ok
  refine reducible_of_merge h3 h5 (Wheel.spider ok) ⟨0, by omega, rfl, show 0 + 1 < w.length by omega⟩ fun χ e1 e2 e3 adj => ?_
  have hn : (ofSizes w).n = w.length := rfl
  generalize hrr : (ofSizes w).r = r at *
  have gd : ∀ q < r, ((List.range r).map χ).getD q 0 = χ q := fun q hq => by rw [List.getD_eq_getElem _ _ (by simpa using hq)]; simp
  refine H _ (by simp) (fun q h2 hq => ?_) fun q hq => ?_
  · -- the even places have the color of the hub
    rw [List.length_map, List.length_range] at hq
    rw [gd q (by omega)]
    obtain ⟨o1, o2, o3⟩ := ok.ow q (by omega)
    have hst := hc q h2 hq
    by_cases l : (ofSizes w).ow q % 2 = 0 ∧ (ofSizes w).ow q + 1 < (ofSizes w).n
    · rw [e2 q (by omega) ⟨l, h2, by omega⟩]; exact e1 _ o1 l
    · -- the neighbor before is a leg
      have o0 : (ofSizes w).ow q % 2 = 1 := by
        by_contra ho
        have hn : (ofSizes w).ow q = w.length - 1 := by omega
        have := he (by omega)
        rw [← hn, hst] at this; omega
      have hp : (ofSizes w).sc ((ofSizes w).ow q - 1) = (ofSizes w).ow q := by
        unfold Wheel.sc; split_ifs <;> omega
      have hl : ((ofSizes w).ow q - 1) % 2 = 0 ∧ (ofSizes w).ow q - 1 + 1 < (ofSizes w).n := by omega
      have := e3 ((ofSizes w).ow q - 1) (by omega) ⟨hl, by rw [hp, hst]; exact ⟨h2, by omega⟩⟩
      rw [hp, hst] at this
      rw [this]; exact e1 _ (by omega) hl
  · rw [List.length_map, List.length_range] at hq ⊢
    rw [gd q hq, gd _ (Nat.mod_lt _ (by omega))]; exact adj q hq

end Wheels
