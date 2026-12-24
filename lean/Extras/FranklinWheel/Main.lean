module

public import FranklinWheel.Merge
public import FranklinWheel.Cycle

@[expose] public section

/-!
# Franklin's wheel is not in a minimal counterexample

Color the merged map (`Merge`): the odd ring faces round the wheel all get one color `B`.
Read on the collapsed map `O`, color the hub `B` and the wheel faces from their two-color lists
(`cycle_list`). That fails only for odd `n` with all even ring faces one color `t`; then a Kempe
switch at the collapsed node either breaks that (case A), or recolors the last corner alone, and
an explicit coloring finishes (case B).
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

theorem xor_bad : ∀ t B b : Fin 4, t ≠ B → b ≠ B → ¬ (t ^^^ B = 0 ∨ t ^^^ B = t ^^^ b) := by decide
theorem xor_bad' : ∀ t B b : Fin 4, t ≠ B → b ≠ B → ¬ (B ^^^ t = 0 ∨ B ^^^ t = t ^^^ b) := by decide
theorem xor_tb : ∀ t b : Fin 4, t ^^^ (t ^^^ b) = b := by decide
theorem xor_last : ∀ t B b : Fin 4, t ≠ B → b ≠ B → b ≠ t →
    B ^^^ (t ^^^ b) ≠ B ∧ B ^^^ (t ^^^ b) ≠ t ∧ B ^^^ (t ^^^ b) ≠ b := by decide
theorem third : ∀ B t : Fin 4, ∃ b, b ≠ B ∧ b ≠ t := by decide

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : D} {n : ℕ}

namespace FranklinAt

variable (h : G.FranklinAt x n) (hp : G.Plain)
include h hp

/-- Color the hub `h0` and the wheel faces `w`, given a coloring of the collapsed map. -/
theorem ext_general {κ : {z // G.Outer (G.KN x n) z} → Fin 4}
    (hκ : (G.shrink (G.Outer (G.KN x n))).Coloring κ) (h0 : Fin 4) (w : ℕ → Fin 4)
    (hhub : ∀ k < n, w k ≠ h0) (hcyc : ∀ k < n, w k ≠ w (nxt n k))
    (hring : ∀ k < n, ∀ j, 2 ≤ j → j + 2 ≤ wsize n k → w k ≠ liftCol κ (G.rr x n (pos n k j))) :
    G.FourColorable := by
  have h5 := h.hn5
  let col : ℕ → Fin 4 := fun i =>
    if i = 0 then h0 else if i ≤ n then w (i - 1) else liftCol κ (G.rr x n (i - 1 - n))
  refine h.kernel_glue hp hκ col (fun q _ => ?_) (fun k hk j hj => ?_)
  · simp only [col]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 2; omega
  · have c1 : col (1 + k) = w k := by
      simp only [col]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
    rw [c1]
    rcases sideReg_cases hj with ⟨-, e⟩ | e | e | ⟨j2, jl, e⟩
    · rw [e]; exact hhub k hk
    · have hpk := prv_lt (by omega : 0 < n) hk
      have : col (1 + prv n k) = w (prv n k) := by
        simp only [col]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
      rw [e, this]; have := hcyc _ hpk; rw [nxt_prv (by omega) hk] at this; exact this.symm
    · have hnk := nxt_lt (by omega : 0 < n) hk
      have : col (1 + nxt n k) = w (nxt n k) := by
        simp only [col]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
      rw [e, this]; exact hcyc k hk
    · have : col (1 + n + pos n k j) = liftCol κ (G.rr x n (pos n k j)) := by
        simp only [col]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 2; omega
      rw [e, this]; exact hring k hk j j2 jl

theorem lc_eq {κ : {z // G.Outer (G.KN x n) z} → Fin 4} {q : ℕ} (hq : q < 2 * n - 2) :
    liftCol κ (G.rr x n q) = κ (h.rO hp hq) := liftCol_of κ _

/-- The generic case: odd ring faces colored `B`, and the even ones not all alike (or `n`
even). -/
theorem ext_of_ring {κ : {z // G.Outer (G.KN x n) z} → Fin 4}
    (hκ : (G.shrink (G.Outer (G.KN x n))).Coloring κ) (B : Fin 4)
    (hodd : ∀ q < 2 * n - 2, q % 2 = 1 → liftCol κ (G.rr x n q) = B)
    (hgood : n % 2 = 0 ∨ ∃ k < n, liftCol κ (G.rr x n (ev n k)) ≠ liftCol κ (G.rr x n (ev n 0))) :
    G.FourColorable := by
  have h5 := h.hn5
  let a : ℕ → Fin 4 := fun k => liftCol κ (G.rr x n (ev n k))
  have ha : ∀ k < n, a k ≠ B := by
    intro k hk
    obtain ⟨e1, e2⟩ := ev_lt h5 hk
    have := h.ring_ne hp hκ e1
    rw [← h.lc_eq hp (κ := κ) e1, ← h.lc_eq hp (κ := κ) (rnx_lt h5 e1), hodd _ (rnx_lt h5 e1)
      (by have := rnx_parity h5 e1; omega)] at this
    exact this
  obtain ⟨w, hw⟩ := cycle_list (by omega) B a ha hgood
  refine h.ext_general hp hκ B w (fun k hk => (hw k hk).1) (fun k hk => (hw k hk).2.2)
    (fun k hk j j2 jl => ?_)
  rcases pos_parity h5 hk j2 jl with ho | he
  · rw [hodd _ (pos_lt h5 hk j2 jl) ho]; exact (hw k hk).1
  · rw [he]; exact (hw k hk).2.1

end FranklinAt

/-- **A clean Franklin wheel makes the map colorable**, once the merged map is colored. -/
theorem FranklinAt.colorable {D : Type} [DecidableEq D] [Finite D] {G : Map D} {x : D} {n : ℕ}
    (h : G.FranklinAt x n) (hM : G.Planar) (hp : G.Plain)
    (hmc : (G.merge (G.WheelKeep x n)).FourColorable) : G.FourColorable := by
  classical
  have h5 := h.hn5
  obtain ⟨κs, hκ⟩ := hmc
  set O := G.shrink (G.Outer (G.KN x n))
  set κO : {z // G.Outer (G.KN x n) z} → Fin 4 := fun z => liftCol κs z.1
  have hO : O.Coloring κO := h.coloring_O hp (fun z => (hκ z).1) hκ
  set B := liftCol κs ((⇑G.f)^[n - 1] x)
  have lcO : ∀ q < 2 * n - 2, liftCol κO (G.rr x n q) = liftCol κs (G.rr x n q) := fun q hq =>
    liftCol_of κO (h.outer_rr hp hq)
  have hodd : ∀ q < 2 * n - 2, q % 2 = 1 → liftCol κO (G.rr x n q) = B := fun q hq ho => by
    rw [lcO q hq]; exact h.corner_B hp (fun z => (hκ z).1) hq ho
  by_cases hg : n % 2 = 0 ∨ ∃ k < n, liftCol κO (G.rr x n (ev n k)) ≠ liftCol κO (G.rr x n (ev n 0))
  · exact h.ext_of_ring hp hO B hodd hg
  push Not at hg
  obtain ⟨hn2, hall⟩ := hg
  -- the bad case: `n` odd, every even ring face colored `t`
  have hN0 : 0 < 2 * n - 2 := by omega
  set r0 := h.rO hp hN0
  set t := liftCol κO (G.rr x n 0)
  have ev0 : ev n 0 = 0 := by unfold ev; split_ifs <;> omega
  have hev : ∀ q < 2 * n - 2, q % 2 = 0 → liftCol κO (G.rr x n q) = t := by
    intro q hq he
    obtain ⟨k, hk, rfl⟩ := even_ev h5 hq he
    rw [hall k (by omega), ev0]
  have htB : t ≠ B := by
    have := h.ring_ne hp hO hN0
    rw [← h.lc_eq hp (κ := κO) hN0, ← h.lc_eq hp (κ := κO) (rnx_lt h5 hN0), hodd _ (rnx_lt h5 hN0) (by unfold rnx; split_ifs <;> omega)]
      at this
    exact this
  obtain ⟨b, hbB, hbt⟩ := third B t
  set cc := t ^^^ b
  have hOp : O.Plain := plain_shrink G hp (G.outer_eclosed hp _)
  have hOP : O.Planar := planar_shrink G hp (G.outer_eclosed hp _) hM
  have rdq : ∀ {q} (hq : q < 2 * n - 2), O.rd r0 q = h.rO hp hq := fun hq => h.ring_rd hp hq
  have cls : ∀ {i j} (hi : i < 2 * n - 2) (hj : j < 2 * n - 2), O.RingLink κO cc r0 i j →
      liftCol κO (G.rr x n i) ^^^ liftCol κO (G.rr x n j) = 0 ∨
      liftCol κO (G.rr x n i) ^^^ liftCol κO (G.rr x n j) = cc := by
    intro i j hi hj hl
    have := ringLink_class O hO cc r0 hl
    rwa [rdq hi, rdq hj, ← h.lc_eq hp (κ := κO) hi, ← h.lc_eq hp (κ := κO) hj] at this
  by_cases hA : ∃ k1 < n, ∃ k2 < n, ¬ O.RingLink κO cc r0 (ev n k1) (ev n k2)
  · -- case A: switch the class of one even ring face
    obtain ⟨k1, hk1, k2, hk2, hnl⟩ := hA
    obtain ⟨e1, e1e⟩ := ev_lt h5 hk1
    obtain ⟨e2, e2e⟩ := ev_lt h5 hk2
    let S : ℕ → Prop := fun i => O.RingLink κO cc r0 (ev n k1) i
    have hS : ∀ i j, O.RingLink κO cc r0 i j → (S i ↔ S j) := fun i j hij =>
      ⟨fun hi => (ringLink_equiv O κO cc r0).trans hi hij,
       fun hj => (ringLink_equiv O κO cc r0).trans hj ((ringLink_equiv O κO cc r0).symm hij)⟩
    obtain ⟨κ1, hκ1, hv⟩ : ∃ κ, O.Coloring κ ∧ ∀ i, κ (O.rd r0 i) = if S i then κO (O.rd r0 i) ^^^ cc else κO (O.rd r0 i) :=
      ⟨_, ringSwitch_coloring O hOp hO cc r0 S, ringSwitch_rd O κO cc r0 hS⟩
    have v1 : ∀ {q} (hq : q < 2 * n - 2), liftCol κ1 (G.rr x n q) =
        if S q then liftCol κO (G.rr x n q) ^^^ cc else liftCol κO (G.rr x n q) := by
      intro q hq
      have := hv q; rw [rdq hq] at this
      rw [h.lc_eq hp hq, h.lc_eq hp hq, this]
    have nS : ∀ q < 2 * n - 2, q % 2 = 1 → ¬ S q := by
      intro q hq ho hs
      have := cls e1 hq hs
      rw [hev _ e1 e1e, hodd q hq ho] at this
      exact xor_bad t B b htB hbB this
    refine h.ext_of_ring hp hκ1 B (fun q hq ho => by rw [v1 hq, ite_eq_right (nS q hq ho)]; exact hodd q hq ho)
      (Or.inr ?_)
    have a1 : liftCol κ1 (G.rr x n (ev n k1)) = b := by
      rw [v1 e1, ite_eq_left ((ringLink_equiv O κO cc r0).refl _), hev _ e1 e1e]; exact xor_tb t b
    have a2 : liftCol κ1 (G.rr x n (ev n k2)) = t := by
      rw [v1 e2, ite_eq_right hnl, hev _ e2 e2e]
    by_cases hc : liftCol κ1 (G.rr x n (ev n k1)) = liftCol κ1 (G.rr x n (ev n 0))
    · exact ⟨k2, hk2, by rw [← hc, a1, a2]; exact hbt.symm⟩
    · exact ⟨k1, hk1, hc⟩
  · -- case B: all even ring faces linked; recolor the last corner alone
    push Not at hA
    have hL : O.RingLink κO cc r0 0 (2 * n - 4) := by
      have := hA 0 (by omega) (n - 1) (by omega)
      rwa [ev0, show ev n (n - 1) = 2 * n - 4 by unfold ev; split_ifs <;> omega] at this
    have hl3 : 2 * n - 3 < 2 * n - 2 := by omega
    let S : ℕ → Prop := fun i => O.RingLink κO cc r0 (2 * n - 3) i
    have hS : ∀ i j, O.RingLink κO cc r0 i j → (S i ↔ S j) := fun i j hij =>
      ⟨fun hi => (ringLink_equiv O κO cc r0).trans hi hij,
       fun hj => (ringLink_equiv O κO cc r0).trans hj ((ringLink_equiv O κO cc r0).symm hij)⟩
    obtain ⟨κ2, hκ2, hv⟩ : ∃ κ, O.Coloring κ ∧ ∀ i, κ (O.rd r0 i) = if S i then κO (O.rd r0 i) ^^^ cc else κO (O.rd r0 i) :=
      ⟨_, ringSwitch_coloring O hOp hO cc r0 S, ringSwitch_rd O κO cc r0 hS⟩
    have v2 : ∀ {q} (hq : q < 2 * n - 2), liftCol κ2 (G.rr x n q) =
        if S q then liftCol κO (G.rr x n q) ^^^ cc else liftCol κO (G.rr x n q) := by
      intro q hq
      have := hv q; rw [rdq hq] at this
      rw [h.lc_eq hp hq, h.lc_eq hp hq, this]
    have per : 2 * n - 2 ≤ minimalPeriod O.n r0 := h.period_ge hp
    have nS : ∀ q < 2 * n - 2, q ≠ 2 * n - 3 → ¬ S q := by
      intro q hq hne hs
      by_cases he : q % 2 = 0
      · have := cls hl3 hq hs
        rw [hodd _ hl3 (by omega), hev q hq he] at this
        exact xor_bad' t B b htB hbB this
      · have hl' : O.RingLink κO cc r0 q (2 * n - 3) := (ringLink_equiv O κO cc r0).symm hs
        have := ringLink_noncross O hOP hOp κO cc r0 (i := 0) (j := q) (l := 2 * n - 4)
          (m := 2 * n - 3) (by omega) (by omega) (by omega) (by omega) hL hl'
        have := cls hN0 hq this
        rw [hodd q hq (by omega)] at this
        exact xor_bad t B b htB hbB this
    have last : liftCol κ2 (G.rr x n (2 * n - 3)) = B ^^^ (t ^^^ b) := by
      rw [v2 hl3, ite_eq_left ((ringLink_equiv O κO cc r0).refl _), hodd _ hl3 (by omega)]
    have other : ∀ q < 2 * n - 2, q ≠ 2 * n - 3 →
        liftCol κ2 (G.rr x n q) = liftCol κO (G.rr x n q) := fun q hq hne => by
      rw [v2 hq, ite_eq_right (nS q hq hne)]
    obtain ⟨l1, l2, l3⟩ := xor_last t B b htB hbB hbt
    let w : ℕ → Fin 4 := fun k => if k + 1 = n then B else if k % 2 = 0 then b else B ^^^ (t ^^^ b)
    refine h.ext_general hp hκ2 t w (fun k hk => ?_) (fun k hk => ?_) (fun k hk j j2 jl => ?_)
    · simp only [w]; split_ifs
      · exact htB.symm
      · exact hbt
      · exact l2
    · simp only [w, nxt]
      split_ifs <;> first | omega | exact hbB.symm | exact hbB | exact l3 | exact l3.symm | exact l1 | exact l1.symm
    · have hpl := pos_lt h5 hk j2 jl
      obtain ⟨pl1, pl2⟩ := pos_last h5 hk j2 jl
      by_cases h3 : pos n k j = 2 * n - 3
      · rw [h3, last]
        rcases pl1 h3 with rfl | hk1
        · simp only [w]; split_ifs <;> first | omega | exact l3.symm | exact l1.symm
        · simp only [w]; rw [ite_eq_left hk1]; exact l1.symm
      · rw [other _ hpl h3]
        rcases Nat.mod_two_eq_zero_or_one (pos n k j) with he | ho
        · rw [hev _ hpl he]; simp only [w]; split_ifs
          · exact htB.symm
          · exact hbt
          · exact l2
        · rw [hodd _ hpl ho]
          have hk1 : k + 1 ≠ n := fun e => h3 (pl2 e ho)
          simp only [w]; rw [ite_eq_right hk1]; split_ifs
          · exact hbB
          · exact l1

end Map

end FCT
