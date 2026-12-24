module

public import FCT.Bulk.GluePend

@[expose] public section

/-!
# Pinched merged boundaries

When a contraction merges two ring faces into one face `u`, the merged boundary is pinched at
`u` (a figure eight): the glued triangles form two disks meeting only at `u`, and edge-by-edge
growth from one disk never reaches the other. In edge-digit coordinates the ring word is just
the two disks' words side by side, so the second disk can be started as a 2-gon `(u, a, u)` at
the pinch face: that is exactly a pendant step (two dead slots get the same code), after which
the usual Y/H steps grow it. So the run is a first Y/H phase followed by phases of
(pendant steps, Y/H steps). Completeness follows from the invariants already proved.
-/

namespace FCT.Bulk

open Glue FCT.Dred

/-- A phase: pendant steps, then Y/H steps (with the new faces of the Y steps). -/
abbrev Phase := List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List ℕ

def runPh (W : ℕ) : List Phase → ℕ → ℕ
  | [], S => S
  | (pd, ops, _) :: L, S => runPh W L (run W ops (pends W pd S))

/-- The glued set with phases before the final swaps. -/
def goodQ (W k : ℕ) (st : List (ℕ × ℕ × ℕ)) (ph : List Phase) (sw : List (ℕ × ℕ)) : ℕ :=
  proj W (k - 1) (swaps W sw (runPh W ph (run W st (init W))))

def cph (R : List (ℕ × ℕ)) (W : ℕ) : List Phase → PSt → Option PSt
  | [], s => some s
  | (pd, ops, xs) :: L, s =>
    match cpends R W pd s with
    | some s1 => match cpsim R W ops xs s1 with
      | some s2 => cph R W L s2
      | none => none
    | none => none

def cplanOKQ (R : List (ℕ × ℕ)) (mu : List ℕ) (W k : ℕ) (ops : List (ℕ × ℕ × ℕ)) (xs : List ℕ)
    (ph : List Phase) (sw : List (ℕ × ℕ)) : Bool :=
  decide (3 ≤ W) && decide (W ≤ 40) && decide (2 ≤ k) && decide (k ≤ W) &&
  match xs with
  | x0 :: x1 :: x2 :: xs' =>
    inR R x0 x1 && inR R x1 x2 && inR R x2 x0 &&
    match cpsim R W ops xs' (pinit x0 x1 x2) with
    | some s => match cph R W ph s with
      | some s1 => match pswaps W sw s1 with
        | some s' => cfinOK mu W k s'
        | none => false
      | none => false
    | none => false
  | _ => false

theorem inv_cph {R : List (ℕ × ℕ)} {W : ℕ} (hW : W ≤ 40) :
    ∀ (ph : List Phase) (s s' : PSt) (S : ℕ),
      CInv R W S s → cph R W ph s = some s' → CInv R W (runPh W ph S) s'
  | [], s, s', S, hI, h => by
    simp only [cph, Option.some.injEq] at h; subst h; exact hI
  | (pd, ops, xs) :: L, s, s', S, hI, h => by
    simp only [cph] at h
    split at h
    · rename_i s1 hs1
      split at h
      · rename_i s2 hs2
        exact inv_cph hW L s2 s' _ (inv_cpsim hW ops xs s1 s2 _ (inv_cpends hW pd s s1 S hI hs1) hs2) h
      · exact absurd h (by simp)
    · exact absurd h (by simp)

/-- **Completeness of the gluing with pendant/pinch phases.** -/
theorem cglue_completeQ {R : List (ℕ × ℕ)} {mu : List ℕ} {W k : ℕ} {ops : List (ℕ × ℕ × ℕ)}
    {xs : List ℕ} {ph : List (List (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ) × List ℕ)} {sw : List (ℕ × ℕ)}
    (hplan : cplanOKQ R mu W k ops xs ph sw = true)
    {col : ℕ → ℕ} (c4 : ∀ x, col x < 4) (cR : ∀ e ∈ R, col e.1 ≠ col e.2) {v : List ℕ}
    (hg : ∀ t, Dred.get v t < 4) (hring : ∀ i < k, Dred.get v i = col (Dred.get mu i)) :
    (goodQ W k ops ph sw).testBit (dI v (k - 1)) = true := by
  unfold cplanOKQ at hplan
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hplan
  obtain ⟨⟨⟨⟨h3, hW⟩, hk2⟩, hkW⟩, hrest⟩ := hplan
  match xs, hrest with
  | x0 :: x1 :: x2 :: xs', hrest =>
    simp only [Bool.and_eq_true] at hrest
    obtain ⟨⟨⟨h01, h12⟩, h20⟩, hrest⟩ := hrest
    split at hrest
    · rename_i s hs
      split at hrest
      · rename_i s1 hs1
        split at hrest
        · rename_i s' hs'
          have I0 := inv_initc hW h3 h01 h12 h20
          have I1 := inv_cpsim hW ops xs' _ s _ I0 hs
          have I1' := inv_cph hW ph s s1 _ I1 hs1
          obtain ⟨-, I2⟩ := inv_cpswaps hW sw s1 s' _ I1' hs'
          have hS := I2 col c4 cR
          set w0 := wordOf W s' col
          have hp := proj_mem hW (show k - 1 < W by omega) hS (wordOf_lt W s' c4)
          unfold goodQ
          convert hp using 2
          simp only [cfinOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
            Bool.or_eq_true] at hrest
          obtain ⟨hlv, hbd⟩ := hrest
          have hdlt : dI v (k - 1) < 3 ^ W :=
            lt_of_lt_of_le (dI_lt' hg) (Nat.pow_le_pow_right (by norm_num) (by omega))
          have hf3 : ∀ r, Function.update (fun r => digit w0 r) (k - 1) 0 r < 3 :=
            upd_lt (fun r => digit_lt w0 r) (by norm_num)
          apply eq_of_digits W _ _ hdlt (fromDigits_lt _ hf3 W)
          intro q hq
          rw [digit_upd hf3 hq]
          by_cases e : q = k - 1
          · subst e
            rw [Function.update_self, digit_big (dI_lt' hg) le_rfl]
          · rw [Function.update_of_ne e, digit_wordOf W s' c4 hq]
            by_cases hqk : q < k - 1
            · have hl : s'.lv q = true := by have := hlv q hq; rw [this]; simp; omega
              simp only [hl, ↓reduceIte]
              rw [digit_dI' hg hqk]
              have hmod : (q + 1) % k = q + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hring q (by omega), hring (q + 1) (by omega)]
              rcases hbd q (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · rw [e1, e2, hmod, Nat.xor_comm]
              · rw [e1, e2, hmod]
            · have hl : s'.lv q = false := by have := hlv q hq; rw [this]; simp; omega
              simp only [hl, Bool.false_eq_true, ↓reduceIte]
              rw [digit_big (dI_lt' hg) (by omega)]
        · exact absurd hrest (by simp)
      · exact absurd hrest (by simp)
    · exact absurd hrest (by simp)

end FCT.Bulk
