module

public import FCT.Bulk.GlueComp

@[expose] public section

/-!
# Pendant faces in the merged gluing

After a contraction a ring face can end up touching only one merged face `u` (its two ring
neighbors and its inner neighbors all merge into `u`). It is not in any glued triangle, so the
plain gluing cannot reach it. A pendant step adds such a face `x` directly: two dead slots `p2`,
`p3` become the boundary edges `(u, x)` and `(x, u)`, both with the digit of `col u ⊕ col x`. The
only condition on `x` is `col x ≠ col u`, so completeness needs just the allowed edge `(u, x)`.
-/

namespace FCT.Bulk

open Glue FCT.Dred

/-- Pendant step: dead slots `p2`, `p3` get the same code `c`, for each `c < 3`. -/
def stepP (W p2 p3 S : ℕ) : ℕ :=
  [0, 1, 2].foldl (fun acc c => Nat.lor acc (gmv W p2 0 p3 0 c c S)) 0

def pends (W : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], S => S
  | (p2, p3, _, _) :: L, S => pends W L (stepP W p2 p3 S)

def okPc (R : List (ℕ × ℕ)) (W : ℕ) (s : PSt) (p2 p3 u x : ℕ) : Bool :=
  decide (p2 < W) && decide (p3 < W) && (p2 != p3) && !s.lv p2 && !s.lv p3 && inR R u x

def doP (s : PSt) (p2 p3 u x : ℕ) : PSt :=
  ⟨Function.update (Function.update s.bd p2 (u, x)) p3 (x, u),
   Function.update (Function.update s.lv p2 true) p3 true, s.E⟩

def cpends (R : List (ℕ × ℕ)) (W : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → PSt → Option PSt
  | [], s => some s
  | (p2, p3, u, x) :: L, s => if okPc R W s p2 p3 u x then cpends R W L (doP s p2 p3 u x) else none

theorem inv_Pc {R : List (ℕ × ℕ)} {W S p2 p3 u x : ℕ} {s : PSt} (hW : W ≤ 40)
    (hok : okPc R W s p2 p3 u x = true) (hI : CInv R W S s) :
    CInv R W (stepP W p2 p3 S) (doP s p2 p3 u x) := by
  simp only [okPc, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨hp2, hp3⟩, hne⟩, hl2⟩, hl3⟩, hux⟩ := hok
  obtain ⟨hL, hC⟩ := hI
  have hxu : inR R x u = true := by
    simp only [inR, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hux ⊢
    obtain ⟨e, he, h⟩ := hux
    exact ⟨e, he, h.symm⟩
  refine ⟨fun q hq hl => ?_, fun col c4 cR => ?_⟩
  · by_cases e3 : q = p3
    · subst e3; simp only [doP, Function.update_self]; exact hxu
    · by_cases e2 : q = p2
      · subst e2; simp only [doP, Function.update_of_ne e3, Function.update_self]; exact hux
      · simp only [doP, Function.update_of_ne e3, Function.update_of_ne e2] at hl ⊢
        exact hL q hq hl
  · set w0 := wordOf W s col
    have hS := hC col c4 cR
    set c := (col u ^^^ col x) - 1 with hc
    have hc3 : c < 3 := xm1_lt (c4 _) (c4 _)
    have hd2 : digit w0 p2 = 0 := by rw [digit_wordOf W s c4 hp2, ite_eq_right (by simp [hl2])]
    have hd3 : digit w0 p3 = 0 := by rw [digit_wordOf W s c4 hp3, ite_eq_right (by simp [hl3])]
    have hg := gmv_mem (a' := c) (b' := c) hW hp2 hp3 hne (by norm_num) (by norm_num) hS
      (wordOf_lt W s c4) hd2 hd3
    have hmem : c ∈ [0, 1, 2] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h := testBit_foldl_lor_mem (fun c => gmv W p2 0 p3 0 c c S) _ [0, 1, 2] 0 c hmem hg
    unfold stepP
    convert h using 2
    unfold wordOf
    apply fromDigits_congr
    intro q hq
    by_cases e3 : q = p3
    · subst e3
      simp only [doP, Function.update_self, ↓reduceIte]
      rw [Nat.xor_comm]
    · by_cases e2 : q = p2
      · subst e2
        simp only [doP, Function.update_of_ne e3, Function.update_self, ↓reduceIte]
        rfl
      · simp only [doP, Function.update_of_ne e3, Function.update_of_ne e2]
        exact (digit_wordOf W s c4 hq).symm

theorem inv_cpends {R : List (ℕ × ℕ)} {W : ℕ} (hW : W ≤ 40) :
    ∀ (pd : List (ℕ × ℕ × ℕ × ℕ)) (s s' : PSt) (S : ℕ),
      CInv R W S s → cpends R W pd s = some s' → CInv R W (pends W pd S) s'
  | [], s, s', S, hI, h => by
    simp only [cpends, Option.some.injEq] at h; subst h; exact hI
  | (p2, p3, u, x) :: L, s, s', S, hI, h => by
    simp only [cpends] at h
    split_ifs at h with hok
    exact inv_cpends hW L _ s' _ (inv_Pc hW hok hI) h

end FCT.Bulk
