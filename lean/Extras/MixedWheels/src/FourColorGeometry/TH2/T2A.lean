import FourColorGeometry.TH.THB

/-! # A spider with chosen legs and feet, plus a four-edge chain, on any mixed wheel

On the mixed wheel `mwProg mid last` (ring `R`, hub degree `n`) the contract is
(1) a spider: hub – legs (`L i`) – feet (ring names `x` with `F x`, next to the leg), and
(2) a chain `a 0 – a 1 – a 2 – a 3 – a 4` of five faces.
Legality follows from a few conditions on `L`, `F` and the chain (legs apart, a foot touches one leg,
feet apart, no pentagon touches two feet; the chain is apart from the spider, has no shortcut and no
apex). Unlike `MW`, the ring may be odd and feet need not be the even names. -/

namespace FourColor
namespace TH2

open _root_.List Hypermap MW

variable (mid : List Bool) (last : Bool) (L F : ℕ → Bool) (a : ℕ → ℕ)

def SpE (x y : ℕ) : Prop :=
  rq mid last + 1 ≤ y ∧ y < rq mid last + 1 + (mid.length + 2) ∧ L (y - (rq mid last + 1)) = true ∧
    (x = rq mid last + 1 + (mid.length + 2) ∨
      (x < rq mid last + 1 ∧ F x = true ∧ WAdj mid last (rq mid last + 1) (y - (rq mid last + 1)) x))

instance (x y : ℕ) : Decidable (SpE mid last L F x y) := by unfold SpE; infer_instance

def SpS (x y : ℕ) : Prop := SpE mid last L F x y ∨ SpE mid last L F y x

instance (x y : ℕ) : Decidable (SpS mid last L F x y) := by unfold SpS; infer_instance

/-- the chain `a 0 – a 1 – a 2 – a 3 – a 4` -/
def ChS (x y : ℕ) : Prop := ∃ k < 4, (x = a k ∧ y = a (k + 1)) ∨ (x = a (k + 1) ∧ y = a k)

instance (x y : ℕ) : Decidable (ChS a x y) := by unfold ChS; infer_instance

def TS (x y : ℕ) : Prop := SpS mid last L F x y ∨ ChS a x y

instance (x y : ℕ) : Decidable (TS mid last L F a x y) := by unfold TS; infer_instance

def t2CC : List ℕ :=
  (range (mwC mid last).length).filter fun t =>
    decide (TS mid last L F a ((mwC mid last).getD t (0, 0)).1 ((mwC mid last).getD t (0, 0)).2)

def cfT2 : Config := ⟨false, t2CC mid last L F a, mwProg mid last⟩

variable {mid last L F a}

theorem ts_symm {x y : ℕ} (h : TS mid last L F a x y) : TS mid last L F a y x := by
  rcases h with h | ⟨k, hk, h⟩
  · exact Or.inl (Or.symm h)
  · exact Or.inr ⟨k, hk, by tauto⟩

theorem mask_t2 (hm : mid ≠ []) (i : ℕ) :
    (cfcontractMask (cfT2 mid last L F a)).getD i false = true ↔ i ∈ t2CC mid last L F a := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    show i < ctrmsize (mwProg mid last)
    rw [ctrmsize_mw hm]
    simp only [t2CC, mem_filter, mem_range] at h; exact h.1

theorem mem_t2CC {i : ℕ} : i ∈ t2CC mid last L F a ↔ i < (mwC mid last).length ∧
    TS mid last L F a ((mwC mid last).getD i (0, 0)).1 ((mwC mid last).getD i (0, 0)).2 := by
  simp [t2CC]

theorem t2_dart (hm : mid ≠ []) {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfT2 mid last L F a)) :
    TS mid last L F a d.2.1 d.2.2 := by
  obtain ⟨i, hi, hmk, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfT2 mid last L F a).prog = (mwC mid last).length := ctrmsize_mw hm
  have hiC := (mask_t2 hm i).mp hmk
  have hcp : (cfT2 mid last L F a).prog = mwProg mid last := rfl
  have hb := ctrband_eq_band (mwProg mid last) (range (rq mid last + 1))
    (range' (rq mid last + 1) (mid.length + 3))
    (singleMask (ctrmsize (cfT2 mid last L F a).prog) i) (RYH_mw mid last) (mw_isConfig mid last hm).2
    (by rw [← bandL_mw.range_add_eq]; exact nodup_range) (by simp [cprsize_mw])
    (by simp [cpksize_mw]) (by rw [length_singleMask, hcp])
  rw [ctrE_mw mid last hm, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, ← bandL_mw.range_add_eq, length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := (mem_t2CC.mp hiC).2
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact hsp
  · rw [← h, ← h']; exact ts_symm hsp
  · exact absurd (h.symm.trans h') hne

/-! ### The spider -/


def IsLeg (mid : List Bool) (last : Bool) (L : ℕ → Bool) (v : ℕ) : Prop :=
  rq mid last + 1 ≤ v ∧ v < rq mid last + 1 + (mid.length + 2) ∧ L (v - (rq mid last + 1)) = true

/-- spider faces -/
def SpF (mid : List Bool) (last : Bool) (L F : ℕ → Bool) (v : ℕ) : Prop :=
  IsLeg mid last L v ∨ v = rq mid last + 1 + (mid.length + 2) ∨ (v < rq mid last + 1 ∧ F v = true)

theorem sp_struct {x y : ℕ} (h : SpS mid last L F x y) :
    (IsLeg mid last L x ∧ (y = (rq mid last + 1) + (mid.length + 2) ∨ (y < (rq mid last + 1) ∧ F y = true ∧ WAdj mid last (rq mid last + 1) (x - (rq mid last + 1)) y))) ∨
    (IsLeg mid last L y ∧ (x = (rq mid last + 1) + (mid.length + 2) ∨ (x < (rq mid last + 1) ∧ F x = true ∧ WAdj mid last (rq mid last + 1) (y - (rq mid last + 1)) x))) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨⟨h1, h2, h3⟩, h4⟩
  · exact Or.inl ⟨⟨h1, h2, h3⟩, h4⟩

theorem sp_faces {x y : ℕ} (h : SpS mid last L F x y) : SpF mid last L F x ∧ SpF mid last L F y := by
  unfold SpF
  rcases sp_struct h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · refine ⟨Or.inl hx, ?_⟩; rcases hy with hy | ⟨a, b, -⟩ <;> [exact Or.inr (Or.inl hy); exact Or.inr (Or.inr ⟨a, b⟩)]
  · refine ⟨?_, Or.inl hy⟩; rcases hx with hx | ⟨a, b, -⟩ <;> [exact Or.inr (Or.inl hx); exact Or.inr (Or.inr ⟨a, b⟩)]

theorem leg_or {x y : ℕ} (h : SpS mid last L F x y) : IsLeg mid last L x ∨ IsLeg mid last L y := by
  rcases sp_struct h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

theorem not_both {x y : ℕ} (h : SpS mid last L F x y) : ¬ (IsLeg mid last L x ∧ IsLeg mid last L y) := by
  rintro ⟨hx, hy⟩
  rcases sp_struct h with ⟨-, h'⟩ | ⟨-, h'⟩
  · unfold IsLeg at hy; rcases h' with h' | ⟨h', -⟩ <;> omega
  · unfold IsLeg at hx; rcases h' with h' | ⟨h', -⟩ <;> omega

section
variable
  (hLL : ∀ i j, i < (mid.length + 2) → j < (mid.length + 2) → L i = true → L j = true → Str mid last (rq mid last + 1) (mid.length + 2) ((rq mid last + 1) + i) ((rq mid last + 1) + j) → False)
  (hF1 : ∀ x i j, x < (rq mid last + 1) → F x = true → i < (mid.length + 2) → j < (mid.length + 2) → L i = true → L j = true →
    WAdj mid last (rq mid last + 1) i x → WAdj mid last (rq mid last + 1) j x → i = j)
  (hFF : ∀ x y, x < (rq mid last + 1) → y < (rq mid last + 1) → F x = true → F y = true → Str mid last (rq mid last + 1) (mid.length + 2) x y → False)
  (hAp : ∀ c x y, c ∉ mwEx mid last → x < (rq mid last + 1) → y < (rq mid last + 1) → F x = true → F y = true → x ≠ y →
    Str mid last (rq mid last + 1) (mid.length + 2) c x → Str mid last (rq mid last + 1) (mid.length + 2) c y → Str mid last (rq mid last + 1) (mid.length + 2) c ((rq mid last + 1) + (mid.length + 2)) → False)

include hF1 in
theorem sp_mid_hub {x y z : ℕ} (h1 : SpS mid last L F x y) (h2 : SpS mid last L F y z) (hxz : x ≠ z)
    (hy : ¬ IsLeg mid last L y) : y = (rq mid last + 1) + (mid.length + 2) := by
  rcases sp_struct h1 with ⟨hx, hy'⟩ | ⟨hy', -⟩
  · rcases sp_struct h2 with ⟨hy'', -⟩ | ⟨hz, hy''⟩
    · exact absurd hy'' hy
    · rcases hy' with h | ⟨hyR, hyF, hwx⟩
      · exact h
      · rcases hy'' with h | ⟨-, -, hwz⟩
        · exact h
        · exfalso; apply hxz
          obtain ⟨a1, a2, a3⟩ := hx; obtain ⟨b1, b2, b3⟩ := hz
          have := hF1 y _ _ hyR hyF (by omega) (by omega) a3 b3 hwx hwz
          omega
  · exact absurd hy' hy

include hF1 in
theorem sp_no_path5 {f1 f2 f3 f4 f5 f6 : ℕ} (h1 : SpS mid last L F f1 f2) (h2 : SpS mid last L F f2 f3)
    (h3 : SpS mid last L F f3 f4) (h4 : SpS mid last L F f4 f5) (h5 : SpS mid last L F f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  by_cases hl2 : IsLeg mid last L f2
  · have n3 : ¬ IsLeg mid last L f3 := fun h => not_both h2 ⟨hl2, h⟩
    have l4 := (leg_or h3).resolve_left n3
    have n5 : ¬ IsLeg mid last L f5 := fun h => not_both h4 ⟨l4, h⟩
    have e3 := sp_mid_hub hF1 h2 h3 (by tauto) n3
    have e5 := sp_mid_hub hF1 h4 h5 (by tauto) n5
    exact hnd.2.2.1.2.1 (e3.trans e5.symm)
  · have e2 := sp_mid_hub hF1 h1 h2 (by tauto) hl2
    have l3 := (leg_or h2).resolve_left hl2
    have n4 : ¬ IsLeg mid last L f4 := fun h => not_both h3 ⟨l3, h⟩
    have e4 := sp_mid_hub hF1 h3 h4 (by tauto) n4
    exact hnd.2.1.2.1 (e2.trans e4.symm)

/-- a non-leg end of a spider edge at a leg is a foot or the hub -/
theorem sp_end {x y : ℕ} (h : SpS mid last L F x y) (hx : IsLeg mid last L x) :
    y = (rq mid last + 1) + (mid.length + 2) ∨ (y < (rq mid last + 1) ∧ F y = true) := by
  rcases sp_struct h with ⟨-, hy⟩ | ⟨hy, -⟩
  · rcases hy with h | ⟨a, b, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, b⟩
  · exact absurd ⟨hx, hy⟩ (not_both h)

include hF1 hAp in
theorem sp_no_apex {f1 f2 f3 f4 f5 c : ℕ} (hc : c ∉ mwEx mid last)
    (h1 : SpS mid last L F f1 f2) (h2 : SpS mid last L F f2 f3) (h3 : SpS mid last L F f3 f4)
    (h4 : SpS mid last L F f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : Str mid last (rq mid last + 1) (mid.length + 2) c f1) (a3 : Str mid last (rq mid last + 1) (mid.length + 2) c f3) (a5 : Str mid last (rq mid last + 1) (mid.length + 2) c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  by_cases hl2 : IsLeg mid last L f2
  · have n3 : ¬ IsLeg mid last L f3 := fun h => not_both h2 ⟨hl2, h⟩
    have l4 := (leg_or h3).resolve_left n3
    have e3 := sp_mid_hub hF1 h2 h3 (by tauto) n3
    have n1 : ¬ IsLeg mid last L f1 := fun h => not_both h1 ⟨h, hl2⟩
    have n5 : ¬ IsLeg mid last L f5 := fun h => not_both h4 ⟨l4, h⟩
    rcases sp_end (Or.symm h1) hl2 with e1 | ⟨r1, F1⟩
    · exact hnd.1.2.1 (e1.trans e3.symm)
    rcases sp_end h4 l4 with e5 | ⟨r5, F5⟩
    · exact hnd.2.2.1.2 (e3.trans e5.symm)
    exact hAp c f1 f5 hc r1 r5 F1 F5 hnd.1.2.2.2 a1 a5 (e3 ▸ a3)
  · have e2 := sp_mid_hub hF1 h1 h2 (by tauto) hl2
    have l3 := (leg_or h2).resolve_left hl2
    have n4 : ¬ IsLeg mid last L f4 := fun h => not_both h3 ⟨l3, h⟩
    have e4 := sp_mid_hub hF1 h3 h4 (by tauto) n4
    exact hnd.2.1.2.1 (e2.trans e4.symm)

include hLL hF1 hFF in
theorem sp_no_tri {x y z : ℕ} (h1 : SpS mid last L F x y) (h2 : SpS mid last L F y z)
    (h3 : Str mid last (rq mid last + 1) (mid.length + 2) z x) : False := by
  by_cases hy : IsLeg mid last L y
  · rcases sp_end (Or.symm h1) hy with ex | ⟨xr, xF⟩ <;> rcases sp_end h2 hy with ez | ⟨zr, zF⟩
    · subst ex; rw [ez] at h3; exact str_irrefl h3
    · subst ex; exact str_hub_ring zr (str_symm h3)
    · subst ez; exact str_hub_ring xr h3
    · exact hFF z x zr xr zF xF h3
  · have lx := (leg_or h1).resolve_right hy
    have lz := (leg_or h2).resolve_left hy
    obtain ⟨x1, x2, x3⟩ := lx
    obtain ⟨z1, z2, z3⟩ := lz
    obtain ⟨i, rfl⟩ : ∃ i, x = (rq mid last + 1) + i := ⟨x - (rq mid last + 1), by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, z = (rq mid last + 1) + j := ⟨z - (rq mid last + 1), by omega⟩
    simp only [Nat.add_sub_cancel_left] at x3 z3
    exact hLL j i (by omega) (by omega) z3 x3 h3

end

end TH2
end FourColor
