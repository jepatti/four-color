import FourColorGeometry.F7.F7ReducibleJ
import FourColorGeometry.F7Kempe.F7CompatJ
import FourColorGeometry.F7Kempe.F7Join

/-! # F7, even hub degree: reducible from one Kempe statement

`JEKempe` is the graph-level statement the even search must deliver: every JE-compatible ring word lies in the Kempe
co-closure of the ring words (same length) that extend into F7 (`Ext`).  Given it, `not_embed_f7_even V`. -/

namespace FourColor

open _root_.List Hypermap

/-- **The JE Kempe statement** (the even analogue of `f7_odd`; SEARCH-ONLY at present). -/
def JEKempe (V : ℕ) : Prop := ∀ w : List Color, CompatJ w → w.length = 2 * V + 11 →
    KempeCoclosure (Sym.F7Link.ExtTr w.length) (trace w)

/-- **Coclosure, at the level of the construction map.** -/
theorem f7_coclosure_cpJ {j V : ℕ} (hj : j = 2 * V) {mask : List Bool} (HB : F7BandsJ j V mask)
    (HK : JEKempe V)
    (et : List Color)
    (h : (cpmap (f7Prog j)).map.CcRingTrace (listMask mask (ctrenum (f7Prog j))) (cpmap (f7Prog j)).cpring et) :
    KempeCoclosure ((cpmap (f7Prog j)).map.RingTrace (cpmap (f7Prog j)).cpring) et := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨hcomp, hzf⟩ := f7_cc_compatJ hj HB hk
  have hlen : ((cpmap (f7Prog j)).cpring.map k).length = j + 11 := by
    rw [length_map, size_ring_cpmap, cprsize_f7M]
  have key := HK _ hcomp (by rw [hlen]; omega)
  rw [hlen] at key
  intro P hP hPet
  obtain ⟨et', ⟨g, w', hw'l, hext, rfl⟩, hP', hz'⟩ := key _ (kempeClosed_zf hP) ⟨hPet, hzf⟩
  refine ⟨_, ?_, hP'⟩
  apply RingTrace.map_edgePerm
  rw [zero_mem_map_edgePerm] at hz'
  let φ : ℕ → Color := fun i => if i < j + 11 then w'.getD i 0 else w'.getD 0 0
  have hwφ : (range (j + 11)).map φ = w' := by
    rw [← f7_getD_range_map w', hw'l]
    apply map_congr_left; intro i hi; simp [φ, mem_range.mp hi]
  have hφw : φ (j + 11) = φ 0 := by simp [φ]
  have htr := trace_range φ (j + 11) (by omega) hφw
  rw [hwφ] at htr
  have hp : ∀ i < j + 11, φ i ≠ φ (i + 1) := by
    intro i hi heq
    apply hz'
    rw [htr]
    exact mem_map.mpr ⟨i, mem_range.mpr hi, by rw [heq, Color.add_self]⟩
  rw [← hwφ] at hext ⊢
  exact f7_ext_ringTrace j hφw hp hext

/-- **The coclosure field for `⟨s, ctr, f7Prog j⟩`**, even hub degree `j + 8 = 2V + 8`, provided the
contract mask satisfies `F7BandsJ`. -/
theorem f7Even_coclosure {j V : ℕ} (hj : j = 2 * V) (HK : JEKempe V) (s : Bool) (ctr : List ℕ)
    (HB : F7BandsJ j V (cfcontractMask ⟨s, ctr, f7Prog j⟩)) : ∀ et : List Color,
    (cfmap ⟨s, ctr, f7Prog j⟩).map.CcRingTrace (cfcontract ⟨s, ctr, f7Prog j⟩)
      (cfring ⟨s, ctr, f7Prog j⟩).reverse et →
    KempeCoclosure ((cfmap ⟨s, ctr, f7Prog j⟩).map.RingTrace (cfring ⟨s, ctr, f7Prog j⟩).reverse) et := by
  intro et ⟨k, hk, het⟩
  change (cpmap (f7Prog j)).map.CcColoring
    (listMask (cfcontractMask ⟨s, ctr, f7Prog j⟩) (ctrenum (f7Prog j))) k at hk
  change et = trace ((cpmap (f7Prog j)).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (f7Prog j)).map.RingTrace
    (cpmap (f7Prog j)).cpring.reverse.reverse) et
  rw [List.reverse_reverse]
  exact f7_coclosure_cpJ hj HB HK et ⟨k, hk, het⟩

/-- Each tree edge of reducer C is, up to orientation, the face pair of a contract edge of `f7CC U`. -/
theorem f7TJ_idx (V : ℕ) : ∀ e ∈ f7TJ (2 * V) V, ∃ i ∈ f7CJ (2 * V),
    (f7C (2 * V)).getD i (0, 0) = e ∨ (f7C (2 * V)).getD i (0, 0) = e.swap := by
  set j := 2 * V with hj
  have hpre : ∀ r, (f7C j).getD (9 + r) (0, 0) =
      (f7BC j (j + 12) 3 (j + 14) 0 (j + 13)).getD r (0, 0) := by
    intro r
    rw [f7C, gD_app_right _ _ _ _ (by simp)]
    simp
  obtain ⟨b, hb⟩ := getD_f7BC_tail (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13)
  have htl : ∀ r, (f7C j).getD (9 + (4 * j + r)) (0, 0) =
      (f7TailC b (3 + j) (j + 14 + j) 0 (j + 13)).getD r (0, 0) := fun r => by rw [hpre, hb]
  have mt : ∀ r, 8 * V + 9 + r ∈ f7CJ j → (f7C j).getD (8 * V + 9 + r) (0, 0) =
      (f7TailC b (3 + j) (j + 14 + j) 0 (j + 13)).getD r (0, 0) := fun r _ => by
    rw [show 8 * V + 9 + r = 9 + (4 * j + r) by omega, htl]
  have m19 : 8 * V + 15 ∈ f7CJ j := (mem_f7CJ j _).mpr (by omega)
  have m20 : 8 * V + 16 ∈ f7CJ j := (mem_f7CJ j _).mpr (by omega)
  have m23 : 8 * V + 19 ∈ f7CJ j := (mem_f7CJ j _).mpr (by omega)
  have m26 : 8 * V + 22 ∈ f7CJ j := (mem_f7CJ j _).mpr (by omega)
  have m32 : 8 * V + 28 ∈ f7CJ j := (mem_f7CJ j _).mpr (by omega)
  have m34 : 8 * V + 30 ∈ f7CJ j := (mem_f7CJ j _).mpr (by omega)
  intro e he
  simp only [f7TJ, mem_append, mem_cons, not_mem_nil, or_false, mem_map, mem_range] at he
  rcases he with ((h|h|h|h|h|h|h|h) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
  · subst h; refine ⟨_, m23, Or.inl ?_⟩
    rw [show 8 * V + 19 = 8 * V + 9 + 10 from rfl, mt 10 m23]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; omega
  · subst h; refine ⟨_, m26, Or.inl ?_⟩
    rw [show 8 * V + 22 = 8 * V + 9 + 13 from rfl, mt 13 m26]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; omega
  · subst h; refine ⟨_, m32, Or.inl ?_⟩
    rw [show 8 * V + 28 = 8 * V + 9 + 19 from rfl, mt 19 m32]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; omega
  · subst h; refine ⟨_, m34, Or.inl ?_⟩
    rw [show 8 * V + 30 = 8 * V + 9 + 21 from rfl, mt 21 m34]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; omega
  · subst h; refine ⟨_, m19, Or.inl ?_⟩
    rw [show 8 * V + 15 = 8 * V + 9 + 6 from rfl, mt 6 m19]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff]; (try simp only [true_and, and_true]) <;> omega
  · subst h; refine ⟨_, m20, Or.inr ?_⟩
    rw [show 8 * V + 16 = 8 * V + 9 + 7 from rfl, mt 7 m20]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero, Prod.ext_iff, Prod.swap]; omega
  · subst h; refine ⟨6, (mem_f7CJ j _).mpr (Or.inl (Or.inr rfl)), Or.inr ?_⟩
    simp [f7C]
  · subst h; refine ⟨0, (mem_f7CJ j _).mpr (Or.inl (Or.inl rfl)), Or.inr ?_⟩
    simp [f7C]
  · refine ⟨12 + 4 * (2 * m), (mem_f7CJ j _).mpr (Or.inr (Or.inr (Or.inl ⟨2 * m, ⟨by omega, by omega⟩, rfl⟩))), Or.inl ?_⟩
    rw [show 12 + 4 * (2 * m) = 9 + (4 * (2 * m) + 3) by omega, hpre,
      (getD_f7BC_blk (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13) (2 * m) (by omega)).2]
  · refine ⟨9 + 4 * (2 * m), (mem_f7CJ j _).mpr (Or.inr (Or.inl ⟨2 * m, ⟨by omega, by omega⟩, rfl⟩)), Or.inr ?_⟩
    rw [hpre,
      (getD_f7BC_blk (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13) (2 * m) (by omega)).1]
    show _ = (2 * m + 3, j + 14 + 2 * m)
    simp only [Prod.mk.injEq]; (try simp only [true_and, and_true]) <;> omega

/-- Each contract edge of `f7CC U` (a `Sp7` pair) is a tree edge, up to orientation. -/
theorem f7TJ_of_sp7 (V : ℕ) {x y : ℕ} (h : Sp7 (2 * V) x y) :
    ∃ e ∈ f7TJ (2 * V) V, (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x) := by
  set j := 2 * V with hj
  unfold Sp7 at h
  have mem : ∀ e, e ∈ [(j + 5, 2 * j + 16), (2 * j + 16, 2 * j + 17), (2 * j + 17, j + 7), (2 * j + 17, j + 9),
      (j + 13, 2 * j + 15), (2 * j + 15, j + 4), (j + 13, j + 11), (j + 11, 1)] → e ∈ f7TJ j V :=
    fun e he => mem_append_left _ (mem_append_left _ he)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx1, hx2, hx3, rfl⟩ | ⟨rfl, hy1, hy2, hy3⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(j + 11, 1), mem _ (by simp), Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨(j + 13, j + 11), mem _ (by simp), Or.inr ⟨rfl, rfl⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 3 := ⟨(x - 3) / 2, by omega⟩
    refine ⟨(j + 14 + 2 * m, 2 * m + 3), mem_append_right _ (mem_map.mpr ⟨m, mem_range.mpr (by omega), rfl⟩),
      Or.inr ⟨by omega, rfl⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, y = j + 14 + 2 * m := ⟨(y - (j + 14)) / 2, by omega⟩
    exact ⟨(j + 13, j + 14 + 2 * m), mem_append_left _ (mem_append_right _
      (mem_map.mpr ⟨m, mem_range.mpr (by omega), rfl⟩)), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(j + 13, 2 * j + 15), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(2 * j + 15, j + 4), mem _ (by simp), Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨(j + 5, 2 * j + 16), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(2 * j + 16, 2 * j + 17), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(2 * j + 17, j + 7), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(2 * j + 17, j + 9), mem _ (by simp), Or.inl ⟨rfl, rfl⟩⟩

/-- **`F7Bands` for the contract `cfF7 U`, every `U`.** -/
theorem f7BandsJ_cfF7J (V : ℕ) : F7BandsJ (2 * V) V (cfcontractMask (cfF7J (2 * V))) := by
  have hms := ctrmsize_f7 (2 * V)
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, hie⟩ := f7TJ_idx V e he
    have hlt : i < 4 * (2 * V) + 32 := by rw [mem_f7CJ] at hi; omega
    refine ⟨i, by rw [hms]; exact hlt, (mask_f7CJ _ i).mpr hi, fun p hp hb => ?_⟩
    rw [bandL_f7J _ hlt hp] at hb
    rcases hie with h | h <;> rw [h] at hb
    · exact hb
    · exact hb.symm
  · intro i _ hbit
    have hiC := (mask_f7CJ _ i).mp hbit
    obtain ⟨x, y, hsp, hb⟩ := bandL_f7CJ _ hiC
    obtain ⟨e, he, hxy⟩ := f7TJ_of_sp7 V hsp
    refine ⟨e, he, fun p hp hbp => ?_⟩
    rcases (hb p hp).mp hbp with rfl | rfl <;> rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
    · exact Or.inr h2.symm
    · exact Or.inl h1.symm

/-- **The coclosure condition for `cfF7J (2V)`, every `V`, from the JE Kempe statement.** -/
theorem f7_hcoJ (V : ℕ) (HK : JEKempe V) : ∀ et : List Color,
    (cfmap (cfF7J (2 * V))).map.CcRingTrace (cfcontract (cfF7J (2 * V))) (cfring (cfF7J (2 * V))).reverse et →
    KempeCoclosure ((cfmap (cfF7J (2 * V))).map.RingTrace (cfring (cfF7J (2 * V))).reverse) et :=
  f7Even_coclosure rfl HK false (f7CJ (2 * V)) (f7BandsJ_cfF7J V)

/-- **F7 with even hub degree `2V + 8` does not embed in a minimal counter-example, given `JEKempe`**
(the graph-level Kempe statement for the JE reducer, still SEARCH-ONLY). -/
theorem not_embed_f7_even (V : ℕ) (HK : JEKempe V)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfF7J (2 * V))).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfF7J (2 * V))).map Gm h
      {z | (cfmap (cfF7J (2 * V))).map.Kernel (cfring (cfF7J (2 * V))) z}) : False :=
  not_embed_f7J_of_coclosure (2 * V) (f7_hcoJ V HK) hmin hpre

end FourColor

