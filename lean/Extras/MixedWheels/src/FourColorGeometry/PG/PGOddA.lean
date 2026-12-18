import FourColorGeometry.PG.PGReducer

/-! # Gap wheel, odd hub degree: the two-part contract and its legality

`j` even.  Contract (1) the spider (hub – even wheel faces – their feet) and (2) the path
`z – w_{j+1} – r_{j+1}`, i.e. the face pairs `(2j+5, 2)` and `(2j+5, 4)`.  The two parts share no
face, so every chain of contract edges stays in one part; part (2) has three faces only. -/

namespace FourColor
namespace PG

open _root_.List Hypermap StromquistPort MW

/-- part (2): `z = 2` and `r_{j+1} = 4` with the last wheel face `w_{j+1} = 2j+5` -/
def ZpS (j x y : ℕ) : Prop :=
  (x = 2 * j + 5 ∧ (y = 2 ∨ y = 4)) ∨ (y = 2 * j + 5 ∧ (x = 2 ∨ x = 4))

instance (j x y : ℕ) : Decidable (ZpS j x y) := by unfold ZpS; infer_instance

/-- the two-part contract relation -/
def TS (j x y : ℕ) : Prop := SpS j x y ∨ ZpS j x y

instance (j x y : ℕ) : Decidable (TS j x y) := by unfold TS; infer_instance

def pgCC2 (j : ℕ) : List ℕ :=
  (range (pgC j).length).filter fun t =>
    decide (TS j ((pgC j).getD t (0, 0)).1 ((pgC j).getD t (0, 0)).2)

/-- **The gap configuration with its two-part contract.** -/
def cfPG2 (j : ℕ) : Config := ⟨false, pgCC2 j, pgProg j⟩

theorem mask_pg2 (j i : ℕ) :
    (cfcontractMask (cfPG2 j)).getD i false = true ↔ i ∈ pgCC2 j := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    show i < ctrmsize (pgProg j)
    rw [ctrmsize_pg]
    simp only [pgCC2, mem_filter, mem_range] at h; exact h.1

theorem mem_pgCC2 {j i : ℕ} : i ∈ pgCC2 j ↔ i < (pgC j).length ∧
    TS j ((pgC j).getD i (0, 0)).1 ((pgC j).getD i (0, 0)).2 := by
  simp [pgCC2]

theorem pg_dart2 (j : ℕ) {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfPG2 j)) : TS j d.2.1 d.2.2 := by
  obtain ⟨i, hi, hmk, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfPG2 j).prog = (pgC j).length := ctrmsize_pg j
  have hiC := (mask_pg2 j i).mp hmk
  have hcp : (cfPG2 j).prog = pgProg j := rfl
  have hb := ctrband_eq_band (pgProg j) (range (j + 4)) (range' (j + 4) (j + 3))
    (singleMask (ctrmsize (cfPG2 j).prog) i) (RYH_pg j) (pg_isConfig j).2
    (by rw [← range_add_pg]; exact nodup_range) (by simp [cprsize_pg])
    (by simp [cpksize_pg]) (by rw [length_singleMask, hcp])
  rw [ctrE_pg j, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, ← range_add_pg, length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := (mem_pgCC2.mp hiC).2
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact hsp
  · rw [← h, ← h']
    rcases hsp with hs | hs
    · exact Or.inl (Or.symm hs)
    · right; unfold ZpS at hs ⊢; omega
  · exact absurd (h.symm.trans h') hne

/-! ### The two parts are apart -/

def Zf (j x : ℕ) : Prop := x = 2 ∨ x = 4 ∨ x = 2 * j + 5

variable {j : ℕ}

theorem zp_faces {x y : ℕ} (h : ZpS j x y) : Zf j x ∧ Zf j y := by unfold ZpS at h; unfold Zf; omega

theorem sp_not_zf (hj : j % 2 = 0) (hj2 : 2 ≤ j) {x y : ℕ} (h : SpS j x y) : ¬ Zf j x ∧ ¬ Zf j y := by
  have key : ∀ a b, SpE j a b → ¬ Zf j a ∧ ¬ Zf j b := by
    intro a b h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have k := ft_cases (j := j) (b - (j + 4))
    constructor
    · intro hz; unfold Zf at hz; omega
    · intro hz; unfold Zf at hz; omega
  rcases h with h | h
  · exact key x y h
  · exact (key y x h).symm

theorem zf_four {a b c d : ℕ} (ha : Zf j a) (hb : Zf j b) (hc : Zf j c) (hd : Zf j d)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : False := by
  unfold Zf at ha hb hc hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;> omega

theorem t_fwd_sp (hj : j % 2 = 0) (hj2 : 2 ≤ j) {a b c : ℕ} (h1 : SpS j a b) (h2 : TS j b c) : SpS j b c := by
  rcases h2 with h | h
  · exact h
  · exact absurd (zp_faces h).1 (sp_not_zf hj hj2 h1).2

theorem t_fwd_zp (hj : j % 2 = 0) (hj2 : 2 ≤ j) {a b c : ℕ} (h1 : ZpS j a b) (h2 : TS j b c) : ZpS j b c := by
  rcases h2 with h | h
  · exact absurd (zp_faces h1).2 (sp_not_zf hj hj2 h).1
  · exact h

theorem t_no_path5 (hj : j % 2 = 0) (hj2 : 2 ≤ j) {f1 f2 f3 f4 f5 f6 : ℕ} (h1 : TS j f1 f2) (h2 : TS j f2 f3)
    (h3 : TS j f3 f4) (h4 : TS j f4 f5) (h5 : TS j f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  rcases h1 with s1 | z1
  · have s2 := t_fwd_sp hj hj2 s1 h2; have s3 := t_fwd_sp hj hj2 s2 h3
    have s4 := t_fwd_sp hj hj2 s3 h4; have s5 := t_fwd_sp hj hj2 s4 h5
    exact sp_no_path5 s1 s2 s3 s4 s5 hnd
  · have z2 := t_fwd_zp hj hj2 z1 h2; have z3 := t_fwd_zp hj hj2 z2 h3
    have a := zp_faces z1; have b := zp_faces z3
    simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
    exact zf_four a.1 a.2 b.1 b.2 hnd.1.1 hnd.1.2.1 hnd.1.2.2.1 hnd.2.1.1 hnd.2.1.2.1 hnd.2.2.1.1

theorem t_no_apex (hj : j % 2 = 0) (hj2 : 2 ≤ j) {f1 f2 f3 f4 f5 c : ℕ}
    (h1 : TS j f1 f2) (h2 : TS j f2 f3) (h3 : TS j f3 f4) (h4 : TS j f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : S j c f1) (a3 : S j c f3) (a5 : S j c f5) : False := by
  rcases h1 with s1 | z1
  · have s2 := t_fwd_sp hj hj2 s1 h2; have s3 := t_fwd_sp hj hj2 s2 h3; have s4 := t_fwd_sp hj hj2 s3 h4
    exact sp_no_apex s1 s2 s3 s4 hnd a1 a3 a5
  · have z2 := t_fwd_zp hj hj2 z1 h2; have z3 := t_fwd_zp hj hj2 z2 h3
    have a := zp_faces z1; have b := zp_faces z3
    simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
    exact zf_four a.1 a.2 b.1 b.2 hnd.1.1 hnd.1.2.1 hnd.1.2.2.1 hnd.2.1.1 hnd.2.1.2.1 hnd.2.2.1.1

theorem t_no_tri (hj : j % 2 = 0) (hj2 : 2 ≤ j) {a b c : ℕ} (h1 : TS j a b) (h2 : TS j b c)
    (h3 : S j c a) : False := by
  rcases h1 with s1 | z1
  · exact sp_no_tri s1 (t_fwd_sp hj hj2 s1 h2) h3
  · have z2 := t_fwd_zp hj hj2 z1 h2
    have : a = c ∨ ((a = 2 ∨ a = 4) ∧ (c = 2 ∨ c = 4) ∧ a ≠ c) := by unfold ZpS at z1 z2; omega
    rcases this with rfl | ⟨ha, hc, hne⟩
    · exact s_irrefl h3
    · have := s_ring_ring (j := j) (by omega) (by omega) h3; omega

/-! ### Legality -/

theorem pg2_liftCheckB5X (hj : j % 2 = 0) (hj2 : 2 ≤ j) :
    liftCheckB5X (cfPG2 j) (adjRows (cfPG2 j).prog)
      (nearMatrix5 (cprsize (cfPG2 j).prog) (cprsize (cfPG2 j).prog + cpksize (cfPG2 j).prog)
        (adjRows (cfPG2 j).prog)) [] = true := by
  unfold liftCheckB5X
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  rw [show (cfPG2 j).prog = pgProg j from rfl, cprsize_pg, cpksize_pg]
  constructor
  · apply liftOK5L_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 d5 h5 l1 l2 l3 l4 hn
    have e1 := pg_lk_eq j l1; have e2 := pg_lk_eq j l2; have e3 := pg_lk_eq j l3
    have e4 := pg_lk_eq j l4
    have s1 := pg_dart2 j h1; have s2 := pg_dart2 j h2; have s3 := pg_dart2 j h3
    have s4 := pg_dart2 j h4; have s5 := pg_dart2 j h5
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4
    exact t_no_path5 hj hj2 s1 s2 s3 s4 s5 hn
  · apply apexOK_of
    intro d1 h1 d2 h2 d3 h3 d4 h4 l1 l2 l3 hn
    apply apexFree_of
    intro c1 hc1 c2 hc2 c4 hc4 k12 k14
    have e1 := pg_lk_eq j l1; have e2 := pg_lk_eq j l2; have e3 := pg_lk_eq j l3
    have f12 := pg_lk_eq j k12; have f14 := pg_lk_eq j k14
    subst f12 f14
    have s1 := pg_dart2 j h1; have s2 := pg_dart2 j h2; have s3 := pg_dart2 j h3
    have s4 := pg_dart2 j h4
    rw [e1] at s1; rw [e2] at s2; rw [e3] at s3
    have m1 := maskRows_trueF (mem_commonNbrs hc1).1
    have m3 := maskRows_trueF (mem_commonNbrs hc2).2
    have m5 := maskRows_trueF (mem_commonNbrs hc4).2
    have a1 := rows_s j m1.1
    have a3 := rows_s j m3.1
    have a5 := rows_s j m5.1
    rw [e2] at a3
    exact t_no_apex hj hj2 s1 s2 s3 s4 hn a1 a3 a5

theorem pg2_noLongLiftB5X (hj : j % 2 = 0) (hj2 : 2 ≤ j) :
    (cfmap (cfPG2 j)).map.NoLongLiftB₅X (cfring (cfPG2 j)) (cfcontract (cfPG2 j))
      (exemptAt (cfPG2 j).prog []) :=
  noLongLiftB5X_of_check (pg_isConfig j) (pg2_liftCheckB5X hj hj2)

theorem pg2_sparse (hj : j % 2 = 0) (hj2 : 2 ≤ j) :
    (cfmap (cfPG2 j)).map.Sparse ((cfmap (cfPG2 j)).map.insertE (cfcontract (cfPG2 j))) := by
  refine sparse_of_check (pg_isConfig j) rfl ?_
  intro d₁ h1 d₂ h2 he
  have s1 := pg_dart2 j h1; have s2 := pg_dart2 j h2
  rw [he] at s1
  by_contra hb
  rw [Bool.not_eq_false] at hb
  exact t_no_tri hj hj2 s1 s2 (rows_s j hb)

theorem mask_pg2_zero (j : ℕ) : (cfcontractMask (cfPG2 j)).getD 0 false = true := by
  rw [mask_pg2, mem_pgCC2]
  refine ⟨by simp [pgC], ?_⟩
  simp only [pgC, cons_append, getD_cons_zero]
  left; left
  refine ⟨le_refl _, by omega, by simp, Or.inr ⟨by omega, by simp [ft]⟩⟩

theorem creducibleLiftB5X_pg2 (hj : j % 2 = 0) (hj2 : 2 ≤ j)
    (hco : ∀ et : List Color,
      (cfmap (cfPG2 j)).map.CcRingTrace (cfcontract (cfPG2 j)) (cfring (cfPG2 j)).reverse et →
      KempeCoclosure ((cfmap (cfPG2 j)).map.RingTrace (cfring (cfPG2 j)).reverse) et) :
    (cfmap (cfPG2 j)).map.CReducibleLiftB₅X (cfring (cfPG2 j)) (cfcontract (cfPG2 j))
      (exemptAt (cfPG2 j).prog []) := by
  classical
  have hcfg : ConfigProg (cfPG2 j).prog := pg_isConfig j
  refine ⟨fun x hx => notMem_cfring_of_mem_insertE_cfcontract hcfg hx, pg2_sparse hj hj2, ?_,
    pg2_noLongLiftB5X hj hj2, hco⟩
  rw [length_cfcontract]
  have h1 := mask_pg2_zero j
  apply List.count_pos_iff.mpr
  rw [List.getD_eq_getElem?_getD] at h1
  cases h : (cfcontractMask (cfPG2 j))[0]? with
  | none => rw [h] at h1; simp at h1
  | some b =>
    rw [h] at h1; simp at h1; subst h1
    exact List.mem_of_getElem? h

theorem not_embed_pg2_of_coclosure (hj : j % 2 = 0) (hj2 : 2 ≤ j)
    (hco : ∀ et : List Color,
      (cfmap (cfPG2 j)).map.CcRingTrace (cfcontract (cfPG2 j)) (cfring (cfPG2 j)).reverse et →
      KempeCoclosure ((cfmap (cfPG2 j)).map.RingTrace (cfring (cfPG2 j)).reverse) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfPG2 j)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfPG2 j)).map Gm h
      {z | (cfmap (cfPG2 j)).map.Kernel (cfring (cfPG2 j)) z}) : False :=
  not_embed_reducible_liftB₅X (embeddable_pg j) hmin hpre (pg_exempt j)
    (creducibleLiftB5X_pg2 hj hj2 hco)

end PG
end FourColor
