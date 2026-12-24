module

public import FCT.Cubic
public import FCT.Cut

@[expose] public section

/-!
# Filling a node of degree five by a pentagon

`loopMap M a` adds a loop edge `p q` at the node of `a` (new face `{p}`). Four node splits then
grow the loop face into a pentagon whose five nodes carry the five darts of the original node.
A coloring of the result restricts to a coloring of `M` in which the five faces at the node
avoid one color.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function

universe u

variable {D : Type u} [DecidableEq D] [Finite D]

section Loop

variable (M : Map D) (a : D)

/-- Add a loop edge `p q` right after `a` at its node; the loop face is `{p}`. -/
def loopMap : Map (D ⊕ Bool) := (split1 M a).stepNF pD qD

variable {M a}

theorem loop_n_inl (x : D) : (loopMap M a).n (.inl x) = if x = a then pD else .inl (M.n x) := by
  simp only [loopMap, stepNF_n, Perm.mul_apply]
  rw [swap_apply_of_ne_of_ne (by simp) (by simp), split1_n]

theorem loop_n_p : (loopMap M a).n pD = qD := by
  simp only [loopMap, stepNF_n, Perm.mul_apply, swap_apply_left]; exact split1_n_q

theorem loop_n_q : (loopMap M a).n qD = .inl (M.n a) := by
  simp only [loopMap, stepNF_n, Perm.mul_apply, swap_apply_right]; exact split1_n_p

theorem loop_f_inl (x : D) : (loopMap M a).f (.inl x) = if M.f x = a then qD else .inl (M.f x) := by
  simp only [loopMap, stepNF_f, Perm.mul_apply, split1_f]
  split_ifs
  · simp
  · rw [swap_apply_of_ne_of_ne (by simp) (by simp)]

theorem loop_f_p : (loopMap M a).f pD = pD := by
  simp only [loopMap, stepNF_f, Perm.mul_apply, split1_f_p, swap_apply_right]

theorem loop_f_q : (loopMap M a).f qD = .inl a := by
  simp only [loopMap, stepNF_f, Perm.mul_apply, split1_f_q]
  rw [swap_apply_of_ne_of_ne (by simp) (by simp)]

theorem loop_e (u : D ⊕ Bool) : (loopMap M a).e u = (edgeBase M).e u := rfl

theorem split1_detour : Detour M.f (split1 M a).f := by
  constructor
  · intro x
    by_cases ha : M.f x = a
    · refine ⟨3, by omega, ?_, ?_⟩
      · simp [split1_f, ha, split1_f_p, split1_f_q]
      · intro i h1 h2
        rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
        · simp [split1_f, ha]
        · simp [split1_f, ha, split1_f_p]
    · exact ⟨1, by omega, by simp [split1_f, ha], fun i h1 h2 => by omega⟩
  · intro r; cases r
    · exact ⟨2, by simp [split1_f_p, split1_f_q]⟩
    · exact ⟨1, by simp [split1_f_q]⟩

theorem loop_defect : (loopMap M a).defect = M.defect := by
  have d0 := defect_edgeBase M
  have hBe : ∀ u, ((edgeBase M).e u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have hBn : ∀ u, ((edgeBase M).n u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have hBf : ∀ u, ((edgeBase M).f u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have c1n : ¬ (edgeBase M).n.SameCycle (.inl a) pD := fun h => by
    have := isLeft_rec hBn h; simp at this
  have c1f : ¬ (edgeBase M).f.SameCycle (.inl a) pD := fun h => by
    have := isLeft_rec hBf h; simp at this
  have c1c : ¬ (edgeBase M).Conn (.inl a) pD := fun h => by
    have := conn_isLeft hBe hBn hBf h; simp at this
  have d1 := defect_stepNF_mm_join (edgeBase M) (.inl a) pD c1n c1f c1c
  have c2n : ¬ (split1 M a).n.SameCycle pD qD := fun h => by
    have := h.eq_of_right (show (split1 M a).n qD = qD from split1_n_q); simp at this
  have c2f : (split1 M a).f.SameCycle pD qD := ⟨1, by simp [split1_f_p]⟩
  have d2 := defect_stepNF_ms (split1 M a) pD qD (by simp) c2n c2f
  have e1 : (split1 M a).defect = (edgeBase M).defect := d1
  have e2 : (loopMap M a).defect = (split1 M a).defect := d2
  omega

theorem loop_planar (hP : M.Planar) : (loopMap M a).Planar := by
  rw [planar_iff_defect] at hP ⊢; rw [loop_defect, hP]

theorem loop_plain (hp : M.Plain) : (loopMap M a).Plain := by
  rintro (x | r)
  · refine ⟨?_, ?_⟩
    · simp [loop_e, edgeBase, (hp x).1]
    · simp [loop_e, edgeBase, (hp x).2]
  · cases r <;> simp [loop_e, edgeBase]

theorem loop_faces : orbits (loopMap M a).f = orbits M.f + 1 := by
  have h1 : orbits (split1 M a).f = orbits M.f := by
    rw [orbits_eq, orbits_eq]; exact split1_detour.ncyc_eq
  have c2f : (split1 M a).f.SameCycle pD qD := ⟨1, by simp [split1_f_p]⟩
  have h2 := ncyc_swapL_split (split1 M a).f pD qD (by simp) c2f
  rw [orbits_eq, ← h1, orbits_eq]
  simp only [loopMap, stepNF_f]
  omega

theorem loop_sameCycle {x y : D} (h : (loopMap M a).f.SameCycle (.inl x) (.inl y)) :
    M.f.SameCycle x y := by
  have c2f : (split1 M a).f.SameCycle pD qD := ⟨1, by simp [split1_f_p]⟩
  have h' : (split1 M a).f.SameCycle (.inl x) (.inl y) := by
    simp only [loopMap, stepNF_f] at h
    exact sameCycle_of_swapL_split _ _ _ (by simp) c2f h
  exact (split1_detour.sameCycle_iff x y).1 h'

theorem loop_bridgeless (hb : M.Bridgeless) : (loopMap M a).Bridgeless := by
  have hfix : ∀ u, (loopMap M a).f.SameCycle pD u → u = pD := fun u h =>
    (h.eq_of_left (show (loopMap M a).f pD = pD from loop_f_p)).symm
  rintro (x | r) h
  · rw [loop_e] at h
    exact hb x (loop_sameCycle (by simpa [edgeBase] using h))
  · cases r
    · have := hfix _ (by simpa [loop_e, edgeBase] using h); simp at this
    · have := hfix _ (by simpa [loop_e, edgeBase] using h.symm); simp at this

theorem loop_coloring {κ : D ⊕ Bool → Fin 4} (hκ : (loopMap M a).Coloring κ) :
    M.Coloring (fun x => κ (.inl x)) ∧ κ pD ≠ κ (.inl a) := by
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · have h := (hκ (.inl x)).1
    rw [loop_f_inl] at h
    split_ifs at h with hx
    · show κ (.inl (M.f x)) = κ (.inl x)
      rw [hx, ← h]
      have := (hκ qD).1; rw [loop_f_q] at this; exact this
    · exact h
  · have := (hκ (.inl x)).2; simpa [loop_e, edgeBase] using this
  · have h1 := (hκ pD).2
    have h2 := (hκ qD).1
    rw [loop_f_q] at h2
    simp only [loop_e, edgeBase, Equiv.sumCongr_apply, Sum.map_inr, swap_apply_left] at h1
    rw [h2]; exact fun h => h1 h.symm

end Loop

theorem sc_of_iter {α : Type*} {σ : Perm α} {x y : α} (k : ℕ) (h : (⇑σ)^[k] x = y) :
    σ.SameCycle x y := h ▸ sameCycle_iter σ k x

/-- **Pentagon filling.** If every planar plain bridgeless map with one face more than `M` is
four-colorable, then `M` has a coloring in which the five faces at a node of degree five
avoid one color. -/
theorem pent_fill (M : Map D) (hP : M.Planar) (hp : M.Plain) (hb : M.Bridgeless) (r : D)
    (hd : ∀ i j, i < 5 → j < 5 → (⇑M.n)^[i] r = (⇑M.n)^[j] r → i = j)
    (h5 : (⇑M.n)^[5] r = r)
    (hcol : ∀ (E : Type u) [DecidableEq E] [Finite E] (N : Map E), N.Planar → N.Plain →
      N.Bridgeless → orbits N.f = orbits M.f + 1 → N.FourColorable) :
    ∃ κ, M.Coloring κ ∧ ∃ c, ∀ i < 5, κ ((⇑M.n)^[i] r) ≠ c := by
  classical
  set rr : ℕ → D := fun i => (⇑M.n)^[i] r with hrr
  have ne : ∀ i j, i < 5 → j < 5 → i ≠ j → rr i ≠ rr j := fun i j hi hj hij h => hij (hd i j hi hj h)
  have n01 : M.n (rr 0) = rr 1 := rfl
  have n12 : M.n (rr 1) = rr 2 := by simp only [hrr]; rw [← iterate_succ_apply' M.n]
  have n23 : M.n (rr 2) = rr 3 := by simp only [hrr]; rw [← iterate_succ_apply' M.n]
  have n34 : M.n (rr 3) = rr 4 := by simp only [hrr]; rw [← iterate_succ_apply' M.n]
  have n40 : M.n (rr 4) = rr 0 := by
    simp only [hrr]; rw [← iterate_succ_apply' M.n]; exact h5
  have e04 := ne 0 4 (by omega) (by omega) (by omega)
  have e14 := ne 1 4 (by omega) (by omega) (by omega)
  have e24 := ne 2 4 (by omega) (by omega) (by omega)
  have e34 := ne 3 4 (by omega) (by omega) (by omega)
  have e13 := ne 1 3 (by omega) (by omega) (by omega)
  have e10 := ne 1 0 (by omega) (by omega) (by omega)
  have e12 := ne 1 2 (by omega) (by omega) (by omega)
  have e30 := ne 3 0 (by omega) (by omega) (by omega)
  have e32 := ne 3 2 (by omega) (by omega) (by omega)
  have e02 := ne 0 2 (by omega) (by omega) (by omega)
  -- stage 1: the loop
  set S1 := loopMap M (rr 4) with hS1
  have f1p : S1.f pD = pD := loop_f_p
  have fix1 : ∀ x : D, ¬ S1.f.SameCycle pD (.inl x) := fun x h => by
    have := h.eq_of_left f1p; simp at this
  -- stage 2
  have hab2 : (pD : D ⊕ Bool) ≠ .inl (rr 1) := by simp
  have hn2 : S1.n.SameCycle pD (.inl (rr 1)) := sc_of_iter 3 (by
    simp [hS1, loop_n_p, loop_n_q, loop_n_inl, n40, n01, e04])
  have hf2 : ¬ S1.f.SameCycle pD (.inl (rr 1)) := fix1 _
  set S2 := splitNode S1 pD (.inl (rr 1)) with hS2
  -- stage 3
  have hab3 : (.inl pD : (D ⊕ Bool) ⊕ Bool) ≠ .inl (.inl (rr 3)) := by simp
  have hn3 : S2.n.SameCycle (.inl pD) (.inl (.inl (rr 3))) := sc_of_iter 3 (by
    simp [hS2, split_n_inl hab2, split_n_p hab2, hS1, loop_n_inl, n12, n23, e14, e24, e12.symm])
  have hf3 : ¬ S2.f.SameCycle (.inl pD) (.inl (.inl (rr 3))) := fun h =>
    fix1 _ (((split_detour hab2).sameCycle_iff _ _).1 h)
  set S3 := splitNode S2 (.inl pD) (.inl (.inl (rr 3))) with hS3
  -- stage 4
  have hab4 : (.inl qD : ((D ⊕ Bool) ⊕ Bool) ⊕ Bool) ≠ .inl (.inl (.inl (rr 0))) := by simp
  have hn4 : S3.n.SameCycle (.inl qD) (.inl (.inl (.inl (rr 0)))) := sc_of_iter 2 (by
    simp [hS3, split_n_inl hab3, hS2, split_n_q hab2, split_n_inl hab2, hS1, loop_n_p, loop_n_q,
      n40])
  have q2 : S2.f.SameCycle qD (.inl pD) := sc_of_iter 1 (by simp [hS2, split_f_q hab2])
  have hf4 : ¬ S3.f.SameCycle (.inl qD) (.inl (.inl (.inl (rr 0)))) := fun h => by
    have h1 := ((split_detour hab3).sameCycle_iff _ _).1 h
    have h2 := ((split_detour hab2).sameCycle_iff _ _).1 (q2.symm.trans h1)
    exact fix1 _ h2
  set S4 := splitNode S3 (.inl qD) (.inl (.inl (.inl (rr 0)))) with hS4
  -- stage 5
  have hab5 : (.inl qD : (((D ⊕ Bool) ⊕ Bool) ⊕ Bool) ⊕ Bool) ≠
      .inl (.inl (.inl (.inl (rr 2)))) := by simp
  have hn5 : S4.n.SameCycle (.inl qD) (.inl (.inl (.inl (.inl (rr 2))))) := sc_of_iter 2 (by
    simp [hS4, split_n_inl hab4, hS3, split_n_q hab3, split_n_inl hab3, hS2, split_n_p hab2,
      split_n_inl hab2, hS1, loop_n_inl, n12, e14])
  have q3 : S3.f.SameCycle qD (.inl (.inl pD)) := sc_of_iter 1 (by simp [hS3, split_f_q hab3])
  have hf5 : ¬ S4.f.SameCycle (.inl qD) (.inl (.inl (.inl (.inl (rr 2))))) := fun h => by
    have h1 := ((split_detour hab4).sameCycle_iff _ _).1 h
    have h2 := ((split_detour hab3).sameCycle_iff _ _).1 (q3.symm.trans h1)
    have h3 := ((split_detour hab2).sameCycle_iff _ _).1 h2
    exact fix1 _ h3
  set S5 := splitNode S4 (.inl qD) (.inl (.inl (.inl (.inl (rr 2))))) with hS5
  -- the filled map
  have P5 : S5.Planar := split_planar hab5 hn5 hf5 (split_planar hab4 hn4 hf4
    (split_planar hab3 hn3 hf3 (split_planar hab2 hn2 hf2 (loop_planar hP))))
  have p5 : S5.Plain := split_plain (split_plain (split_plain (split_plain (loop_plain hp))))
  have b2 : S2.Bridgeless := split_bridgeless hab2 (loop_bridgeless hb) hf2
  have b3 : S3.Bridgeless := split_bridgeless hab3 b2 hf3
  have b4 : S4.Bridgeless := split_bridgeless hab4 b3 hf4
  have b5 : S5.Bridgeless := split_bridgeless hab5 b4 hf5
  have F5 : orbits S5.f = orbits M.f + 1 := by
    rw [hS5, split_faces hab5, hS4, split_faces hab4, hS3, split_faces hab3, hS2, split_faces hab2,
      hS1, loop_faces]
  obtain ⟨κ5, hκ5⟩ := hcol _ S5 P5 p5 b5 F5
  obtain ⟨hκ4, d5⟩ := split_coloring hab5 hκ5
  obtain ⟨hκ3, d4⟩ := split_coloring hab4 hκ4
  obtain ⟨hκ2, d3⟩ := split_coloring hab3 hκ3
  obtain ⟨hκ1, d2⟩ := split_coloring hab2 hκ2
  obtain ⟨hκ0, d1⟩ := loop_coloring hκ1
  refine ⟨_, hκ0, κ5 (.inl (.inl (.inl (.inl pD)))), fun i hi => ?_⟩
  have c2 : κ5 (.inl (.inl (.inl qD))) = κ5 (.inl (.inl (.inl (.inl pD)))) :=
    coloring_const hκ2 q2
  have c3 : κ5 (.inl (.inl qD)) = κ5 (.inl (.inl (.inl (.inl pD)))) :=
    coloring_const hκ3 q3
  show κ5 (.inl (.inl (.inl (.inl (.inl (rr i)))))) ≠ _
  interval_cases i
  · rw [← c2]; exact fun h => d4 h.symm
  · exact fun h => d2 h.symm
  · rw [← c3]; exact fun h => d5 h.symm
  · exact fun h => d3 h.symm
  · exact fun h => d1 h.symm

end FCT.Map
