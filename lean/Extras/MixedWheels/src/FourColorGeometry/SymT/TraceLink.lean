import FourColorGeometry.SymT.SparseT

/-!
# Trace automata from color automata (both directions)

The Kempe certificates read *tagged traces* (letter `k` = color change from ring position `k` to `k + 1`,
tagged with the tag of position `k + 1`; the closing letter returns to position 0, whose tag is `false`).
The wheel facts are about *ring colorings*. A trace automaton built by a generator from a color automaton
carries a label `(color-automaton state, current color)` on each of its states; these lemmas turn label
checks (decidable, checked by the kernel on the generated data) into statements about colorings.

* `color_run_of_runGT` (soundness, for the target automaton `G`): an accepting run of the trace automaton
  gives a ring coloring with that trace and an accepting run of the color automaton.
* `runT_of_color_run` (completeness, for the source automaton `W`): every proper ring coloring with an
  accepting color run has its tagged trace accepted.

Colors are normalised: position 0 has color `0`.
-/

namespace FourColor
namespace SymT

open _root_.List Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse

/-! ### Runs as state sequences -/

theorem seq_of_runGT {G : GT} : ∀ {ls : List TL} {i j : ℕ}, RunGT G i ls j →
    ∃ st : ℕ → ℕ, st 0 = i ∧ st ls.length = j ∧
      ∀ k (hk : k < ls.length), Mem (G ls[k].1 ls[k].2).br (st k) (st (k + 1))
  | [], i, j, h => ⟨fun _ => i, rfl, h, fun k hk => absurd hk (by simp)⟩
  | c :: ls, i, j, ⟨m, hm, hr⟩ => by
    obtain ⟨st, h0, hl, hs⟩ := seq_of_runGT hr
    refine ⟨fun k => if k = 0 then i else st (k - 1), by simp, by simp [hl], ?_⟩
    intro k hk
    rcases k with _ | k
    · simpa [h0] using hm
    · simp only [length_cons] at hk
      simpa using hs k (by omega)

/-! ### Soundness (target automaton) -/

section sound
variable {S : Type} (init : S) (step : S → Color → Bool → S → Prop) (acc : S → Prop)

/-- an accepting color run over ring positions `0 … R-1` -/
def CRun (x : ℕ → Color) (tg : ℕ → Bool) (R : ℕ) : Prop :=
  ∃ σ : ℕ → S, σ 0 = init ∧ (∀ p < R, step (σ p) (x p) (tg p) (σ (p + 1))) ∧ acc (σ R)

/-- the label checks for a target trace automaton -/
structure LabOK (G : GT) (Gs : List ℕ) (Gf : ℕ) (lab : ℕ → S × Color) : Prop where
  st : ∀ i ∈ Gs, (lab i).2 = 0 ∧ step init 0 false (lab i).1
  ed : ∀ c t, ∀ r ∈ (G c t).rows, ∀ j ∈ r.2, j ≠ Gf → (lab j).2 = (lab r.1).2 + c ∧ step (lab r.1).1 (lab j).2 t (lab j).1
  fin : ∀ c t, ∀ r ∈ (G c t).rows, Gf ∈ r.2 → (lab r.1).2 + c = 0 ∧ t = false ∧ acc (lab r.1).1
  out : ∀ c t, ∀ r ∈ (G c t).rows, r.1 = Gf → r.2 = []

variable {init step acc}

/-- **Soundness.** An accepting run of the labelled trace automaton comes from an accepting color run. -/
theorem color_run_of_runGT {G : GT} {Gs : List ℕ} {Gf : ℕ} {lab : ℕ → S × Color}
    (hL : LabOK init step acc G Gs Gf lab) {ls : List TL} {i : ℕ} (hi : i ∈ Gs) (hr : RunGT G i ls Gf)
    (hne : ls ≠ []) :
    ∃ x : ℕ → Color, x 0 = 0 ∧
      (∀ k (hk : k < ls.length), ls[k].1 = x k + (if k + 1 = ls.length then x 0 else x (k + 1))) ∧
      (∀ k (hk : k < ls.length), k + 1 = ls.length → ls[k].2 = false) ∧
      CRun init step acc x (fun p => if p = 0 then false else (ls.getD (p - 1) (c0, false)).2) ls.length := by
  obtain ⟨st, h0, hl, hs⟩ := seq_of_runGT hr
  set R := ls.length with hR
  have hR1 : 1 ≤ R := by rcases ls with _ | _ <;> simp_all
  have mem : ∀ k (hk : k < R), ∃ cs, (st k, cs) ∈ (G ls[k].1 ls[k].2).rows ∧ st (k + 1) ∈ cs := by
    intro k hk; exact ST.mem_rows_of_mem (hs k hk)
  -- no state before the last is the final state
  have notF : ∀ k, k < R → st k ≠ Gf := by
    intro k hk he
    obtain ⟨cs, hc, hj⟩ := mem k hk
    have h2 : cs = [] := hL.out _ _ _ hc he
    rw [h2] at hj; simp at hj
  let x : ℕ → Color := fun k => (lab (st k)).2
  have hx0 : x 0 = 0 := by simp only [x, h0]; exact (hL.st i hi).1
  have edge : ∀ k (hk : k + 1 < R), x (k + 1) = x k + ls[k].1 ∧
      step (lab (st k)).1 (x (k + 1)) ls[k].2 (lab (st (k + 1))).1 := by
    intro k hk
    obtain ⟨cs, hc, hj⟩ := mem k (by omega)
    exact hL.ed _ _ _ hc _ hj (notF (k + 1) hk)
  have last : x (R - 1) + ls[R - 1].1 = 0 ∧ ls[R - 1].2 = false ∧ acc (lab (st (R - 1))).1 := by
    obtain ⟨cs, hc, hj⟩ := mem (R - 1) (by omega)
    rw [show R - 1 + 1 = R by omega, hl] at hj
    exact hL.fin _ _ _ hc hj
  refine ⟨x, hx0, ?_, ?_, ?_⟩
  · intro k hk
    split_ifs with he
    · have hk' : k = R - 1 := by omega
      subst hk'
      rw [hx0]
      have := last.1
      have e : ∀ a b : Color, a + b = 0 → b = a + 0 := by decide
      exact e _ _ this
    · have := (edge k (by omega)).1
      rw [this]
      have e : ∀ a b : Color, b = a + (a + b) := by decide
      exact e _ _
  · intro k hk he
    have hk' : k = R - 1 := by omega
    subst hk'; exact last.2.1
  · refine ⟨fun p => if p = 0 then init else (lab (st (p - 1))).1, by simp, ?_, ?_⟩
    · intro p hp
      rcases p with _ | p
      · simp only [if_neg (show (0 + 1) ≠ 0 by omega)]
        simp only [x, h0, Nat.add_sub_cancel]
        have := (hL.st i hi)
        rw [this.1]; exact this.2
      · simp only [if_neg (show p + 1 ≠ 0 by omega), if_neg (show p + 1 + 1 ≠ 0 by omega),
          show p + 1 - 1 = p by omega, show p + 1 + 1 - 1 = p + 1 by omega]
        have hg : ls.getD p (c0, false) = ls[p] := by
          rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl
        rw [hg]
        exact (edge p (by omega)).2
    · show acc (if R = 0 then init else (lab (st (R - 1))).1)
      rw [if_neg (show R ≠ 0 by omega)]
      exact last.2.2

end sound

/-! ### Completeness (source automaton) -/

section complete
variable {S : Type} [DecidableEq S] (init : S) (wstep : S → Color → Bool → List S) (wacc : S → Bool)

/-- the label checks for a source trace automaton (closure under every color step) -/
structure LabCompl (W : TEdges) (Ws : List ℕ) (Wf : ℕ) (idx : List ℕ) (lab : ℕ → S × Color) : Prop where
  st : ∀ s ∈ wstep init 0 false, ∃ i ∈ Ws, i ∈ idx ∧ lab i = (s, 0)
  ed : ∀ i ∈ idx, ∀ c : Color, c ≠ (lab i).2 → ∀ t : Bool, ∀ s ∈ wstep (lab i).1 c t,
    ∃ j ∈ idx, lab j = (s, c) ∧ (i, ((lab i).2 + c, t), j) ∈ W
  fin : ∀ i ∈ idx, wacc (lab i).1 = true → (lab i).2 ≠ 0 → (i, ((lab i).2, false), Wf) ∈ W

variable {init wstep wacc}

/-- **Completeness.** A proper ring coloring (position 0 colored `0`) with an accepting color run has its
tagged trace accepted by the labelled source automaton. -/
theorem runT_of_color_run {W : TEdges} {Ws : List ℕ} {Wf : ℕ} {idx : List ℕ} {lab : ℕ → S × Color}
    (hL : LabCompl init wstep wacc W Ws Wf idx lab) {R : ℕ} (hR : 1 ≤ R) {x : ℕ → Color} {tg : ℕ → Bool}
    (hx0 : x 0 = 0) (hprop : ∀ p, p + 1 < R → x p ≠ x (p + 1)) (hwrap : x (R - 1) ≠ x 0)
    (htg : tg 0 = false) {σ : ℕ → S} (hσ0 : σ 0 = init)
    (hσ : ∀ p < R, σ (p + 1) ∈ wstep (σ p) (x p) (tg p)) (hacc : wacc (σ R) = true) :
    ∃ i ∈ Ws, RunT W i ((range R).map fun k =>
      (x k + (if k + 1 = R then x 0 else x (k + 1)), if k + 1 = R then false else tg (k + 1))) Wf := by
  -- prefix runs
  have pre : ∀ k, k < R → ∃ i ∈ Ws, ∃ j ∈ idx, lab j = (σ (k + 1), x k) ∧
      RunT W i ((range k).map fun m => (x m + x (m + 1), tg (m + 1))) j := by
    intro k hk
    induction k with
    | zero =>
      have h1 := hσ 0 hR
      rw [hσ0, hx0, htg] at h1
      obtain ⟨i, hi, hix, hl⟩ := hL.st _ h1
      exact ⟨i, hi, i, hix, by rw [hl, hx0], by simp [RunT]⟩
    | succ k ih =>
      obtain ⟨i, hi, j, hj, hl, hrun⟩ := ih (by omega)
      have hs := hσ (k + 1) hk
      have hne : x (k + 1) ≠ (lab j).2 := by rw [hl]; exact Ne.symm (hprop k (by omega))
      obtain ⟨j', hj', hl', he⟩ := hL.ed j hj (x (k + 1)) hne (tg (k + 1)) _ (by rw [hl]; exact hs)
      refine ⟨i, hi, j', hj', hl', ?_⟩
      rw [range_succ, map_append, runT_append]
      refine ⟨j, hrun, runT_single.2 ?_⟩
      rw [hl] at he; simpa using he
  obtain ⟨i, hi, j, hj, hl, hrun⟩ := pre (R - 1) (by omega)
  refine ⟨i, hi, ?_⟩
  have hsplit : range R = range (R - 1) ++ [R - 1] := by
    rw [← range_succ]; congr 1; omega
  rw [hsplit, map_append, runT_append]
  refine ⟨j, ?_, runT_single.2 ?_⟩
  · have e : (range (R - 1)).map (fun k =>
        (x k + (if k + 1 = R then x 0 else x (k + 1)), if k + 1 = R then false else tg (k + 1))) =
        (range (R - 1)).map (fun m => (x m + x (m + 1), tg (m + 1))) := by
      apply map_congr_left
      intro m hm
      simp at hm
      simp [show m + 1 ≠ R by omega]
    rw [e]; exact hrun
  · have hf := hL.fin j hj (by rw [hl, show R - 1 + 1 = R by omega]; exact hacc)
      (by rw [hl, hx0] at *; exact fun h => hwrap (by rw [hx0]; exact h))
    rw [hl] at hf
    simpa [show R - 1 + 1 = R by omega, hx0] using hf

end complete

end SymT
end FourColor
