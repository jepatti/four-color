import FourColorGeometry.SymT.TraceLink

/-!
# Boolean label checks for `LabOK` and `LabCompl`

The generator labels every state of a trace automaton with `(color-automaton state, current color)`.
`labOKb` / `labComplb` are the kernel-evaluable checks; `labOK_of` / `labCompl_of` turn them into the
structures `LabOK` / `LabCompl` of `SymT.TraceLink`.
-/

namespace FourColor
namespace SymT

open _root_.List Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse

def allColors : List Color := [c0, c1, c2, c3]
theorem mem_allColors (c : Color) : c ∈ allColors := by cases c <;> simp [allColors]

def allB : List Bool := [false, true]
theorem mem_allB (b : Bool) : b ∈ allB := by cases b <;> simp [allB]

section
variable {S : Type} [DecidableEq S] (init : S) (stepB : S → Color → Bool → S → Bool) (accB : S → Bool)

/-- the check behind `LabOK` (soundness labels of the target automaton) -/
def labOKb (G : GT) (Gs : List ℕ) (Gf : ℕ) (lab : ℕ → S × Color) : Bool :=
  Gs.all (fun i => decide ((lab i).2 = 0) && stepB init 0 false (lab i).1) &&
  allColors.all fun c => allB.all fun t => (G c t).rows.all fun r =>
    (r.2.all fun j => decide (j = Gf) ||
      (decide ((lab j).2 = (lab r.1).2 + c) && stepB (lab r.1).1 (lab j).2 t (lab j).1)) &&
    (!(r.2.contains Gf) || (decide ((lab r.1).2 + c = 0) && !t && accB (lab r.1).1)) &&
    (!(decide (r.1 = Gf)) || r.2.isEmpty)

theorem labOK_of {G : GT} {Gs : List ℕ} {Gf : ℕ} {lab : ℕ → S × Color}
    (h : labOKb init stepB accB G Gs Gf lab = true) :
    LabOK init (fun s c t s' => stepB s c t s' = true) (fun s => accB s = true) G Gs Gf lab := by
  unfold labOKb at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  have hrow := fun c t r (hr : r ∈ (G c t).rows) => he c (mem_allColors c) t (mem_allB t) r hr
  refine ⟨fun i hi => ?_, fun c t r hr j hj hjf => ?_, fun c t r hr hf => ?_, fun c t r hr h1 => ?_⟩
  · have := hs i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this
  · have := (hrow c t r hr).1.1 j hj
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · exact absurd h hjf
    · exact h
  · have := (hrow c t r hr).1.2
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with h | ⟨⟨h1, h2⟩, h3⟩
    · rw [List.contains_eq_any_beq, List.any_eq_false] at h
      exact absurd (beq_self_eq_true Gf) (h Gf hf)
    · exact ⟨h1, by simpa using h2, h3⟩
  · have := (hrow c t r hr).2
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.isEmpty_iff] at this
    rcases this with h | h
    · exact absurd h1 h
    · exact h
end

section
variable {S : Type} [DecidableEq S] (init : S) (wstep : S → Color → Bool → List S) (wacc : S → Bool)

/-- the check behind `LabCompl` (completeness labels of the source automaton) -/
def labComplb (W : TEdges) (Ws : List ℕ) (Wf : ℕ) (idx : List ℕ) (lab : ℕ → S × Color) : Bool :=
  (wstep init 0 false).all (fun s => Ws.any fun i => idx.contains i && decide (lab i = (s, 0))) &&
  idx.all (fun i => allColors.all fun c => decide (c = (lab i).2) || allB.all fun t =>
    (wstep (lab i).1 c t).all fun s => idx.any fun j =>
      decide (lab j = (s, c)) && W.contains (i, ((lab i).2 + c, t), j)) &&
  idx.all (fun i => !(wacc (lab i).1) || decide ((lab i).2 = 0) || W.contains (i, ((lab i).2, false), Wf))

theorem labCompl_of {W : TEdges} {Ws : List ℕ} {Wf : ℕ} {idx : List ℕ} {lab : ℕ → S × Color}
    (h : labComplb init wstep wacc W Ws Wf idx lab = true) :
    LabCompl init wstep wacc W Ws Wf idx lab := by
  unfold labComplb at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hs, he⟩, hf⟩ := h
  refine ⟨fun s hs' => ?_, fun i hi c hc t s hs' => ?_, fun i hi ha hc => ?_⟩
  · obtain ⟨i, hi, h⟩ := hs s hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    exact ⟨i, hi, h.1, h.2⟩
  · have := he i hi c (mem_allColors c)
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at this
    rcases this with h | h
    · exact absurd h hc
    · obtain ⟨j, hj, h2⟩ := h t (mem_allB t) s hs'
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h2
      exact ⟨j, hj, h2.1, h2.2⟩
  · have := hf i hi
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.contains_iff_mem] at this
    rcases this with (h | h) | h
    · rw [ha] at h; exact absurd h (by decide)
    · exact absurd h hc
    · exact h
end

end SymT
end FourColor
