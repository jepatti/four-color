module

public import FCT.Near.Thin
public import FCT.Near.Valid
public import FCT.Mirror
public import FCT.Cap.PlaceLink

@[expose] public section

/-!
# Hub letters that place a reducible configuration

`noFit`: for a reducible configuration `C` that passes its checks, the letters computed by `dev` around any of its
darts never occur at a hub of a minimal counterexample, and neither do their mirror images (`mir`).
-/
namespace FCT.Near
open FCT.Dred FCT.Map FCT.Cap FCT.LD Function

/-- all entries fit in a byte -/
def bytes (C : Conf) : Bool :=
  C.nL.all (fun a => Nat.blt a 256) && C.niL.all (fun a => Nat.blt a 256) && C.eL.all (fun a => Nat.blt a 256) &&
  C.faceL.all (fun a => Nat.blt a 256) && Nat.blt C.m 256

theorem fnP_eq {C : Conf} (S : C.Spec) (h : bytes C = true) : fnP C = fnOf C := by
  simp only [bytes, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hF : rd (pk C.faceL) = C.face := funext fun y => rd_pk h4 y
  simp only [fnP, fnOf, Fn.mk.injEq, true_and]
  refine ⟨funext fun y => rd_pk h1 y, funext fun y => rd_pk h2 y, funext fun y => rd_pk h3 y, hF, funext fun P => ?_⟩
  rw [hF]
  have hl : ∀ P, ((List.range C.m).filter (fun y => C.face y == P)).length ≤ C.m := fun P =>
    (List.length_filter_le _ _).trans (by simp)
  rw [rd_pk (fun a ha => by obtain ⟨P, _, rfl⟩ := List.mem_map.mp ha; exact lt_of_le_of_lt (hl P) h5)]
  by_cases hP : P < C.nF
  · simp [Dred.get, List.getD_eq_getElem?_getD, hP, Conf.flen]
  · have : C.flen P = 0 := by
      rw [Conf.flen, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro y hy e
      have := S.face_lt y (List.mem_range.mp hy)
      rw [beq_iff_eq] at e; omega
    rw [this]; simp [Dred.get, List.getD_eq_getElem?_getD, hP]

/-- what is computed once for a configuration -/
def good (C : Conf) : Bool := bytes C && thin (fnP C) C.nF

/-- what the hubs need of a configuration: it is well formed and reducible -/
structure Usable (C : Conf) : Prop where
  valid : validP C = true
  good : good C = true
  red : Reducible C

/-- letters as a pattern of the hub word -/
def pat (P : List (ℕ × ℕ)) : Pat := (0, P.map (fun c => (c.1, c.2, c.2)))

/-- the letters lie in the hub word, the degrees are small -/
def okP (n : ℕ) (P : List (ℕ × ℕ)) : Bool := P.all (fun c => Nat.blt c.1 (1 + 5 * n) && Nat.blt c.2 12) && Nat.blt 0 n

theorem holds_of_fits {D : Type} [Finite D] {G : Map D} {n : ℕ} {z : D} {P : List (ℕ × ℕ)} (hP : okP n P = true)
    (hf : (pat P).fits (fun p => letter G z (stdA n) p) = true) : Holds G n z P := by
  intro c hc
  simp only [okP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hP
  simp only [Pat.fits, pat, List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, cfits,
    Bool.and_eq_true, decide_eq_true_eq] at hf
  have h1 := hf c hc
  exact per_of_letter (hP.1 c hc).2 (by omega)

theorem noFit_core {n : ℕ} {P : List (ℕ × ℕ)} (hP : okP n P = true)
    (h : ∀ (D : Type) [DecidableEq D] [Finite D] (G : Map D), Good G → ∀ z, minimalPeriod G.f z = n → ¬ Holds G n z P) :
    NoFitR n (pat P) := by
  intro D _ _ G hG z hn r _
  have hP' := hP
  simp only [okP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hP'
  rw [fits_rot_letter hP'.2 (fun c hc => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc; exact (hP'.1 x hx).1) hn r]
  cases hf : (pat P).fits (fun p => letter G ((G.f^[r]) z) (stdA n) p)
  · rfl
  · exact absurd (holds_of_fits hP hf) (h D G hG _ (by have := Fintype.ofFinite D; rw [FCT.Map.per_iter]; exact hn))

/-- **The letters of a reducible configuration never occur.** -/
theorem noFit {C : Conf} (hv : C.valid = true) (hg : good C = true) (red : Reducible C) {n h : ℕ} {P : List (ℕ × ℕ)}
    (hd : (fnP C).dev n h = some P) (hP : okP n P = true) : NoFitR n (pat P) := by
  have S := Conf.spec_of_valid C hv
  simp only [good, Bool.and_eq_true] at hg
  rw [fnP_eq S hg.1] at hg hd
  refine noFit_core hP fun D _ _ G hG z hz H => ?_
  obtain ⟨o⟩ := dev_occ S (thin_ok S hg.2) hG hz hd H
  exact red D G hG o
end FCT.Near
