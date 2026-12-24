module

public import FCT.Near.Mir
public import FCT.Chunks

@[expose] public section

/-!
# Placement lists for the hub checks

An entry `Ent` names a dart `h` of a configuration and the letters `dev` finds there (`A`), or their mirror image (`B`).
`E : List (ℕ × List Ent)` collects entries by the number of the configuration in a list `cfgs`; `useB` checks them.
-/
namespace FCT.Near
open FCT.Dred FCT.Map FCT.Cap FCT.LD

structure Ent where
  h : ℕ
  A : List (List (ℕ × ℕ))
  B : List (List (ℕ × ℕ))

def entB (c : Fn) (n : ℕ) (e : Ent) : Bool :=
  match c.dev n e.h with
  | none => false
  | some P => okP n P && e.A.all (fun Q => decide (Q = P)) &&
      e.B.all (fun Q => decide (Q = mir n P) && okP n Q && Q.all (fun c => !Nat.beq c.1 0))

def useB (cfgs : List Conf) (n : ℕ) (x : ℕ × List Ent) : Bool :=
  match cfgs[x.1]? with
  | none => false
  | some C => x.2.all (entB (fnP C) n)

/-- the patterns of a list of entries -/
def patsOf (E : List (ℕ × List Ent)) : List Pat := E.flatMap (fun x => x.2.flatMap (fun e => (e.A ++ e.B).map pat))

theorem noFit_use {cfgs : List Conf} (hc : ∀ C ∈ cfgs, Usable C) {n : ℕ}
    {E : List (ℕ × List Ent)} (h : ∀ x ∈ E, useB cfgs n x = true) : ∀ P ∈ patsOf E, NoFitR n P := by
  intro P hP
  simp only [patsOf, List.mem_flatMap, List.mem_map, List.mem_append] at hP
  obtain ⟨x, hx, e, he, Q, hQ, rfl⟩ := hP
  have h1 := h x hx
  unfold useB at h1
  split at h1
  · cases h1
  rename_i C hC
  have hm : C ∈ cfgs := List.mem_of_getElem? hC
  have h2 := List.all_eq_true.mp h1 e he
  have h3 := And.intro (valid_of_validP (hc C hm).valid) (hc C hm).good
  unfold entB at h2
  split at h2
  · cases h2
  rename_i P0 hP0
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨h4, h5⟩, h6⟩ := h2
  rcases hQ with hQ | hQ
  · rw [h5 Q hQ]; exact noFit h3.1 h3.2 (hc C hm).red hP0 h4
  · obtain ⟨⟨e1, e2⟩, e3⟩ := h6 Q hQ
    rw [e1] at e2 e3 ⊢
    exact noFit_mir h3.1 h3.2 (hc C hm).red hP0 h4 e2 (List.all_eq_true.mpr e3)

/-! ### In pieces of `k` configurations -/

def useChunk (cfgs : List Conf) (n k i : ℕ) (E : List (ℕ × List Ent)) : Bool := ((E.drop (k * i)).take k).all (useB cfgs n)

theorem noFit_chunks {cfgs : List Conf} (hc : ∀ C ∈ cfgs, Usable C) {n k m : ℕ} {E : List (ℕ × List Ent)}
    (hE : (Nat.blt 0 k && Nat.ble E.length (k * m)) = true) (h : ∀ i < m, useChunk cfgs n k i E = true) : ∀ P ∈ patsOf E, NoFitR n P := by
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hE
  exact noFit_use hc (List.all_eq_true.mp (all_chunks k m hE.1 hE.2 h))
end FCT.Near
