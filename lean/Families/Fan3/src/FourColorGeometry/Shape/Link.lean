import FourColorGeometry.Shape.Basic

/-!
# The shape of a hub, as a statement for every size

`hubAt` (`Shape.Basic`) is a `Bool` check, good for `decide` at a fixed size. `HubLink` is the same shape
written as a proposition, so that it can be proved for a whole family at once (by induction or in closed form):

* face `h` is a kernel face with `n` sides (`label`, which `label_sound` ties to the arity in the map);
* its neighbours in the face-adjacency graph `faceEdges` (tied to the map by `adj_sound`) are exactly the
  entries of `L`, and these are distinct, so `h` has exactly `n` neighbours;
* two entries of `L` are adjacent exactly when they are next to each other going round `L`: the neighbours
  form a cycle in that order, with no chord;
* the labels read round `L` are `run` (`0` for a ring face, the number of sides for a kernel face).
-/

namespace FourColor.Shape

/-- Positions `i`, `j` are next to each other on a cycle of length `n`. -/
def CycNbr (n i j : ℕ) : Prop :=
  j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n)

/-- Kernel face `h` of `cp` has `n` sides, its neighbours going round are `L` (an induced cycle), and their
labels are `run`. -/
def HubLink (cp : CProg) (h n : ℕ) (L run : List ℕ) : Prop :=
  cprsize cp ≤ h ∧ h < cprsize cp + cpksize cp ∧ label cp h = n ∧ L.length = n ∧ L.Nodup ∧
  (∀ x, adj (faceEdges cp) h x = true ↔ x ∈ L) ∧
  (∀ i j, i < n → j < n →
    (adj (faceEdges cp) (L.getD i 0) (L.getD j 0) = true ↔ CycNbr n i j)) ∧
  L.map (label cp) = run

instance (n i j : ℕ) : Decidable (CycNbr n i j) := by unfold CycNbr; infer_instance

/-- `HubLink` as a `Bool` check, for `decide` at a fixed size. The neighbour condition is checked on the
finite edge list: every edge at `h` ends in `L`, and every entry of `L` is adjacent to `h`. -/
def hubLinkB (cp : CProg) (h n : ℕ) (L run : List ℕ) : Bool :=
  let E := faceEdges cp
  decide (cprsize cp ≤ h) && decide (h < cprsize cp + cpksize cp) && label cp h == n && L.length == n &&
    decide L.Nodup &&
    E.all (fun e => (e.1 != h || L.contains e.2) && (e.2 != h || L.contains e.1)) &&
    L.all (fun x => adj E h x) &&
    (List.range n).all (fun i => (List.range n).all fun j =>
      adj E (L.getD i 0) (L.getD j 0) == decide (CycNbr n i j)) &&
    L.map (label cp) == run

/-- **`hubLinkB` is sound**: it implies `HubLink`. -/
theorem hubLink_of_B {cp : CProg} {h n : ℕ} {L run : List ℕ} (hb : hubLinkB cp h n L run = true) :
    HubLink cp h n L run := by
  unfold hubLinkB at hb
  obtain ⟨hb, h10⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hb, h9⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hb, h8⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hb, h7⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hb, h5⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hb, h4⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hb, h3⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hb
  rw [List.all_eq_true] at h7 h8 h9
  refine ⟨of_decide_eq_true h1, of_decide_eq_true h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4,
    of_decide_eq_true h5, fun x => ⟨fun hx => ?_, fun hx => h8 x hx⟩, fun i j hi hj => ?_, beq_iff_eq.mp h10⟩
  · simp only [adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨e, he, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hx
    · have := (h7 e he); simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        List.contains_iff_mem] at this
      rw [← e2]; exact this.1.resolve_left (not_not.mpr e1)
    · have := (h7 e he); simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        List.contains_iff_mem] at this
      rw [← e1]; exact this.2.resolve_left (not_not.mpr e2)
  · have := h9 i (List.mem_range.mpr hi)
    rw [List.all_eq_true] at this
    have := beq_iff_eq.mp (this j (List.mem_range.mpr hj))
    rw [this]; simp

end FourColor.Shape
