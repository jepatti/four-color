module

public import Bernhart.Runs
public import Bernhart.OneHex.All
public import Bernhart.LongRuns.All
public import Bernhart.OnePent.All

@[expose] public section

/-!
# Wheels with an even hub and exactly two odd runs of pentagons

The neighbors of the hub are pentagons and hexagons. In all three theorems `A` and `C` are any rows of blocks, a block is one hexagon or two
pentagons, so the wheels have any number of hexagons and any even runs of pentagons.

* `one_hexagon`: the two odd runs have a single hexagon between them on one side;
* `long_runs`: both odd runs have three pentagons or more;
* `one_pentagon`: one of them is a single pentagon, the other has three pentagons or more.
-/

namespace Bernhart
open List Fam Fam.Color Fam.Sym Wheels FCT.Map

/-- the first gap: a pentagon that is a leg if the neighbor before it is none, a pentagon, and a pentagon that is a leg if `q` -/
def gap3 (p q : Bool) : List Nb := [⟨false, !p, true, false⟩, ⟨false, false, false, false⟩, ⟨false, q, false, false⟩]
/-- a pentagon and a hexagon -/
def gap2 (p q : Bool) : List Nb := [⟨false, !p, true, false⟩, ⟨true, q, false, false⟩]

theorem side_xor (p q : Bool) (A : List Bool) : side (p ^^ q) A = (side p A ^^ q) := by
  rw [side_eq, side_eq]; cases p <;> cases q <;> simp

theorem side_append (p : Bool) (A B : List Bool) : side p (A ++ B) = side (side p A) B := foldl_append
theorem mark_long : ∀ {A : List Bool} (h : Bool), h = true ∨ true ∈ A → mark false h A = true
  | [], h, hA => by simpa [mark] using hA
  | t :: A, h, hA => mark_long (A := A) (t || (h && !false)) (by
      rcases hA with rfl | hA
      · simp
      · rcases mem_cons.1 hA with rfl | hA
        · simp
        · exact Or.inr hA)

theorem count_side {A C : List Bool} (h : (A.count true + C.count true) % 2 = 0) : side (side false A) C = false := by
  rw [← side_append, side_eq, count_append]; simp [h]

/-- the wheel `5 5 5 A 5 5 5 C`. With hexagons in both rows, an even number in all, it has two odd runs of three pentagons or more. -/
theorem long_runs {A C : List Bool} (hA : true ∈ A) (hC : true ∈ C) (h : (A.count true + C.count true) % 2 = 0) :
    Reducible (ofSizes ([5, 5, 5] ++ blocks A ++ [5, 5, 5] ++ blocks C)).conf := by
  have hs := count_side h
  have e : [5, 5, 5] ++ blocks A ++ [5, 5, 5] ++ blocks C =
      sizes (gap3 false false ++ (stretch false A ++ (gap3 (side false A) (side false A) ++ stretch (side false A) C))) := by
    simp only [sizes_append, sizes_stretch, append_assoc]; rfl
  rw [e]
  refine reducible_of_auto (s := (false, false)) ?_ (by simp [gap3]) ⟨0, _, rfl, rfl⟩ rfl longRuns.won fun L hL hx =>
    twoGap_word false (A := A) (C := C) (mark_long _ (.inr hA)) (mark_long _ (.inr hC)) (by simpa using hs) ?_ hx
  · show go (false, false) (gap3 false false ++ _) = _
    rw [go_append (t := (false, false)) rfl, go_append (go_stretch _ _), go_append (t := (side false A, false)) (by cases side false A <;> rfl),
      go_stretch, hs]
  · have e2 : places (gap3 false false ++ (stretch false A ++ (gap3 (side false A) (side false A) ++ stretch (side false A) C))) =
        [(false, true), (false, false), (false, false)] ++ (feet A ++ ([(false, true), (false, false), (false, false)] ++ feet C)) := by
      simp only [places_append, places_stretch]; rfl
    exact e2 ▸ hL

/-- the wheel `5 5 5 A 6 5 6 C 6`. With an odd number of hexagons in `A` and `C` it has a run of one pentagon and another odd run of three or more. -/
theorem one_pentagon {A C : List Bool} (h : (A.count true + C.count true) % 2 = 1) :
    Reducible (ofSizes ([5, 5, 5] ++ blocks A ++ [6, 5, 6] ++ blocks C ++ [6])).conf := by
  have m1 : ∀ B : List Bool, mark true false (B ++ [true]) = true := fun B => by simp [mark]
  have hs : side (side false (A ++ [true]) ^^ true) (C ++ [true]) = false := by
    have : ((A ++ [true] ++ (C ++ [true])).count true) % 2 = 1 := by simp only [count_append, count_singleton_self]; omega
    rw [side_xor, ← side_append, side_eq, decide_eq_true this]; rfl
  -- the row `A` begins on the side for which the foot after it touches the leg before it
  obtain ⟨q, hq⟩ : ∃ q, side q (A ++ [true]) = true :=
    ⟨!side false (A ++ [true]), by have := side_xor false (!side false (A ++ [true])) (A ++ [true]); rw [Bool.false_xor] at this; rw [this]; simp⟩
  have e : [5, 5, 5] ++ blocks A ++ [6, 5, 6] ++ blocks C ++ [6] =
      sizes (gap3 (side true (C ++ [true])) q ++ (stretch q (A ++ [true]) ++ (gap2 true true ++ stretch true (C ++ [true])))) := by
    simp only [sizes_append, sizes_stretch, blocks_append, append_assoc]; rfl
  rw [e]
  refine reducible_of_auto (s := (side true (C ++ [true]), false)) ?_ (by simp) ?_ rfl onePent.won fun L hL hx =>
    twoGap_word true (A := A ++ [true]) (C := C ++ [true]) (m1 _) (m1 _) hs ?_ hx
  · show go _ (gap3 _ q ++ _) = _
    rw [go_append (t := (q, false)) (by cases side true (C ++ [true]) <;> cases q <;> rfl), go_append (go_stretch _ _), hq,
      go_append (t := (true, false)) rfl, go_stretch]
  · have : (⟨true, true, false, false⟩ : Nb) ∈ gap3 (side true (C ++ [true])) q ++ (stretch q (A ++ [true]) ++ (gap2 true true ++ stretch true (C ++ [true]))) := by
      simp [gap2]
    obtain ⟨i, hi⟩ := mem_iff_getElem?.1 this
    exact ⟨i, _, hi, rfl⟩
  · have e2 : places (gap3 (side true (C ++ [true])) q ++ (stretch q (A ++ [true]) ++ (gap2 true true ++ stretch true (C ++ [true])))) =
        [(false, true), (false, false), (false, false)] ++ (feet (A ++ [true]) ++ ([(false, true), (false, false), (true, false)] ++ feet (C ++ [true]))) := by
      simp only [places_append, places_stretch]; rfl
    exact e2 ▸ hL

/-- the wheel `5 6 5 A`. With an odd number of hexagons in `A` it has two odd runs with a single hexagon between them. -/
theorem one_hexagon {A : List Bool} (h : A.count true % 2 = 1) : Reducible (ofSizes ([5, 6, 5] ++ blocks A)).conf := by
  have hs : side false A = true := by rw [side_eq]; simp [h]
  have e : [5, 6, 5] ++ blocks A = sizes ([⟨false, false, true, false⟩, ⟨true, true, false, true⟩, ⟨false, false, false, false⟩] ++ stretch false A) := by
    simp only [sizes_append, sizes_stretch]; rfl
  rw [e]
  refine reducible_of_auto (s := (true, false)) ?_ ?_ ⟨1, _, rfl, rfl⟩ rfl oneHex.won fun L hL hx => oneSix_word (A := A) hs ?_ hx
  · show go (true, false) ([⟨false, false, true, false⟩, ⟨true, true, false, true⟩, ⟨false, false, false, false⟩] ++ stretch false A) = _
    rw [go_append (t := (false, false)) rfl, go_stretch, hs]
  · simp
  · have e2 : places ([⟨false, false, true, false⟩, ⟨true, true, false, true⟩, ⟨false, false, false, false⟩] ++ stretch false A) =
        [(false, true), (false, false), (true, true), (false, false)] ++ feet A := by
      simp only [places_append, places_stretch]; rfl
    exact e2 ▸ hL

end Bernhart
