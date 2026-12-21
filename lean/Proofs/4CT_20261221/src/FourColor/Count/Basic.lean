import FourColor.Count.Gram

/-!
# Counting colorings by ring trace

`cntT G r et` is the number of colorings of `G` whose trace along `r` is `et`; `cntR` is the
same with the right-rotated trace used inside the induction.  `Rep f` says that `f` is a
sum of indicator functions of chromogram match sets (a list with repeats).
-/

namespace FourColor
namespace Count

open Color Hypermap

noncomputable section


/-- `f` is a non-negative integer combination of chromogram match sets. -/
def Rep (f : List Color → ℕ) : Prop :=
  ∃ ws : List Chromogram, ∀ et, f et = (ws.map fun w => ind (matchg [] et w)).sum

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Number of colorings of `G` with trace `et` along `r`. -/
def cntT (G : Hypermap D) (r : List D) (et : List Color) : ℕ :=
  ∑ k : D → Color, if G.Coloring k ∧ trace (r.map k) = et then 1 else 0

/-- Number of colorings of `G` with right-rotated trace `et` along `s`. -/
def cntR (G : Hypermap D) (s : List D) (et : List Color) : ℕ :=
  ∑ k : D → Color, if G.Coloring k ∧ rotTrace (s.map k) = et then 1 else 0

theorem cntT_eq_cntR (G : Hypermap D) {l m : List D} (h : l.rotate 1 = m) :
    cntT G l = cntR G m := by
  funext et
  unfold cntT cntR
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Hypermap.trace_map_of_rotate_one h k]

/-- Rotating the ring by one step. -/
theorem rep_cntT_rotate_one (G : Hypermap D) (r : List D) (h : Rep (cntT G r)) :
    Rep (cntT G (r.rotate 1)) := by
  obtain ⟨ws, hws⟩ := h
  refine ⟨ws.map gramRot, fun et => ?_⟩
  obtain ⟨es, rfl⟩ := Hypermap.exists_rotate_one et
  have h1 : cntT G (r.rotate 1) (es.rotate 1) = cntT G r es := by
    unfold cntT
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [List.map_rotate, trace_rotate]
    congr 1
    exact propext ⟨fun ⟨a, b⟩ => ⟨a, List.rotate_injective 1 b⟩, fun ⟨a, b⟩ => ⟨a, by rw [b]⟩⟩
  rw [h1, hws, List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  simp [matchg_gramRot]

theorem rep_cntT_rotate (G : Hypermap D) (r : List D) (h : Rep (cntT G r)) :
    ∀ n, Rep (cntT G (r.rotate n)) := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih => simpa [← List.rotate_rotate] using rep_cntT_rotate_one G _ ih

theorem rep_cntT_of_rotate (G : Hypermap D) (r : List D) (i : ℕ)
    (h : Rep (cntT G (r.rotate i))) : Rep (cntT G r) := by
  obtain ⟨m, hm⟩ := Hypermap.exists_rotate_inv r i
  have := rep_cntT_rotate G _ h m
  rwa [hm] at this

/-- The induction hypothesis in rotated form. -/
theorem rep_cntR_of_cntT (G : Hypermap D) (s : List D) (h : Rep (cntT G s)) :
    Rep (cntR G s) := by
  obtain ⟨n, hn⟩ := Hypermap.exists_rotate_succ s
  rw [← cntT_eq_cntR G hn]
  exact rep_cntT_rotate G s h n

/-- Summing a product with an indicator over a list of chromograms. -/
theorem sum_flatMap {α : Type*} (l : List α) (f : α → List Chromogram) (g : Chromogram → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_replicate_map (m : ℕ) (x : Chromogram) (g : Chromogram → ℕ) :
    ((List.replicate m x).map g).sum = m * g x := by
  simp

end

end Count
end FourColor
