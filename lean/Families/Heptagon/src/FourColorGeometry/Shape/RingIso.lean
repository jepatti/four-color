import FourColorGeometry.Shape.StepIso

/-! # A pointed isomorphism from the ring list and the nodes off the ring

`PIso.ofRing`: a bijection of darts is a pointed isomorphism as soon as it commutes with `edge`, sends the ring
list to the ring list, and commutes with `node` at the darts off the ring. The ring part of `node` and the base
dart then follow, because the ring list is a `node`-cycle that starts at `node` of the base dart.
The port already computes the ring list of every step (`cpring_ecpU`, `cpring_ecpN_of_long`, `cpring_ecpR`),
and a dart off the ring keeps its `node` for ever (`node_ecpY_icp`, `node_ecpH_icp`). -/

namespace FourColor

open Hypermap

theorem chain_pairs {D D' : Type} (σ : D → D') (f : D → D) (g : D' → D') :
    ∀ p : List D, List.IsChain (fun u v => u = f v) p → List.IsChain (fun u v => u = g v) (p.map σ) →
      ∀ v ∈ p.tail, σ (f v) = g (σ v)
  | [], _, _, v, hv => by simp at hv
  | [_], _, _, v, hv => by simp at hv
  | a :: b :: l, h1, h2, v, hv => by
    rw [List.isChain_cons_cons] at h1
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at h2
    rw [List.tail_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rw [← h1.1]; exact h2.1
    · exact chain_pairs σ f g (b :: l) h1.2 h2.2 v hv

theorem cyclic_pairs {D D' : Type} (σ : D → D') (f : D → D) (g : D' → D') {p : List D}
    (h1 : IsCyclicChain (fun u v => u = f v) p) (h2 : IsCyclicChain (fun u v => u = g v) (p.map σ))
    {v : D} (hv : v ∈ p) : σ (f v) = g (σ v) := by
  cases p with
  | nil => simp at hv
  | cons a l =>
    rw [List.mem_cons] at hv
    rcases hv with rfl | hv
    · obtain ⟨z, hz⟩ : ∃ z, (v :: l).getLast? = some z := by
        cases h : (v :: l).getLast? with
        | none => simp at h
        | some z => exact ⟨z, rfl⟩
      have e1 : z = f v := h1.2 z hz v rfl
      have e2 : σ z = g (σ v) := h2.2 (σ z) (by rw [List.getLast?_map, hz]; rfl) (σ v) rfl
      rw [← e1]; exact e2
    · exact chain_pairs σ f g (a :: l) h1.1 h2.1 v hv

/-- **Ring list + nodes off the ring + edges give a pointed isomorphism.** -/
noncomputable def PIso.ofRing {M M' : PointedMap} (e : M.Dart ≃ M'.Dart)
    (hedge : ∀ x, e (M.map.edge x) = M'.map.edge (e x))
    (hring : M.cpring.map e = M'.cpring)
    (hoff : ∀ x, x ∉ M.cpring → e (M.map.node x) = M'.map.node (e x)) : PIso M M' :=
  have hnode : ∀ x, e (M.map.node x) = M'.map.node (e x) := fun x => by
    by_cases hx : x ∈ M.cpring
    · have h1 : IsCyclicChain (fun u v => u = M.map.node v) M.cpring := isCyclicChain_cpring
      have h2 : IsCyclicChain (fun u v => u = M'.map.node v) (M.cpring.map e) := by
        rw [hring]; exact isCyclicChain_cpring
      exact cyclic_pairs e _ _ h1 h2 hx
    · exact hoff x hx
  { e := e
    edge := hedge
    node := hnode
    point := by
      have h1 : M.cpring = M.map.node M.point :: M.cpring.tail := head_cpring
      have h2 : M'.cpring = M'.map.node M'.point :: M'.cpring.tail := head_cpring
      rw [h1, List.map_cons, h2] at hring
      have h3 : e (M.map.node M.point) = M'.map.node M'.point := (List.cons.inj hring).1
      rw [hnode] at h3
      exact M'.map.node.injective h3 }

end FourColor

