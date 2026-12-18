import FourColorGeometry.Flip.FranklinLink
import FourColorGeometry.Flip.EmbedDarts

/-! # Darts of the even fan: face positions of the flip darts, every even n -/

set_option autoImplicit false

namespace FourColor

open _root_.List Hypermap

section Pos
variable {cp : CProg} (hcfg : ConfigProg cp)
include hcfg

/-- `x` lies on the face at position `p` of `cpring ++ cpker`. -/
def IsP (cp : CProg) (x : (cpmap cp).Dart) (p : ℕ) : Prop :=
  ∃ hp : p < ((cpmap cp).cpring ++ cpker cp).length, (cpmap cp).map.CFace x ((cpmap cp).cpring ++ cpker cp)[p]

omit hcfg in
theorem IsP.congr {x y : (cpmap cp).Dart} {p : ℕ} (h : IsP cp x p) (hxy : (cpmap cp).map.CFace x y) :
    IsP cp y p := by
  obtain ⟨hp, hx⟩ := h; exact ⟨hp, hxy.symm.trans hx⟩

omit hcfg in
theorem cface_of_isP {x y : (cpmap cp).Dart} {p : ℕ} (hx : IsP cp x p) (hy : IsP cp y p) :
    (cpmap cp).map.CFace x y := by
  obtain ⟨hp, hx⟩ := hx; obtain ⟨_, hy⟩ := hy; exact hx.trans hy.symm

theorem isP_exists (x : (cpmap cp).Dart) : ∃ p, IsP cp x p := by
  obtain ⟨p, hp, h⟩ := exists_pos hcfg x; exact ⟨p, hp, h⟩

theorem isP_unique {x : (cpmap cp).Dart} {p q : ℕ} (hp : IsP cp x p) (hq : IsP cp x q) : p = q := by
  obtain ⟨hp, h1⟩ := hp; obtain ⟨hq, h2⟩ := hq; exact pos_unique hcfg hp hq h1 h2

theorem isP_lt {x : (cpmap cp).Dart} {p : ℕ} (h : IsP cp x p) : p < cprsize cp + cpksize cp := by
  obtain ⟨hp, _⟩ := h; rwa [length_L hcfg] at hp

/-- Ring darts lie on ring faces. -/
theorem isP_of_mem_cpring {x : (cpmap cp).Dart} (hx : x ∈ (cpmap cp).cpring) :
    ∃ p, p < cprsize cp ∧ IsP cp x p := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  have hpl : p < ((cpmap cp).cpring ++ cpker cp).length := by simp; omega
  refine ⟨p, by rwa [size_ring_cpmap] at hp, hpl, ?_⟩
  rw [List.getElem_append_left hp]

/-- A dart on a kernel face is a kernel dart. -/
theorem kernel_of_isP {x : (cpmap cp).Dart} {p : ℕ} (h : IsP cp x p) (hR : cprsize cp ≤ p) :
    (cpmap cp).map.Kernel (cpmap cp).cpring.reverse x := by
  rintro ⟨y, hy, hxy⟩
  rw [List.mem_reverse] at hy
  obtain ⟨q, hq, hyq⟩ := isP_of_mem_cpring hcfg hy
  have := isP_unique hcfg h (hyq.congr hxy.symm)
  omega

theorem not_mem_of_isP {x : (cpmap cp).Dart} {p : ℕ} (h : IsP cp x p) (hR : cprsize cp ≤ p) :
    x ∉ (cpmap cp).cpring.reverse :=
  Hypermap.not_mem_of_kernel (kernel_of_isP hcfg h hR)

/-- Real adjacency of darts gives a bit of the adjacency row. -/
theorem adjRow_of_isP {x y : (cpmap cp).Dart} {p k : ℕ} (hx : IsP cp x p) (hy : IsP cp y k)
    (hadj : (cpmap cp).map.Adj x y) : (adjRow cp k).getD p false = true := by
  obtain ⟨hp, hxp⟩ := hx; obtain ⟨hk, hyk⟩ := hy
  apply adjRow_of_adj hcfg (by rwa [length_L hcfg] at hk) (by rwa [length_L hcfg] at hp)
  exact (adj_congr_right hyk _).mp ((adj_congr_left hxp _).mp hadj)

/-- The two darts of the `i`-th kernel edge lie on its two band faces. -/
theorem isP_ctrenum {i : ℕ} (hi : i < (ctrenum cp).length) {a b : ℕ}
    (hband : ∀ q, q < cprsize cp + cpksize cp → ((bandL cp i).getD q false = true ↔ q = a ∨ q = b)) :
    (IsP cp (ctrenum cp)[i] a ∧ IsP cp ((cpmap cp).map.edge (ctrenum cp)[i]) b) ∨
    (IsP cp (ctrenum cp)[i] b ∧ IsP cp ((cpmap cp).map.edge (ctrenum cp)[i]) a) := by
  have hbridge : (cpmap cp).map.Bridgeless := cpmap_bridgeless hcfg.cubicProg
  obtain ⟨p, hp⟩ := isP_exists hcfg (ctrenum cp)[i]
  obtain ⟨q, hq⟩ := isP_exists hcfg ((cpmap cp).map.edge (ctrenum cp)[i])
  have bp := band_of_face hcfg hi (Or.inl rfl) hp.1 hp.2
  have bq := band_of_face hcfg hi (Or.inr rfl) hq.1 hq.2
  have hpq : p ≠ q := by
    rintro rfl; exact hbridge _ (cface_of_isP hp hq)
  rcases (hband p (isP_lt hcfg hp)).mp bp with rfl | rfl <;>
    rcases (hband q (isP_lt hcfg hq)).mp bq with rfl | rfl
  · exact absurd rfl hpq
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hp, hq⟩
  · exact absurd rfl hpq

end Pos

/-! ### Third faces in a cubic corner -/

section Corner
variable {D : Type*} {G : Hypermap D}

/-- `edge (node x)` shares the face of `x`. -/
theorem cface_edge_node' (x : D) : G.CFace (G.edge (G.node x)) x := cface_edge_node G x

/-- At a cubic node, `edge x` shares the face of `node (node x)`. -/
theorem cface_edge_nn {x : D} (h3 : G.node (G.node (G.node x)) = x) :
    G.CFace (G.edge x) (G.node (G.node x)) := by
  have := cface_edge_node G (G.node (G.node x)); rwa [h3] at this

end Corner

/-! ### The even fan -/

section FanDarts

theorem fep_nbr2 {m c : ℕ} (h1 : Adj m c (kf m 1)) (h2 : Adj m c (kf m (m + 4))) :
    c = kf m (m + 3) ∨ c = kf m 2 := by
  simp only [kf] at h1 h2 ⊢
  rcases fep_of_adj h1 with h | h <;> unfold FEP at h <;>
    rcases h with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h) | ⟨t, h⟩ | h | ⟨t, h⟩ | ⟨t, h⟩ | h | h <;>
    rcases fep_of_adj h2 with h' | h' <;> unfold FEP at h' <;>
    rcases h' with (h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h') | ⟨t', h'⟩ | h' | ⟨t', h'⟩ | ⟨t', h'⟩ | h' | h' <;>
    omega

theorem fep_nbr3 {m c : ℕ} (h1 : Adj m c (kf m (m + 4))) (h2 : Adj m c (kf m 2)) :
    c = kf m 1 ∨ c = m + 4 := by
  simp only [kf] at h1 h2 ⊢
  rcases fep_of_adj h1 with h | h <;> unfold FEP at h <;>
    rcases h with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h) | ⟨t, h⟩ | h | ⟨t, h⟩ | ⟨t, h⟩ | h | h <;>
    rcases fep_of_adj h2 with h' | h' <;> unfold FEP at h' <;>
    rcases h' with (h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h') | ⟨t', h'⟩ | h' | ⟨t', h'⟩ | ⟨t', h'⟩ | h' | h' <;>
    omega

variable (W : ℕ)

theorem fanW_cfg : ConfigProg (fanProg (2 * W + 6)) := fanProg_isConfig _ (by omega)

theorem fanW_size : cprsize (fanProg (2 * W + 6)) + cpksize (fanProg (2 * W + 6)) = 2 * (2 * W) + 12 := by
  rw [cprsize_fan, cpksize_fan]; omega

theorem fanW_len : (ctrenum (fanProg (2 * W + 6))).length = 4 * (2 * W) + 19 := by
  rw [length_ctrenum, fr_ctrmsize_fanE]

/-- Adjacent darts sit on adjacent faces of the fan. -/
theorem fan_adj_isP {x y : (cpmap (fanProg (2 * W + 6))).Dart} {p k : ℕ}
    (hx : IsP _ x p) (hy : IsP _ y k) (hadj : (cpmap (fanProg (2 * W + 6))).map.Adj x y) :
    Adj (2 * W) p k := by
  have hb := adjRow_of_isP (fanW_cfg W) hx hy hadj
  have hp := isP_lt (fanW_cfg W) hx
  rw [fanW_size] at hp
  exact fan_rowbit_adj hp hb

/-- The darts of the `i`-th kernel edge of the fan. -/
theorem fan_isP_E {i : ℕ} (hi : i < 4 * (2 * W) + 19) :
    let e := (ctrenum (fanProg (2 * W + 6)))[i]'(by rw [fanW_len]; exact hi)
    (IsP _ e ((ctrFanE (2 * W)).getD i (0, 0)).1 ∧
      IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge e) ((ctrFanE (2 * W)).getD i (0, 0)).2) ∨
    (IsP _ e ((ctrFanE (2 * W)).getD i (0, 0)).2 ∧
      IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge e) ((ctrFanE (2 * W)).getD i (0, 0)).1) := by
  intro e
  apply isP_ctrenum (fanW_cfg W)
  intro q hq
  rw [fanW_size] at hq
  exact bandL_fanE (2 * W) hi hq

end FanDarts

end FourColor
