-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import WinnMayer.Mayer.MSound

/-!
# Presentations for Mayer's case

`MayerHub G x`: a dart of a minimal counter-example with every face of arity at most 7, no two
adjacent faces of arity 7, and a positive charge under the discharging rules (`MtheDrules`).
A part closes by reducibility, by forcing a face of arity at least 8 (`maxBad`), by forcing two
adjacent faces of arity 7 (`adjBad`), by discharging (a hubcap), or by splitting a range.
-/

namespace FourColor.WinnMayer.Mayer

open FourColor FourColor.Hypermap

structure MayerHub {D : Type} [Finite D] (G : Hypermap D) (x : D) : Prop where
  mce : G.MinimalCounterExample
  pentagonal : G.Pentagonal
  hmax : ∀ y, G.arity y ≤ 7
  noadj : ∀ y, G.arity y = 7 → G.arity (G.edge y) ≠ 7
  pos : 0 < G.Mdscore x

def SuccessfulM (p : Part) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), MayerHub G x → ¬ G.ExactFitp x p

def ForcedPartM (p₀ p : Part) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), MayerHub G x → G.ExactFitp x p₀ → G.ExactFitp x p

def SucceedsInM (p₀ p : Part) : Prop := ForcedPartM p₀ p → SuccessfulM p

/-! ### Darts of adjacent faces -/

section Darts
variable {D : Type} [Finite D] {G : Hypermap D}

/-- Consecutive spokes are adjacent: `face (edge (face y))` lies on the spoke of `face y` and its
`edge` on the spoke of `y`. -/
theorem face_edge_spoke (hp : G.Plain) (hc : G.Cubic) (y : D) :
    G.face (G.edge (G.face (G.edge (G.face y)))) = G.edge y := by
  have h1 : G.node (G.node (G.face (G.edge (G.face (G.edge (G.face y)))))) = G.face y := by
    rw [edgeK, edgeK]
  have h2 : G.node (G.face y) = G.edge y := by
    have := G.faceK y
    calc G.node (G.face y) = G.edge (G.edge (G.node (G.face y))) := (hp.edge_edge _).symm
      _ = G.edge y := by rw [this]
  calc G.face (G.edge (G.face (G.edge (G.face y))))
      = G.node (G.node (G.node (G.face (G.edge (G.face (G.edge (G.face y))))))) :=
        (hc.node_node_node _).symm
    _ = G.node (G.face y) := by rw [h1]
    _ = G.edge y := h2

/-- The hat of the next subpart touches the spoke of this one. -/
theorem face2_edge_hat (hp : G.Plain) (hc : G.Cubic) (y : D) :
    G.face (G.face (G.edge (G.face (G.edge (G.face^[2] (G.edge (G.face y))))))) = G.edge y := by
  have e1 := face_edge_spoke hp hc (G.face (G.edge (G.face y)))
  have e2 := face_edge_spoke hp hc y
  have hf : G.face^[2] (G.edge (G.face y)) = G.face (G.face (G.edge (G.face y))) := rfl
  rw [hf, e1, e2]

end Darts

/-! ### Reading locations off a fitting part -/

section Leaves
variable {D : Type} [Finite D] {G : Hypermap D}

theorem le_of_big {r : PRange} {a k : ℕ} (hm : r.Mem a) (hb : big k r = true) : k ≤ a := by
  have h5 : k ≤ r.lo := of_decide_eq_true hb
  have := hm.1; omega

theorem le_of_big59 {a k : ℕ} (ha : 4 < a) (hb : big k .pr59 = true) : k ≤ a := by
  have h5 : k ≤ PRange.pr59.lo := of_decide_eq_true hb
  have : PRange.pr59.lo = 5 := rfl
  omega

theorem fit_spokeR (hG : G.Pentagonal) {q : Part} {y : D} (hf : G.Fitp y q) {k : ℕ}
    (hk : big k (spokeR 0 q) = true) : k ≤ G.arity (G.edge y) := by
  cases q with
  | nil => exact le_of_big59 (hG _) hk
  | cons s h p => exact le_of_big hf.1 hk
  | cons6 h f p => exact le_of_big hf.1 hk
  | cons7 h f1 f2 p => exact le_of_big hf.1 hk
  | cons8 h f1 f2 f3 p => exact le_of_big hf.1 hk

theorem fit_hatR (hG : G.Pentagonal) {q : Part} {y : D} (hf : G.Fitp y q) {k : ℕ}
    (hk : big k (hatR 0 q) = true) : k ≤ G.arity (G.edge (G.face^[2] (G.edge y))) := by
  cases q with
  | nil => exact le_of_big59 (hG _) hk
  | cons s h p => exact le_of_big hf.2.1 hk
  | cons6 h f p => exact le_of_big hf.2.1 hk
  | cons7 h f1 f2 p => exact le_of_big hf.2.1 hk
  | cons8 h f1 f2 f3 p => exact le_of_big hf.2.1 hk

theorem fit_fanR (hG : G.Pentagonal) {q : Part} {y : D} (hf : G.Fitp y q) {k t : ℕ}
    (hk : big k (fanR t 0 q) = true) : k ≤ G.arity (G.edge (G.face^[t + 2] (G.edge y))) := by
  rcases t with _ | _ | _ | _ | t
  · cases q <;> exact le_of_big59 (hG _) hk
  · cases q with
    | cons6 h f p => exact le_of_big hf.2.2.1 hk
    | cons7 h f1 f2 p => exact le_of_big hf.2.2.1 hk
    | cons8 h f1 f2 f3 p => exact le_of_big hf.2.2.1 hk
    | _ => exact le_of_big59 (hG _) hk
  · cases q with
    | cons7 h f1 f2 p => exact le_of_big hf.2.2.2.1 hk
    | cons8 h f1 f2 f3 p => exact le_of_big hf.2.2.2.1 hk
    | _ => exact le_of_big59 (hG _) hk
  · cases q with
    | cons8 h f1 f2 f3 p => exact le_of_big hf.2.2.2.2.1 hk
    | _ => exact le_of_big59 (hG _) hk
  · cases q <;> exact le_of_big59 (hG _) hk

theorem spokeR_drop (j : ℕ) (p : Part) : spokeR j p = spokeR 0 (p.drop j) := rfl
theorem hatR_drop (j : ℕ) (p : Part) : hatR j p = hatR 0 (p.drop j) := rfl
theorem fanR_drop (t j : ℕ) (p : Part) : fanR t j p = fanR t 0 (p.drop j) := rfl

theorem iterate_mod {x : D} {n j : ℕ} (hn : G.arity x = n) (hj : j < n) :
    G.face^[(j + 1) % n] x = G.face (G.face^[j] x) := by
  rw [← Function.iterate_succ_apply' G.face j x]
  by_cases h : j + 1 < n
  · rw [Nat.mod_eq_of_lt h]
  · have h0 : (j + 1) % n = 0 := by rw [show j + 1 = n by omega, Nat.mod_self]
    rw [h0, Function.iterate_zero_apply, show j.succ = G.arity x by omega, iterate_face_arity]

theorem maxBad_sound (hG : G.Pentagonal) (hmax : ∀ y, G.arity y ≤ 7) {x : D} {p : Part}
    (hf : G.Fitp x p) (h : maxBad p = true) : False := by
  unfold maxBad at h
  rw [List.any_eq_true] at h
  obtain ⟨j, -, hj⟩ := h
  have hfj := G.fitp_drop j hf
  simp only [Bool.or_eq_true] at hj
  rcases hj with (((h1 | h2) | h3) | h4) | h5
  · have := fit_spokeR hG hfj (by rw [← spokeR_drop]; exact h1); have := hmax (G.edge (G.face^[j] x)); omega
  · have := fit_hatR hG hfj (by rw [← hatR_drop]; exact h2); have := hmax (G.edge (G.face^[2] (G.edge (G.face^[j] x)))); omega
  · have := fit_fanR (t := 1) hG hfj (by rw [← fanR_drop]; exact h3); have := hmax (G.edge (G.face^[1 + 2] (G.edge (G.face^[j] x)))); omega
  · have := fit_fanR (t := 2) hG hfj (by rw [← fanR_drop]; exact h4); have := hmax (G.edge (G.face^[2 + 2] (G.edge (G.face^[j] x)))); omega
  · have := fit_fanR (t := 3) hG hfj (by rw [← fanR_drop]; exact h5); have := hmax (G.edge (G.face^[3 + 2] (G.edge (G.face^[j] x)))); omega

/-- Two darts across an edge on faces of arity at least 7 contradict the hypotheses. -/
theorem adj_contra (hmax : ∀ y, G.arity y ≤ 7) (hno : ∀ y, G.arity y = 7 → G.arity (G.edge y) ≠ 7)
    (d : D) (h1 : 7 ≤ G.arity d) (h2 : 7 ≤ G.arity (G.edge d)) : False := by
  have := hmax d; have := hmax (G.edge d)
  exact hno d (by omega) (by omega)

theorem adjBad_sound (hp : G.Plain) (hc : G.Cubic) (hG : G.Pentagonal) (hmax : ∀ y, G.arity y ≤ 7)
    (hno : ∀ y, G.arity y = 7 → G.arity (G.edge y) ≠ 7) {x : D} {p : Part}
    (hf : G.ExactFitp x p) (h : adjBad p = true) : False := by
  have hn : G.arity x = p.size := hf.1
  unfold adjBad at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at h
  rcases h with ⟨h7, j, hj, hb⟩ | ⟨j, hj, hb, hor⟩
  · have hs := fit_spokeR hG (G.fitp_drop j hf.2) (by rw [← spokeR_drop]; exact hb)
    exact adj_contra hmax hno (G.face^[j] x) (by rw [G.arity_iterate_face]; omega) hs
  · set y := G.face^[j] x with hy
    have hs := fit_spokeR hG (G.fitp_drop j hf.2) (by rw [← spokeR_drop]; exact hb)
    have hfy : G.Fitp (G.face y) (p.drop ((j + 1) % p.size)) := by
      have := G.fitp_drop ((j + 1) % p.size) hf.2
      rwa [iterate_mod hn hj] at this
    rcases hor with ((((hA | hB) | hC) | hD) | hE) | hF
    · have h2 := fit_spokeR hG hfy (by rw [← spokeR_drop]; exact hA)
      refine adj_contra hmax hno (G.face (G.edge (G.face y))) (by rw [G.arity_face]; exact h2) ?_
      rw [← G.arity_face, face_edge_spoke hp hc]; exact hs
    · have h2 := fit_hatR hG (G.fitp_drop j hf.2) (by rw [← hatR_drop]; exact hB)
      exact adj_contra hmax hno (G.face^[2] (G.edge y)) (by rw [G.arity_iterate_face]; exact hs) h2
    · have h2 := fit_hatR hG hfy (by rw [← hatR_drop]; exact hC)
      refine adj_contra hmax hno (G.face (G.edge (G.face^[2] (G.edge (G.face y))))) (by rw [G.arity_face]; exact h2) ?_
      rw [← G.arity_face, ← G.arity_face, face2_edge_hat hp hc]; exact hs
    · have h2 := fit_fanR (t := 1) hG (G.fitp_drop j hf.2) (by rw [← fanR_drop]; exact hD)
      exact adj_contra hmax hno _ (by rw [G.arity_iterate_face]; exact hs) h2
    · have h2 := fit_fanR (t := 2) hG (G.fitp_drop j hf.2) (by rw [← fanR_drop]; exact hE)
      exact adj_contra hmax hno _ (by rw [G.arity_iterate_face]; exact hs) h2
    · have h2 := fit_fanR (t := 3) hG (G.fitp_drop j hf.2) (by rw [← fanR_drop]; exact hF)
      exact adj_contra hmax hno _ (by rw [G.arity_iterate_face]; exact hs) h2

theorem mredp_sound {x : D} (hx : MayerHub G x) : ∀ (y : D) (q : Part), mredp q = true → ¬ G.ExactFitp y q := by
  intro y q hq hf
  unfold mredp at hq
  simp only [Bool.or_eq_true] at hq
  rcases hq with (h | h) | h
  · exact mayerRedpart_sound G hx.mce y q h hf
  · exact maxBad_sound hx.pentagonal hx.hmax hf.2 h
  · exact adjBad_sound hx.mce.plain hx.mce.cubic hx.pentagonal hx.hmax hx.noadj hf h

end Leaves

/-! ### Presentation steps -/

theorem succeedM_by_reducibility {p₀ p : Part} (h : mredp p = true) : SucceedsInM p₀ p := by
  intro _ D _ G x hx
  exact mredp_sound hx x p h

theorem mconverseSpec {D : Type} [Finite D] {G : Hypermap D} (hp : G.Plain) (hc : G.Cubic)
    (hG : G.Pentagonal) : G.MConverseSpec Part.conversePart :=
  fun p y hfit => fitp_converse G hp hc hG p y hfit

theorem succeedM_by_hubcap (hc : MHubcap) {p₀ p : Part} (h2 : 2 ≤ p.size)
    (hcover : MhubcapCover p.size hc = true)
    (hfitc : MhubcapFit mredp (MdruleFork Part.conversePart p.size) p hc = true) :
    SucceedsInM p₀ p := by
  intro _ D _ G x hx
  exact Mnot_exactFitp_of_hubcap hx.mce.plain
    (mconverseSpec hx.mce.plain hx.mce.cubic hx.pentagonal)
    (mredp_sound hx) rfl h2 hx.pos hcover hfitc

theorem succeedM_by_split (i : SubpartLoc) (j k : ℕ) (lo : Bool) {p₀ p : Part}
    (hgs : Part.GoodSplit i j k p)
    (hl : SucceedsInM
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) (Part.splitPart i j k lo p))
    (hr : SuccessfulM
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) →
      SucceedsInM p₀ (Part.splitPart i j k (!lo) p)) :
    SucceedsInM p₀ p := by
  intro hforced
  have hp0lpl : ForcedPartM
      (if Part.GoodSplit i j k p₀ then Part.splitPart i j k lo p₀
        else Part.splitPart i j k lo p) (Part.splitPart i j k lo p) := by
    intro D _ G x hx hfit
    by_cases hgs0 : Part.GoodSplit i j k p₀
    · simp only [hgs0, ite_true] at hfit
      rw [G.exact_fitp_split hx.pentagonal i j k p₀ hgs0 lo x] at hfit
      rw [G.exact_fitp_split hx.pentagonal i j k p hgs lo x]
      exact ⟨hfit.1, hforced G x hx hfit.2⟩
    · simp only [hgs0, ite_false] at hfit
      exact hfit
  have hplok : SuccessfulM (Part.splitPart i j k lo p) := hl hp0lpl
  have hprok : SuccessfulM (Part.splitPart i j k (!lo) p) := by
    refine hr (fun G x hx hfit => hplok G x hx (hp0lpl G x hx hfit)) ?_
    intro D _ G x hx hfit
    have h1 := hplok G x hx
    rw [G.exact_fitp_split hx.pentagonal i j k p hgs lo x] at h1
    rw [G.exact_fitp_split hx.pentagonal i j k p hgs (!lo) x]
    have h2 : G.ExactFitp x p := hforced G x hx hfit
    exact ⟨(splitCond_not lo k _).mpr fun hc => h1 ⟨hc, h2⟩, h2⟩
  intro D _ G x hx hfit
  have h1 := hplok G x hx
  have h2 := hprok G x hx
  rw [G.exact_fitp_split hx.pentagonal i j k p hgs lo x] at h1
  rw [G.exact_fitp_split hx.pentagonal i j k p hgs (!lo) x] at h2
  by_cases hc : PRange.SplitCond lo k (G.arity (i.dart G (G.face^[j] x)))
  · exact h1 ⟨hc, hfit⟩
  · exact h2 ⟨(splitCond_not lo k _).mpr hc, hfit⟩

theorem excludeM {n : ℕ} (h : SucceedsInM (Part.free n) (Part.free n))
    {D : Type} [Finite D] (G : Hypermap D) (x : D) (hx : MayerHub G x) : G.arity x ≠ n := by
  intro harity
  refine h (fun _ _ _ hfit => hfit) G x hx ?_
  rw [← harity]
  exact G.exact_fitp_free hx.pentagonal x

end FourColor.WinnMayer.Mayer
