import FourColor.Kempe
import FourColorGeometry.ValencyLoweringGeom

/-!
# Valency lowering: moving the lowered spot to the head of the ring

`coclosure_rotate`: Kempe co-closure is carried along any rotation of the trace
(via the port's `matchg_gramRot`).  `dreducible_rotate`: D-reducibility of a hypermap on
ring `r` gives D-reducibility on `r.rotate j`.  So the head-of-ring statements of
`ValencyLoweringGeom` apply at any ring position.
-/

namespace FourColor
namespace ValencyLowering

open Color Hypermap

theorem length_of_matchg : ∀ (w : Chromogram) (lb : List Bool) (et : List Color),
    matchg lb et w = true → et.length = w.length
  | [], lb, [], _ => rfl
  | [], _, _ :: _, h => by simp [matchg] at h
  | _ :: _, _, [], h => by simp [matchg] at h
  | s :: w, lb, e :: et, h => by
    simp only [matchg] at h
    cases hs : matchStep e s lb with
    | none => simp [hs] at h
    | some lb' =>
      simp only [hs, Option.elim] at h
      simp [length_of_matchg w lb' et h]

theorem matchg_gramRot_iter (w : Chromogram) : ∀ (i : ℕ) (et : List Color),
    matchg [] (et.rotate i) (gramRot^[i] w) = matchg [] et w
  | 0, et => by simp
  | i + 1, et => by
    rw [Function.iterate_succ_apply', ← List.rotate_rotate, matchg_gramRot,
      matchg_gramRot_iter w i et]

theorem rotate_back {α : Type*} (y : List α) (j : ℕ) :
    (y.rotate j).rotate (y.length - j % y.length) = y := by
  rw [List.rotate_rotate]
  rcases Nat.eq_zero_or_pos y.length with hN | hN
  · have : y = [] := List.length_eq_zero_iff.mp hN
    simp [this]
  · rw [← List.rotate_mod]
    have : (j + (y.length - j % y.length)) % y.length = 0 := by
      have hlt := Nat.mod_lt j hN
      rw [← Nat.add_sub_assoc hlt.le, Nat.add_comm, Nat.add_sub_assoc
        (Nat.mod_le j _), Nat.add_mod]
      simp
      exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod j _).symm
    rw [this, List.rotate_zero]

theorem rotate_back' {α : Type*} (y : List α) (j : ℕ) :
    (y.rotate (y.length - j % y.length)).rotate j = y := by
  have h := rotate_back y j
  rw [List.rotate_rotate] at h ⊢
  rwa [Nat.add_comm]

theorem coclosure_mono {P Q : List Color → Prop} (h : ∀ t, P t → Q t) {et : List Color}
    (hc : KempeCoclosure P et) : KempeCoclosure Q et := by
  intro P' hP' h'
  obtain ⟨t, h1, h2⟩ := hc P' hP' h'
  exact ⟨t, h _ h1, h2⟩

/-- Kempe co-closure is carried along a rotation of the trace. -/
theorem coclosure_rotate {P : List Color → Prop} (j : ℕ) {κ : List Color}
    (h : KempeCoclosure P κ) :
    KempeCoclosure (fun t => ∃ s, P s ∧ t = s.rotate j) (κ.rotate j) := by
  set N := κ.length
  refine coclosure_transfer (Dom := fun l => l.length = N) (fun l => l.rotate j)
    (fun s _ hs => ⟨s, hs, rfl⟩) (fun g s => (List.map_rotate _ _ _).symm)
    (fun g s hs => by simpa using hs) ?_ rfl h
  intro x hx w' hm
  have rot_back : ∀ y : List Color, y.length = N → (y.rotate j).rotate (N - j % N) = y := by
    intro y hy; rw [← hy]; exact rotate_back y j
  have key : ∀ y : List Color, y.length = N →
      matchg [] y (gramRot^[N - j % N] w') = matchg [] (y.rotate j) w' := by
    intro y hy
    conv_lhs => rw [← rot_back y hy]
    exact matchg_gramRot_iter w' _ _
  have hxm : matchg [] x (gramRot^[N - j % N] w') = true := by rw [key x hx]; exact hm
  refine ⟨gramRot^[N - j % N] w', hxm, ?_⟩
  intro y hy
  have hlen : y.length = N := by
    rw [length_of_matchg _ _ _ hy, ← length_of_matchg _ _ _ hxm, hx]
  exact ⟨hlen, by rw [← key y hlen]; exact hy⟩

variable {D : Type*} (G : Hypermap D)

theorem ringTrace_rotate {r : List D} {et : List Color} (j : ℕ) (h : G.RingTrace r et) :
    G.RingTrace (r.rotate j) (et.rotate j) := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, hk, by rw [List.map_rotate, trace_rotate]⟩

/-- D-reducibility on a ring gives D-reducibility on any rotation of it. -/
theorem dreducible_rotate {r : List D} {n : ℕ} (j : ℕ)
    (hK : ∀ κ, AllTr n κ → KempeCoclosure (G.RingTrace r) κ) :
    ∀ κ, AllTr n κ → KempeCoclosure (G.RingTrace (r.rotate j)) κ := by
  intro κ hκ
  -- pick the trace that rotates onto κ
  set N := κ.length
  have hκ' : AllTr n (κ.rotate (N - j % N)) := by
    obtain ⟨h1, h2, h3⟩ := hκ
    refine ⟨by simp [h1], fun c hc => h2 c ((List.mem_rotate).mp hc), ?_⟩
    rw [(List.rotate_perm κ _).sum_eq]; exact h3
  have hc := coclosure_rotate j (hK _ hκ')
  have hback : (κ.rotate (N - j % N)).rotate j = κ := rotate_back' κ j
  rw [hback] at hc
  exact coclosure_mono (fun t ⟨s, hs, hts⟩ => hts ▸ ringTrace_rotate G j hs) hc

end ValencyLowering
end FourColor
