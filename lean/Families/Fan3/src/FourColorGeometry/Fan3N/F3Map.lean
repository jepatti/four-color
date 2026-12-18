import FourColorGeometry.Fan.CtrFan
import FourColorGeometry.Fan.FanAdj

/-! # Renaming faces commutes with the edge folds; the n − 3 fan inside the n − 2 fan

`adjE` / `ctrE` only move names around, so renaming the names renames the edges.
`fanProg n = [H, R 1] ++ fan3Prog n`, so the edges of the n − 3 fan are the n − 2 fan's
edges after its first step, renamed. -/

namespace FourColor

open _root_.List

theorem rotrL_map3 (f : ℕ → ℕ) (n : ℕ) (l : List ℕ) : rotrL n (l.map f) = (rotrL n l).map f := by
  simp [rotrL, map_rotate]

theorem headD_map3 (f : ℕ → ℕ) (l : List ℕ) (d : ℕ) : (l.map f).headD (f d) = f (l.headD d) := by
  cases l <;> rfl

theorem adjE_map (f : ℕ → ℕ) : ∀ (cp : CProg) (r k : List ℕ),
    adjE cp (r.map f) (k.map f) = (adjE cp r k).map (Prod.map f f) := by
  intro cp
  induction cp with
  | nil =>
    intro r k
    match r with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ => rfl
  | cons s cp ih =>
    intro r k
    cases s with
    | R n => simp only [adjE]; rw [rotrL_map3, ih]
    | Y =>
      match r with
      | [] => rfl
      | [_] => rfl
      | [_, _] => rfl
      | b0 :: b1 :: b2 :: mr =>
        simp only [map_cons, adjE]
        rw [← map_cons, ← map_cons, ih]; rfl
    | H =>
      match r, k with
      | [], _ => rfl
      | [_], _ => rfl
      | _ :: _ :: _, [] => rfl
      | b0 :: b1 :: mr, b1' :: km =>
        simp only [map_cons, adjE]
        rw [← map_cons, ← map_cons, ih, headD_map3]; rfl
    | _ => rfl

theorem ctrE_map (f : ℕ → ℕ) : ∀ (cp : CProg) (r k : List ℕ),
    ctrE cp (r.map f) (k.map f) = (ctrE cp r k).map (Prod.map f f) := by
  intro cp
  induction cp with
  | nil => intro r k; rfl
  | cons s cp ih =>
    intro r k
    cases s with
    | R n => simp only [ctrE]; rw [rotrL_map3, ih]
    | Y =>
      cases cp with
      | nil => rfl
      | cons t cp =>
        match r with
        | [] => rfl
        | [_] => rfl
        | [_, _] => rfl
        | b0 :: b1 :: b2 :: mr =>
          simp only [map_cons, ctrE]
          rw [← map_cons, ← map_cons, ih]; rfl
    | H =>
      match r, k with
      | [], _ => rfl
      | [_], _ => rfl
      | _ :: _ :: _, [] => rfl
      | b0 :: b1 :: mr, b1' :: km =>
        simp only [map_cons, ctrE]
        rw [← map_cons, ← map_cons, ih, headD_map3]; rfl
    | _ => rfl

end FourColor
