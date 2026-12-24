module

public import Fam.Reducible

@[expose] public section

/-!
# Short ways to the hub

To see that two faces of a configuration are joined by at most four kernel faces it is enough to know a short way from each of
them to one kernel face `h`, the hub. `Way h y i` says that the face of `y` is the hub (`i = 0`) or that `i` kernel faces,
the hub included, lead to it. For `i = 3` no pentagon lies beside the way and the next edge `p` of the hub. Two ways of total length at most five give `Sep`.
-/

namespace FCT.Dred.Conf

variable {C : Conf}

inductive Way (C : Conf) (h y : ℕ) : ℕ → Prop
  | zero (e : C.face y = h) : Way C h y 0
  | one {q} (hq : C.Lk q y) (e : C.face q = h) : Way C h y 1
  | two {q r} (hq : C.Lk q r) (hr : C.Lk r y) (e : C.face q = h) : Way C h y 2
  | three {q r s} (hq : C.Lk q r) (hr : C.Lk r s) (hs : C.Lk s y) (e : C.face q = h)
      (hx : ∀ p < C.m, C.k ≤ C.face (C.eC p) →
        ¬ (C.fC (C.nC q) = C.nC (C.eC p) ∧ C.fC (C.nC r) = C.nC q ∧ C.fC (C.nC s) = C.nC r))
      (hy : ∀ p < C.m, C.k ≤ C.face (C.eC p) →
        ¬ (C.fC (C.nC p) = C.nC (C.eC q) ∧ C.fC (C.nC (C.eC q)) = C.nC (C.eC r) ∧ C.fC (C.nC (C.eC r)) = C.nC (C.eC s))) : Way C h y 3

/-- an edge seen from its other side -/
theorem Lk.flip (S : C.Spec) {q r : ℕ} (h : C.Lk q r) (hr : C.k ≤ C.face r) : C.Lk (C.eC q) q ∧ C.face (C.eC q) = C.face r :=
  ⟨⟨S.eC_lt _ h.1, by rw [h.2.2.2]; exact hr, h.1, by rw [S.ee _ h.1]⟩, h.2.2.2⟩

theorem Lk.to {q r s : ℕ} (h : C.Lk q r) (hs : s < C.m) (e : C.face s = C.face r) : C.Lk q s := ⟨h.1, h.2.1, hs, h.2.2.2.trans e.symm⟩

theorem Way.sep (S : C.Spec) {h y z i j : ℕ} (hy : y < C.m) (a : C.Way h y i) (b : C.Way h z j)
    (hij : i + j ≤ 5) (hle : i ≤ j) (hne : C.face y ≠ C.face z) : C.Sep y z := by
  cases a with
  | zero e =>
    cases b with
    | zero e' => exact absurd (e.trans e'.symm) hne
    | one hq e' => exact .adj hq hy (e.trans e'.symm)
    | @two q r hq hr e' =>
      obtain ⟨h1, h2⟩ := hq.flip S hr.2.1
      exact .one (h1.to hy (e.trans e'.symm)) hr h2
    | @three q r s hq hr hs e' _ _ =>
      obtain ⟨h1, h2⟩ := hq.flip S hr.2.1
      exact .two (h1.to hy (e.trans e'.symm)) hr hs h2.symm
  | one ha e =>
    cases b with
    | zero _ => omega
    | one hq e' => exact .one ha hq (e.trans e'.symm)
    | two hq hr e' => exact .two ha hq hr (e'.trans e.symm)
    | three hq hr hs e' _ _ => exact .three ha hq hr hs (e'.trans e.symm)
  | @two q r ha hr e =>
    obtain ⟨h1, h2⟩ := ha.flip S hr.2.1
    cases b with
    | zero _ => omega
    | one _ _ => omega
    | @two q' r' hq' hr' e' => exact .three hr (h1.to hq'.1 (e'.trans e.symm)) hq' hr' h2
    | @three q' r' s' hq' hr' hs' e' hx hy =>
      exact .four hr (h1.to hq'.1 (e'.trans e.symm)) hq' hr' hs' h2
        (fun h => hx q ha.1 (h2 ▸ hr.2.1) h.2) (fun h => hy q ha.1 (h2 ▸ hr.2.1) (by simpa only [S.ee _ ha.1] using h.2))
  | three _ _ _ _ _ _ => omega

end FCT.Dred.Conf
