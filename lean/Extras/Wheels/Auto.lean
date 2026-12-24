module

public import Wheels.Spider
public import Traces.Shapes

@[expose] public section

/-!
# An automaton for the words that extend

The neighbors of the hub are `m` hexagons and then a short end: two pentagons, one pentagon or one more hexagon. `Lab.next` describes how to
color them one after the other while the ring colors are read. Any automaton whose states are labelled so that every edge follows `Lab.next`
accepts only words that extend to the wheel (`ext_of_acc`), for every number of hexagons at once.
-/

namespace Wheels

open Fam Fam.Color Fam.Sym

/-- how the row of hexagons ends -/
inductive End
  | pair | one | six
  deriving DecidableEq

namespace End
def sizes : End → List ℕ
  | pair => [5, 5]
  | one => [5]
  | six => [6]
end End

/-- what a state knows. `h` is the color of the hub and `l` that of the last neighbor. -/
inductive Lab
  /-- nothing is read -/
  | start (h l : Color)
  /-- the ring color `x` where the next neighbor begins is read, and the neighbor before has the color `p` -/
  | at_ (h l p x : Color)
  /-- a hexagon has got the color `s`, and its own ring color is read -/
  | in_ (h l s : Color)
  | fin
  deriving DecidableEq

namespace Lab

/-- the labels that may follow when the color `c` is read -/
def next (e : End) : Lab → Color → Lab → Bool
  | start h l, c, at_ h' l' p x => h' = h && l' = l && p = l && x = c && l != h && c != l
  | at_ h l p x, c, in_ h' l' s => h' = h && l' = l && s != h && s != p && s != x && s != c
  | at_ h l p x, c, fin => match e with
    | .pair => c != l && [c0, c1, c2, c3].any fun a => a != h && a != p && a != x && a != c && a != l
    | .one => false
    | .six => l != p && l != x && l != c
  | in_ h l s, c, at_ h' l' p x => h' = h && l' = l && p = s && x = c && c != s
  | in_ _ l s, c, fin => e = .one && c != s && s != l && c != l
  | _, _, _ => false

theorem next_fin (e : End) (c : Color) (t : Lab) : next e fin c t = false := by cases t <;> rfl

end Lab

/-- every edge of `V` follows the labels, and the run starts at `start` and ends at `fin` -/
def labelled (e : End) (V : VA) (lab : List Lab) : Bool :=
  (V.E.all fun x => (lab.getD x.1 .fin).next e x.2.1 (lab.getD x.2.2 .fin)) &&
    (V.st.all fun s => match lab.getD s .fin with | .start _ _ => true | _ => false) && V.acc.all fun s => lab.getD s (.start c0 c0) = .fin

variable {e : End} {V : VA} {lab : List Lab}

theorem fits_of_run (hE : ∀ x ∈ V.E, (lab.getD x.1 .fin).next e x.2.1 (lab.getD x.2.2 .fin) = true) {f : ℕ} (hf : lab.getD f .fin = .fin)
    {h l c : Color} (hl : l ≠ h) (hc : c ≠ l) : ∀ (N : ℕ) (s : ℕ) (p x : Color) (u : List Color), u.length ≤ N → lab.getD s .fin = .at_ h l p x →
      Run V.E s u f → ∃ m, (edges (List.replicate m 6 ++ e.sizes)).sum = u.length + 1 ∧
        Fits h (edges (List.replicate m 6 ++ e.sizes)) p x (u ++ [c]) l := by
  intro N
  induction N with
  | zero =>
    intro s p x u hu hs hr
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hu)
    obtain rfl : s = f := hr
    rw [hf] at hs; cases hs
  | succ N ih =>
    intro s p x u hu hs hr
    obtain _ | ⟨y, u⟩ := u
    · obtain rfl : s = f := hr
      rw [hf] at hs; cases hs
    obtain ⟨t, ht, hr⟩ := hr
    have h1 := hE _ ht
    simp only [hs] at h1
    cases hlt : lab.getD t .fin with
    | start => rw [hlt] at h1; simp [Lab.next] at h1
    | at_ => rw [hlt] at h1; simp [Lab.next] at h1
    | fin =>
      rw [hlt] at h1
      -- nothing can be read after the end
      obtain _ | ⟨y', u⟩ := u
      · cases e with
        | one => simp [Lab.next] at h1
        | six =>
          simp only [Lab.next, bne_iff_ne, ne_eq, Bool.and_eq_true] at h1
          obtain ⟨⟨a1, a2⟩, a3⟩ := h1
          exact ⟨0, rfl, l, hl, a1, a2, by simp [Ne.symm hc, a3], by simp, rfl, rfl⟩
        | pair =>
          simp only [Lab.next, bne_iff_ne, ne_eq, Bool.and_eq_true, List.any_eq_true] at h1
          obtain ⟨a0, a, -, ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h1
          exact ⟨0, rfl, a, a1, a2, a3, by simp [a4], by simp, l, hl, Ne.symm a5, by simpa using Ne.symm a0, by simp [Ne.symm hc], by simp,
            rfl, rfl⟩
      · obtain ⟨t', ht', -⟩ := hr
        have h2 := hE _ ht'
        simp only [hlt, Lab.next_fin, Bool.false_eq_true] at h2
    | in_ h' l' s' =>
      rw [hlt] at h1
      simp only [Lab.next, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, a1⟩, a2⟩, a3⟩, a4⟩ := h1
      obtain _ | ⟨y', u⟩ := u
      · obtain rfl : t = f := hr
        rw [hf] at hlt; cases hlt
      obtain ⟨t', ht', hr⟩ := hr
      have h2 := hE _ ht'
      simp only [hlt] at h2
      cases hlt' : lab.getD t' .fin with
      | start => rw [hlt'] at h2; simp [Lab.next] at h2
      | in_ => rw [hlt'] at h2; simp [Lab.next] at h2
      | fin =>
        rw [hlt'] at h2
        simp only [Lab.next, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨⟨⟨rfl, b1⟩, b2⟩, b3⟩ := h2
        obtain _ | ⟨y'', u⟩ := u
        · exact ⟨1, rfl, s', a1, a2, a3, by simp [a4, Ne.symm b1], by simp, l', hl, Ne.symm b2, by simpa using Ne.symm b3, by simp [Ne.symm hc],
            by simp, rfl, rfl⟩
        · obtain ⟨t'', ht'', -⟩ := hr
          have h3 := hE _ ht''
          simp only [hlt', Lab.next_fin, Bool.false_eq_true] at h3
      | at_ h'' l'' p' x' =>
        rw [hlt'] at h2
        simp only [Lab.next, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h2
        obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, b1⟩ := h2
        obtain ⟨m, hm, hF⟩ := ih t' _ _ u (by simp at hu; omega) hlt' hr
        refine ⟨m + 1, ?_, p', a1, a2, a3, by simp [a4, Ne.symm b1], by simp, ?_⟩
        · have : (edges (List.replicate (m + 1) 6 ++ e.sizes)).sum = 2 + (edges (List.replicate m 6 ++ e.sizes)).sum := by
            simp [edges, List.replicate_succ]
          rw [this, hm]; simp; omega
        · exact hF

/-- **Accepted words extend to the wheel with the right number of hexagons.** -/
theorem ext_of_acc (hV : labelled e V lab = true) {c : Color} {z : List Color} (h : V.Acc (c :: z)) {m : ℕ}
    (hm : (edges (List.replicate m 6 ++ e.sizes)).sum = z.length + 1) : Ext (List.replicate m 6 ++ e.sizes) (c :: z) := by
  simp only [labelled, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hV
  obtain ⟨⟨hE, hs⟩, ha⟩ := hV
  obtain ⟨s, h1, f, h2, t, ht, hr⟩ := h
  have hf : lab.getD f .fin = .fin := by
    have := ha f h2
    by_cases hl : f < lab.length
    · rw [List.getD_eq_getElem _ _ hl] at this ⊢; exact this
    · rw [List.getD_eq_default _ _ (by omega)]
  have h3 := hs s h1
  have h4 := hE _ ht
  simp only at h4
  cases hls : lab.getD s .fin with
  | at_ => simp only [hls, Bool.false_eq_true] at h3
  | in_ => simp only [hls, Bool.false_eq_true] at h3
  | fin => simp only [hls, Bool.false_eq_true] at h3
  | start h l =>
    rw [hls] at h4
    cases hlt : lab.getD t .fin with
    | start => rw [hlt] at h4; simp [Lab.next] at h4
    | in_ => rw [hlt] at h4; simp [Lab.next] at h4
    | fin => rw [hlt] at h4; simp [Lab.next] at h4
    | at_ h' l' p x =>
      rw [hlt] at h4
      simp only [Lab.next, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, a1⟩, a2⟩ := h4
      obtain ⟨m', hm', hF⟩ := fits_of_run hE hf a1 a2 _ t _ _ z le_rfl hlt hr
      have : m' = m := by
        have : ∀ k, (edges (List.replicate k 6 ++ e.sizes)).sum = 2 * k + (edges e.sizes).sum := fun k => by
          simp [edges, Nat.mul_comm]
        rw [this] at hm hm'; omega
      exact ⟨_, _, a1, this ▸ hF⟩

end Wheels
