module

public import Wheels.Map

@[expose] public section

/-!
# Contracting a spider

`Merge W` says which edges of a wheel are contracted: the hub is joined to its *legs*, no two of them neighbors, and some neighbors of the hub
are joined to ring faces that they touch. `csparse` shows that this is legal in every wheel under four plain conditions, and `reducible` turns the
reducibility of the wheel into a statement about the colors of its ring.
-/

namespace Wheels

open FCT.Dred (Conf RingSet)
open FCT FCT.Map FCT.Dred.Conf
open Fam.Piece (nS niS)

namespace Wheel

variable {W : Wheel}

/-- `leg i`: the hub is joined to `S i`. `M i q`: `S i` is joined to the ring face `q` that it touches. -/
structure Merge (W : Wheel) where
  leg : ℕ → Prop
  M : ℕ → ℕ → Prop
  legs : ∀ i < W.n, leg i → ¬ leg (W.sc i)
  corner : ∀ i < W.n, M i (W.st (W.sc i)) → ¬ M (W.sc i) (W.st (W.sc i))
  side : ∀ q < W.r, M (W.ow q) q → ¬ M (W.ow q) (W.wr (q + 1))
  /-- a pentagon between two legs does not touch ring faces joined to both -/
  pent : ∀ i < W.n, leg i → leg (W.sc (W.sc i)) → M i (W.st (W.sc i)) → M (W.sc (W.sc i)) (W.st (W.sc (W.sc i))) →
    W.st (W.sc i + 1) ≠ W.st (W.sc i) + 1

namespace Merge

variable (g : Merge W)

/-- the contracted darts -/
def X : Dart → Prop
  | .h i 0 => g.leg (W.sc i)
  | .h i 1 => g.leg i
  | .h _ _ => False
  | .c i 0 => g.M (W.sc i) (W.st (W.sc i))
  | .c _ 1 => False
  | .c i _ => g.M i (W.st (W.sc i))
  | .p q 0 => g.M (W.ow q) (W.wr (q + 1))
  | .p q 1 => g.M (W.ow q) q
  | .p _ _ => False

def Xn (y : ℕ) : Prop := ∃ d, W.In d ∧ g.X d ∧ W.num d = y

end Merge

/-- the corner after -/
def nxt : Dart → Dart
  | .h i s => .h i (nS s)
  | .c i s => .c i (nS s)
  | .p q s => .p q (nS s)

theorem nS_add (k : ℕ) {s : ℕ} (hs : s < 3) : nS (3 * k + s) = 3 * k + nS s := by
  unfold nS; split_ifs <;> omega

theorem nS_lt {s : ℕ} (hs : s < 3) : nS s < 3 := by unfold nS; split_ifs <;> omega

theorem in_nxt {d : Dart} (h : W.In d) : W.In (nxt d) := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> exact ⟨h.1, nS_lt h.2⟩

theorem num_nxt {d : Dart} (h : W.In d) : W.conf.nC (W.num d) = W.num (nxt d) := by
  rw [nC_eq (num_lt h)]
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := h <;> simp only [num, nxt] <;> rw [nS_add _ h2]

section
variable (h : W.Ok) (g : Merge W)
include h

theorem wr_ow {q : ℕ} (hq : q < W.r) (e : W.st (W.ow q + 1) = q + 1) : W.wr (q + 1) = W.st (W.sc (W.ow q)) := by
  rw [← e, wr_st h (h.ow q hq).1]

theorem st_sc_ne {i : ℕ} (hi : i < W.n) : W.st (W.sc i + 1) - 1 < W.r := by
  have := st_le h (show W.sc i + 1 ≤ W.n from sc_lt h hi); have := h.lt _ (sc_lt h hi); omega

theorem X_E {d : Dart} (hd : W.In d) (hx : g.X d) : g.X (W.E d) := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [Merge.X] at hx <;> simp only [E]
  · exact hx
  · simpa only [Merge.X, sc_pr h h1] using hx
  · rw [wr_st h h1]; simpa only [Merge.X, ow_st h (sc_lt h h1)] using hx
  · have := h.lt i h1
    simp only [Merge.X, ow_last h h1]; rwa [Nat.sub_add_cancel (by omega), wr_st h h1]
  · obtain ⟨a, b, c⟩ := h.ow q h1
    split_ifs with e
    · rw [wr_ow h h1 e] at hx; exact hx
    · have := st_le h (show W.ow q + 1 ≤ W.n by omega)
      have hw : W.wr (q + 1) = q + 1 := ite_eq_right (by omega)
      simp only [Merge.X, ow_eq h a (show W.st (W.ow q) ≤ q + 1 by omega) (by omega)]; rwa [hw] at hx
  · obtain ⟨a, b, c⟩ := h.ow q h1
    split_ifs with e
    · simp only [Merge.X, sc_pr h a, e]; exact hx
    · have hw : W.wr (q - 1 + 1) = q := by rw [Nat.sub_add_cancel (by omega)]; exact ite_eq_right (by omega)
      simp only [Merge.X, ow_eq h a (show W.st (W.ow q) ≤ q - 1 by omega) (by omega), hw]; exact hx

theorem X_nxt {d : Dart} (hd : W.In d) (hx : g.X d) : ¬ g.X (nxt d) := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;>
    simp only [Merge.X, nxt, nS] at hx ⊢ <;> norm_num [Merge.X]
  · exact fun h' => g.legs i h1 h' hx
  · exact fun h' => g.corner i h1 hx h'
  · exact fun h' => g.side q h1 h' hx

/-! ### All faces are close to each other -/

/-- the inner face `f` shares an edge with the face `f'` -/
def Meet (W : Wheel) (f f' : ℕ) : Prop := ∃ y < W.m, W.r ≤ f ∧ W.conf.face y = f ∧ W.conf.face (W.conf.eC y) = f'

theorem meet_of {d : Dart} (hd : W.In d) (hf : W.r ≤ W.F d) : Meet W (W.F d) (W.F (W.E d)) :=
  ⟨_, num_lt hd, hf, face_eq hd, by rw [eC_eq hd, face_eq (in_E h hd)]⟩

theorem meet_hub {i : ℕ} (hi : i < W.n) : Meet W (W.r + W.n) (W.r + i) := by
  have := meet_of h (d := .h (W.pr i) 0) ⟨pr_lt h hi, by omega⟩ (by simp [F])
  simpa only [E, F, sc_pr h hi] using this

theorem meet_nb {i : ℕ} (hi : i < W.n) : Meet W (W.r + i) (W.r + W.n) := by
  have := meet_of h (d := .h i 1) ⟨hi, by omega⟩ (by simp [F])
  simpa only [E, F] using this

theorem F_E_p1 {q : ℕ} (hq : q < W.r) : W.F (W.E (.p q 1)) = W.r + W.ow q := by
  obtain ⟨a, b, c⟩ := h.ow q hq
  simp only [E]
  split_ifs with e
  · simp only [F, sc_pr h a]
  · simp only [F, ow_eq h a (show W.st (W.ow q) ≤ q - 1 by omega) (by omega)]

theorem meet_ring {q : ℕ} (hq : q < W.r) : Meet W (W.r + W.ow q) q := by
  have hd : W.In (.p q 1) := ⟨hq, by omega⟩
  have := meet_of h (in_E h hd) (by rw [F_E_p1 h hq]; omega)
  rwa [E_E h hd, F_E_p1 h hq] at this

theorem sep {a b : ℕ} (ha : a < W.m) (hb : b < W.m) (hne : W.conf.face a ≠ W.conf.face b) : W.conf.Sep a b ∨ W.conf.Sep b a := by
  have lk : ∀ {f : ℕ} {z : ℕ}, z < W.m → Meet W f (W.conf.face z) → ∃ p, W.conf.Lk p z ∧ W.conf.face p = f := by
    rintro f z hz ⟨y, hy, hr, e1, e2⟩; exact ⟨y, ⟨hy, by rw [conf_k, e1]; exact hr, hz, e2⟩, e1⟩
  have cases : ∀ {z : ℕ}, z < W.m → W.conf.face z = W.r + W.n ∨ (∃ i < W.n, W.conf.face z = W.r + i) ∨ W.conf.face z < W.r := by
    intro z hz; obtain ⟨d, hd, rfl⟩ := exists_dart hz; have := F_lt h hd; rw [face_eq hd]
    by_cases h1 : W.F d < W.r
    · exact .inr (.inr h1)
    · by_cases h2 : W.F d = W.r + W.n
      · exact .inl h2
      · exact .inr (.inl ⟨W.F d - W.r, by omega, by omega⟩)
  -- one of them is the hub
  have hub : ∀ {a b : ℕ}, a < W.m → b < W.m → W.conf.face a ≠ W.conf.face b → W.conf.face a = W.r + W.n → W.conf.Sep a b := by
    intro a b ha hb hne ea
    rcases cases hb with e | ⟨i, hi, e⟩ | e
    · exact absurd (ea.trans e.symm) hne
    · obtain ⟨p, h1, h2⟩ := lk hb (e ▸ meet_hub h hi); exact .adj h1 ha (ea.trans h2.symm)
    · have ho := (h.ow _ e).1
      obtain ⟨p, h1, h2⟩ := lk ha (ea ▸ meet_nb h ho)
      obtain ⟨q, h3, h4⟩ := lk hb (meet_ring h e)
      exact .one h1 h3 (h2.trans h4.symm)
  -- a neighbor and a ring face
  have mix : ∀ {a b : ℕ}, a < W.m → b < W.m → ∀ i < W.n, W.conf.face a = W.r + i → W.conf.face b < W.r → W.conf.Sep a b := by
    intro a b ha hb i hi ea eb
    have ho := (h.ow _ eb).1
    obtain ⟨q, h3, h4⟩ := lk hb (meet_ring h eb)
    by_cases e : W.ow (W.conf.face b) = i
    · exact .adj h3 ha (by rw [ea, h4, e])
    · obtain ⟨p, h1, h2⟩ := lk ha (ea ▸ meet_hub h hi)
      obtain ⟨s, h5, h6⟩ := lk h3.1 (h4 ▸ meet_hub h ho)
      exact .two h1 h5 h3 (h6.trans h2.symm)
  rcases cases ha with ea | ⟨i, hi, ea⟩ | ea
  · exact .inl (hub ha hb hne ea)
  · rcases cases hb with eb | ⟨j, hj, eb⟩ | eb
    · exact .inr (hub hb ha hne.symm eb)
    · obtain ⟨p, h1, h2⟩ := lk ha (ea ▸ meet_hub h hi)
      obtain ⟨q, h3, h4⟩ := lk hb (eb ▸ meet_hub h hj)
      exact .inl (.one h1 h3 (h2.trans h4.symm))
    · exact .inl (mix ha hb i hi ea eb)
  · rcases cases hb with eb | ⟨j, hj, eb⟩ | eb
    · exact .inr (hub hb ha hne.symm eb)
    · exact .inr (mix hb ha j hj eb ea)
    · have ho := (h.ow _ ea).1; have ho' := (h.ow _ eb).1
      obtain ⟨p, h1, h2⟩ := lk ha (meet_ring h ea)
      obtain ⟨q, h3, h4⟩ := lk hb (meet_ring h eb)
      by_cases e : W.ow (W.conf.face a) = W.ow (W.conf.face b)
      · exact .inl (.one h1 h3 (by rw [h2, h4, e]))
      · obtain ⟨t, h5, h6⟩ := lk h3.1 (h4 ▸ meet_hub h ho')
        obtain ⟨s, h7, h8⟩ := lk h5.1 (h6 ▸ meet_nb h ho)
        exact .inl (.three h1 h7 h5 h3 (h8.trans h2.symm))

/-! ### Ways along contracted edges -/

/-- from the hub, to the hub, to the ring, from the ring -/
inductive Kind (g : Merge W) : Dart → ℕ → Prop
  | hub {i} (hi : i < W.n) (l : g.leg i) : Kind g (.h (W.pr i) 0) 0
  | leg {i} (hi : i < W.n) (l : g.leg i) : Kind g (.h i 1) 1
  | outc {i} (hi : i < W.n) (l : g.M (W.sc i) (W.st (W.sc i))) : Kind g (.c i 0) 2
  | outp {q} (hq : q < W.r) (l : g.M (W.ow q) (W.wr (q + 1))) : Kind g (.p q 0) 2
  | inc {i} (hi : i < W.n) (l : g.M i (W.st (W.sc i))) : Kind g (.c i 2) 3
  | inp {q} (hq : q < W.r) (l : g.M (W.ow q) q) : Kind g (.p q 1) 3

theorem kind {d : Dart} (hd : W.In d) (hx : g.X d) : ∃ k, Kind g d k := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [Merge.X] at hx
  · have := Kind.hub (g := g) (sc_lt h h1) hx; rw [pr_sc h h1] at this; exact ⟨_, this⟩
  · exact ⟨_, .leg h1 hx⟩
  · exact ⟨_, .outc h1 hx⟩
  · exact ⟨_, .inc h1 hx⟩
  · exact ⟨_, .outp h1 hx⟩
  · exact ⟨_, .inp h1 hx⟩

theorem st_inj {i j : ℕ} (hi : i < W.n) (hj : j < W.n) (e : W.st i = W.st j) : i = j := by
  rw [← ow_st h hi, e, ow_st h hj]

theorem sc_inj {i j : ℕ} (hi : i < W.n) (hj : j < W.n) (e : W.sc i = W.sc j) : i = j := by
  rw [← pr_sc h hi, e, pr_sc h hj]

/-- a contracted way ends at the ring -/
theorem ring_end {d e : Dart} (hd : W.In d) (hx : g.X d) (he : W.In e) (hy : g.X e) (hF : W.F (W.E d) = W.F e) (hr : W.F e < W.r) : e = W.E d := by
  -- both `E d` and `e` are darts of one ring face, joined to a neighbor
  have hd' := in_E h hd; have hx' := X_E h g hd hx
  generalize W.E d = d at *
  clear hd hx
  have key : ∀ {d : Dart}, W.In d → g.X d → W.F d < W.r →
      (∃ i < W.n, d = .c i 2 ∧ W.F d = W.st (W.sc i) ∧ g.M i (W.st (W.sc i))) ∨ (d = .p (W.F d) 1 ∧ g.M (W.ow (W.F d)) (W.F d)) := by
    intro d hd hx hr
    rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [Merge.X] at hx <;> simp only [F] at hr
    any_goals omega
    · exact .inl ⟨i, h1, rfl, by simp only [F, wr_st h h1], hx⟩
    · exact .inr ⟨rfl, hx⟩
  rcases key hd' hx' (hF ▸ hr) with ⟨i, hi, rfl, e1, m1⟩ | ⟨e1, m1⟩ <;> rcases key he hy hr with ⟨j, hj, rfl, e2, m2⟩ | ⟨e2, m2⟩
  · have := sc_inj h hi hj (st_inj h (sc_lt h hi) (sc_lt h hj) (by rw [← e1, ← e2, hF])); rw [this]
  · rw [← hF, e1, ow_st h (sc_lt h hi)] at m2; exact absurd m2 (g.corner i hi m1)
  · rw [hF, e2, ow_st h (sc_lt h hj)] at m1; exact absurd m1 (g.corner j hj m2)
  · rw [e1, e2, hF]

theorem F_kind {d : Dart} {k : ℕ} (hk : Kind g d k) :
    (k = 0 → W.F d = W.r + W.n ∧ ∃ i < W.n, W.F (W.E d) = W.r + i) ∧ (k = 1 → W.F (W.E d) = W.r + W.n ∧ ∃ i < W.n, W.F d = W.r + i) ∧
    (k = 2 → W.F (W.E d) < W.r ∧ ∃ i < W.n, W.F d = W.r + i) ∧ (k = 3 → W.F d < W.r ∧ ∃ i < W.n, W.F (W.E d) = W.r + i) := by
  cases hk with
  | @hub i hi l => simp only [E, F, sc_pr h hi]; exact ⟨fun _ => ⟨trivial, _, hi, rfl⟩, by simp, by simp, by simp⟩
  | @leg i hi l => simp only [E, F]; exact ⟨by simp, fun _ => ⟨trivial, _, hi, rfl⟩, by simp, by simp⟩
  | @outc i hi l =>
    refine ⟨by simp, by simp, fun _ => ⟨?_, _, sc_lt h hi, rfl⟩, by simp⟩
    simp only [E, F, wr_st h hi]; exact st_lt h (sc_lt h hi)
  | @outp q hq l =>
    refine ⟨by simp, by simp, fun _ => ⟨?_, _, (h.ow q hq).1, rfl⟩, by simp⟩
    have a := (h.ow q hq).1
    simp only [E]; split_ifs with e
    · simp only [F, wr_st h a]; exact st_lt h (sc_lt h a)
    · have := st_le h (show W.ow q + 1 ≤ W.n by omega); have := (h.ow q hq).2.2; simp only [F]; omega
  | @inc i hi l =>
    refine ⟨by simp, by simp, by simp, fun _ => ⟨?_, i, hi, ?_⟩⟩
    · simp only [F, wr_st h hi]; exact st_lt h (sc_lt h hi)
    · simp only [E, F, ow_last h hi]
  | @inp q hq l => exact ⟨by simp, by simp, by simp, fun _ => ⟨hq, _, (h.ow q hq).1, F_E_p1 h hq⟩⟩

/-- which kinds follow each other -/
theorem follow {d e : Dart} {k l : ℕ} (hd : W.In d) (he : W.In e) (hx : g.X d) (hy : g.X e) (hk : Kind g d k) (hl : Kind g e l)
    (hF : W.F (W.E d) = W.F e) (hne : e ≠ W.E d) : (k = 0 ∧ l = 2) ∨ (k = 1 ∧ l = 0) ∨ (k = 3 ∧ (l = 1 ∨ l = 2)) := by
  have a := F_kind h g hk; have b := F_kind h g hl
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by cases hk <;> simp
  have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by cases hl <;> simp
  have hr : ¬ W.F e < W.r := fun hr => hne (ring_end h g hd hx he hy hF hr)
  rcases hk4 with rfl | rfl | rfl | rfl <;> rcases hl4 with rfl | rfl | rfl | rfl <;> simp at a b ⊢
  any_goals omega
  -- from the hub to a leg and back
  cases hk with
  | @hub i hi l => cases hl with
    | @leg j hj l' => simp only [E, F, sc_pr h hi] at hF hne; exact hne (by congr 1; omega)

theorem walk_dart {r : ℕ} {u : ℕ → ℕ} (hu : W.conf.XWalk g.Xn r u) : ∃ d : ℕ → Dart, (∀ i < r, W.In (d i) ∧ g.X (d i) ∧ W.num (d i) = u i) ∧
    ∀ i, i + 1 < r → W.F (W.E (d i)) = W.F (d (i + 1)) ∧ d (i + 1) ≠ W.E (d i) := by
  have : ∀ i, ∃ d, i < r → W.In d ∧ g.X d ∧ W.num d = u i := fun i => by
    by_cases hi : i < r
    · obtain ⟨d, h1⟩ := hu.1 i hi; exact ⟨d, fun _ => h1⟩
    · exact ⟨.h 0 0, fun h => absurd h hi⟩
  choose d hd using this
  refine ⟨d, hd, fun i hi => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hd i (by omega); obtain ⟨b1, b2, b3⟩ := hd (i + 1) hi
  obtain ⟨c1, c2⟩ := hu.2 i hi
  rw [← a3, ← b3, eC_eq a1] at c1 c2
  rw [face_eq (in_E h a1), face_eq b1] at c1
  exact ⟨c1, fun e => c2 (by rw [e])⟩

/-- **The contraction is legal.** -/
theorem csparse : W.conf.CSparse g.Xn where
  inner := by
    rintro y ⟨d, hd, hx, rfl⟩
    refine ⟨num_lt hd, (inner_iff h hd).2 fun e => ?_⟩
    obtain ⟨q, rfl⟩ := (E_eq h hd).1 e; exact hx
  edge := by rintro y ⟨d, hd, hx, rfl⟩; exact ⟨_, in_E h hd, X_E h g hd hx, (eC_eq hd).symm⟩
  node := by
    rintro y ⟨d, hd, hx, rfl⟩ ⟨e, he, hy, e'⟩
    rw [num_nxt hd] at e'
    rw [num_inj he (in_nxt hd) e'] at hy; exact X_nxt h g hd hx hy
  sep := by rintro y z ⟨d, hd, hx, rfl⟩ ⟨e, he, hy, rfl⟩ hne; exact sep h (num_lt hd) (num_lt he) hne
  short := by
    intro u hu
    obtain ⟨d, h1, h2⟩ := walk_dart h g hu
    have hk : ∀ i, ∃ k, i < 5 → Kind g (d i) k := fun i => by
      by_cases hi : i < 5
      · obtain ⟨k, hk⟩ := kind h g (h1 i hi).1 (h1 i hi).2.1; exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose k hk using hk
    have fo : ∀ i, i + 1 < 5 → _ := fun i hi => follow h g (h1 i (by omega)).1 (h1 (i + 1) hi).1 (h1 i (by omega)).2.1 (h1 (i + 1) hi).2.1
      (hk i (by omega)) (hk (i + 1) hi) (h2 i hi).1 (h2 i hi).2
    have := fo 0 (by omega); have := fo 1 (by omega); have := fo 2 (by omega); have := fo 3 (by omega)
    norm_num at *; omega
  apex := by
    intro u hu
    obtain ⟨d, h1, h2⟩ := walk_dart h g hu
    obtain ⟨a0, x0, e0⟩ := h1 0 (by omega); obtain ⟨a1, x1, e1⟩ := h1 1 (by omega)
    obtain ⟨a2, x2, e2⟩ := h1 2 (by omega); obtain ⟨a3, x3, e3⟩ := h1 3 (by omega)
    obtain ⟨k0, hk0⟩ := kind h g a0 x0; obtain ⟨k1, hk1⟩ := kind h g a1 x1
    obtain ⟨k2, hk2⟩ := kind h g a2 x2; obtain ⟨k3, hk3⟩ := kind h g a3 x3
    have f0 := follow h g a0 a1 x0 x1 hk0 hk1 (h2 0 (by omega)).1 (h2 0 (by omega)).2
    have f1 := follow h g a1 a2 x1 x2 hk1 hk2 (h2 1 (by omega)).1 (h2 1 (by omega)).2
    have f2 := follow h g a2 a3 x2 x3 hk2 hk3 (h2 2 (by omega)).1 (h2 2 (by omega)).2
    obtain rfl : k0 = 3 := by omega
    obtain rfl : k1 = 1 := by omega
    obtain rfl : k2 = 0 := by omega
    obtain rfl : k3 = 2 := by omega
    rw [← e0, ← e1, ← e2, ← e3, num_nxt a0, num_nxt a1, num_nxt a2, num_nxt a3]
    generalize d 0 = d0 at *; generalize d 1 = d1 at *; generalize d 2 = d2 at *; generalize d 3 = d3 at *
    rintro ⟨c1, c2, c3, c4⟩
    -- the third faces are one face
    have st : ∀ {x y : Dart}, W.In x → W.In y → W.E (nxt x) ≠ nxt x → (W.conf.inner (W.num (nxt x)) = true → W.conf.fC (W.num (nxt x)) = W.num (nxt y)) →
        pre (W.E (nxt x)) = nxt y := by
      intro x y hx hy hne hh
      have hn := in_nxt hx
      have := hh ((inner_iff h hn).2 hne)
      rw [fC_eq h hn] at this; exact num_inj (in_pre (in_E h hn)) (in_nxt hy) this
    cases hk1 with
    | @leg i hi l => cases hk2 with
      | @hub j hj l' =>
        have s1 := st a1 a0 (by simp [nxt, nS, E]) c1
        have s2 := st a2 a1 (by simp [nxt, nS, E]) c2
        simp only [nxt, nS, E, pre, niS] at s1 s2
        norm_num [E, pre, niS] at s1 s2
        cases hk0 with
        | @inp q hq m => simp at s1
        | @inc i' hi' m =>
          simp only [Dart.c.injEq] at s1; norm_num at s1
          subst s1
          have hji : j = W.sc (W.sc i) := by rw [← s2, sc_pr h (pr_lt h hj), sc_pr h hj]
          cases hk3 with
          | @outp q hq m' =>
            have s3 := st a3 a2 (by obtain ⟨a, b, c⟩ := h.ow q hq; simp only [nxt, nS]; norm_num [E]; split_ifs <;> simp <;> omega) c3
            simp only [nxt, nS] at s3; norm_num [E] at s3; split_ifs at s3 <;> simp [pre] at s3
          | @outc i3 hi3 m' =>
            have s3 := st a3 a2 (by simp [nxt, nS, E]) c3
            simp only [nxt, nS] at s3; norm_num [E, pre, niS] at s3
            have hj3 : W.sc i3 = j := by rw [s3, sc_pr h hj]
            have h31 : i3 = W.sc i := by rw [s3, hji, pr_sc h (sc_lt h hi)]
            rw [hj3, hji] at m'
            have hq : W.st (W.sc i) < W.r := st_lt h (sc_lt h hi)
            have ho := ow_st h (sc_lt h hi)
            have hn : W.In (.c i 0) := ⟨hi, by omega⟩
            have hn' : W.In (.p (W.st (W.sc i)) 0) := ⟨hq, by omega⟩
            have t1 : W.conf.fC (W.num (.c i 0)) = W.num (.p (W.st (W.sc i)) 0) := by
              rw [fC_eq h hn]; simp only [E, wr_st h hi, pre, niS]; rfl
            have i1 := (inner_iff h hn).2 (by simp [E])
            have i2 := (inner_iff h hn').2 (by simp only [E]; split_ifs <;> simp)
            have c4' := c4 i1 (by simp only [nxt, nS]; norm_num; rw [t1]; exact i2)
            simp only [nxt, nS] at c4'; norm_num at c4'
            rw [t1, fC_eq h hn'] at c4'
            have := num_inj (e := .c i3 1) (in_pre (in_E h hn')) ⟨hi3, by omega⟩ c4'
            simp only [E, ho] at this
            split_ifs at this with e
            · exact g.pent i hi l (hji ▸ l') m m' e
            · simp [pre] at this

/-- **Reducibility from the colors of the ring.** `ψ` colors the faces: `0, …, r-1` the ring, `r + i` the neighbor `S i`, `r + n` the hub. -/
theorem reducible (hne : ∃ i < W.n, g.leg i)
    (H : ∀ Λ : List ℕ → Prop, RingSet W.r Λ → ∀ ψ : ℕ → ℕ, (∀ x, ψ x < 4) → (∀ i < W.n, g.leg i → ψ (W.r + i) = ψ (W.r + W.n)) →
      (∀ q < W.r, g.M (W.ow q) q → ψ q = ψ (W.r + W.ow q)) → (∀ i < W.n, g.M i (W.st (W.sc i)) → ψ (W.st (W.sc i)) = ψ (W.r + i)) →
      Λ ((List.range W.r).map ψ) → ∃ v, Λ v ∧ W.conf.Good v) : Reducible W.conf := by
  obtain ⟨i, hi, l⟩ := hne
  refine reducible_of_sparse (valid h) (conn h) (csparse h g) ⟨_, .h i 1, ⟨hi, by omega⟩, l, rfl⟩ fun Λ hR ψ h4 _ heq hΛ => ?_
  rw [conf_k] at hR hΛ
  have eq : ∀ d, W.In d → g.X d → ψ (W.F (W.E d)) = ψ (W.F d) := fun d hd hx => by
    have := heq _ ⟨d, hd, hx, rfl⟩; rwa [eC_eq hd, face_eq (in_E h hd), face_eq hd] at this
  refine H Λ hR ψ h4 (fun i hi l => ?_) (fun q hq l => ?_) (fun i hi l => ?_) hΛ
  · have := eq (.h i 1) ⟨hi, by omega⟩ l; simpa only [E, F] using this.symm
  · have := eq (.p q 1) ⟨hq, by omega⟩ l; rw [F_E_p1 h hq] at this; exact this.symm
  · have := eq (.c i 2) ⟨hi, by omega⟩ l; simp only [E, F, wr_st h hi, ow_last h hi] at this; exact this.symm

end

end Wheel

end Wheels
