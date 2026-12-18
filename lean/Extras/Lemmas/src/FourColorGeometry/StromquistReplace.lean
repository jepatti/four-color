import FourColorGeometry.StromquistTriad

/-!
# Stromquist's replacement theorem (thesis 1975, Thm 3), trace layer

`C` has an interior vertex `v0` adjoining three consecutive ring vertices `v1 v2 v3`; `B` is
obtained by removing `v2` and splicing in a copy of `A` along the path `v1 v0 v3` (so `v0` is a
ring vertex of `A`).  Ring of `B`: `v1 →(tC)→ v3 →(tA)→ v1`; ring of `A`: `v1 → v0 → v3 →(tA)→ v1`,
trace `a :: b :: tA`; ring of `C`: `v1 →(tC)→ v3 → v2 → v1`, trace `tC ++ [b2, a2]`.

* `kclosed_catS`, `kclosed_pinch2`: joining two Kempe-closed sets at a point, and closing up two
  equal adjacent ring edges, keep Kempe-closedness.  Stromquist's splice of open sets
  (`splice`, figure 45) is built from these and rotations: `kclosed_splice`.
* `kclosed_tr`: the universal open set (all proper traces) is Kempe-closed.
* `flip_first`: the chain argument of the abnormal case.
* `replacement`: if `A` and `C` are not D-reducible then neither is `B`.
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-! ### Runs and stack heights -/

theorem matchg_iff_run : ∀ (S : List Bool) (x : List Color) (w : Chromogram),
    matchg S x w = true ↔ run S x w = some []
  | S, [], [] => by cases S <;> simp [matchg, run]
  | S, [], _ :: _ => by simp [run]
  | S, _ :: _, [] => by simp [run]
  | S, e :: x, s :: w => by
    simp only [matchg_cons, run]
    cases matchStep e s S with
    | none => simp
    | some S' => simpa using matchg_iff_run S' x w

def gPush : GramSymbol → ℕ
  | .push => 1
  | _ => 0

def gPop : GramSymbol → ℕ
  | .pop0 => 1
  | .pop1 => 1
  | _ => 0

theorem matchStep_len (e : Color) (s : GramSymbol) (S S1 : List Bool)
    (h : matchStep e s S = some S1) : S1.length + gPop s = S.length + gPush s := by
  cases s <;> cases e <;> rcases S with _ | ⟨b, S⟩ <;> (try cases b) <;>
    simp [matchStep] at h <;> subst h <;> simp [gPop, gPush]

theorem run_len : ∀ (w : Chromogram) (S : List Bool) (x : List Color) (S' : List Bool),
    run S x w = some S' → S'.length + (w.map gPop).sum = S.length + (w.map gPush).sum
  | [], S, [], S', h => by simp [run] at h; subst h; simp
  | [], S, _ :: _, S', h => by simp [run] at h
  | _ :: _, S, [], S', h => by simp [run] at h
  | s :: w, S, e :: x, S', h => by
    simp only [run] at h
    cases hs : matchStep e s S with
    | none => simp [hs] at h
    | some S1 =>
      simp only [hs, Option.bind_some] at h
      have h1 := run_len w S1 x S' h
      have h2 := matchStep_len e s S S1 hs
      simp only [List.map_cons, List.sum_cons]
      omega

/-! ### Joining at a point -/

/-- Traces whose first `p` edges lie in `X` and the rest in `Y`. -/
def catS (p : ℕ) (X Y : List Color → Prop) : List Color → Prop :=
  fun t => X (t.take p) ∧ Y (t.drop p)

theorem kclosed_catS {p : ℕ} {X Y : List Color → Prop} (hX : KempeClosed X) (hY : KempeClosed Y)
    (hXl : ∀ x, X x → x.length = p) : KempeClosed (catS p X Y) := by
  intro t ⟨hx, hy⟩
  obtain ⟨hpx, wx, hmx, hallx⟩ := hX _ hx
  obtain ⟨hpy, wy, hmy, hally⟩ := hY _ hy
  have hlx : wx.length = p := by rw [← length_of_matchg _ _ _ hmx, hXl _ hx]
  refine ⟨fun g => ⟨?_, ?_⟩, wx ++ wy, ?_, ?_⟩
  · rw [← List.map_take]; exact hpx g
  · rw [← List.map_drop]; exact hpy g
  · rw [← List.take_append_drop p t, matchg_append [] _ _ _ _
      (by rw [length_of_matchg _ _ _ hmx])]
    rw [(matchg_iff_run _ _ _).mp hmx]
    exact hmy
  · intro t' ht'
    have hl' := length_of_matchg _ _ _ ht'
    simp only [List.length_append] at hl'
    rw [← List.take_append_drop p t', matchg_append [] _ _ _ _
      (by simp [List.length_take]; omega)] at ht'
    cases hr : run [] (t'.take p) wx with
    | none => simp [hr] at ht'
    | some S' =>
      simp only [hr, Option.elim] at ht'
      have e1 := run_len wx [] _ _ hr
      have e2 := run_len wx [] _ _ ((matchg_iff_run _ _ _).mp hmx)
      have hS : S' = [] := by
        apply List.eq_nil_of_length_eq_zero; simp at e1 e2; omega
      subst hS
      exact ⟨hallx _ ((matchg_iff_run _ _ _).mpr hr), hally _ ht'⟩

/-! ### Closing up two equal adjacent edges -/

/-- Traces that extend by two equal edges in front. -/
def pinch2 (W : List Color → Prop) : List Color → Prop := fun z => ∃ a, W (a :: a :: z)

theorem kclosed_pinch2 {W : List Color → Prop} (hW : KempeClosed W) :
    KempeClosed (pinch2 W) := by
  intro z ⟨a, ha⟩
  obtain ⟨hp, w, hm, hall⟩ := hW _ ha
  refine ⟨fun g => ⟨g a, by simpa using hp g⟩, ?_⟩
  have key := fun t => matchg_mergeA w.tail.tail false [] 0 [] t (le_refl _)
  rcases w with _ | ⟨s1, _ | ⟨s2, u⟩⟩
  · simp at hm
  · cases h : matchStep a s1 [] <;> simp [h] at hm
  · simp only [List.tail_cons] at key
    cases a <;> cases s1 <;> cases s2 <;> simp [matchStep] at hm
    · exact ⟨u, hm, fun z' h => ⟨c1, hall _ (by simp [matchStep, h])⟩⟩
    · refine ⟨mergeA false 0 0 u, (key z).mpr ⟨false, by simpa [ins] using hm⟩, fun z' h => ?_⟩
      obtain ⟨x, hx⟩ := (key z').mp h
      cases x
      · exact ⟨c2, hall _ (by simpa [matchStep, ins] using hx)⟩
      · exact ⟨c3, hall _ (by simpa [matchStep, ins] using hx)⟩
    · exact ⟨u, hm, fun z' h => ⟨c2, hall _ (by simp [matchStep, h])⟩⟩
    · refine ⟨mergeA false 0 0 u, (key z).mpr ⟨true, by simpa [ins] using hm⟩, fun z' h => ?_⟩
      obtain ⟨x, hx⟩ := (key z').mp h
      cases x
      · exact ⟨c2, hall _ (by simpa [matchStep, ins] using hx)⟩
      · exact ⟨c3, hall _ (by simpa [matchStep, ins] using hx)⟩
    · exact ⟨u, hm, fun z' h => ⟨c3, hall _ (by simp [matchStep, h])⟩⟩

/-! ### Stromquist's splice of open sets (figure 45) -/

theorem rot_app {α : Type*} (l l' : List α) (n : ℕ) (h : l.length = n) :
    (l ++ l').rotate n = l' ++ l := h ▸ List.rotate_append_length_eq l l'

theorem rot_back {α : Type*} {s t : List α} {j k : ℕ} (h : s.rotate j = t)
    (hl : s.length = j + k) : s = t.rotate k := by
  rw [← h, List.rotate_rotate, ← hl, List.rotate_length]

/-- `W_B`: traces `tC ++ tA` of `B` such that, for some color of the shared vertex `v4`,
`tC ++ [b, a]` is in `WC` and `a :: b :: tA` is in `WA`. -/
def splice (r nA : ℕ) (WC WA : List Color → Prop) : List Color → Prop :=
  rotSet nA (pinch2 (rotSet (1 + nA + r) (pinch2 (rotSet (r + 1) (catS (r + 2) WC WA)))))

theorem kclosed_splice {r nA : ℕ} {WC WA : List Color → Prop} (hC : KempeClosed WC)
    (hA : KempeClosed WA) (hCl : ∀ x, WC x → x.length = r + 2) :
    KempeClosed (splice r nA WC WA) :=
  kclosed_rotSet _ (kclosed_pinch2 (kclosed_rotSet _ (kclosed_pinch2 (kclosed_rotSet _
    (kclosed_catS hC hA hCl)))))

theorem splice_mk {r nA : ℕ} {WC WA : List Color → Prop} (tC tA : List Color) (a b : Color)
    (hC : tC.length = r) (hA : tA.length = nA) (hc : WC (tC ++ [b, a]))
    (ha : WA (a :: b :: tA)) : splice r nA WC WA (tC ++ tA) := by
  refine ⟨tA ++ tC, ⟨b, b :: (tA ++ tC) ++ [b], ⟨a, tC ++ [b, a] ++ a :: b :: tA, ⟨?_, ?_⟩, ?_⟩,
    ?_⟩, ?_⟩
  · have : (tC ++ [b, a] ++ a :: b :: tA).take (r + 2) = tC ++ [b, a] := by
      rw [List.take_append_of_le_length (by simp; omega)]
      exact List.take_of_length_le (by simp; omega)
    rw [this]; exact hc
  · have : (tC ++ [b, a] ++ a :: b :: tA).drop (r + 2) = a :: b :: tA := by
      rw [List.drop_append_of_le_length (by simp; omega)]
      simp; omega
    rw [this]; exact ha
  · have e : tC ++ [b, a] ++ a :: b :: tA = (tC ++ [b]) ++ (a :: a :: b :: tA) := by simp
    rw [e, rot_app _ _ (r + 1) (by simp; omega)]; simp
  · have e : b :: (tA ++ tC) ++ [b] = (b :: (tA ++ tC)) ++ [b] := rfl
    rw [rot_app _ _ (1 + nA + r) (by simp; omega)]; simp
  · rw [rot_app _ _ nA hA]

theorem splice_dest {r nA : ℕ} {WC WA : List Color → Prop}
    (hCl : ∀ x, WC x → x.length = r + 2) (hAl : ∀ x, WA x → x.length = nA + 2)
    {t : List Color} (h : splice r nA WC WA t) :
    ∃ tC tA a b, t = tC ++ tA ∧ tC.length = r ∧ tA.length = nA ∧ WC (tC ++ [b, a]) ∧
      WA (a :: b :: tA) := by
  obtain ⟨s1, ⟨b, s2, ⟨a, s3, ⟨hc, ha⟩, e3⟩, e2⟩, e1⟩ := h
  have l3a := hCl _ hc
  have l3b := hAl _ ha
  simp only [List.length_take, List.length_drop] at l3a l3b
  have l3 : s3.length = (r + 1) + (nA + 3) := by omega
  have l2 : s2.length = (1 + nA + r) + 1 := by
    have := congrArg List.length e3; simp at this; omega
  have l1 : s1.length = nA + r := by
    have := congrArg List.length e2; simp at this; omega
  have hs3 := rot_back e3.symm l3
  have hs2 := rot_back e2.symm l2
  have hs1 := rot_back e1.symm l1
  have lt : t.length = r + nA := by rw [e1]; simp; omega
  refine ⟨t.take r, t.drop r, a, b, (List.take_append_drop r t).symm, by simp; omega,
    by simp; omega, ?_, ?_⟩
  all_goals
    have et : t.rotate r = t.drop r ++ t.take r := by
      conv_lhs => rw [← List.take_append_drop r t]
      exact rot_app _ _ r (by simp; omega)
    rw [et] at hs1
    rw [hs1] at hs2
    simp only [List.rotate_cons_succ, List.rotate_zero] at hs2
    rw [hs2] at hs3
    have e4 : a :: a :: (b :: (t.drop r ++ t.take r) ++ [b]) =
        (a :: a :: b :: t.drop r) ++ (t.take r ++ [b]) := by simp
    rw [e4, rot_app _ _ (nA + 3) (by simp; omega)] at hs3
    have e5 : t.take r ++ [b] ++ (a :: a :: b :: t.drop r) =
        (t.take r ++ [b, a]) ++ (a :: b :: t.drop r) := by simp
    rw [e5] at hs3
    rw [hs3] at hc ha
  · rwa [List.take_left' (by simp; omega)] at hc
  · rwa [List.drop_left' (by simp; omega)] at ha

/-! ### The universal open set -/

/-- Proper traces (no zero edge, sum zero), any length. -/
def Tr (x : List Color) : Prop := (0 : Color) ∉ x ∧ x.sum = 0

/-- Greedy chromogram: pair the non-`c1` edges consecutively. -/
def grd : Option Bool → List Color → Chromogram
  | _, [] => []
  | o, .c1 :: x => .skip :: grd o x
  | none, e :: x => .push :: grd (some (cbit e)) x
  | some b, e :: x => (if cbit e = b then .pop0 else .pop1) :: grd none x

theorem matchg_grd : ∀ (x : List Color) (o : Option Bool), (0 : Color) ∉ x →
    x.sum.hi = o.isSome → matchg o.toList x (grd o x) = true
  | [], o, _, h => by cases o <;> simp_all [grd]
  | e :: x, o, hnz, h => by
    simp only [List.mem_cons, not_or] at hnz
    simp only [List.sum_cons, hi_add] at h
    cases e with
    | c0 => exact absurd rfl hnz.1
    | c1 =>
      have h' : x.sum.hi = o.isSome := by simpa using h
      have := matchg_grd x o hnz.2 h'
      cases o <;> simpa [grd, matchStep] using this
    | c2 =>
      cases o with
      | none =>
        have h' : x.sum.hi = (some false).isSome := by simpa using h
        simpa [grd, matchStep, cbit] using matchg_grd x (some false) hnz.2 h'
      | some b =>
        have h' : x.sum.hi = (none : Option Bool).isSome := by simpa using h
        have := matchg_grd x none hnz.2 h'
        cases b <;> simpa [grd, matchStep, cbit] using this
    | c3 =>
      cases o with
      | none =>
        have h' : x.sum.hi = (some true).isSome := by simpa using h
        simpa [grd, matchStep, cbit] using matchg_grd x (some true) hnz.2 h'
      | some b =>
        have h' : x.sum.hi = (none : Option Bool).isSome := by simpa using h
        have := matchg_grd x none hnz.2 h'
        cases b <;> simpa [grd, matchStep, cbit] using this

theorem kclosed_tr : KempeClosed Tr := by
  intro x ⟨h0, hs⟩
  refine ⟨fun g => ⟨?_, ?_⟩, grd none x, matchg_grd x none h0 (by simp [hs]), ?_⟩
  · intro hc
    obtain ⟨d, hd, hd0⟩ := List.mem_map.mp hc
    exact h0 (perm_inj g d 0 (by rw [hd0, perm_zero]) ▸ hd)
  · rw [sum_map_perm, hs, perm_zero]
  · intro κ hκ
    refine ⟨matchg_notMem_zero κ [] _ hκ, ?_⟩
    have hb := (matchg_balanced (matchg_grd x none h0 (by simp [hs]))).2
    rw [hs] at hb
    exact sum_eq_zero_of_matchg (by simpa using hb) hκ

theorem exists_path : ∀ r : ℕ, 2 ≤ r → ∀ s : Color,
    ∃ l : List Color, l.length = r ∧ (0 : Color) ∉ l ∧ l.sum = s := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro s
    obtain ⟨x, y, hx, hy, hs⟩ : ∃ x y : Color, x ≠ 0 ∧ y ≠ 0 ∧ x + y = s := by
      revert s; decide
    exact ⟨[x, y], rfl, by simp [Ne.symm hx, Ne.symm hy], by simpa using hs⟩
  | succ r _ ih =>
    intro s
    obtain ⟨l, hl, h0, hs⟩ := ih (s + c1)
    refine ⟨c1 :: l, by simp [hl], by simp [h0], ?_⟩
    simp only [List.sum_cons, hs]
    have key : ∀ s : Color, c1 + (s + c1) = s := by decide
    exact key s

/-! ### The chain argument -/

theorem perm_to_c1 : ∀ f : Color, f ≠ 0 → ∃ g : EdgePerm, g f = c1 := by decide

theorem perm_inv : ∀ g : EdgePerm, ∃ g' : EdgePerm, ∀ x, g' (g x) = x := by decide

theorem perm_pair : ∀ a b a' b' : Color, a ≠ 0 → b ≠ 0 → a' ≠ 0 → b' ≠ 0 →
    (a = b ↔ a' = b') → ∃ g : EdgePerm, g a = a' ∧ g b = b' := by decide

theorem flip_key {W : List Color → Prop} : ∀ (x y : Color) (u : List Color) (w : Chromogram),
    x ≠ c1 → y ≠ c1 → matchg [] (x :: y :: u) w = true → (∀ e, matchg [] e w = true → W e) →
    W ((x + c1) :: (y + c1) :: u) ∨ ∃ u', W ((x + c1) :: y :: u') := by
  intro x y u w hx hy hm hall
  rcases w with _ | ⟨s1, _ | ⟨s2, v⟩⟩
  · simp at hm
  · cases h : matchStep x s1 [] <;> simp [h] at hm
  · cases x <;> cases y <;> cases s1 <;> cases s2 <;> simp [matchStep] at hm hx hy ⊢ <;>
      first
      | (left; apply hall; simpa [matchStep] using hm)
      | (right
         obtain ⟨u', hu'⟩ := matchg_flip_exists v [false, true] _ u (by simp) hm
         exact ⟨u', hall _ (by simpa [matchStep, xorS] using hu')⟩)

/-- **The chain argument.**  In a Kempe-closed set, for a trace `a :: b :: t` and a color
`f ∉ {0, a, b}`: either the vertex between the first two edges can be recolored (both edges
shift by `f`), or the first edge alone shifts by `f` (and the tail changes). -/
theorem flip_first {W : List Color → Prop} (hW : KempeClosed W) {a b f : Color} {t : List Color}
    (h : W (a :: b :: t)) (hf : f ≠ 0) (hfa : f ≠ a) (hfb : f ≠ b) :
    W ((a + f) :: (b + f) :: t) ∨ ∃ t', W ((a + f) :: b :: t') := by
  obtain ⟨g, hg⟩ := perm_to_c1 f hf
  obtain ⟨g', hg'⟩ := perm_inv g
  have hy := (hW _ h).1 g
  simp only [List.map_cons] at hy
  obtain ⟨_, w, hm, hall⟩ := hW _ hy
  have hga : g a ≠ c1 := fun e => hfa (perm_inj g _ _ (by rw [e, hg]))
  have hgb : g b ≠ c1 := fun e => hfb (perm_inj g _ _ (by rw [e, hg]))
  have hc1 : g' c1 = f := by rw [← hg, hg']
  have hmap : (t.map g).map g' = t := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id t]
    exact List.map_congr_left (fun x _ => hg' x)
  rcases flip_key (W := W) _ _ _ w hga hgb hm hall with h1 | ⟨u', h2⟩
  · left
    have := (hW _ h1).1 g'
    simpa [perm_add, hg', hc1, hmap] using this
  · right
    refine ⟨u'.map g', ?_⟩
    have := (hW _ h2).1 g'
    simpa [perm_add, hg', hc1] using this

/-! ### D-irreducibility through open sets -/

theorem open_of_not_dred {m : ℕ} {P : List Color → Prop} (h : ¬ DRed m P) :
    ∃ W : List Color → Prop, KempeClosed W ∧ (∀ x, W x → AllTr m x) ∧ (∃ κ, W κ) ∧
      ∀ x, W x → ¬ P x := by
  unfold DRed KempeCoclosure at h
  push Not at h
  obtain ⟨κ, hκ, P', hP', hκ', hdis⟩ := h
  exact ⟨fun x => P' x ∧ AllTr m x, allTr_closed hP', fun x hx => hx.2, ⟨κ, hκ', hκ⟩,
    fun x hx hp => hdis x hp hx.1⟩

theorem not_dred_of_open {m : ℕ} {P W : List Color → Prop} (hW : KempeClosed W) {κ : List Color}
    (hκ : W κ) (hκa : AllTr m κ) (hdis : ∀ x, W x → ¬ P x) : ¬ DRed m P := by
  intro hD
  obtain ⟨e, hPe, hWe⟩ := hD κ hκa W hW hκ
  exact hdis e hWe hPe

/-! ### The replacement theorem -/

theorem split_last2 {α : Type*} (l : List α) (r : ℕ) (h : l.length = r + 2) :
    ∃ tC x y, l = tC ++ [x, y] ∧ tC.length = r := by
  obtain ⟨l1, y, rfl⟩ := (List.eq_nil_or_concat l).resolve_left (by rintro rfl; simp at h)
  obtain ⟨tC, x, rfl⟩ := (List.eq_nil_or_concat l1).resolve_left (by rintro rfl; simp at h)
  exact ⟨tC, x, y, by simp, by simp at h; omega⟩

theorem sum_tail_ab (s t a b : Color) (h1 : s + (b + a) = 0) (h2 : a + (b + t) = 0) :
    s + t = 0 := by revert s t a b; decide

theorem kl1 : ∀ a b a0 b0 s : Color, a0 + b0 = s → s + (b + a) = 0 → a0 = a → b0 = b := by
  decide
theorem kl2 : ∀ a b a0 b0 s : Color, a0 + b0 = s → s + (b + a) = 0 → a + b = a0 + b0 := by
  decide
theorem kl3 : ∀ a b s : Color, a + (b + s) = 0 → b + a + s = 0 := by decide
theorem kl5 : ∀ a b a0 b0 s : Color, a0 ≠ 0 → b0 ≠ 0 → a0 + b0 = s → s + (b + a) = 0 →
    a ≠ 0 → b ≠ 0 → a ≠ b → (a0 = a ∧ b0 = b) ∨ (a0 = b ∧ b0 = a) := by decide
theorem kl6 : ∀ a b : Color, a ≠ 0 → b ≠ 0 → a ≠ b →
    a + b ≠ 0 ∧ a + b ≠ a ∧ a + b ≠ b ∧ a + (a + b) = b ∧ b + (a + b) = a := by decide
theorem kl7 : ∀ a a0 b0 s : Color, a0 + b0 = s → s + (a + a) = 0 → b0 = a0 := by decide
theorem kl8 : ∀ a b0 : Color, b0 ≠ 0 → b0 ≠ a →
    b0 + a ≠ 0 ∧ b0 + a ≠ a ∧ a + (b0 + a) = b0 := by decide

/-- **Stromquist's replacement theorem** (thesis 1975, Thm 3), trace layer.  `PA`: traces
`a :: b :: tA` of `A` that extend (`a`, `b` = the edges `v1 v0`, `v0 v3`); `PC`: traces
`tC ++ [b2, a2]` of `C` that extend (`b2`, `a2` = the edges `v3 v2`, `v2 v1`); `PB`: traces
`tC ++ tA` of `B` that extend, with `|tC| = r ≥ 2`.  An extension of `B` gives one of `A`
(edges `a b` at `v0`), and, recoloring `v2` with any color other than `v0`'s, one of `C`.
If `A` and `C` are not D-reducible, neither is `B`. -/
theorem replacement (r nA : ℕ) (hr : 2 ≤ r) (PA PC PB : List Color → Prop)
    (hB : ∀ β, AllTr (r + nA) β → PB β → ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧
      a + b = (β.take r).sum ∧ PA (a :: b :: β.drop r) ∧
      ∀ a2 b2 : Color, a2 ≠ 0 → b2 ≠ 0 → a2 + b2 = a + b → a2 ≠ a → PC (β.take r ++ [b2, a2]))
    (hA : ¬ DRed (nA + 2) PA) (hC : ¬ DRed (r + 2) PC) : ¬ DRed (r + nA) PB := by
  obtain ⟨WA, hWA, hWAt, ⟨κA, hκA⟩, hWAd⟩ := open_of_not_dred hA
  have hAl : ∀ x, WA x → x.length = nA + 2 := fun x hx => (hWAt x hx).1
  have decA : ∀ x, WA x → ∃ a b tA, x = a :: b :: tA := by
    intro x hx
    have hl := hAl x hx
    rcases x with _ | ⟨a, _ | ⟨b, tA⟩⟩
    · simp at hl
    · simp at hl
    · exact ⟨a, b, tA, rfl⟩
  have infoA : ∀ a b tA, WA (a :: b :: tA) → a ≠ 0 ∧ b ≠ 0 ∧ tA.length = nA ∧
      (0 : Color) ∉ tA ∧ a + (b + tA.sum) = 0 := by
    intro a b tA h
    obtain ⟨hl, hnz, hs⟩ := hWAt _ h
    refine ⟨hnz a (by simp), hnz b (by simp), by simpa using hl,
      fun h0 => hnz 0 (by simp [h0]) rfl, by simpa using hs⟩
  -- The two halves of a trace of B.
  have halves : ∀ tC tA : List Color, tC.length = r →
      (tC ++ tA).take r = tC ∧ (tC ++ tA).drop r = tA := fun tC tA h =>
    ⟨List.take_left' h, List.drop_left' h⟩
  by_cases hN : (∃ a tA, WA (a :: a :: tA)) ∧ (∃ a b tA, a ≠ b ∧ WA (a :: b :: tA))
  · -- normal case: splice `WC` and `WA`
    obtain ⟨WC, hWC, hWCt, ⟨κC, hκC⟩, hWCd⟩ := open_of_not_dred hC
    have hCl : ∀ x, WC x → x.length = r + 2 := fun x hx => (hWCt x hx).1
    have hS := allTr_closed (k := r + nA) (kclosed_splice (nA := nA) hWC hWA hCl)
    -- a trace of `WC`, split as `tC ++ [b', a']`
    obtain ⟨tC, b', a', rfl, hlC⟩ := split_last2 κC r (hCl _ hκC)
    obtain ⟨hlκ, hnzκ, hsκ⟩ := hWCt _ hκC
    have hb' : b' ≠ 0 := hnzκ b' (by simp)
    have ha' : a' ≠ 0 := hnzκ a' (by simp)
    -- a trace of `WA` with the same pattern at `v0`
    obtain ⟨a, b, tA, hab, hA0⟩ : ∃ a b tA, (a = b ↔ a' = b') ∧ WA (a :: b :: tA) := by
      by_cases he : a' = b'
      · obtain ⟨a, tA, h⟩ := hN.1; exact ⟨a, a, tA, by simp [he], h⟩
      · obtain ⟨a, b, tA, hne, h⟩ := hN.2; exact ⟨a, b, tA, by simp [he, hne], h⟩
    obtain ⟨ha, hb, hlA, h0A, hsA⟩ := infoA _ _ _ hA0
    obtain ⟨g, hga, hgb⟩ := perm_pair a b a' b' ha hb ha' hb' hab
    have hAg := (hWA _ hA0).1 g
    simp only [List.map_cons, hga, hgb] at hAg
    obtain ⟨_, _, hlAg, h0Ag, hsAg⟩ := infoA _ _ _ hAg
    refine not_dred_of_open hS (κ := tC ++ tA.map g) ⟨splice_mk _ _ a' b' hlC hlAg hκC hAg, ?_⟩
      ⟨?_, ?_, ?_⟩ ?_
    · refine ⟨by simp [hlC, hlAg], ?_, ?_⟩
      · intro c hc h0; subst h0
        rcases List.mem_append.mp hc with h | h
        · exact hnzκ 0 (by simp [h]) rfl
        · exact h0Ag h
      · simp only [List.sum_append] at hsκ ⊢
        simp at hsκ
        exact sum_tail_ab _ _ _ _ hsκ hsAg
    · simp [hlC, hlAg]
    · intro c hc h0; subst h0
      rcases List.mem_append.mp hc with h | h
      · exact hnzκ 0 (by simp [h]) rfl
      · exact h0Ag h
    · simp only [List.sum_append] at hsκ ⊢
      simp at hsκ
      exact sum_tail_ab _ _ _ _ hsκ hsAg
    · -- disjointness
      intro x ⟨hsp, hx⟩ hPB
      obtain ⟨tC, tA, a, b, rfl, hlC, hlA, hc, ha⟩ :=
        splice_dest hCl hAl hsp
      obtain ⟨a0, b0, ha0, hb0, hs0, hPA, hPC⟩ := hB _ hx hPB
      rw [(halves tC tA hlC).1] at hs0 hPC
      rw [(halves tC tA hlC).2] at hPA
      obtain ⟨-, hnzc, hsc⟩ := hWCt _ hc
      obtain ⟨hza, hzb, -, -, -⟩ := infoA _ _ _ ha
      simp at hsc
      by_cases he : a0 = a
      · have hb := kl1 a b a0 b0 _ hs0 hsc he
        rw [he, hb] at hPA
        exact hWAd _ ha hPA
      · exact hWCd _ hc (hPC a b hza hzb (kl2 a b a0 b0 _ hs0 hsc) (Ne.symm he))
  · -- abnormal case: splice the universal open set with `WA`
    let U : List Color → Prop := fun x => Tr x ∧ AllTr (r + 2) x
    have hU : KempeClosed U := allTr_closed kclosed_tr
    have hUl : ∀ x, U x → x.length = r + 2 := fun x hx => hx.2.1
    have hS := allTr_closed (k := r + nA) (kclosed_splice (nA := nA) hU hWA hUl)
    obtain ⟨a, b, tA, rfl⟩ := decA κA hκA
    obtain ⟨ha, hb, hlA, h0A, hsA⟩ := infoA _ _ _ hκA
    obtain ⟨tC, hlC, h0C, hsC⟩ := exists_path r hr (b + a)
    have hUc : U (tC ++ [b, a]) := by
      refine ⟨⟨?_, ?_⟩, by simp [hlC], ?_, ?_⟩
      · simp [h0C, Ne.symm ha, Ne.symm hb]
      · simp [hsC]
      · intro c hc h0; subst h0; simp [h0C, Ne.symm ha, Ne.symm hb] at hc
      · simp [hsC]
    refine not_dred_of_open hS (κ := tC ++ tA) ⟨splice_mk _ _ a b hlC hlA hUc hκA, ?_⟩ ?_ ?_
    · refine ⟨by simp [hlC, hlA], ?_, ?_⟩
      · intro c hc h0; subst h0
        rcases List.mem_append.mp hc with h | h
        · exact h0C h
        · exact h0A h
      · simp only [List.sum_append, hsC]; exact kl3 a b _ hsA
    · refine ⟨by simp [hlC, hlA], ?_, ?_⟩
      · intro c hc h0; subst h0
        rcases List.mem_append.mp hc with h | h
        · exact h0C h
        · exact h0A h
      · simp only [List.sum_append, hsC]; exact kl3 a b _ hsA
    · intro x ⟨hsp, hx⟩ hPB
      obtain ⟨tC, tA, a, b, rfl, hlC, hlA, hc, ha⟩ := splice_dest hUl hAl hsp
      obtain ⟨a0, b0, ha0, hb0, hs0, hPA, -⟩ := hB _ hx hPB
      rw [(halves tC tA hlC).1] at hs0
      rw [(halves tC tA hlC).2] at hPA
      have hsc := hc.1.2
      simp at hsc
      obtain ⟨hza, hzb, -, -, -⟩ := infoA _ _ _ ha
      -- the color of `v0` can be set to `a0`
      suffices WA (a0 :: b0 :: tA) from hWAd _ this hPA
      rcases not_and_or.mp hN with hN1 | hN2
      · -- no trace of `WA` has `v1 = v3`
        have hne : a ≠ b := fun e => hN1 ⟨a, tA, e ▸ ha⟩
        rcases kl5 a b a0 b0 _ ha0 hb0 hs0 hsc hza hzb hne with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact ha
        · rw [e1, e2]
          obtain ⟨h1, h2, h3, e3, e4⟩ := kl6 a b hza hzb hne
          rcases flip_first hWA ha h1 h2 h3 with h | ⟨t', h⟩
          · rwa [e3, e4] at h
          · rw [e3] at h
            exact absurd ⟨b, t', h⟩ hN1
      · -- every trace of `WA` has `v1 = v3`
        have hab : a = b := by
          by_contra hne; exact hN2 ⟨a, b, tA, hne, ha⟩
        subst hab
        rw [kl7 a a0 b0 _ hs0 hsc]
        by_cases he : a0 = a
        · rw [he]; exact ha
        · obtain ⟨h1, h2, e1⟩ := kl8 a a0 ha0 he
          rcases flip_first hWA ha h1 h2 h2 with h | ⟨t', h⟩
          · rwa [e1] at h
          · rw [e1] at h
            exact absurd ⟨a0, a, t', he, h⟩ hN2

end Stromquist
end FourColor

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-- The largest trace set the replacement theorem allows for `B`. -/
def replSet (r : ℕ) (PA PC : List Color → Prop) (β : List Color) : Prop :=
  ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧ a + b = (β.take r).sum ∧ PA (a :: b :: β.drop r) ∧
    ∀ a2 b2 : Color, a2 ≠ 0 → b2 ≠ 0 → a2 + b2 = a + b → a2 ≠ a → PC (β.take r ++ [b2, a2])

theorem replSet_not_dred (r nA : ℕ) (hr : 2 ≤ r) (PA PC : List Color → Prop)
    (hA : ¬ DRed (nA + 2) PA) (hC : ¬ DRed (r + 2) PC) : ¬ DRed (r + nA) (replSet r PA PC) :=
  replacement r nA hr PA PC _ (fun _ _ h => h) hA hC

/-! ### Articulation points (thesis Ch. III, corollaries of Thm 3) -/

/-- 1-extension at the last-but-one ring vertex: a new ring vertex `v2` adjacent to `v1 v0 v3`
takes `v0`'s place on the ring (`v0` becomes interior). -/
def ext1 (P : List Color → Prop) (κ : List Color) : Prop :=
  ∃ tC b2 a2 a b, κ = tC ++ [b2, a2] ∧ a ≠ 0 ∧ b ≠ 0 ∧ a + b = a2 + b2 ∧ a ≠ a2 ∧
    P (tC ++ [b, a])

/-- **Corollary 2 (2-legger articulation points).**  An articulation point `v0` splits `B` into
two wings: `A` (ring `a :: b :: tA`, `v0` between the first two edges) and `W` (ring
`tC ++ [b, a]`, `v0` between the last two).  If `A` is not D-reducible and `W` stays not
D-reducible after a 1-extension at `v0`, then `B` is not D-reducible. -/
theorem two_legger (r nA : ℕ) (hr : 2 ≤ r) (PA PW PB : List Color → Prop)
    (hB : ∀ β, AllTr (r + nA) β → PB β → ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧
      a + b = (β.take r).sum ∧ PA (a :: b :: β.drop r) ∧ PW (β.take r ++ [b, a]))
    (hA : ¬ DRed (nA + 2) PA) (hW : ¬ DRed (r + 2) (ext1 PW)) : ¬ DRed (r + nA) PB := by
  refine replacement r nA hr PA (ext1 PW) PB ?_ hA hW
  intro β hβ hP
  obtain ⟨a, b, ha, hb, hs, hPA, hPW⟩ := hB β hβ hP
  exact ⟨a, b, ha, hb, hs, hPA, fun a2 b2 _ _ h3 h4 =>
    ⟨β.take r, b2, a2, a, b, rfl, ha, hb, h3.symm, Ne.symm h4, hPW⟩⟩

/-- **Hanging pairs** (thesis fig. 46).  The upper wing is a pair of adjacent fives hanging at
`v0`; after a 1-extension at `v0` it is the Triad (`v2` = the Triad's ring vertex `p_x`).  So any
configuration made of a hanging pair and a D-irreducible lower wing `A` is not D-reducible. -/
theorem hanging_pair (nA : ℕ) (PA PB : List Color → Prop)
    (hB : ∀ β, AllTr (4 + nA) β → PB β → ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧
      a + b = (β.take 4).sum ∧ PA (a :: b :: β.drop 4) ∧
      ∀ a2 b2 : Color, a2 ≠ 0 → b2 ≠ 0 → a2 + b2 = a + b → a2 ≠ a →
        rotSet 1 triad (β.take 4 ++ [b2, a2]))
    (hA : ¬ DRed (nA + 2) PA) : ¬ DRed (4 + nA) PB :=
  replacement 4 nA (by omega) PA (rotSet 1 triad) PB hB hA
    (fun h => triad_not_dred (dred_of_rotSet 1 h))

/-- **Corollary 1 (3-legger articulation points)**, trace layer: two replacements.  `C` is not
D-reducible (Stromquist: a 5-legger, `five_legger`); replace one of its boundary vertices by a
D-irreducible wing `A1`, rotate, and replace another by a D-irreducible wing `A2`. -/
theorem three_legger (r n1 r2 n2 j : ℕ) (hr : 2 ≤ r) (hr2 : 2 ≤ r2) (he : r + n1 = r2 + 2)
    (PC PA1 PA2 PB : List Color → Prop) (hC : ¬ DRed (r + 2) PC)
    (h1 : ¬ DRed (n1 + 2) PA1) (h2 : ¬ DRed (n2 + 2) PA2)
    (hB : ∀ β, AllTr (r2 + n2) β → PB β → replSet r2 PA2 (rotSet j (replSet r PA1 PC)) β) :
    ¬ DRed (r2 + n2) PB := by
  refine not_dred_mono hB (replSet_not_dred r2 n2 hr2 PA2 _ h2 ?_)
  intro h
  have h' := dred_of_rotSet j h
  rw [← he] at h'
  exact replSet_not_dred r n1 hr PA1 PC h1 hC h'

end Stromquist
end FourColor
