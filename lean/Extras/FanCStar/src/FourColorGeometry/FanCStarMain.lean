import FourColorGeometry.FanCStarClosed
import FourColorGeometry.FanCStarLink
import FourColorGeometry.FanCStarGen
import FourColorGeometry.StromquistThm4

/-!
# The n−4 fan is C*-irreducible for every `n ≥ 6`

`fan4_cstar_irred n`: Stromquist's open set `Wc (fan4Seq n)` of the n−4 fan meets every AB-diagram
(reducer without interior vertices) on its ring.  Route: an AB-diagram is a reduction script
(`runD`), which is a script with fixed positions on a rotated ring (`runD_runI`); the closed item
list `certS` (generated in Lean, checked by the kernel) meets every such script (`core`); a trace it
gives is a closed walk of the fan automaton (`leafCheck`), which, rotated so the seam sits at edge 2,
reads a trace of the open set (`link`).
-/

namespace FourColor
namespace FanCStar

open Color Stromquist ValencyLowering

def stOf (i : ℕ) : St := sts.getD i (.B c1)

/-- The leaf relations are the automaton's transitions. -/
def leafCheck : Bool :=
  [false, true].all fun f => [c0, c1, c2, c3].all fun d => (List.range 57).all fun a =>
    (List.range 64).all fun c => !((leafRel d f).testBit (64 * a + c)) ||
      (decide (c < 57) && decide ((stOf c, f) ∈ vstep (stOf a) (vcol (stOf a) + d)))

theorem leafCheck_ok : leafCheck = true := by decide +kernel

theorem leafRel_lt : ∀ f : Bool, ∀ d : Color, leafRel d f < 2 ^ 3648 := by decide +kernel

theorem rel_leaf {f : Bool} {d : Color} {a c : ℕ} (h : rel (leafRel d f) a c) :
    a < 57 ∧ c < 57 ∧ (stOf c, f) ∈ vstep (stOf a) (vcol (stOf a) + d) := by
  obtain ⟨hc, hb⟩ := h
  have ha : a < 57 := by
    by_contra ha
    have : leafRel d f < 2 ^ (64 * a + c) :=
      lt_of_lt_of_le (leafRel_lt f d) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow this] at hb; exact absurd hb (by simp)
  have hk := leafCheck_ok
  simp only [leafCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk f (by cases f <;> simp) d (by cases d <;> simp) a ha c hc with h | ⟨h1, h2⟩
  · rw [hb] at h; exact absurd h (by simp)
  · exact ⟨ha, h1, h2⟩

/-! ### The starting values -/

theorem find_mem {p : Item → Bool} (h : (certS.find? p).isSome = true) :
    ∃ y ∈ certS, p y = true := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  exact ⟨y, List.mem_of_find?_eq_some hy, List.find?_some hy⟩

theorem leaf_dom_some : ∀ f : Bool,
    (certS.find? (fun y => domV y (leafItem f).val)).isSome = true := by decide +kernel

theorem id_dom_some : (certS.find? (fun y => domV y idItem.val)).isSome = true := by decide +kernel

theorem leaf_vrel {f : Bool} {y : Item} (hd : domV y (leafItem f).val = true) {d : Color} {a c : ℕ}
    (h : rel (y.rel d) a c) : a < 57 ∧ c < 57 ∧ (stOf c, f) ∈ vstep (stOf a) (vcol (stOf a) + d) := by
  have h' := (domV_spec hd).2.2.2 d a c h
  cases d with
  | c0 => exact absurd h' (rel_zero a c)
  | c1 => exact rel_leaf h'
  | c2 => exact rel_leaf h'
  | c3 => exact rel_leaf h'

/-! ### Walks -/

theorem walk_of_RW (dl : Bool → Item) (hdl : ∀ f, domV (dl f) (leafItem f).val = true) :
    ∀ (κ : List Color) (fl : List Bool) (a b : ℕ), κ.length = fl.length →
      RW (List.zipWith Item.rel (fl.map dl) κ) a b → a < 57 → SW (stOf a) κ fl (stOf b)
  | [], [], a, b, _, h, _ => by simp only [List.map_nil, List.zipWith_nil_left, RW] at h; subst h; rfl
  | d :: κ, f :: fl, a, b, hl, h, ha => by
    simp only [List.map_cons, List.zipWith_cons_cons, RW] at h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨-, hc57, hst⟩ := leaf_vrel (hdl f) hc
    exact ⟨stOf c, hst, walk_of_RW dl hdl κ fl c b (by simpa using hl) h hc57⟩
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl

theorem SW_length : ∀ (q q' : St) (κ : List Color) (fl : List Bool), SW q κ fl q' → κ.length = fl.length
  | _, _, [], [], _ => rfl
  | _, q', _ :: κ, _ :: fl, ⟨q1, _, h⟩ => by simp [SW_length q1 q' κ fl h]
  | _, _, [], _ :: _, h => h.elim
  | _, _, _ :: _, [], h => h.elim

theorem SW_append : ∀ (q q' : St) (κ1 κ2 : List Color) (f1 f2 : List Bool), κ1.length = f1.length →
    (SW q (κ1 ++ κ2) (f1 ++ f2) q' ↔ ∃ m, SW q κ1 f1 m ∧ SW m κ2 f2 q')
  | q, q', [], κ2, [], f2, _ => by simp [SW]
  | q, q', d :: κ1, κ2, f :: f1, f2, hl => by
    simp only [List.cons_append, SW]
    constructor
    · rintro ⟨q1, h1, h2⟩
      obtain ⟨m, h3, h4⟩ := (SW_append q1 q' κ1 κ2 f1 f2 (by simpa using hl)).1 h2
      exact ⟨m, ⟨q1, h1, h3⟩, h4⟩
    · rintro ⟨m, ⟨q1, h1, h3⟩, h4⟩
      exact ⟨q1, h1, (SW_append q1 q' κ1 κ2 f1 f2 (by simpa using hl)).2 ⟨m, h3, h4⟩⟩
  | _, _, [], _, _ :: _, _, hl => by simp at hl
  | _, _, _ :: _, _, [], _, hl => by simp at hl

theorem SW_rotate (q : St) (κ : List Color) (fl : List Bool) (h : SW q κ fl q) (r : ℕ) :
    ∃ q', SW q' (κ.rotate r) (fl.rotate r) q' := by
  have hl := SW_length q q κ fl h
  rcases κ.eq_nil_or_concat with h0 | ⟨_, _, h0⟩
  · subst h0
    have : fl = [] := List.eq_nil_of_length_eq_zero (by simp at hl; omega)
    subst this; exact ⟨q, by simpa using h⟩
  have hpos : 0 < κ.length := by rw [h0]; simp
  rw [← List.rotate_mod κ, ← List.rotate_mod fl, ← hl]
  have hr : r % κ.length ≤ κ.length := (Nat.mod_lt _ hpos).le
  rw [List.rotate_eq_drop_append_take hr, List.rotate_eq_drop_append_take (hl ▸ hr)]
  rw [← List.take_append_drop (r % κ.length) κ, ← List.take_append_drop (r % κ.length) fl] at h
  obtain ⟨m, h1, h2⟩ := (SW_append _ _ _ _ _ _ (by simp [hl])).1 h
  exact ⟨m, (SW_append _ _ _ _ _ _ (by simp [hl])).2 ⟨q, h2, h1⟩⟩

/-! ### The theorem -/

theorem tr_rotate {n : ℕ} {κ : List Color} (h : AllTr n κ) (p : ℕ) : Tr (κ.rotate p) :=
  ⟨fun h0 => h.2.1 0 (List.mem_rotate.1 h0) rfl, by rw [(List.rotate_perm κ p).sum_eq]; exact h.2.2⟩

/-- **The n−4 fan is C*-irreducible for every hub valence `n ≥ 6`**: Stromquist's open set meets
every AB-diagram (reducer without interior vertices) on the fan's ring. -/
theorem fan4_cstar_irred (n : ℕ) (hn : 6 ≤ n) : CStarIrred (fan4 n) (n + 1) := by
  have hlen := fan4Seq_length n (by omega)
  obtain ⟨hK, hUP⟩ := Wc_open (fan4Seq n)
  rw [hlen] at hUP
  refine ⟨Wc (fan4Seq n), hK, hUP, ?_⟩
  rintro sc ⟨κ1, hA, hrun⟩
  set L := n + 1 with hL
  obtain ⟨p, scI, hsc⟩ := runD_runI sc L
  have hrunI : runI scI (κ1.rotate p) = true := by rw [← hsc κ1 hA.1]; exact hrun
  -- starting values
  obtain ⟨pre, hpre, hpd⟩ := find_mem id_dom_some
  have dex : ∀ f, ∃ y ∈ certS, domV y (leafItem f).val = true := fun f => find_mem (leaf_dom_some f)
  choose dl hdlS hdl using dex
  set F0 : List Bool := [false, false, true] ++ List.replicate (n - 2) false with hF0
  have hF0l : F0.length = L := by simp [hF0]; omega
  set fl := F0.rotate (p % L) with hfl
  have hfll : fl.length = L := by simp [hfl, hF0l]
  obtain ⟨hps, hpseam, hpsize, -⟩ := domV_spec hpd
  have hkind : ∀ f, (dl f).seg = true ∧ (dl f).seam = (if f then 1 else 0) ∧ (dl f).size = 1 := by
    intro f
    obtain ⟨h1, h2, h3, -⟩ := domV_spec (hdl f)
    refine ⟨?_, ?_, ?_⟩ <;> simp_all [leafItem, mkItem, Item.val]
  have hG : Good certS pre (fl.map dl) := by
    refine ⟨hpre, by simp_all [idItem, mkItem, Item.val], fun v hv => ?_, ?_, ?_⟩
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 hv
      exact ⟨hdlS f, (hkind f).1⟩
    · have e : (fl.map dl).map Item.seam = fl.map (fun f => if f then 1 else 0) := by
        simp [Function.comp_def, hkind]
      have hp0 : pre.seam = 0 := by simp_all [idItem, mkItem, Item.val]
      rw [e, hp0, hfl, ((List.rotate_perm F0 _).map _).sum_eq, hF0]
      simp
    · have e : (fl.map dl).map Item.size = fl.map (fun _ => 1) := by
        simp [Function.comp_def, hkind]
      rw [e]
      simp [hfll, WM]; omega
  obtain ⟨κ, hκl, hκr, q, hq⟩ := core certS_closed certS_roots scI pre (fl.map dl) hG
    ⟨κ1.rotate p, tr_rotate hA p, by simp [hfll, hA.1], hrunI⟩
  simp only [List.length_map] at hκl
  -- the closed walk
  simp only [RW] at hq
  obtain ⟨c, hc, hq⟩ := hq
  have hc' := (domV_spec hpd).2.2.2 c1 q c hc
  obtain ⟨hqc, hq57⟩ := rel_id hc'
  rw [← hqc] at hq
  have hw := walk_of_RW dl hdl κ fl q q (by rw [hκl, hfll]) hq hq57
  -- rotate the seam to edge 2
  obtain ⟨q', hw'⟩ := SW_rotate _ κ fl hw (L - p % L)
  have hLpos : 0 < L := by omega
  have hrot : fl.rotate (L - p % L) = F0 := by
    rw [hfl, List.rotate_rotate, show p % L + (L - p % L) = F0.length by
      rw [hF0l]; have := Nat.mod_lt p hLpos; omega, List.rotate_length]
  rw [hrot] at hw'
  set κ2 := κ.rotate (L - p % L) with hκ2
  have hκ2l : κ2.length = L := by simp [hκ2, hκl, hfll]
  refine ⟨κ2, ?_, ?_⟩
  · match hm : κ2, hκ2l with
    | a :: b :: d :: t, hl2 =>
      simp only [List.length_cons] at hl2
      exact link n hn a b d t (by omega) q' hw'
    | [], hl2 => simp at hl2
    | [_], hl2 => simp at hl2; omega
    | [_, _], hl2 => simp at hl2; omega
  · rw [hsc κ2 hκ2l, hκ2, List.rotate_rotate]
    have : (L - p % L + p) % κ.length = 0 := by
      rw [hκl, hfll]; have := Nat.mod_lt p hLpos
      rw [show L - p % L + p = L * (p / L + 1) by
        have := Nat.div_add_mod p L; rw [Nat.mul_add, Nat.mul_one]; omega]
      simp
    rw [← List.rotate_mod, this, List.rotate_zero]
    exact hκr

end FanCStar
end FourColor
