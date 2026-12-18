import FourColorGeometry.TH3.W3Link
import FourColorGeometry.TH3.W3Good
import FourColorGeometry.TH3.W3Ring
import FourColorGeometry.Sym.W656All

/-! # The wheel `6 5 6 5^(2k)` (hub degree `2k + 3`, every `k ≥ 2`) is reducible

Contract: a pure spider (hub, legs `w_0`, the even pentagons `w_2 … w_{2k-2}` and the second hexagon
`w_{2k+1}`, one foot each, two for the hexagon).  A coloring of the contracted map gives a ring word in
which every foot has the hub's color: after a color shift, the ring word (read from name `3` in name
order) is `0 a 0 (y 0)^k b c`, a word of the automaton `VallJ`.  The Kempe theorem `W656All.H` (eight
segment classes, three rounds, every `k`) puts its trace in the Kempe co-closure of the good traces, and
`w3_kc_of_good` turns that into the co-closure of the ring traces of the configuration. -/

namespace FourColor
namespace TH3

open _root_.List Hypermap StromquistPort MW TH TH2 Color

/-- an automaton run from per-letter edges -/
theorem run_of_idx (E : Sym.Edges) : ∀ (w : List Color) (st : ℕ → ℕ),
    (∀ i, i < w.length → (st i, w.getD i c0, st (i + 1)) ∈ E) → Sym.Run E (st 0) w (st w.length)
  | [], _, _ => rfl
  | c :: w, st, h => ⟨st 1, by simpa using h 0 (by simp),
      by simpa using run_of_idx E w (fun i => st (i + 1)) (fun i hi => by simpa using h (i + 1) (by simp; omega))⟩

theorem chain_range : ∀ (m : ℕ) (c : Color) (f : ℕ → Color), (m ≠ 0 → c ≠ f 0) →
    (∀ i, i + 1 < m → f i ≠ f (i + 1)) → Sym.Chain c ((range m).map f)
  | 0, _, _, _, _ => by simp [Sym.Chain]
  | m + 1, c, f, h0, h => by
    rw [range_succ_eq_map, map_cons, map_map]
    simp only [Sym.Chain]
    exact ⟨h0 (by omega), chain_range m (f 0) (f ∘ Nat.succ) (fun _ => h 0 (by omega))
      (fun i hi => h (i + 1) (by omega))⟩

theorem getD_mr (f : ℕ → Color) (n i : ℕ) (hi : i < n) : ((range n).map f).getD i c0 = f i := by
  rw [getD_eq_getElem?_getD, getElem?_map, getElem?_range hi]; rfl

/-! ### The contract words `0 a 0 (y 0)^k b c` are words of `VallJ` -/

def cn : Color → ℕ
  | c0 => 0
  | c1 => 11
  | c2 => 12
  | c3 => 13

theorem e_odd : ∀ y : Color, y ≠ c0 →
    (1, y, 2) ∈ Sym.W656Cover.VallJE ∧ (3, y, 4) ∈ Sym.W656Cover.VallJE ∧
    (5, y, 6) ∈ Sym.W656Cover.VallJE ∧ (7, y, 6) ∈ Sym.W656Cover.VallJE ∧
    (7, y, cn y) ∈ Sym.W656Cover.VallJE := by decide

theorem e_last : ∀ b c : Color, b ≠ c0 → c ≠ c0 → c ≠ b → (cn b, c, 40) ∈ Sym.W656Cover.VallJE := by
  decide

theorem e_zero : (0, c0, 1) ∈ Sym.W656Cover.VallJE ∧ (2, c0, 3) ∈ Sym.W656Cover.VallJE ∧
    (4, c0, 5) ∈ Sym.W656Cover.VallJE ∧ (6, c0, 7) ∈ Sym.W656Cover.VallJE := by decide

variable (k : ℕ)

def vst (b : Color) (i : ℕ) : ℕ :=
  if i ≤ 6 then i else if i = 2 * k + 4 then cn b else if i = 2 * k + 5 then 40
  else if i % 2 = 1 then 7 else 6

theorem vst_lo (b : Color) {i : ℕ} (h : i ≤ 6) : vst k b i = i := by
  simp only [vst]; split_ifs <;> first | rfl | omega

theorem vst_odd (b : Color) {i : ℕ} (h7 : 7 ≤ i) (ho : i % 2 = 1) (hi : i ≠ 2 * k + 5) : vst k b i = 7 := by
  simp only [vst]; split_ifs <;> first | rfl | omega

theorem vst_even (b : Color) {i : ℕ} (h7 : 7 ≤ i) (he : i % 2 = 0) (hi : i ≠ 2 * k + 4) : vst k b i = 6 := by
  simp only [vst]; split_ifs <;> first | rfl | omega

theorem vst_A (hk : 2 ≤ k) (b : Color) : vst k b (2 * k + 4) = cn b := by
  simp only [vst]; split_ifs <;> first | rfl | omega

theorem vst_F (hk : 2 ≤ k) (b : Color) : vst k b (2 * k + 5) = 40 := by
  simp only [vst]; split_ifs <;> first | rfl | omega

/-- **Contract words are words of `VallJ`.** -/
theorem vall_acc (hk : 2 ≤ k) (F : ℕ → Color)
    (hev : ∀ i, i ≤ 2 * k + 2 → i % 2 = 0 → F i = c0)
    (hpr : ∀ i, i + 1 < 2 * k + 5 → F i ≠ F (i + 1))
    (hwr : F (2 * k + 4) ≠ F 0) :
    Sym.W656Cover.VallJ.Acc ((range (2 * k + 5)).map F) := by
  have hod : ∀ i, i ≤ 2 * k + 3 → i % 2 = 1 → F i ≠ c0 := by
    intro i hi ho he
    apply hpr (i - 1) (by omega)
    rw [hev (i - 1) (by omega) (by omega), show i - 1 + 1 = i by omega, he]
  set b := F (2 * k + 3)
  have hr := run_of_idx Sym.W656Cover.VallJE ((range (2 * k + 5)).map F) (vst k b) ?_
  · rw [vst_lo k b (by omega), length_map, length_range, vst_F k hk] at hr
    exact ⟨0, by simp [Sym.W656Cover.VallJ], 40, by simp [Sym.W656Cover.VallJ], hr⟩
  intro i hi
  rw [length_map, length_range] at hi
  rw [getD_mr F _ i hi]
  rcases (show i ≤ 5 ∨ i = 6 ∨ (7 ≤ i ∧ i < 2 * k + 3 ∧ i % 2 = 1) ∨
      (7 ≤ i ∧ i ≤ 2 * k + 2 ∧ i % 2 = 0) ∨ i = 2 * k + 3 ∨ i = 2 * k + 4 by omega)
    with h | h | h | h | h | h
  · rw [vst_lo k b (by omega), vst_lo k b (by omega)]
    interval_cases i
    · rw [hev 0 (by omega) rfl]; exact e_zero.1
    · exact (e_odd _ (hod 1 (by omega) rfl)).1
    · rw [hev 2 (by omega) rfl]; exact e_zero.2.1
    · exact (e_odd _ (hod 3 (by omega) rfl)).2.1
    · rw [hev 4 (by omega) rfl]; exact e_zero.2.2.1
    · exact (e_odd _ (hod 5 (by omega) rfl)).2.2.1
  · subst h
    rw [vst_lo k b (by omega), vst_odd k b (by omega) (by omega) (by omega), hev 6 (by omega) rfl]
    exact e_zero.2.2.2
  · rw [vst_odd k b h.1 h.2.2 (by omega), vst_even k b (by omega) (by omega) (by omega)]
    exact (e_odd _ (hod i (by omega) h.2.2)).2.2.2.1
  · rw [vst_even k b h.1 h.2.2 (by omega), vst_odd k b (by omega) (by omega) (by omega),
      hev i h.2.1 h.2.2]
    exact e_zero.2.2.2
  · subst h
    rw [vst_odd k b (by omega) (by omega) (by omega), vst_A k hk]
    exact (e_odd _ (hod _ (le_refl _) (by omega))).2.2.2.2
  · subst h
    rw [vst_A k hk, vst_F k hk]
    refine e_last _ _ (hod _ (le_refl _) (by omega)) ?_ (hpr (2 * k + 3) (by omega)).symm
    intro hc
    exact hwr (by rw [hc, hev 0 (by omega) rfl])

theorem add_cancel_C : ∀ a x y : Color, a + x = a + y → x = y := by decide

theorem add_self_C : ∀ a : Color, a + a = c0 := by decide

theorem hchR_w3 : ∀ i < 4, rq (w3Mid k) false + 1 ≤ ch k i ∨ rq (w3Mid k) false + 1 ≤ ch k (i + 1) := by
  intro i _; left; rw [rq_w3]; simp [ch]; omega

/-- **The coclosure condition.** -/
theorem w3_hco (hk : 2 ≤ k) : ∀ et : List Color,
    (cfmap (cfW3 k)).map.CcRingTrace (cfcontract (cfW3 k)) (cfring (cfW3 k)).reverse et →
    KempeCoclosure ((cfmap (cfW3 k)).map.RingTrace (cfring (cfW3 k)).reverse) et := by
  intro et ⟨c, hc', het⟩
  change (cpmap (mwProg (w3Mid k) false)).map.CcColoring
    (listMask (cfcontractMask (cfT2 (w3Mid k) false (LB k) (FB k) (ch k)))
      (ctrenum (mwProg (w3Mid k) false))) c at hc'
  change et = trace ((cpmap (mwProg (w3Mid k) false)).cpring.reverse.reverse.map c) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (mwProg (w3Mid k) false)).map.RingTrace
    (cpmap (mwProg (w3Mid k) false)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨g, hmap, hleg, hadj, hwr⟩ := t3_cc_ring (w3Mid_ne k) (hchR_w3 k) hc'
  erw [hmap]
  have hR : rq (w3Mid k) false + 1 = 2 * k + 5 := by rw [rq_w3]
  rw [hR] at hleg hadj hwr ⊢
  rw [w3Mid_len] at hleg
  set R := 2 * k + 5 with hRdef
  set H := g (R + (2 * k + 1 + 2))
  -- every foot has the hub color
  have foot : ∀ x, x < R → FP k x → g x = H := by
    intro x hx hf
    rcases hf with rfl | ⟨ho, h3, hx3⟩
    · exact hleg 0 (by omega) ((LB_iff k 0).mpr (Or.inl rfl)) 0 hx ((FB_iff k 0).mpr (Or.inl rfl))
        (wadj_w3' k (by omega) hx (Or.inl ⟨rfl, by omega⟩))
    by_cases h5 : x ≤ 5
    · exact hleg (2 * k + 1) (by omega) ((LB_iff k _).mpr (Or.inr (Or.inr rfl))) x hx
        ((FB_iff k x).mpr (Or.inr ⟨ho, h3, hx3⟩))
        (wadj_w3' k (by omega) hx (Or.inr ⟨by omega, x, Or.inr ⟨by omega, rfl⟩,
          by split_ifs <;> omega, by split_ifs <;> omega⟩))
    · exact hleg (2 * k + 5 - x) (by omega) ((LB_iff k _).mpr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
        x hx ((FB_iff k x).mpr (Or.inr ⟨ho, h3, hx3⟩))
        (wadj_w3' k (by omega) hx (Or.inr ⟨by omega, x, Or.inr ⟨by omega, rfl⟩,
          by split_ifs <;> omega, by split_ifs <;> omega⟩))
  -- the shifted frame word
  let G : ℕ → Color := fun i => g ((i + 3) % R)
  let F : ℕ → Color := fun i => H + G i
  have hG : ∀ i, i + 1 < R → G i ≠ G (i + 1) := by
    intro i hi
    simp only [G]
    by_cases h1 : i + 4 < R
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show i + 1 + 3 < R by omega)]
      have := hadj (i + 4) (by omega) h1
      rw [show i + 4 - 1 = i + 3 by omega] at this
      exact fun h => this (by rw [show i + 1 + 3 = i + 4 by omega] at h; exact h.symm)
    by_cases h2 : i + 4 = R
    · rw [Nat.mod_eq_of_lt (by omega), show i + 1 + 3 = R by omega, Nat.mod_self,
        show i + 3 = R - 1 by omega]
      exact fun h => hwr h.symm
    · rw [show (i + 3) % R = i + 3 - R by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
        show (i + 1 + 3) % R = i + 4 - R by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]
      have := hadj (i + 4 - R) (by omega) (by omega)
      rw [show i + 4 - R - 1 = i + 3 - R by omega] at this
      exact fun h => this h.symm
  have hGw : G (2 * k + 4) ≠ G 0 := by
    simp only [G]
    rw [show (2 * k + 4 + 3) % R = 2 by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega,
      Nat.mod_eq_of_lt (show 0 + 3 < R by omega)]
    have := hadj 3 (by omega) (by omega)
    exact fun h => this h.symm
  have hGe : ∀ i, i ≤ 2 * k + 2 → i % 2 = 0 → G i = H := by
    intro i hi he
    simp only [G]
    by_cases h : i ≤ 2 * k
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact foot _ (by omega) (Or.inr ⟨by omega, by omega, by omega⟩)
    · rw [show i = 2 * k + 2 by omega, show 2 * k + 2 + 3 = R by omega, Nat.mod_self]
      exact foot 0 (by omega) (Or.inl rfl)
  have hacc := vall_acc k hk F
    (fun i hi he => by simp only [F]; rw [hGe i hi he]; exact add_self_C H)
    (fun i hi he => hG i hi (add_cancel_C _ _ _ he))
    (fun he => hGw (add_cancel_C _ _ _ he))
  -- the ring word, as `c0 :: l`
  have hF0 : F 0 = c0 := by simp only [F]; rw [hGe 0 (by omega) rfl]; exact add_self_C H
  have hsplit : (range R).map F = c0 :: (range (2 * k + 4)).map (fun i => F (i + 1)) := by
    rw [hRdef, show 2 * k + 5 = 2 * k + 4 + 1 by omega, range_succ_eq_map, map_cons, map_map, hF0]; rfl
  have htr : (trace ((range R).map g)).rotate 3 = trace ((range R).map F) := by
    rw [← trace_rotate]
    have : ((range R).map g).rotate 3 = (range R).map G := by
      apply ext_getElem (by simp)
      intro i h1 h2
      simp only [length_rotate, length_map, length_range] at h1
      rw [getElem_rotate]
      simp [G]
    rw [this, show (range R).map F = ((range R).map G).map (H + ·) by rw [map_map]; rfl, trace_map_add]
  have hW : Sym.WordTr Sym.W656Cover.VallJ ((trace ((range R).map g)).rotate 3) := by
    refine ⟨(range (2 * k + 4)).map (fun i => F (i + 1)), ?_, ?_, ?_, ?_⟩
    · rw [← hsplit]; exact hacc
    · refine chain_range _ _ _ (fun _ => ?_) (fun i hi he => hG (i + 1) (by omega) (add_cancel_C _ _ _ he))
      intro he; exact hG 0 (by omega) (add_cancel_C H _ _ (by show F 0 = F (0 + 1); rw [hF0]; exact he))
    · have hl : ((range (2 * k + 4)).map (fun i => F (i + 1))).getLastD c0 = F (2 * k + 4) := by
        rw [show 2 * k + 4 = 2 * k + 3 + 1 by omega, range_succ]; simp
      rw [hl]
      intro he; exact hGw (add_cancel_C H _ _ (by show F (2 * k + 4) = F 0; rw [hF0]; exact he))
    · rw [htr, hsplit]
  have hz : (0 : Color) ∉ trace ((range R).map g) :=
    MW.zero_notin_trace R g (by omega)
      (fun p hp he => hadj (p + 1) (by omega) (by omega) (by rw [Nat.add_sub_cancel]; exact he.symm))
      (fun he => hwr he.symm)
  exact w3_kc_of_good k hk (by simp [hRdef]) hz (Sym.W656All.H _ hW)

/-- **A face of odd degree `2k + 3` (`k ≥ 2`) whose neighbors are, in cyclic order, a hexagon, a
pentagon, a hexagon and `2k` pentagons does not embed in a minimal counter-example.** -/
theorem not_embed_656 (hk : 2 ≤ k)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfW3 k)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfW3 k)).map Gm h
      {z | (cfmap (cfW3 k)).map.Kernel (cfring (cfW3 k)) z}) : False :=
  not_embed_t2_of_coclosure (good_w3 k hk) (w3_hco k hk) hmin hpre

end TH3
end FourColor

