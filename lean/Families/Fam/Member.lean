module

public import Fam.Words
public import Fam.Sym.Levels

@[expose] public section

/-!
# Every member of a family is reducible

`Piece.reducible` joins the parts. For a piece `P` with a contraction `X`, given

* an automaton `V` that accepts the ring words of the contracted member (`WordOK`),
* an automaton `V0` whose words extend to the inside (`ExtOK`, `covers`),
* the class certificate: color sums of words of `V` lead by Kempe chains to words of `V0`,

the member of length `n` is reducible for every long enough `n` of the right parity.
-/

namespace Fam

open _root_.List Color Fam.Sym
open FCT.Dred (Conf)
open FCT FCT.Map FCT.Dred.Conf

theorem leads_of_map {Q : List Color → Prop} {et : List Color} (g : Ren) (h : Leads Q (et.map g)) : Leads Q et :=
  fun S hS he => h S hS ((hS et he).1 g)

theorem trace_shift (x : Color) (l : List Color) : trace (l.map (· + x)) = trace l := by
  cases l with
  | nil => rfl
  | cons c l => rw [map_cons, trace_cons, trace_cons, ← steps_shift x c (l ++ [c]), map_append]; rfl

theorem exists_norm : ∀ a b c : Color, a ≠ b → ∃ g : Ren, g (b + a) = c1 ∧ g (c + a) ≠ c3 := by decide

/-- a coloring of the places round a ring gives a proper word -/
theorem chain_range (χ : ℕ → Color) : ∀ m i, (∀ j, i ≤ j → j < i + m → χ j ≠ χ (j + 1)) → Chain (χ i) ((range' (i + 1) m).map χ)
  | 0, _, _ => trivial
  | m + 1, i, h => ⟨h i le_rfl (by omega), chain_range χ m (i + 1) fun j h1 h2 => h j (by omega) (by omega)⟩

namespace Piece

variable {P : Piece} {X : Cut}

/-- everything checked for one half of a family, except the class certificate -/
structure Half (P : Piece) (X : Cut) (V0 V : VA) : Prop where
  ok : P.Ok
  cut : P.OkX X
  ext : ∃ steps lab, P.covers steps = true ∧ ExtOK P.l P.a steps lab V0
  word : ∃ t f ord ks C L Ms, P.WordOK X V t f ord ks C L Ms

/-- **Every long enough member of the right parity is reducible.** -/
theorem Half.reducible {V0 V : VA} (h : P.Half X V0 V) (H : ∀ et, WordTr V et → Leads (GoodTr V0) et) {n : ℕ}
    (hpar : n % 2 = X.s % 2) (hJ : P.J X + 2 ≤ P.a + n) : Reducible (P.conf n) := by
  obtain ⟨hP, hX, ⟨steps, lab, hc, hE⟩, t, f, ord, ks, C, L, Ms, hV⟩ := h
  have ha := hP.a_le
  have hs : X.s ≤ n ∧ 1 ≤ n := by unfold J at hJ; split_ifs at hJ <;> omega
  obtain ⟨hs, hn⟩ := hs
  have hk : 3 ≤ P.k n := by unfold k; omega
  refine reducible_of_sparse (valid hP hn) (conn hP hn) (csparse hP hn hX hpar) ⟨_, .inl ⟨X.s, 0, ⟨le_rfl, hs, rfl⟩, by decide, rfl⟩⟩
    fun Λ hR ψ h4 hne heq hΛ => ?_
  have hkc : (P.conf n).k = P.k n := conf_k n
  rw [hkc] at hR hΛ
  have hprop := (hR.proper _ hΛ).2.2
  have adj : ∀ i < P.k n, ψ i ≠ ψ ((i + 1) % P.k n) := by
    intro i hi
    simp only [FCT.Dred.properV, all_eq_true, mem_range, bne_iff_ne, ne_eq] at hprop
    have hj : (i + 1) % P.k n < P.k n := Nat.mod_lt _ (by omega)
    have hji : ((i + 1) % P.k n + P.k n - 1) % P.k n = i := by
      by_cases h : i + 1 = P.k n
      · rw [h, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 < P.k n), show i + 1 + P.k n - 1 = i + P.k n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have := hprop _ hj
    rw [hji, FCT.Dred.get_map_range _ hi, FCT.Dred.get_map_range _ hj] at this
    exact Ne.symm this
  obtain ⟨g, g1, g2⟩ := exists_norm (of (ψ 0)) (of (ψ 1)) (of (ψ 2)) fun e => by
    have := adj 0 (by omega)
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact this (of_inj (h4 _) (h4 _) e)
  let χ : ℕ → Color := fun x => g (of (ψ x) + of (ψ 0))
  have inj : ∀ {x y}, χ x = χ y → ψ x = ψ y := fun e => of_inj (h4 _) (h4 _) (add_right_cancel (g.apply_injective e))
  have hχ : P.Contracted X n χ := by
    refine ⟨fun y hy => ?_, fun y hy h1 h2 e => ?_, fun i hi e => adj i hi (inj e), by simp [χ], g1, g2⟩
    · obtain ⟨r, hr⟩ := rk_of hy
      have hm := (rk_lt hP hn hX hr).1
      have := heq y hy
      rw [eC_eq hm, face_eq hm, face_eq (edge_cases hP hn hm).1] at this
      simp only [χ, this]
    · have := hne y hy ((inner_iff hP hn hy).2 h1) h2
      rw [eC_eq hy, face_eq hy, face_eq (edge_cases hP hn hy).1] at this
      exact this (inj e)
  have acc := word_acc hP hX hn hχ hV hpar hJ
  have hr : (range (P.k n)).map χ = c0 :: (range' 1 (P.k n - 1)).map χ := by
    rw [range_eq_range', show P.k n = P.k n - 1 + 1 by omega, range'_succ, map_cons, hχ.c0]; rfl
  have ht : trace ((range (P.k n)).map χ) = (trace (((range (P.k n)).map ψ).map of)).map g := by
    rw [← trace_shift (of (ψ 0)) (((range (P.k n)).map ψ).map of), ← trace_map, map_map, map_map, map_map]; rfl
  have L : Leads (GoodTr V0) (trace ((range (P.k n)).map χ)) := H _ ⟨(range' 1 (P.k n - 1)).map χ, by rw [← hr]; exact acc, ?_, ?_, by rw [hr]⟩
  · rw [ht] at L
    obtain ⟨l, hl, hΛ'⟩ := exists_word hR (by omega) (W := V0.Acc) hΛ (leads_of_map g L)
    exact ⟨_, hΛ', good hP hc hE hn hl (by simpa using (hR.proper _ hΛ').1)⟩
  · have := chain_range χ (P.k n - 1) 0 fun j _ h2 => by
      have := hχ.adj j (by omega)
      rwa [Nat.mod_eq_of_lt (by omega)] at this
    rwa [hχ.c0] at this
  · have : ((range' 1 (P.k n - 1)).map χ).getLastD c0 = χ (P.k n - 1) := by
      rw [show P.k n - 1 = P.k n - 2 + 1 by omega, range'_concat, map_append]
      simp; congr 1; omega
    rw [this, ← hχ.c0]
    have := hχ.adj (P.k n - 1) (by omega)
    rwa [show P.k n - 1 + 1 = P.k n by omega, Nat.mod_self] at this

end Piece

end Fam
