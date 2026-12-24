module

public import Fam.Shape
public import FCT.Counted

@[expose] public section

/-!
# From sets of ring vectors to shapes

`RingSet k Λ` is what the base library proves about the colorings of the rest of a map, seen on the ring. Here it is read off on
the color sums round the ring: the set of these lists is `Stable`, that is, closed under renaming, and each of its lists has a
shape all of whose fillings are again in the set. `Leads P et` says that every stable set with `et` also meets `P`; it is
what the certificates of a family prove, for rings of every length at once.
-/

namespace Fam

open Color FCT.Dred

/-- closed under renamings and under the swaps of Kempe chains -/
def Stable (Q : List Color → Prop) : Prop :=
  ∀ et, Q et → (∀ g : Ren, Q (et.map g)) ∧ ∃ w, MS et w ∧ ∀ et', MS et' w → Q et'

/-- every stable set that holds `et` meets `P` -/
def Leads (P : List Color → Prop) (et : List Color) : Prop := ∀ Q, Stable Q → Q et → ∃ et', P et' ∧ Q et'

theorem steps_inj {c : Color} : ∀ {l m : List Color}, steps c l = steps c m → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [steps] at h
  | _ :: _, [], h => by simp [steps] at h
  | d :: l, e :: m, h => by
    simp only [steps, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : d = e := add_left_cancel h1
    subst this
    rw [steps_inj h2]

/-- the color at position `i`, read round the ring -/
def round (v : List ℕ) (i : ℕ) : Color := of (get v (i % v.length))

theorem trace_eq_seg {v : List ℕ} (h : 0 < v.length) : trace (v.map of) = seg (round v) 0 v.length := by
  obtain _ | ⟨x, l⟩ := v
  · simp at h
  rw [List.map_cons, trace_cons, ← steps_eq_seg]
  have h0 : round (x :: l) 0 = of x := by simp [round, FCT.Dred.get]
  rw [h0]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_append, List.length_map, List.length_singleton] at h1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | rfl
    · rw [List.getElem_append_left (by simpa using h3), List.getElem_map]
      simp [round, FCT.Dred.get, Nat.mod_eq_of_lt (show i + 1 < l.length + 1 by omega), h3]
    · simp [round, FCT.Dred.get]

theorem get_lt {v : List ℕ} (h : ∀ d ∈ v, d < 4) (i : ℕ) : get v i < 4 := by
  unfold FCT.Dred.get
  rcases Nat.lt_or_ge i v.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; decide

section
variable {k : ℕ} {Λ : List ℕ → Prop}

theorem blocks_of {v : List ℕ} (h4 : ∀ d ∈ v, d < 4) (hp : properV v.length v = true) {B : ℕ → ℕ → Prop}
    (hB : Adm v 1 B) : Blocks (round v) v.length fun i j => B (i % v.length) (j % v.length) := by
  have hl := get_lt h4
  have hx : ∀ i j, get v i ^^^ get v j < 4 := fun i j => Nat.xor_lt_two_pow (n := 2) (hl i) (hl j)
  have hm : ∀ i < v.length, i % v.length = i := fun i h => Nat.mod_eq_of_lt h
  have hs : ∀ i j, of (get v i) + of (get v j) = of (get v i ^^^ get v j) := fun i j => (of_xor (hl i) (hl j)).symm
  constructor
  · exact ⟨fun _ => hB.equiv.refl _, fun h => hB.equiv.symm h, fun h h' => hB.equiv.trans h h'⟩
  · intro i hi e
    have e := of_inj (hl _) (hl _) e
    simp only [properV, List.all_eq_true, List.mem_range, bne_iff_ne] at hp
    rw [hm i hi] at e
    rcases Nat.lt_or_ge (i + 1) v.length with h | h
    · refine hp (i + 1) h ?_
      rw [hm _ h] at e
      rw [show i + 1 + v.length - 1 = i + v.length by omega, Nat.add_mod_right, hm i hi]; exact e.symm
    · have : i + 1 = v.length := by omega
      refine hp 0 (by omega) ?_
      rw [this, Nat.mod_self] at e
      rw [show 0 + v.length - 1 = i by omega, hm i hi]; exact e.symm
  · intro i hi e
    have e : get v (i % v.length) ^^^ get v ((i + 1) % v.length) = 1 :=
      of_inj (hx _ _) (by decide) ((hs _ _).symm.trans e)
    rw [hm i hi] at e ⊢
    rcases Nat.lt_or_ge (i + 1) v.length with h | h
    · rw [hm _ h] at e ⊢
      exact hB.equiv.symm (hB.edge i h (by rw [Nat.xor_comm]; exact e))
    · have h : i + 1 = v.length := by omega
      rw [h, Nat.mod_self] at e ⊢
      have := hB.wrap (by omega)
      rw [show v.length - 1 = i by omega] at this
      exact hB.equiv.symm (this (by rw [Nat.xor_comm]; exact e))
  · intro i j _ _ h
    rcases Nat.eq_zero_or_pos v.length with h0 | h0
    · left; simp [round, FCT.Dred.get, List.eq_nil_of_length_eq_zero h0]
    rcases hB.cls _ _ (Nat.mod_lt _ h0) (Nat.mod_lt _ h0) h with e | e
    · left; exact (hs _ _).trans (by rw [e]; rfl)
    · right; exact (hs _ _).trans (by rw [e]; rfl)
  · intro i j l m h1 h2 h3 h4 h5 h6
    have E := hB.equiv
    rw [hm i (by omega), hm l (by omega)] at h5
    rw [hm j (by omega)] at h6 ⊢
    rw [hm i (by omega)]
    rcases Nat.lt_or_ge m v.length with h | h
    · rw [hm m h] at h6; exact hB.noncross i j l m h1 h2 h3 h h5 h6
    · rw [show m = v.length by omega, Nat.mod_self] at h6
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact E.symm h6
      · have := hB.noncross 0 i j l hi h1 h2 (by omega) (E.symm h6) h5
        exact E.trans (E.symm this) (E.symm h6)

theorem round_flip {v : List ℕ} (h4 : ∀ d ∈ v, d < 4) (S : ℕ → Bool) {i : ℕ} (hv : 0 < v.length) :
    round (flipL v 1 S) i = swapOn (round v) (fun p => S (p % v.length)) i := by
  unfold round swapOn
  rw [flipL_length, get_flipL (Nat.mod_lt _ hv)]
  dsimp only
  split
  · exact of_xor (get_lt h4 _) (by decide)
  · rfl

/-- the color sums of the vectors in `Λ` -/
def Sums (Λ : List ℕ → Prop) (et : List Color) : Prop := ∃ v, Λ v ∧ trace (v.map of) = et

theorem map_ren (g : Ren) {v : List ℕ} : (v.map fun x => (g (of x)).num).map of = (v.map of).map g := by
  simp [List.map_map, Function.comp_def]

/-- **What the base library proves about ring vectors makes their color sums stable.** -/
theorem stable_sums (hR : RingSet k Λ) (hk : 0 < k) : Stable (Sums Λ) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hl, h4, hp⟩ := hR.proper v hv
  subst hl
  constructor
  · intro g
    refine ⟨_, hR.perm v hv (fun x => (g (of x)).num) (fun _ _ => num_lt _) (fun x hx y hy e => ?_), ?_⟩
    · have := congrArg of e
      rw [of_num, of_num] at this
      exact of_inj hx hy (g.apply_injective this)
    · rw [map_ren, trace_map]
  · obtain ⟨B, hB, hF⟩ := hR.kempe v hv 1 (by decide) (by decide)
    obtain ⟨w, hw, H⟩ := (blocks_of h4 hp hB).exists_shape (by simp [round])
    refine ⟨w, by rw [trace_eq_seg hk]; exact hw, fun et' h' => ?_⟩
    obtain ⟨S, hS, rfl⟩ := H et' h'
    refine ⟨_, hF S fun i j hi hj hij => hS i j hi.le hj.le (by
      dsimp only; rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]; exact hij), ?_⟩
    rw [trace_eq_seg (by rw [flipL_length]; exact hk), flipL_length]
    have hS0 : ∀ p ≤ v.length, S (p % v.length) = S p := by
      intro p hp'
      rcases Nat.lt_or_eq_of_le hp' with h | rfl
      · rw [Nat.mod_eq_of_lt h]
      · rw [Nat.mod_self]; exact hS 0 _ (by omega) le_rfl (by simpa using hB.equiv.refl _)
    refine seg_congr fun i hi => ?_
    rw [round_flip h4 S hk, round_flip h4 S hk]
    exact congrArg₂ _ (swapOn_congr (hS0 _ (by omega))) (swapOn_congr (hS0 _ (by omega)))

/-- traces of the words in `W` (first color `c0`), up to a renaming -/
def Traces (W : List Color → Prop) (et : List Color) : Prop := ∃ (g : Ren) (l : List Color), W (c0 :: l) ∧ et = (trace (c0 :: l)).map g

theorem shift_mem (hR : RingSet k Λ) {v : List ℕ} (hv : Λ v) {x : ℕ} (hx : x < 4) : Λ (v.map (· ^^^ x)) := by
  refine hR.perm v hv _ (fun y hy => Nat.xor_lt_two_pow (n := 2) hy hx) (fun a _ b _ e => ?_)
  have := congrArg (· ^^^ x) e
  simpa [Nat.xor_assoc] using this

theorem steps_shift (x : Color) : ∀ (c : Color) (l : List Color), steps (c + x) (l.map (· + x)) = steps c l
  | _, [] => rfl
  | c, d :: l => by
    rw [List.map_cons, steps, steps, steps_shift x d l]
    congr 1
    revert c d x; decide

theorem word_mem (hR : RingSet k Λ) {l : List Color} (h : Sums Λ (trace (c0 :: l))) : Λ ((c0 :: l).map num) := by
  obtain ⟨v, hv, h⟩ := h
  obtain _ | ⟨x, r⟩ := v
  · simp only [List.map_nil, trace_cons] at h
    exact absurd (congrArg List.length h) (by simp [trace])
  have h4 := (hR.proper _ hv).2.1
  have hx : x < 4 := h4 x (by simp)
  have hm := shift_mem hR hv hx
  convert hm using 1
  have hr : r.map (fun y => of y + of x) = l := by
    have e : steps (of x + of x) ((r.map of ++ [of x]).map (· + of x)) = steps c0 (l ++ [c0]) := by
      rw [steps_shift]; exact h
    rw [add_self] at e
    have := steps_inj e
    rw [List.map_append, List.map_map] at this
    exact (List.append_inj' this rfl).1
  rw [← hr]
  simp only [List.map_cons, List.map_map, Nat.xor_self]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  have hy4 : y < 4 := h4 y (by simp [hy])
  change (of y + of x).num = _
  rw [← of_xor hy4 hx, num_of (Nat.xor_lt_two_pow (n := 2) hy4 hx)]

/-- **How a certificate is used.** If the color sums of a vector of `Λ` lead to the words `W`, then `Λ` holds a word of `W`. -/
theorem exists_word (hR : RingSet k Λ) (hk : 0 < k) {W : List Color → Prop} {v : List ℕ} (hv : Λ v)
    (hL : Leads (Traces W) (trace (v.map of))) : ∃ l, W (c0 :: l) ∧ Λ ((c0 :: l).map num) := by
  have hS := stable_sums hR hk
  obtain ⟨_, ⟨g, l, hW, rfl⟩, hQ⟩ := hL _ hS ⟨v, hv, rfl⟩
  refine ⟨l, hW, word_mem hR ?_⟩
  have := (hS _ hQ).1 g⁻¹
  rwa [List.map_map, show (⇑g⁻¹ ∘ ⇑g : Color → Color) = id by funext c; simp, List.map_id] at this

end

end Fam
