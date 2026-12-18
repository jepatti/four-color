import FourColorGeometry.StromquistOneFan

/-!
# Stromquist's interior image theorem (Thm 1) and the 5-legger theorem (trace layer)

Stromquist (1975 thesis, Ch. II): if `B` contains an *interior image* of a D-irreducible
configuration `A`, then `B` is D-irreducible.  Corollaries: the **5-legger theorem** (a
configuration with an interior vertex adjacent to five or more ring vertices is
D-irreducible: it contains an interior image of the Pentagon) and the **gradient theorem**.

Trace form.  `gs : List ℕ` lists the gaps (all `≥ 1`): `A`'s ring has `gs.length`
vertices, `B`'s ring has `gs.sum`, and the `j`-th ring vertex of `A` sits at ring position
`gs[0] + … + gs[j-1]` of `B`.  `comp gs β` (segment sums) is the ring coloring of `A` read
off a ring coloring `β` of `B`.  `interior_image`: if every trace that extends into `B`
compresses to a trace that extends into `A` (whenever the compressed trace is a proper
coloring), and `A` is not D-reducible, then neither is `B`.

Proof: Stromquist's open set `W_B` = all `β` whose compression lies in `W_A`.  It is built
from `W_A` by two moves that keep Kempe-closure: subdividing a ring edge (`sub`, a
finite-prefix table checked by the kernel, as in `Stromquist2Ext`) and rotating (`rotSet`).
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-! ### Subdividing the first ring edge keeps Kempe-closure -/

/-- Big = old trace (prefix `e`), small = new trace (prefix `e1 e2`, `e1 + e2 = e`). -/
def relS : List Color → List Color → Bool
  | [e], [e1, e2] => decide (e ≠ 0 ∧ e1 ≠ 0 ∧ e2 ≠ 0 ∧ e1 + e2 = e)
  | _, _ => false

def witSTable : List ((List Color × List Color × Chromogram) × (Chromogram × Xf)) :=
  Gen.witSRaw.map fun r => (r.1, (r.2.1, ⟨r.2.2.1, r.2.2.2⟩))

theorem fcS : FC 1 2 relS witSTable = true := by decide +kernel

theorem relS_shape : ∀ eB eS : List Color, relS eB eS = true →
    ∃ e e1 e2, eB = [e] ∧ eS = [e1, e2] ∧ e ≠ 0 ∧ e1 ≠ 0 ∧ e2 ≠ 0 ∧ e1 + e2 = e := by
  intro eB eS h
  rcases eB with _ | ⟨e, _ | ⟨c, eB⟩⟩ <;>
    rcases eS with _ | ⟨e1, _ | ⟨e2, _ | ⟨d, eS⟩⟩⟩ <;> simp_all [relS]

theorem relS_nz (eB eS : List Color) (h : relS eB eS = true) :
    (∀ c ∈ eB, c ≠ 0) ∧ (∀ c ∈ eS, c ≠ 0) := by
  obtain ⟨e, e1, e2, rfl, rfl, h0, h1, h2, -⟩ := relS_shape eB eS h
  simp_all

theorem relS_perm : ∀ (g : EdgePerm) (e e1 e2 : Color),
    relS [g e] [g e1, g e2] = relS [e] [e1, e2] := by decide +kernel

theorem TrelS_perm (g : EdgePerm) (s b : List Color) (h : Trel 1 2 relS s b) :
    Trel 1 2 relS (s.map g) (b.map g) := by
  obtain ⟨eS, eB, t, rfl, rfl, -, -, hr⟩ := h
  obtain ⟨e, e1, e2, rfl, rfl, -⟩ := relS_shape _ _ hr
  exact ⟨[g e1, g e2], [g e], t.map g, by simp, by simp, rfl, rfl, by rw [relS_perm]; exact hr⟩

/-- The traces obtained from those of `W` by subdividing the first ring edge. -/
def sub (W : List Color → Prop) (x : List Color) : Prop := ∃ y, Trel 1 2 relS x y ∧ W y

theorem kclosed_sub {W : List Color → Prop} (hW : KempeClosed W) : KempeClosed (sub W) := by
  intro x ⟨y, hxy, hy⟩
  obtain ⟨hpy, w, hm, hall⟩ := hW y hy
  refine ⟨fun g => ⟨y.map g, TrelS_perm g x y hxy, hpy g⟩, ?_⟩
  obtain ⟨w', hw', hall'⟩ := Trel_lift fcS relS_nz x y hxy w hm
  exact ⟨w', hw', fun κ hκ => by
    obtain ⟨b', hT', hm'⟩ := hall' κ hκ
    exact ⟨b', hT', hall b' hm'⟩⟩

/-! ### Rotation keeps Kempe-closure -/

theorem kclosed_rotSet1 {U : List Color → Prop} (hU : KempeClosed U) :
    KempeClosed (rotSet 1 U) := by
  rintro t ⟨s, hs, rfl⟩
  obtain ⟨hp, w, hm, hall⟩ := hU s hs
  refine ⟨fun g => ⟨s.map g, hp g, List.map_rotate _ _ _⟩, gramRot^[1] w, ?_, ?_⟩
  · rw [matchg_gramRot_iter]; exact hm
  · intro κ hκ
    have hb := rotate_back' κ 1
    set κ' := κ.rotate (κ.length - 1 % κ.length)
    have hm' : matchg [] κ' w = true := by
      rw [← matchg_gramRot_iter w 1 κ', hb]; exact hκ
    exact ⟨κ', hall κ' hm', hb.symm⟩

theorem kclosed_rotSet : ∀ (j : ℕ) {U : List Color → Prop}, KempeClosed U →
    KempeClosed (rotSet j U)
  | 0, U, h => by rw [rotSet_zero]; exact h
  | j + 1, U, h => by rw [rotSet_succ]; exact kclosed_rotSet1 (kclosed_rotSet j h)

/-! ### Compression (segment sums) -/

/-- Segment sums of `β` for the gaps `gs`. -/
def comp : List ℕ → List Color → List Color
  | [], _ => []
  | g :: gs, β => (β.take g).sum :: comp gs (β.drop g)

theorem comp_length : ∀ (gs : List ℕ) (β : List Color), (comp gs β).length = gs.length
  | [], _ => rfl
  | _ :: gs, β => by simp [comp, comp_length gs]

theorem comp_ones : ∀ (k : ℕ) (β : List Color), β.length = k → comp (List.replicate k 1) β = β
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | k + 1, e :: β, h => by
    simp only [List.replicate_succ, comp, List.take_succ_cons, List.take_zero, List.sum_cons,
      List.sum_nil, add_zero, List.drop_succ_cons, List.drop_zero]
    rw [comp_ones k β (by simpa using h)]

theorem comp_append : ∀ (gs1 gs2 : List ℕ) (u v : List Color), u.length = gs1.sum →
    comp (gs1 ++ gs2) (u ++ v) = comp gs1 u ++ comp gs2 v
  | [], gs2, [], v, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | g :: gs1, gs2, u, v, h => by
    simp only [List.sum_cons] at h
    simp only [List.cons_append, comp]
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      comp_append gs1 gs2 (u.drop g) v (by simp; omega)]

theorem comp_single (g : ℕ) (u : List Color) (h : u.length = g) : comp [g] u = [u.sum] := by
  simp [comp, ← h]

theorem comp_rotate (g : ℕ) (rest : List ℕ) (y : List Color) (hy : y.length = g + rest.sum) :
    comp (rest ++ [g]) (y.rotate g) = (comp (g :: rest) y).rotate 1 := by
  rw [List.rotate_eq_drop_append_take (by omega), comp_append rest [g] _ _ (by simp; omega),
    comp_single g _ (by simp; omega)]
  simp [comp]

theorem comp_split (g : ℕ) (rest : List ℕ) (e1 e2 : Color) (t : List Color) :
    comp ((g + 1 + 1) :: rest) (e1 :: e2 :: t) = comp ((g + 1) :: rest) ((e1 + e2) :: t) := by
  show ((e1 :: e2 :: t).take (g + 1 + 1)).sum :: comp rest ((e1 :: e2 :: t).drop (g + 1 + 1)) =
    (((e1 + e2) :: t).take (g + 1)).sum :: comp rest (((e1 + e2) :: t).drop (g + 1))
  simp only [List.take_succ_cons, List.drop_succ_cons, List.sum_cons]
  rw [add_assoc]

theorem comp_sum : ∀ (gs : List ℕ) (β : List Color), β.length = gs.sum →
    (comp gs β).sum = β.sum
  | [], β, h => by
    have : β = [] := List.length_eq_zero_iff.mp (by simpa using h)
    simp [comp, this]
  | g :: gs, β, h => by
    simp only [comp, List.sum_cons]
    rw [comp_sum gs (β.drop g) (by simp at h ⊢; omega), List.sum_take_add_sum_drop]

theorem take_sum_comp : ∀ (gs : List ℕ) (β : List Color) (j : ℕ),
    (β.take (gs.take j).sum).sum = ((comp gs β).take j).sum
  | _, β, 0 => by simp
  | [], β, j + 1 => by simp [comp]
  | g :: gs, β, j + 1 => by
    simp only [List.take_succ_cons, List.sum_cons, comp]
    rw [List.take_add, List.sum_append, take_sum_comp gs (β.drop g) j]

/-! ### The open set of `B` -/

/-- `Claim gs`: every nonempty Kempe-closed set `W` of proper ring colorings of `A` has a
nonempty Kempe-closed set of ring colorings of `B` that all compress into `W`. -/
def Claim (gs : List ℕ) : Prop :=
  ∀ W : List Color → Prop, KempeClosed W → (∀ y, W y → AllTr gs.length y) → (∃ y, W y) →
    ∃ U : List Color → Prop, KempeClosed U ∧ (∃ x, U x) ∧
      ∀ x, U x → AllTr gs.sum x ∧ W (comp gs x)

theorem claim_ones (k : ℕ) : Claim (List.replicate k 1) := by
  intro W hW hWA hne
  refine ⟨W, hW, hne, fun x hx => ?_⟩
  have hA := hWA x hx
  simp only [List.length_replicate] at hA
  refine ⟨by simpa [List.sum_replicate] using hA, ?_⟩
  rw [comp_ones k x hA.1]; exact hx

theorem split_color' : ∀ e : Color, e ≠ 0 → ∃ a b : Color, a ≠ 0 ∧ b ≠ 0 ∧ a + b = e := by
  decide

/-- Move A: enlarge the first gap by one (subdivide the first ring edge of `B`). -/
theorem claim_grow (g : ℕ) (rest : List ℕ) (h : Claim ((g + 1) :: rest)) :
    Claim ((g + 1 + 1) :: rest) := by
  intro W hW hWA hne
  obtain ⟨U, hU, ⟨x0, hx0⟩, hUW⟩ := h W hW (by simpa using hWA) hne
  refine ⟨sub U, kclosed_sub hU, ?_, ?_⟩
  · obtain ⟨⟨hl, hnz, -⟩, -⟩ := hUW x0 hx0
    rcases x0 with _ | ⟨e, t⟩
    · simp only [List.length_nil, List.sum_cons] at hl; omega
    obtain ⟨a, b, ha, hb, hab⟩ := split_color' e (hnz e (by simp))
    exact ⟨a :: b :: t, e :: t, ⟨[a, b], [e], t, rfl, rfl, rfl, rfl, by
      simp [relS, ha, hb, hab, hnz e (by simp)]⟩, hx0⟩
  · rintro x ⟨y, ⟨eS, eB, t, rfl, rfl, -, -, hr⟩, hy⟩
    obtain ⟨e, e1, e2, rfl, rfl, he, he1, he2, hsum⟩ := relS_shape _ _ hr
    obtain ⟨⟨hl, hnz, hs⟩, hWy⟩ := hUW _ hy
    refine ⟨⟨by simp at hl ⊢; omega, ?_, ?_⟩, ?_⟩
    · intro c hc
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact he1
      · exact he2
      · exact hnz c (by simp [hc])
    · simp only [List.cons_append, List.nil_append, List.sum_cons] at hs ⊢
      rw [← add_assoc, hsum]; exact hs
    · simp only [List.cons_append, List.nil_append]
      rw [comp_split, hsum]; exact hWy

theorem claim_grow_n (rest : List ℕ) (h : Claim (1 :: rest)) :
    ∀ n, Claim ((n + 1) :: rest)
  | 0 => h
  | n + 1 => claim_grow n rest (claim_grow_n rest h n)

theorem allTr_rotate {m : ℕ} {x : List Color} (j : ℕ) (h : AllTr m x) : AllTr m (x.rotate j) :=
  ⟨by simp [h.1], fun c hc => h.2.1 c (List.mem_rotate.mp hc),
    by rw [(List.rotate_perm x j).sum_eq]; exact h.2.2⟩

/-- Move R: rotate (the first gap goes to the end). -/
theorem claim_rot (g : ℕ) (rest : List ℕ) (h : Claim (g :: rest)) : Claim (rest ++ [g]) := by
  intro W hW hWA hne
  set k := rest.length + 1 with hk
  have hlen : (rest ++ [g]).length = k := by simp [hk]
  -- `W` read from the last vertex of `A`
  set W' := rotSet (k - 1) W
  have hW' : KempeClosed W' := kclosed_rotSet _ hW
  have hW'A : ∀ y, W' y → AllTr (g :: rest).length y := by
    rintro y ⟨z, hz, rfl⟩
    have := hWA z hz
    rw [hlen] at this
    simpa [hk] using allTr_rotate (k - 1) this
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨U, hU, ⟨x0, hx0⟩, hUW⟩ := h W' hW' hW'A ⟨z0.rotate (k - 1), z0, hz0, rfl⟩
  refine ⟨rotSet g U, kclosed_rotSet g hU, ⟨x0.rotate g, x0, hx0, rfl⟩, ?_⟩
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨hyA, z, hz, hzy⟩ := hUW y hy
  have hzl : z.length = k := by have := hWA z hz; rw [hlen] at this; exact this.1
  refine ⟨?_, ?_⟩
  · have := allTr_rotate g hyA
    simpa [List.sum_append, Nat.add_comm] using this
  · rw [comp_rotate g rest y (by simpa using hyA.1), hzy, List.rotate_rotate,
      Nat.sub_add_cancel (by omega), ← hzl, List.rotate_length]
    exact hz

/-- `Claim` for every list of gaps `≥ 1`: first for `1, …, 1, d₁, …, dᵢ`. -/
theorem claim_ones_append : ∀ (ds : List ℕ), (∀ d ∈ ds, 1 ≤ d) →
    ∀ j, Claim (List.replicate j 1 ++ ds) := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil => intro _ j; simpa using claim_ones j
  | append_singleton ds d ih =>
    intro hd j
    have h1 : Claim (1 :: (List.replicate j 1 ++ ds)) := by
      have := ih (fun x hx => hd x (by simp [hx])) (j + 1)
      simpa [List.replicate_succ] using this
    have hd1 : 1 ≤ d := hd d (by simp)
    have h2 := claim_grow_n _ h1 (d - 1)
    rw [Nat.sub_add_cancel hd1] at h2
    have h3 := claim_rot d _ h2
    simpa [List.append_assoc] using h3

theorem claim_all (gs : List ℕ) (h : ∀ g ∈ gs, 1 ≤ g) : Claim gs := by
  simpa using claim_ones_append gs h 0

/-! ### The interior image theorem -/

theorem allTr_closed {k : ℕ} {W : List Color → Prop} (hW : KempeClosed W) :
    KempeClosed (fun x => W x ∧ AllTr k x) := by
  intro x ⟨hx, hl, hnz, hs⟩
  obtain ⟨hp, w, hm, hall⟩ := hW x hx
  refine ⟨fun g => ⟨hp g, by simp [hl], ?_, ?_⟩, w, hm, fun κ hκ => ⟨hall κ hκ, ?_, ?_, ?_⟩⟩
  · intro c hc h0
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hnz d hd (perm_inj g d 0 (by rw [h0, perm_zero]))
  · rw [sum_map_perm, hs, perm_zero]
  · rw [length_of_matchg _ _ _ hκ, ← length_of_matchg _ _ _ hm, hl]
  · exact fun c hc h0 => matchg_notMem_zero κ [] w hκ (h0 ▸ hc)
  · have hb := (matchg_balanced hm).2
    rw [hs] at hb
    exact sum_eq_zero_of_matchg (by simpa using hb) hκ

/-- **Stromquist's interior image theorem** (thesis 1975, Thm 1), trace layer.  If every
ring coloring of `B` that extends compresses (when proper) to one of `A` that extends,
and `A` is not D-reducible, then `B` is not D-reducible. -/
theorem interior_image (gs : List ℕ) (hpos : ∀ g ∈ gs, 1 ≤ g)
    (PA PB : List Color → Prop)
    (h : ∀ β, AllTr gs.sum β → PB β → (∀ c ∈ comp gs β, c ≠ 0) → PA (comp gs β))
    (hA : ¬ DRed gs.length PA) : ¬ DRed gs.sum PB := by
  intro hB
  apply hA
  intro α hα
  by_contra hco
  unfold KempeCoclosure at hco
  push Not at hco
  obtain ⟨W0, hW0, hW0α, hdis⟩ := hco
  obtain ⟨U, hU, ⟨x0, hx0⟩, hUW⟩ := claim_all gs hpos (fun x => W0 x ∧ AllTr gs.length x)
    (allTr_closed hW0) (fun y hy => hy.2) ⟨α, hW0α, hα⟩
  obtain ⟨x, hPB, hUx⟩ := hB x0 (hUW x0 hx0).1 U hU hx0
  obtain ⟨hxA, hW, hcA⟩ := hUW x hUx
  exact hdis _ (h x hxA hPB hcA.2.1) hW

/-! ### Corollaries -/

theorem take_sum_add (β : List Color) (a b : ℕ) :
    (β.take (a + b)).sum = (β.take a).sum + ((β.drop a).take b).sum := by
  rw [List.take_add, List.sum_append]

theorem pent_of_legs : ∀ s1 s2 s3 s4 s5 c : Color, s1 ≠ 0 → s2 ≠ 0 → s3 ≠ 0 → s4 ≠ 0 →
    s5 ≠ 0 → s1 + (s2 + (s3 + (s4 + s5))) = 0 →
    c ∉ [0, s1, s1 + s2, s1 + (s2 + s3), s1 + (s2 + (s3 + s4))] →
    pentB [s1, s2, s3, s4, s5] = true := by decide +kernel

/-- **The 5-legger theorem** (Stromquist 1975, corollary of Thm 1), trace layer.  Five ring
vertices of `B` (gaps `g1 … g5 ≥ 1`, read cyclically from position 0) are all adjacent to one
interior vertex, so every ring coloring that extends leaves one of the four colors off
them.  Then `B` is not D-reducible. -/
theorem five_legger (g1 g2 g3 g4 g5 : ℕ) (h1 : 1 ≤ g1) (h2 : 1 ≤ g2) (h3 : 1 ≤ g3)
    (h4 : 1 ≤ g4) (h5 : 1 ≤ g5) (PB : List Color → Prop)
    (hPB : ∀ β, AllTr (g1 + g2 + g3 + g4 + g5) β → PB β →
      ∃ c : Color, c ∉ [(β.take 0).sum, (β.take g1).sum, (β.take (g1 + g2)).sum,
        (β.take (g1 + g2 + g3)).sum, (β.take (g1 + g2 + g3 + g4)).sum]) :
    ¬ DRed (g1 + g2 + g3 + g4 + g5) PB := by
  have e : g1 + g2 + g3 + g4 + g5 = [g1, g2, g3, g4, g5].sum := by simp; omega
  rw [e]
  refine interior_image [g1, g2, g3, g4, g5] (by simp; omega) pent PB ?_ (by
    simpa using pent_not_dred)
  intro β hβ hP hnz
  obtain ⟨c, hc⟩ := hPB β (by rw [e]; exact hβ) hP
  have hsum : (comp [g1, g2, g3, g4, g5] β).sum = 0 := by
    rw [comp_sum _ _ hβ.1]; exact hβ.2.2
  have t1 := take_sum_comp [g1, g2, g3, g4, g5] β 1
  have t2 := take_sum_comp [g1, g2, g3, g4, g5] β 2
  have t3 := take_sum_comp [g1, g2, g3, g4, g5] β 3
  have t4 := take_sum_comp [g1, g2, g3, g4, g5] β 4
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
    at t1 t2 t3 t4
  simp only [Nat.add_assoc] at hc
  rw [t1, t2, t3, t4] at hc
  have hlen := comp_length [g1, g2, g3, g4, g5] β
  generalize comp [g1, g2, g3, g4, g5] β = cs at *
  rcases cs with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, cs⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
    List.take_zero] at hc hsum
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hnz
  exact pent_of_legs s1 s2 s3 s4 s5 c hnz.1 hnz.2.1 hnz.2.2.1 hnz.2.2.2.1 hnz.2.2.2.2 hsum hc

/-- **The gradient theorem** (Stromquist 1975, corollary of Thm 1), trace layer: `B` has one
more ring vertex than `A` (between ring positions 0 and 2), and its traces that extend give
traces of `A` that extend after merging the first two ring edges. -/
theorem gradient (n : ℕ) (PA PB : List Color → Prop)
    (h : ∀ e1 e2 t, AllTr (n + 2) (e1 :: e2 :: t) → PB (e1 :: e2 :: t) → e1 + e2 ≠ 0 →
      PA ((e1 + e2) :: t))
    (hA : ¬ DRed (n + 1) PA) : ¬ DRed (n + 2) PB := by
  have e1 : n + 2 = (2 :: List.replicate n 1).sum := by simp [List.sum_replicate]; omega
  have e2 : n + 1 = (2 :: List.replicate n 1).length := by simp
  rw [e1]
  refine interior_image _ (by simp) PA PB ?_ (by rw [← e2]; exact hA)
  intro β hβ hP hnz
  have hl : β.length = n + 2 := by rw [hβ.1]; simp [List.sum_replicate]; omega
  rcases β with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hl
  · simp at hl
  have ht : t.length = n := by simpa using hl
  simp only [comp, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
    List.drop_succ_cons, List.drop_zero] at hnz ⊢
  rw [comp_ones n t ht]
  rw [comp_ones n t ht] at hnz
  exact h a b t (by rw [e1]; exact hβ) hP (hnz _ (by simp))

/-! ### Control -/

/-- Control: if every ring coloring extends, the configuration is D-reducible, so the
`¬ DRed` conclusions above are not vacuous. -/
theorem dred_all (m : ℕ) : DRed m (AllTr m) := fun κ hκ _ _ hP' => ⟨κ, hκ, hP'⟩

end Stromquist
end FourColor
