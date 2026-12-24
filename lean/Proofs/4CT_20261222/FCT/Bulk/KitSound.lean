module

public import FCT.Bulk.Kit
public import FCT.Bulk.Pairs
public import FCT.Bulk.Assemble
public import FCT.Bulk.NetCheck
public import FCT.Counted

@[expose] public section

/-!
# A round of a kit is sound

`mkKit` says what each mask of a kit has to be; `KitOK.round`: a round never removes a word that comes from a coloring of the remainder,
given the checks of the ring size.
-/

namespace FCT.Bulk

open Dred

/-- The masks of a tree of pairs in block `j` -/
def mkTr (n j : ℕ) : Pt → Tr
  | .nil => .nil
  | .leaf => .leaf
  | .node a b c s => match Nat.ble b j with
    | true => .two (ch n j * 2 ^ (a - 1)) (ymask n j a) (ch n j * 2 ^ (b - 1)) (ymask n j b) (mkTr n j c) (mkTr n j s)
    | false => .one (ch n j * 2 ^ (a - 1)) (ymask n j a) (mkTr n j c) (mkTr n j s)

/-- First edges are not the closing edge, and edges count from 1. -/
def Pt.ok (j : ℕ) : Pt → Bool
  | .nil => true
  | .leaf => true
  | .node a b c s => Nat.ble 1 a && Nat.ble a j && Nat.ble 1 b && c.ok j && s.ok j

theorem Pt.ok_mono {j j' : ℕ} (hj : j ≤ j') : ∀ {t : Pt}, t.ok j = true → t.ok j' = true
  | .nil, _ => rfl
  | .leaf, _ => rfl
  | .node a b c s, h => by
    simp only [ok, Bool.and_eq_true, Nat.ble_eq] at *
    exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2.trans hj⟩, h.1.1.2⟩, ok_mono hj h.1.2⟩, ok_mono hj h.2⟩

def mkBlks (n : ℕ) (pt : ℕ → Pt) : ℕ → List Blk
  | 0 => []
  | j + 1 => ⟨off n (j + 1), ones (bsize n (j + 1)), mkTr n (j + 1) (pt (mOf (j + 1)))⟩ :: mkBlks n pt j

def trNet (n a b : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | q + 1 => ((b - a) * 3 ^ q, plane n q a) :: trNet n a b q

def mkKit (n : ℕ) (B : List (ℕ × ℕ)) (pt : ℕ → Pt) : Kit :=
  ⟨B, B.reverse, trNet n 1 2 n, trNet n 0 1 n, trNet n 0 2 n, mkBlks n pt n⟩

theorem net_trNet (n a b : ℕ) : ∀ q S, net (trNet n a b q) S = trAll n a b q S
  | 0, _ => rfl
  | q + 1, _S => net_trNet n a b q _

theorem cut_eq {f : ℕ → ℕ} (h : f 0 = 0) (S : ℕ) : cut f S = f S := by
  unfold cut
  split
  · rename_i e; rw [Nat.eq_of_beq_eq_true e, h]
  · rfl

theorem sat_zero (n j : ℕ) : ∀ G, sat n j G 0 = 0
  | [] => rfl
  | _ :: _ => rfl

theorem stay_zero (n j : ℕ) : ∀ Gs, stay n j 0 Gs = 0
  | [] => rfl
  | G :: Gs => by simp only [stay, sat_zero, stay_zero n j Gs]; rfl

theorem stay_append (n j X : ℕ) (Hs : List (List (List ℕ))) : ∀ Gs, stay n j X (Gs ++ Hs) = stay n j X Gs ||| stay n j X Hs
  | [] => (Nat.zero_or _).symm
  | G :: Gs => by
    change sat n j G X ||| stay n j X (Gs ++ Hs) = (sat n j G X ||| stay n j X Gs) ||| _
    rw [stay_append n j X Hs Gs, Nat.or_assoc]

theorem sat_cons (n j : ℕ) (T : List ℕ) (G : List (List ℕ)) (S : ℕ) : sat n j (T :: G) S = sat n j G (S &&& gapp n j T S) := by
  simp only [sat]
  split
  · rename_i e; rw [Nat.eq_of_beq_eq_true e, Nat.zero_and, sat_zero]
  · rfl

theorem stay_map (n j : ℕ) (T : List ℕ) (X : ℕ) : ∀ Gs, stay n j X (Gs.map (T :: ·)) = stay n j (X &&& gapp n j T X) Gs
  | [] => rfl
  | G :: Gs => by
    simp only [List.map_cons, stay]
    rw [sat_cons, stay_map n j T X Gs]

theorem run_mkTr {n j : ℕ} : ∀ {t : Pt}, t.ok j = true → ∀ S, (mkTr n j t).run S = stay n j S t.paths
  | .nil, _, _ => rfl
  | .leaf, _, S => (Nat.or_zero S).symm
  | .node a b c s, h, S => by
    simp only [Pt.ok, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨-, ha⟩, -⟩, hc⟩, hs⟩ := h
    have ha' : Nat.ble a j = true := by rw [Nat.ble_eq]; exact ha
    simp only [mkTr, Pt.paths, stay_append, stay_map]
    have h0 : (mkTr n j c).run 0 = 0 := by rw [run_mkTr hc, stay_zero]
    split
    · rename_i hb
      change cut (mkTr n j c).run (S &&& dswap (dswap S _ _) _ _) ||| (mkTr n j s).run S = _
      rw [cut_eq h0, run_mkTr hc, run_mkTr hs]
      simp only [gapp, tog, ha', hb]
    · rename_i hb
      change cut (mkTr n j c).run (S &&& dswap S _ _) ||| (mkTr n j s).run S = _
      rw [cut_eq h0, run_mkTr hc, run_mkTr hs]
      simp only [gapp, tog, ha', hb]

theorem rem_mkBlks {n : ℕ} {pt : ℕ → Pt} (X : ℕ) : ∀ J, (∀ j, 1 ≤ j → j ≤ J → (pt (mOf j)).ok j = true) →
    rem X (mkBlks n pt J) = remAll (fun m => (pt m).paths) n X J
  | 0, _ => rfl
  | J + 1, h => by
    have ih := rem_mkBlks (n := n) X J fun j h1 h2 => h j h1 (by omega)
    have hok := h (J + 1) (by omega) le_rfl
    have hb : Blk.run ⟨off n (J + 1), ones (bsize n (J + 1)), mkTr n (J + 1) (pt (mOf (J + 1)))⟩ X =
        remBlk (fun m => (pt m).paths) n (J + 1) X := by
      simp only [Blk.run, remBlk, run_mkTr hok]
      rfl
    change rem X (mkBlks n pt J) ||| Blk.run _ X = _
    rw [ih, hb]
    rfl

theorem round_mkKit {n : ℕ} {B : List (ℕ × ℕ)} {pt : ℕ → Pt} (h : ∀ j, 1 ≤ j → j ≤ n → (pt (mOf j)).ok j = true) (L : ℕ) :
    (mkKit n B pt).round L = round (fun m => (pt m).paths) n B L := by
  simp only [Kit.round, mkKit, rem_mkBlks _ n h, net_trNet]
  rfl

/-! ### Soundness -/

theorem _root_.FCT.Dred.RingSet.ringVec {n : ℕ} {Λ : List ℕ → Prop} (h : RingSet (n + 1) Λ) (v : List ℕ) (hv : Λ v) : RingVec n v :=
  ringVec_of_proper (h.proper v hv).1 (h.proper v hv).2.1 (h.proper v hv).2.2

/-- The step `f` never removes a word that comes from a coloring of the remainder. -/
def Sound (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ Λ : List ℕ → Prop, RingSet (n + 1) Λ → ∀ L, (∀ v, Λ v → L.testBit (dI v n) = true) →
    ∀ v, Λ v → (f L).testBit (dI v n) = true

/-- All pairs of paths start at 1 or later. -/
theorem Pt.pos_of_ok {j : ℕ} : ∀ {t : Pt}, t.ok j = true → ∀ G ∈ t.paths, ∀ T ∈ G, ∀ s ∈ T, 1 ≤ s
  | .nil, _, G, hG => by simp [paths] at hG
  | .leaf, _, G, hG => by
    simp only [paths, List.mem_singleton] at hG
    subst hG; simp
  | .node a b c s, h, G, hG => by
    simp only [ok, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨h1, ha⟩, h2⟩, hc⟩, hs⟩ := h
    simp only [paths, List.mem_append, List.mem_map] at hG
    rcases hG with ⟨G', hG', rfl⟩ | hG
    · intro T hT
      rcases List.mem_cons.1 hT with rfl | hT
      · intro s hs; simp at hs; omega
      · exact pos_of_ok hc G' hG' T hT
    · exact pos_of_ok hs G hG

/-- The checks of a ring size: `K` is the kit made from the network `B` and the trees `pt`, and all of its masks are right. -/
structure KitOK (n : ℕ) (K : Kit) (B : List (ℕ × ℕ)) (Q : ℕ → ℕ → ℕ) (Qall : ℕ) (pt : ℕ → Pt) : Prop where
  hn : n ≤ 40
  net : netWFb B = true
  plane : ∀ q < n, ∀ c < 3, FCT.Bulk.net B (FCT.Bulk.plane n q c) = Q q c
  all : FCT.Bulk.net B (ones (3 ^ n)) = Qall
  cov : ∀ j ≤ n, covAll (mOf j) (pt (mOf j)) = true
  tree : ∀ m, (pt m).ok (2 * m - 1) = true
  blk : ∀ j, 1 ≤ j → j ≤ n → BlockOK Q Qall n j
  clos : closOK n = true
  eq : K = mkKit n B pt

theorem KitOK.round {n : ℕ} {K : Kit} {B : List (ℕ × ℕ)} {Q : ℕ → ℕ → ℕ} {Qall : ℕ} {pt : ℕ → Pt} (h : KitOK n K B Q Qall pt) :
    Sound n K.round := by
  obtain ⟨hn, hB, hQ, hA, hpt, hp, hok, hcl, hK⟩ := h
  intro Λ hR L hL v hv
  have hΛ := hR.ringVec
  rw [hK, round_mkKit fun j _ _ => Pt.ok_mono (by unfold mOf; omega) (hp (mOf j))]
  have hlt : ∀ i, wordsOf n Λ i → i < 3 ^ n := by
    rintro _ ⟨u, hu, rfl⟩; exact dI_lt (hΛ u hu).2.1 (hΛ u hu).2.2.1
  refine round_sound hn (netWF_of_b _ hB) hQ hA _ hok hcl ?_ hlt (kone_pairs hpt hR.kempe hΛ) (rclosed_of_perm hΛ hR.perm) ?_ _ ⟨v, hv, rfl⟩
  · intro m G hG T hT s hs
    exact Pt.pos_of_ok (hp m) G hG T hT s hs
  · rintro _ ⟨u, hu, rfl⟩; exact hL u hu

end FCT.Bulk
