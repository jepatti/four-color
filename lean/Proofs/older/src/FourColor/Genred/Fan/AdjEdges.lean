import FourColor.CfMap

/-! # The face-adjacency graph of a construction program, as an edge list

`adjE cp r k` lists the adjacent face pairs of `cpmap cp`, with the ring faces named by
`r` and the kernel faces by `k`.  It is a plain fold of the program (no upward pass).
`cpadj_eq_nbr` shows the port's adjacency masks are exactly neighbourhoods in this graph,
so one symbolic fold gives the whole adjacency matrix of a parametric family. -/

namespace FourColor

open _root_.List

/-- Inverse rotation of a list of names (the name-level `rotrMask`). -/
def rotrL (n : ℕ) (l : List ℕ) : List ℕ := l.rotate (l.length - n % l.length)

/-- The adjacency edges of `cpmap cp`, faces named by ring names `r` and kernel names `k`. -/
def adjE : CProg → List ℕ → List ℕ → List (ℕ × ℕ)
  | [], [x, y], _ => [(x, y)]
  | .R n :: cp, r, k => adjE cp (rotrL n r) k
  | .Y :: cp, b0 :: b1 :: b2 :: mr, k => (b1, b0) :: (b1, b2) :: adjE cp (b0 :: b2 :: mr) k
  | .H :: cp, b0 :: b1 :: mr, b1' :: km =>
      (b1, b0) :: (b1, b1') :: (b1, mr.headD b0) :: adjE cp (b0 :: b1' :: mr) km
  | _, _, _ => []

/-- `x` has a neighbour in `S`. -/
def nbr (E : List (ℕ × ℕ)) (S : ℕ → Bool) (x : ℕ) : Bool :=
  E.any fun e => (e.1 == x && S e.2) || (e.2 == x && S e.1)

theorem nbr_cons (e : ℕ × ℕ) (E : List (ℕ × ℕ)) (S : ℕ → Bool) (x : ℕ) :
    nbr (e :: E) S x = (((e.1 == x && S e.2) || (e.2 == x && S e.1)) || nbr E S x) := by
  simp [nbr]

/-- The steps the fold understands. -/
def RYH (cp : CProg) : Prop := ∀ s ∈ cp, (∃ n, s = .R n) ∨ s = .Y ∨ s = .H

theorem RYH.tail {s : CpStep} {cp : CProg} (h : RYH (s :: cp)) : RYH cp :=
  fun t ht => h t (mem_cons_of_mem _ ht)

theorem two_le_cprsize : ∀ cp : CProg, RYH cp → 2 ≤ cprsize cp
  | [], _ => le_rfl
  | s :: cp, h => by
    have ih := two_le_cprsize cp h.tail
    rcases h s mem_cons_self with ⟨n, rfl⟩ | rfl | rfl <;> simp [cprsize] <;> omega

/-- Edges only join named faces. -/
theorem adjE_support : ∀ (cp : CProg) (r k : List ℕ) (x y : ℕ), (x, y) ∈ adjE cp r k →
    x ∈ r ++ k ∧ y ∈ r ++ k := by
  intro cp
  induction cp with
  | nil =>
    intro r k x y h
    match r, h with
    | [a, b], h => simp [adjE] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons s cp ih =>
    intro r k x y h
    cases s with
    | R n =>
      obtain ⟨h1, h2⟩ := ih _ _ x y h
      simp only [rotrL, mem_append, mem_rotate] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    | Y =>
      match r, h with
      | b0 :: b1 :: b2 :: mr, h =>
        simp only [adjE, mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
        · simp
        · simp
        · obtain ⟨h1, h2⟩ := ih _ _ x y h
          simp only [mem_append, mem_cons] at h1 h2 ⊢
          constructor <;> tauto
    | H =>
      match r, k, h with
      | b0 :: b1 :: mr, b1' :: km, h =>
        simp only [adjE, mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
        · simp
        · simp
        · refine ⟨by simp, ?_⟩
          cases mr <;> simp
        · obtain ⟨h1, h2⟩ := ih _ _ x y h
          simp only [mem_append, mem_cons] at h1 h2 ⊢
          constructor <;> tauto
    | _ => simp [adjE] at h

theorem nbr_adjE_of_not_mem {cp : CProg} {r k : List ℕ} {x : ℕ} (hx : x ∉ r ++ k) (S : ℕ → Bool) :
    nbr (adjE cp r k) S x = false := by
  simp only [nbr, any_eq_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and]
  intro e he
  have := adjE_support cp r k e.1 e.2 he
  exact ⟨fun h => absurd (h ▸ this.1) hx, fun h => absurd (h ▸ this.2) hx⟩

theorem rotrMask_map (n : ℕ) (r : List ℕ) (f : ℕ → Bool) :
    rotrMask n (r.map f) = (rotrL n r).map f := by
  simp [rotrMask, rotrL, map_rotate]

/-- **The adjacency masks are neighbourhoods in the edge graph.** For distinct names, the
port's `cpadj` of the mask of a set `S` marks exactly the faces with a neighbour in `S`. -/
theorem cpadj_eq_nbr : ∀ (cp : CProg) (r k : List ℕ) (S : ℕ → Bool), RYH cp → (r ++ k).Nodup →
    r.length = cprsize cp → k.length = cpksize cp →
    cpadj ⟨r.map S, k.map S⟩ cp =
      ⟨r.map (nbr (adjE cp r k) S), k.map (nbr (adjE cp r k) S)⟩ := by
  intro cp
  induction cp with
  | nil =>
    intro r k S _ hnd hr hk
    match r, k, hnd, hr, hk with
    | [x, y], [], hnd, _, _ =>
      have hxy : x ≠ y := by simp at hnd; exact hnd
      simp [cpadj_nil, adjE, nbr, hxy, Ne.symm hxy]
  | cons s cp ih =>
    intro r k S hcp hnd hr hk
    rcases hcp s mem_cons_self with ⟨n, rfl⟩ | rfl | rfl
    · -- R
      have hnd' : (rotrL n r ++ k).Nodup := by
        rw [rotrL]; exact ((rotate_perm r _).append_right k).nodup_iff.mpr hnd
      have hr' : (rotrL n r).length = cprsize cp := by simp [rotrL, hr, cprsize]
      rw [cpadj_R, rotrMask_map, ih _ _ S hcp.tail hnd' hr' (by simpa [cpksize] using hk)]
      simp only [adjE]
      rw [← rotrMask_map, rotate_rotrMask]
    · -- Y
      have h2 := two_le_cprsize cp hcp.tail
      match r, hnd, hr with
      | b0 :: b1 :: b2 :: mr, hnd, hr =>
        have hr' : (b0 :: b2 :: mr).length = cprsize cp := by simp [cprsize] at hr ⊢; omega
        have hnd' : (b0 :: b2 :: mr ++ k).Nodup := by
          simp only [cons_append] at hnd ⊢
          exact (nodup_cons.mp hnd).2 |> fun h => by
            simp only [nodup_cons, mem_cons, mem_append, not_or] at hnd h ⊢; tauto
        have IH := ih _ _ S hcp.tail hnd' hr' (by simpa [cpksize] using hk)
        simp only [map_cons] at IH ⊢
        rw [cpadj_Y_of _ _ _ _ _ _ _ _ _ _ IH]
        have hb1 := nbr_adjE_of_not_mem (cp := cp) (r := b0 :: b2 :: mr) (k := k) (x := b1)
          (by simp only [cons_append, nodup_cons, mem_cons, mem_append] at hnd ⊢; tauto) S
        simp only [cons_append, nodup_cons, mem_cons, mem_append, not_or] at hnd
        obtain ⟨⟨h01, h02, h0m⟩, ⟨h12, h1m⟩, ⟨h2m, -⟩⟩ := hnd
        rw [show adjE (CpStep.Y :: cp) (b0 :: b1 :: b2 :: mr) k =
          (b1, b0) :: (b1, b2) :: adjE cp (b0 :: b2 :: mr) k from rfl]
        generalize adjE cp (b0 :: b2 :: mr) k = E at hb1 ⊢
        have e10 : (b1 == b0) = false := beq_eq_false_iff_ne.mpr (Ne.symm h01)
        have e01 : (b0 == b1) = false := beq_eq_false_iff_ne.mpr h01
        have e20 : (b2 == b0) = false := beq_eq_false_iff_ne.mpr (Ne.symm h02)
        have e02 : (b0 == b2) = false := beq_eq_false_iff_ne.mpr h02
        have e12 : (b1 == b2) = false := beq_eq_false_iff_ne.mpr h12
        have e21 : (b2 == b1) = false := beq_eq_false_iff_ne.mpr (Ne.symm h12)
        simp only [nbr_cons, CfMask.mk.injEq, cons.injEq]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp [e10, e20, Bool.or_comm]
        · simp [e01, e21, hb1]
        · simp [e02, e12, Bool.or_comm]
        · apply map_congr_left
          intro x hx
          have a0 : (b0 == x) = false := beq_eq_false_iff_ne.mpr (fun h => h0m.1 (h ▸ hx))
          have a1 : (b1 == x) = false := beq_eq_false_iff_ne.mpr (fun h => h1m.1 (h ▸ hx))
          have a2 : (b2 == x) = false := beq_eq_false_iff_ne.mpr (fun h => h2m.1 (h ▸ hx))
          simp [nbr_cons, a0, a1, a2]
        · apply map_congr_left
          intro x hx
          have a0 : (b0 == x) = false := beq_eq_false_iff_ne.mpr (fun h => h0m.2 (h ▸ hx))
          have a1 : (b1 == x) = false := beq_eq_false_iff_ne.mpr (fun h => h1m.2 (h ▸ hx))
          have a2 : (b2 == x) = false := beq_eq_false_iff_ne.mpr (fun h => h2m.2 (h ▸ hx))
          simp [nbr_cons, a0, a1, a2]
      | [], _, hr => simp [cprsize] at hr <;> omega
      | [_], _, hr => simp [cprsize] at hr <;> omega
      | [_, _], _, hr => simp [cprsize] at hr <;> omega
    · -- H
      match r, k, hnd, hr, hk with
      | b0 :: b1 :: mr, b1' :: km, hnd, hr, hk =>
        have hr' : (b0 :: b1' :: mr).length = cprsize cp := by simpa [cprsize] using hr
        have hk' : km.length = cpksize cp := by simpa [cpksize] using hk
        simp only [cons_append, nodup_cons, mem_append, nodup_append, mem_cons, not_or] at hnd
        obtain ⟨⟨h01, h0m, h01', h0k⟩, ⟨h1m, h11', h1k⟩, hmr, ⟨h1'k, hkm⟩, hall⟩ := hnd
        have h1'm : b1' ∉ mr := fun h => hall _ h _ (Or.inl rfl) rfl
        have hmk : ∀ a ∈ mr, a ∉ km := fun a ha hk => hall _ ha _ (Or.inr hk) rfl
        have hnd' : (b0 :: b1' :: mr ++ km).Nodup := by
          simp only [cons_append, nodup_cons, mem_append, nodup_append, mem_cons, not_or]
          exact ⟨⟨h01', h0m, h0k⟩, ⟨h1'm, h1'k⟩, hmr, hkm, fun a ha b hb h => hmk a ha (h ▸ hb)⟩
        have IH := ih _ _ S hcp.tail hnd' hr' hk'
        simp only [map_cons] at IH ⊢
        rw [cpadj_H_of _ _ _ _ _ _ _ _ _ _ IH]
        have hb1 := nbr_adjE_of_not_mem (cp := cp) (r := b0 :: b1' :: mr) (k := km) (x := b1)
          (by simp only [cons_append, mem_cons, mem_append, not_or]
              exact ⟨Ne.symm h01, h11', h1m, h1k⟩) S
        rw [show adjE (CpStep.H :: cp) (b0 :: b1 :: mr) (b1' :: km) =
          (b1, b0) :: (b1, b1') :: (b1, mr.headD b0) :: adjE cp (b0 :: b1' :: mr) km from rfl]
        generalize adjE cp (b0 :: b1' :: mr) km = E at hb1 ⊢
        have e10 : (b1 == b0) = false := beq_eq_false_iff_ne.mpr (Ne.symm h01)
        have e01 : (b0 == b1) = false := beq_eq_false_iff_ne.mpr h01
        have e1'0 : (b1' == b0) = false := beq_eq_false_iff_ne.mpr (Ne.symm h01')
        have e01' : (b0 == b1') = false := beq_eq_false_iff_ne.mpr h01'
        have e11' : (b1 == b1') = false := beq_eq_false_iff_ne.mpr h11'
        have e1'1 : (b1' == b1) = false := beq_eq_false_iff_ne.mpr (Ne.symm h11')
        have ne_of {y : ℕ} {l : List ℕ} {x : ℕ} (hy : y ∉ l) (hx : x ∈ l) : (y == x) = false :=
          beq_eq_false_iff_ne.mpr (fun h => hy (by rw [h]; exact hx))
        cases mr with
        | nil =>
          simp only [headD_nil, map_nil]
          have kx : ∀ x ∈ km, nbr ((b1, b0) :: (b1, b1') :: (b1, b0) :: E) S x = nbr E S x := by
            intro x hx
            simp [nbr_cons, ne_of h0k hx, ne_of h1k hx, ne_of h1'k hx]
          rw [map_congr_left kx]
          simp [nbr_cons, cpadjTail, e10, e01, e1'0, e01', e11', e1'1, hb1]
          cases S b0 <;> cases S b1 <;> cases S b1' <;> cases nbr E S b0 <;> cases nbr E S b1' <;> simp
        | cons c t =>
          simp only [headD_cons, map_cons]
          have hct : c ∉ t := (nodup_cons.mp hmr).1
          have hck : c ∉ km := hmk c mem_cons_self
          have h0c : (b0 == c) = false := ne_of h0m mem_cons_self
          have h1c : (b1 == c) = false := ne_of h1m mem_cons_self
          have h1'c : (b1' == c) = false := ne_of h1'm mem_cons_self
          have hc0 : (c == b0) = false :=
            beq_eq_false_iff_ne.mpr (fun h => h0m (by rw [← h]; exact mem_cons_self))
          have hc1 : (c == b1) = false :=
            beq_eq_false_iff_ne.mpr (fun h => h1m (by rw [← h]; exact mem_cons_self))
          have hc1' : (c == b1') = false :=
            beq_eq_false_iff_ne.mpr (fun h => h1'm (by rw [← h]; exact mem_cons_self))
          have kx : ∀ x ∈ km, nbr ((b1, b0) :: (b1, b1') :: (b1, c) :: E) S x = nbr E S x := by
            intro x hx
            simp [nbr_cons, ne_of h0k hx, ne_of h1k hx, ne_of h1'k hx, ne_of hck hx]
          have tx : ∀ x ∈ t, nbr ((b1, b0) :: (b1, b1') :: (b1, c) :: E) S x = nbr E S x := by
            intro x hx
            have h0t : b0 ∉ t := fun h => h0m (mem_cons_of_mem _ h)
            have h1t : b1 ∉ t := fun h => h1m (mem_cons_of_mem _ h)
            have h1't : b1' ∉ t := fun h => h1'm (mem_cons_of_mem _ h)
            simp [nbr_cons, ne_of h0t hx, ne_of h1t hx, ne_of h1't hx, ne_of hct hx]
          rw [map_congr_left kx, map_congr_left tx]
          simp [nbr_cons, cpadjTail, e10, e01, e1'0, e01', e11', e1'1, hc0, hc1, hc1', h0c, h1c, h1'c,
            hb1]
          cases S b0 <;> cases S b1 <;> cases S b1' <;> cases S c <;> cases nbr E S b0 <;>
            cases nbr E S b1' <;> cases nbr E S c <;> simp
      | [], _, _, hr, _ => have := two_le_cprsize cp hcp.tail; simp [cprsize] at hr <;> omega
      | [_], _, _, hr, _ => have := two_le_cprsize cp hcp.tail; simp [cprsize] at hr <;> omega
      | _ :: _ :: _, [], _, _, hk => simp [cpksize] at hk

end FourColor
