import FourColorGeometry.Fan.AdjEdges
import FourColor.CfContract

/-! # The kernel edges of a construction program, as named face pairs

`ctrE cp r k` lists the kernel edges of `cpmap cp` in the port's `ctrenum` order, each as
the pair of faces it joins (named by `r`, `k` as in `adjE`). `ctrband_eq_band` shows the
port's contract band `ctrband` is the set of faces met by the selected edges. -/

namespace FourColor

open _root_.List

def ctrE : CProg → List ℕ → List ℕ → List (ℕ × ℕ)
  | .R n :: cp, r, k => ctrE cp (rotrL n r) k
  | .Y :: [], _, _ => []
  | .Y :: s :: cp, b0 :: _ :: b2 :: mr, k => (b0, b2) :: ctrE (s :: cp) (b0 :: b2 :: mr) k
  | .H :: cp, b0 :: b1 :: mr, b1' :: km =>
      (b1, b1') :: (b0, b1') :: (mr.headD b0, b1') :: ctrE cp (b0 :: b1' :: mr) km
  | _, _, _ => []

/-- Faces met by the selected edges. -/
def band (l : List (Bool × (ℕ × ℕ))) (x : ℕ) : Bool :=
  l.any fun be => be.1 && (be.2.1 == x || be.2.2 == x)

theorem ctrE_support : ∀ (cp : CProg) (r k : List ℕ) (e : ℕ × ℕ), e ∈ ctrE cp r k →
    e.1 ∈ r ++ k ∧ e.2 ∈ r ++ k := by
  intro cp
  induction cp with
  | nil => intro r k e h; simp [ctrE] at h
  | cons s cp ih =>
    intro r k e h
    cases s with
    | R n =>
      obtain ⟨h1, h2⟩ := ih _ _ e h
      simp only [rotrL, mem_append, mem_rotate] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    | Y =>
      match cp, r, h with
      | [], _, h => simp [ctrE] at h
      | s' :: cp', b0 :: b1 :: b2 :: mr, h =>
        simp only [ctrE, mem_cons] at h
        rcases h with rfl | h
        · simp
        · obtain ⟨h1, h2⟩ := ih _ _ e h
          simp only [mem_append, mem_cons] at h1 h2 ⊢
          constructor <;> tauto
    | H =>
      match r, k, h with
      | b0 :: b1 :: mr, b1' :: km, h =>
        simp only [ctrE, mem_cons] at h
        rcases h with rfl | rfl | rfl | h
        · simp
        · simp
        · refine ⟨?_, by simp⟩
          cases mr <;> simp
        · obtain ⟨h1, h2⟩ := ih _ _ e h
          simp only [mem_append, mem_cons] at h1 h2 ⊢
          constructor <;> tauto
    | _ => simp [ctrE] at h

theorem band_zip_of_not_mem {cp : CProg} {r k : List ℕ} {x : ℕ} (hx : x ∉ r ++ k) (cm : List Bool) :
    band (cm.zip (ctrE cp r k)) x = false := by
  simp only [band, any_eq_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and, not_or]
  intro be hbe _
  have := ctrE_support cp r k be.2 (of_mem_zip hbe).2
  exact ⟨fun h => hx (h ▸ this.1), fun h => hx (h ▸ this.2)⟩

theorem three_le_cprsize' : ∀ cp : CProg, RYH cp → cp.getLast? = some .Y → 3 ≤ cprsize cp
  | [], _, h => by simp at h
  | [s], _, h => by simp at h; subst h; rfl
  | s :: t :: cp, hr, h => by
    have ih := three_le_cprsize' (t :: cp) hr.tail (by simpa using h)
    rcases hr s mem_cons_self with ⟨n, rfl⟩ | rfl | rfl <;> simp only [cprsize] at ih ⊢ <;> omega

theorem band_cons (b : Bool) (e : ℕ × ℕ) (l : List (Bool × (ℕ × ℕ))) (x : ℕ) :
    band ((b, e) :: l) x = ((b && (e.1 == x || e.2 == x)) || band l x) := by
  simp [band]

/-- **The contract band is the set of faces met by the selected kernel edges.** -/
theorem ctrband_eq_band : ∀ (cp : CProg) (r k : List ℕ) (cm : List Bool), RYH cp →
    cp.getLast? = some .Y → (r ++ k).Nodup → r.length = cprsize cp → k.length = cpksize cp →
    cm.length = ctrmsize cp →
    ctrband cp cm = ⟨r.map (band (cm.zip (ctrE cp r k))), k.map (band (cm.zip (ctrE cp r k)))⟩ := by
  intro cp
  induction cp with
  | nil => intro r k cm _ h; simp at h
  | cons s cp ih =>
    intro r k cm hcp hlast hnd hr hk hcm
    have ne_of {y : ℕ} {l : List ℕ} {x : ℕ} (hy : y ∉ l) (hx : x ∈ l) : (y == x) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hy (by rw [h]; exact hx))
    rcases hcp s mem_cons_self with ⟨n, rfl⟩ | rfl | rfl
    · -- R
      have hcpne : cp ≠ [] := by rintro rfl; simp at hlast
      have hlast' : cp.getLast? = some .Y := by
        obtain ⟨t, cp', rfl⟩ := exists_cons_of_ne_nil hcpne; simpa using hlast
      have hnd' : (rotrL n r ++ k).Nodup := by
        rw [rotrL]; exact ((rotate_perm r _).append_right k).nodup_iff.mpr hnd
      have hr' : (rotrL n r).length = cprsize cp := by simp [rotrL, hr, cprsize]
      rw [ctrband_R, ih _ _ cm hcp.tail hlast' hnd' hr' (by simpa [cpksize] using hk)
        (by simpa [ctrmsize] using hcm)]
      simp only [ctrE]
      rw [← rotrMask_map, rotate_rotrMask]
    · -- Y
      match cp, r, cm, hnd, hr, hcm with
      | [], r, cm, hnd, hr, _ =>
        have h3 : r.length = 3 := by simpa [cprsize] using hr
        have hk0 : k = [] := by simpa [cpksize] using hk
        subst hk0
        match r, h3 with
        | [a, b, c], _ => simp [ctrband_Y_nil, ctrE, band]
      | t :: cp', b0 :: b1 :: b2 :: mr, b :: cm', hnd, hr, hcm =>
        have hlast' : (t :: cp').getLast? = some .Y := by simpa using hlast
        have hr' : (b0 :: b2 :: mr).length = cprsize (t :: cp') := by
          simp only [cprsize, length_cons] at hr ⊢; omega
        simp only [cons_append, nodup_cons, mem_cons, mem_append, not_or] at hnd
        obtain ⟨⟨h01, h02, h0m, h0k⟩, ⟨h12, h1m, h1k⟩, ⟨h2m, h2k⟩, hrest⟩ := hnd
        have hnd' : (b0 :: b2 :: mr ++ k).Nodup := by
          simp only [cons_append, nodup_cons, mem_cons, mem_append, not_or]
          exact ⟨⟨h02, h0m, h0k⟩, ⟨h2m, h2k⟩, hrest⟩
        have IH := ih _ _ cm' hcp.tail hlast' hnd' hr' (by simpa [cpksize] using hk)
          (by simp only [ctrmsize, length_cons] at hcm; omega)
        simp only [map_cons] at IH ⊢
        rw [ctrband_Y_cons _ _ _ _ _ _ _ _ IH]
        have hb1 := band_zip_of_not_mem (cp := t :: cp') (r := b0 :: b2 :: mr) (k := k) (x := b1)
          (by simp only [cons_append, mem_cons, mem_append, not_or]
              exact ⟨Ne.symm h01, h12, h1m, h1k⟩) cm'
        rw [show ctrE (CpStep.Y :: t :: cp') (b0 :: b1 :: b2 :: mr) k =
          (b0, b2) :: ctrE (t :: cp') (b0 :: b2 :: mr) k from rfl, zip_cons_cons]
        generalize cm'.zip (ctrE (t :: cp') (b0 :: b2 :: mr) k) = E at hb1 ⊢
        have e10 : (b1 == b0) = false := beq_eq_false_iff_ne.mpr (Ne.symm h01)
        have e20 : (b2 == b0) = false := beq_eq_false_iff_ne.mpr (Ne.symm h02)
        have e01 : (b0 == b1) = false := beq_eq_false_iff_ne.mpr h01
        have e21 : (b2 == b1) = false := beq_eq_false_iff_ne.mpr (Ne.symm h12)
        have e02 : (b0 == b2) = false := beq_eq_false_iff_ne.mpr h02
        have mx : ∀ x ∈ mr, band ((b, (b0, b2)) :: E) x = band E x := by
          intro x hx; simp [band_cons, ne_of h0m hx, ne_of h2m hx]
        have kx : ∀ x ∈ k, band ((b, (b0, b2)) :: E) x = band E x := by
          intro x hx; simp [band_cons, ne_of h0k hx, ne_of h2k hx]
        rw [map_congr_left mx, map_congr_left kx]
        simp [band_cons, e01, e21, e02, hb1]
      | t :: cp', [], _, _, hr, _ => have := two_le_cprsize _ hcp.tail; simp [cprsize] at hr <;> omega
      | t :: cp', [_], _, _, hr, _ => have := two_le_cprsize _ hcp.tail; simp [cprsize] at hr <;> omega
      | t :: cp', [_, _], _, _, hr, _ =>
        have := two_le_cprsize _ hcp.tail; simp [cprsize] at hr <;> omega
      | t :: cp', _ :: _ :: _ :: _, [], _, _, hcm => simp [ctrmsize] at hcm
    · -- H
      have hcpne : cp ≠ [] := by rintro rfl; simp at hlast
      have hlast' : cp.getLast? = some .Y := by
        obtain ⟨t, cp', rfl⟩ := exists_cons_of_ne_nil hcpne; simpa using hlast
      have h3 := three_le_cprsize' cp hcp.tail hlast'
      match r, k, cm, hnd, hr, hk, hcm with
      | b0 :: b1 :: c :: t, b1' :: km, c1 :: c0 :: c2 :: cm', hnd, hr, hk, hcm =>
        simp only [cons_append, nodup_cons, mem_cons, mem_append, not_or] at hnd
        obtain ⟨⟨h01, h0c, h0t, h01', h0km⟩, ⟨h1c, h1t, h11', h1km⟩, ⟨hct, hc1', hckm⟩,
          hrest⟩ := hnd
        simp only [nodup_append, nodup_cons, mem_cons] at hrest
        obtain ⟨htnd, ⟨h1'km, hkmnd⟩, hdisj⟩ := hrest
        have ht1' : b1' ∉ t := fun h => hdisj _ h _ (Or.inl rfl) rfl
        have htkm : ∀ x ∈ t, x ∉ km := fun x hx hk' => hdisj _ hx _ (Or.inr hk') rfl
        have hnd' : (b0 :: b1' :: c :: t ++ km).Nodup := by
          simp only [cons_append, nodup_cons, mem_cons, mem_append, not_or, nodup_append]
          refine ⟨⟨h01', h0c, h0t, h0km⟩, ⟨Ne.symm hc1', ht1', h1'km⟩, ⟨hct, hckm⟩,
            htnd, hkmnd, fun x hx y hy hxy => htkm x hx (hxy ▸ hy)⟩
        have IH := ih _ _ cm' hcp.tail hlast' hnd' (by simpa [cprsize] using hr)
          (by simp only [cpksize, length_cons] at hk ⊢; omega)
          (by simp only [ctrmsize, length_cons] at hcm; omega)
        simp only [map_cons] at IH ⊢
        rw [ctrband_H_cons _ _ _ _ _ _ _ _ _ _ IH]
        have hb1 := band_zip_of_not_mem (cp := cp) (r := b0 :: b1' :: c :: t) (k := km) (x := b1)
          (by simp only [cons_append, mem_cons, mem_append, not_or]
              exact ⟨Ne.symm h01, h11', h1c, h1t, h1km⟩) cm'
        rw [show ctrE (CpStep.H :: cp) (b0 :: b1 :: c :: t) (b1' :: km) =
          (b1, b1') :: (b0, b1') :: (c, b1') :: ctrE cp (b0 :: b1' :: c :: t) km from rfl,
          zip_cons_cons, zip_cons_cons, zip_cons_cons]
        generalize cm'.zip (ctrE cp (b0 :: b1' :: c :: t) km) = E at hb1 ⊢
        have tx : ∀ x ∈ t, band ((c1, (b1, b1')) :: (c0, (b0, b1')) :: (c2, (c, b1')) :: E) x
            = band E x := by
          intro x hx; simp [band_cons, ne_of h0t hx, ne_of h1t hx, ne_of hct hx, ne_of ht1' hx]
        have kx : ∀ x ∈ km, band ((c1, (b1, b1')) :: (c0, (b0, b1')) :: (c2, (c, b1')) :: E) x
            = band E x := by
          intro x hx; simp [band_cons, ne_of h0km hx, ne_of h1km hx, ne_of hckm hx, ne_of h1'km hx]
        rw [map_congr_left tx, map_congr_left kx]
        have q : ∀ {x y : ℕ}, x ≠ y → (x == y) = false := fun h => beq_eq_false_iff_ne.mpr h
        simp only [band_cons, hb1, beq_self_eq_true, q h01, q (Ne.symm h01), q h0c, q (Ne.symm h0c),
          q h1c, q (Ne.symm h1c), q h01', q (Ne.symm h01'), q h11', q (Ne.symm h11'), q hc1',
          q (Ne.symm hc1'), Bool.or_false, Bool.false_or, Bool.and_false, Bool.and_true,
          Bool.or_true, Bool.true_or]
        cases c0 <;> cases c1 <;> cases c2 <;> simp
      | [], _, _, _, hr, _, _ => simp [cprsize] at hr; omega
      | [_], _, _, _, hr, _, _ => simp [cprsize] at hr; omega
      | [_, _], _, _, _, hr, _, _ => simp [cprsize] at hr; omega
      | _ :: _ :: _ :: _, [], _, _, _, hk, _ => simp [cpksize] at hk
      | _ :: _ :: _ :: _, _ :: _, [], _, _, _, hcm => simp [ctrmsize] at hcm
      | _ :: _ :: _ :: _, _ :: _, [_], _, _, _, hcm => simp [ctrmsize] at hcm
      | _ :: _ :: _ :: _, _ :: _, [_, _], _, _, _, hcm => simp [ctrmsize] at hcm

end FourColor
