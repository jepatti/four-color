import FourColorGeometry.Sym.JoinCover

/-!
# Faster backward table check: forward successor lookup

`ckBwd` scans the whole table row of the next state for a matching code (quadratic). With a forward successor
oracle `Nxt` the matching code is computed (state from the oracle, component kept, color = old color + letter) and
only looked up. `kNxt`: the oracle for `comps V0 h K acc`, from a forward tree `KF` of `K` (checked once against
`K.KR`) and a forward tree `G0T` of `V0` (checked once against `V0.E`).
-/

set_option linter.all false

namespace FourColor.Sym.Quot

open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse
open FourColor.Sym.Hint (ceq)

structure Nxt (Bs : List VA) where
  nx : ℕ → ℕ → Color → List ℕ
  hN : ∀ i v c v', v' ∈ nx i v c → (v, c, v') ∈ (Bs.getD i VA.empty).E

def code (v i : ℕ) (c : Color) : ℕ := 32 * v + 4 * i + cn c

theorem cn_lt (c : Color) : cn c < 4 := by cases c <;> simp [cn]

theorem ci_code {v i : ℕ} {c : Color} (hi : i < 8) : ci (code v i c) = i := by
  have := cn_lt c
  unfold ci code
  omega

theorem vi_code {v i : ℕ} {c : Color} (hi : i < 8) : vi (code v i c) = v := by
  have := cn_lt c
  unfold vi code
  omega

theorem ofn_code {v i : ℕ} {c : Color} : ofn (code v i c) = c := by
  have h : code v i c = 4 * (8 * v + i) + cn c := by unfold code; ring
  rw [h, ofn_key]

theorem ci_lt (x : ℕ) : ci x < 8 := Nat.mod_lt _ (by decide)

theorem add_add_self (a e : Color) : a + (a + e) = e := by cases a <;> cases e <;> rfl

def ckBwd2 {Bs : List VA} (O : Orc Bs) (N : Nxt Bs) (G : Color → ST) (Gs : List ℕ) (Gf : ℕ) (tab : ST) : Bool :=
  (Gs.all fun p => (tab.cols p).any fun x => ceq (ofn x) c0 && O.so (ci x) (vi x)) &&
  ([c0, c1, c2, c3].all fun e => (G e).rows.all fun a => !(Nat.beq a.1 Gf) && a.2.all fun p' =>
    (tab.cols a.1).all fun x =>
      bif Nat.beq p' Gf then O.ao (ci x) (vi x) && ceq e (ofn x)
      else (N.nx (ci x) (vi x) (ofn x + e)).any fun v' =>
        (tab.cols p').any (Nat.beq (code v' (ci x) (ofn x + e))))

theorem bwdT2_run {Bs : List VA} {O : Orc Bs} {N : Nxt Bs} {G : Color → ST} {Gs : List ℕ} {Gf : ℕ} {tab : ST}
    (h : ckBwd2 O N G Gs Gf tab = true) :
    ∀ (et : List Color) (p x : ℕ), x ∈ tab.cols p → et ≠ [] → RunG (toGA G) p et Gf →
      ∃ l f, f ∈ (Bs.getD (ci x) VA.empty).acc ∧ Run (Bs.getD (ci x) VA.empty).E (vi x) l f ∧
        pairmap (· + ·) (ofn x) (l ++ [c0]) = et
  | [], _, _, _, hne, _ => absurd rfl hne
  | e :: et, p, x, hx, _, hr => by
    have h0 := h
    unfold ckBwd2 at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, h2⟩ := h
    have hrow : ∀ (e : Color) (a : ℕ × List ℕ), a ∈ (G e).rows →
        (!(Nat.beq a.1 Gf) && a.2.all fun p' => (tab.cols a.1).all fun x =>
          bif Nat.beq p' Gf then O.ao (ci x) (vi x) && ceq e (ofn x)
          else (N.nx (ci x) (vi x) (ofn x + e)).any fun v' =>
            (tab.cols p').any (Nat.beq (code v' (ci x) (ofn x + e)))) = true := by
      intro e a ha
      have he : e ∈ [c0, c1, c2, c3] := by cases e <;> simp
      exact List.all_eq_true.1 (List.all_eq_true.1 h2 e he) a ha
    obtain ⟨p2, hm, hr'⟩ := hr
    obtain ⟨cs, hcs, hp2⟩ := mem_rows_of_mem hm
    have k := hrow e _ hcs
    simp only [Bool.and_eq_true] at k
    have k2 := List.all_eq_true.1 (List.all_eq_true.1 k.2 p2 hp2) x hx
    by_cases hg : p2 = Gf
    · subst hg
      rw [Nat.beq_refl] at k2
      simp only [cond_true, Bool.and_eq_true] at k2
      have het : et = [] := by
        cases et with
        | nil => rfl
        | cons y et =>
          obtain ⟨p3, hm3, -⟩ := hr'
          obtain ⟨cs3, hcs3, -⟩ := mem_rows_of_mem hm3
          have k3 := hrow y _ hcs3
          simp only [Bool.and_eq_true, Nat.beq_refl, Bool.not_true] at k3
          exact absurd k3.1 (by decide)
      subst het
      refine ⟨[], vi x, O.hA _ _ k2.1, rfl, ?_⟩
      have : e = ofn x := ceq_iff.1 k2.2
      subst this
      simp [pairmap]
    · have hb : Nat.beq p2 Gf = false := by
        cases hb : Nat.beq p2 Gf with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hg
      rw [hb] at k2
      simp only [cond_false, List.any_eq_true] at k2
      obtain ⟨v', hv', x2, hx2, hbe⟩ := k2
      have hx2e : x2 = code v' (ci x) (ofn x + e) := (nbeq_iff.1 hbe).symm
      have hne : et ≠ [] := by
        rintro rfl
        exact hg hr'
      obtain ⟨l, f, hf, hrl, hpm⟩ := bwdT2_run h0 et p2 x2 hx2 hne hr'
      rw [hx2e, ci_code (ci_lt x)] at hf
      rw [hx2e, ci_code (ci_lt x), vi_code (ci_lt x)] at hrl
      rw [hx2e, ofn_code] at hpm
      refine ⟨(ofn x + e) :: l, f, hf, ⟨v', N.hN _ _ _ _ hv', hrl⟩, ?_⟩
      · have hpm' : pairmap (· + ·) (ofn x + e) (l ++ [c0]) = et := hpm
        simp only [List.cons_append, pairmap, hpm', add_add_self]

theorem bwdT2 {Bs : List VA} {O : Orc Bs} {N : Nxt Bs} {G : Color → ST} {Gs : List ℕ} {Gf : ℕ} {tab : ST}
    (h : ckBwd2 O N G Gs Gf tab = true) {et : List Color} {p : ℕ} (hp : p ∈ Gs) (hne : et ≠ [])
    (hr : RunG (toGA G) p et Gf) : ∃ i l, (Bs.getD i VA.empty).Acc (c0 :: l) ∧ trace (c0 :: l) = et := by
  have h0 := h
  unfold ckBwd2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨x, hx, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 h.1 p hp)
  simp only [Bool.and_eq_true] at k
  have hc : ofn x = c0 := ceq_iff.1 k.1
  obtain ⟨s, hs, hE⟩ := O.hS _ _ k.2
  obtain ⟨l, f, hf, hrl, hpm⟩ := bwdT2_run h0 et p x hx hne hr
  rw [hc] at hpm
  exact ⟨ci x, l, ⟨s, hs, f, hf, vi x, hE, hrl⟩, by rw [trace_cons]; exact hpm⟩

/-! ### the successor oracle for the joined components -/

/-- every forward edge of `KF` is a reverse edge of `KR` -/
def ckKF (KF KR : ST) : Bool :=
  KF.rows.all fun a => a.2.all fun v' => (KR.cols (4 * v' + a.1 % 4)).any (Nat.beq (a.1 / 4))

/-- every forward edge of `G0T` is an edge of `V0` -/
def ckG0 (G0T : ST) (V0 : VA) : Bool :=
  G0T.rows.all fun a => a.2.all fun v' => edgeB V0.E (a.1 / 4) (ofn a.1) v'

theorem cn_mod (k : ℕ) : cn (ofn k) = k % 4 := cn_ofn k

theorem kf_sound {KF KR : ST} (h : ckKF KF KR = true) {v v' : ℕ} {c : Color}
    (hm : v' ∈ KF.cols (4 * v + cn c)) : (v, c, v') ∈ redgesOf KR := by
  obtain ⟨cs, hrow, hv⟩ := ST.mem_rows_of_cols hm
  have k := List.all_eq_true.1 (List.all_eq_true.1 h _ hrow) v' hv
  obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 k
  have hk : (4 * v + cn c) % 4 = cn c := by have := cn_lt c; omega
  have hd : (4 * v + cn c) / 4 = v := key_div v c
  simp only [hk, hd] at hy hyv
  have : v = y := nbeq_iff.1 hyv
  subst this
  exact mem_redges hy

theorem g0_sound {G0T : ST} {V0 : VA} (h : ckG0 G0T V0 = true) {v v' : ℕ} {c : Color}
    (hm : v' ∈ G0T.cols (4 * v + cn c)) : (v, c, v') ∈ V0.E := by
  obtain ⟨cs, hrow, hv⟩ := ST.mem_rows_of_cols hm
  have k := List.all_eq_true.1 (List.all_eq_true.1 h _ hrow) v' hv
  rw [key_div, ofn_key] at k
  exact edgeB_iff.1 k

def kNxt (V0 : VA) (h : EdgePerm) (K : KA) (accT : ST) (KF G0T : ST)
    (hKF : ckKF KF K.KR = true) (hG0 : ckG0 G0T V0 = true) : Nxt (comps V0 h K (accOf accT)) where
  nx i v c :=
    bif Nat.beq i 0 then G0T.cols (4 * v + cn (h⁻¹ c))
    else bif Nat.blt i 7 then KF.cols (4 * v + cn ((permOf i)⁻¹ c)) else []
  hN := by
    intro i v c v' hm
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, cond_true] at hm
      rw [comps_zero]
      exact List.mem_map.2 ⟨(v, h⁻¹ c, v'), g0_sound hG0 hm, by simp⟩
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, cond_false] at hm
      by_cases h7 : i < 7
      · have : Nat.blt i 7 = true := (Nat.blt_eq ▸ h7 : _)
        rw [this] at hm
        simp only [cond_true] at hm
        rw [comps_mid (by omega) h7]
        exact List.mem_map.2 ⟨(v, (permOf i)⁻¹ c, v'), kf_sound hKF hm, by simp⟩
      · have : Nat.blt i 7 = false := by
          cases hh : Nat.blt i 7 with
          | false => rfl
          | true => exact absurd (by simpa using hh) h7
        rw [this] at hm
        simp at hm

theorem stepP_of2 {V0 : VA} {K : KA} {cs : List Cls} {c : Cls} {accT KF G0T : ST}
    {hKF : ckKF KF K.KR = true} {hG0 : ckG0 G0T V0 = true}
    {W : Edges} {G : Color → ST} {Ws Gs : List ℕ} {Wf Gf : ℕ} {T : CT} {S : AStore}
    {tabF : List (ℕ × Color × ℕ)} {tabB : ST}
    (hfwd : FwdOK c.Vf W Ws Wf tabF)
    (hchk : Sparse.Check W G Ws Wf Gs Gf T S)
    (hbwd : ckBwd2 (kOrc V0 c.h K accT) (kNxt V0 c.h K accT KF G0T hKF hG0) G Gs Gf tabB = true)
    (hgf : Gf ∉ Gs)
    (hlow : ∀ u, (K.va (accOf accT)).Acc u → ∃ c' ∈ lower cs c.lev, ∃ a : EdgePerm, c'.Vf.Acc (u.map a)) :
    StepP V0 cs c := by
  intro l hacc hc hl w hm
  obtain ⟨p, hp, hr⟩ := fwd hfwd hacc hc hl
  obtain ⟨et', hm', i, hi, hr'⟩ := Sparse.cert_sound hchk hp hr hm
  have hne : et' ≠ [] := by
    rintro rfl
    have : i = Gf := hr'
    exact hgf (this ▸ hi)
  obtain ⟨j, l', hacc', htr⟩ := bwdT2 hbwd hi hne hr'
  refine ⟨l', htr ▸ hm', ?_⟩
  by_cases hj : j = 0
  · subst hj
    rw [comps_zero] at hacc'
    exact ⟨V0, List.mem_cons_self, acc_ren hacc'⟩
  · by_cases h7 : j < 7
    · rw [comps_mid (by omega) h7] at hacc'
      obtain ⟨c', hc', a, ha⟩ := hlow _ (acc_ren hacc')
      rw [List.map_map] at ha
      have he : (⇑a ∘ ⇑(permOf j)⁻¹) = ⇑(a * (permOf j)⁻¹) := by funext x; simp [EdgePerm.mul_apply]
      rw [he] at ha
      refine ⟨c'.Vf.ren (c.h⁻¹ * (a * (permOf j)⁻¹)⁻¹), List.mem_cons_of_mem _ ?_, ren_acc_any ha _⟩
      exact List.mem_flatMap.2 ⟨c', hc', List.mem_map.2 ⟨_, mem_allPerms _, rfl⟩⟩
    · rw [comps_big (by omega)] at hacc'
      obtain ⟨s, hs, -⟩ := hacc'
      simp [VA.empty] at hs


/-! ### table versions of the color renamings (no group-instance unfolding in the kernel) -/

def einv : EdgePerm → Color → Color
  | .e123, c => c
  | .e132, c => EdgePerm.e132 c
  | .e213, c => EdgePerm.e213 c
  | .e231, c => EdgePerm.e312 c
  | .e312, c => EdgePerm.e231 c
  | .e321, c => EdgePerm.e321 c

theorem einv_eq : ∀ (g : EdgePerm) (c : Color), einv g c = g⁻¹ c := by decide

def pinvT (i : ℕ) (c : Color) : Color :=
  bif Nat.beq i 1 then c else bif Nat.beq i 2 then einv .e132 c else bif Nat.beq i 3 then einv .e213 c
  else bif Nat.beq i 4 then einv .e231 c else bif Nat.beq i 5 then einv .e312 c else einv .e321 c

theorem pinvT_eq {i : ℕ} (h1 : 0 < i) (h7 : i < 7) (c : Color) : pinvT i c = (permOf i)⁻¹ c := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  all_goals (rw [← einv_eq]; cases c <;> rfl)

def kOrc2 (V0 : VA) (h : EdgePerm) (K : KA) (accT : ST) : Orc (comps V0 h K (accOf accT)) where
  eo i v c v' :=
    bif Nat.beq i 0 then edgeB V0.E v (einv h c) v'
    else Nat.blt i 7 && (K.KR.cols (4 * v' + cn (pinvT i c))).any (Nat.beq v)
  ao := (kOrc V0 h K accT).ao
  so := (kOrc V0 h K accT).so
  sto := (kOrc V0 h K accT).sto
  hE := by
    intro i v c v' hh
    apply (kOrc V0 h K accT).hE
    by_cases hi : i = 0
    · subst hi
      simp only [kOrc, Nat.beq_refl, cond_true] at hh ⊢
      rwa [einv_eq] at hh
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [kOrc, hb, cond_false, Bool.and_eq_true, Nat.blt_eq] at hh ⊢
      obtain ⟨h7, hh⟩ := hh
      rw [pinvT_eq (by omega) h7] at hh
      exact ⟨h7, hh⟩
  hA := (kOrc V0 h K accT).hA
  hS := (kOrc V0 h K accT).hS
  hSt := (kOrc V0 h K accT).hSt

def kNxt2 (V0 : VA) (h : EdgePerm) (K : KA) (accT : ST) (KF G0T : ST)
    (hKF : ckKF KF K.KR = true) (hG0 : ckG0 G0T V0 = true) : Nxt (comps V0 h K (accOf accT)) where
  nx i v c :=
    bif Nat.beq i 0 then G0T.cols (4 * v + cn (einv h c))
    else bif Nat.blt i 7 then KF.cols (4 * v + cn (pinvT i c)) else []
  hN := by
    intro i v c v' hm
    apply (kNxt V0 h K accT KF G0T hKF hG0).hN
    by_cases hi : i = 0
    · subst hi
      simp only [kNxt, Nat.beq_refl, cond_true] at hm ⊢
      rwa [einv_eq] at hm
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [kNxt, hb, cond_false] at hm ⊢
      by_cases h7 : i < 7
      · have : Nat.blt i 7 = true := by simpa using h7
        rw [this] at hm ⊢
        simp only [cond_true] at hm ⊢
        rwa [pinvT_eq (by omega) h7] at hm
      · have : Nat.blt i 7 = false := by
          cases hh : Nat.blt i 7 with
          | false => rfl
          | true => exact absurd (by simpa using hh) h7
        rw [this] at hm
        simp at hm

/-- `stepP_of2` for any oracles over the joined components. -/
theorem stepP_gen {V0 : VA} {K : KA} {cs : List Cls} {c : Cls} {accT : ST}
    (O : Orc (comps V0 c.h K (accOf accT))) (N : Nxt (comps V0 c.h K (accOf accT)))
    {W : Edges} {G : Color → ST} {Ws Gs : List ℕ} {Wf Gf : ℕ} {T : CT} {S : AStore}
    {tabF : List (ℕ × Color × ℕ)} {tabB : ST}
    (hfwd : FwdOK c.Vf W Ws Wf tabF)
    (hchk : Sparse.Check W G Ws Wf Gs Gf T S)
    (hbwd : ckBwd2 O N G Gs Gf tabB = true)
    (hgf : Gf ∉ Gs)
    (hlow : ∀ u, (K.va (accOf accT)).Acc u → ∃ c' ∈ lower cs c.lev, ∃ a : EdgePerm, c'.Vf.Acc (u.map a)) :
    StepP V0 cs c := by
  intro l hacc hc hl w hm
  obtain ⟨p, hp, hr⟩ := fwd hfwd hacc hc hl
  obtain ⟨et', hm', i, hi, hr'⟩ := Sparse.cert_sound hchk hp hr hm
  have hne : et' ≠ [] := by
    rintro rfl
    have : i = Gf := hr'
    exact hgf (this ▸ hi)
  obtain ⟨j, l', hacc', htr⟩ := bwdT2 hbwd hi hne hr'
  refine ⟨l', htr ▸ hm', ?_⟩
  by_cases hj : j = 0
  · subst hj
    rw [comps_zero] at hacc'
    exact ⟨V0, List.mem_cons_self, acc_ren hacc'⟩
  · by_cases h7 : j < 7
    · rw [comps_mid (by omega) h7] at hacc'
      obtain ⟨c', hc', a, ha⟩ := hlow _ (acc_ren hacc')
      rw [List.map_map] at ha
      have he : (⇑a ∘ ⇑(permOf j)⁻¹) = ⇑(a * (permOf j)⁻¹) := by funext x; simp [EdgePerm.mul_apply]
      rw [he] at ha
      refine ⟨c'.Vf.ren (c.h⁻¹ * (a * (permOf j)⁻¹)⁻¹), List.mem_cons_of_mem _ ?_, ren_acc_any ha _⟩
      exact List.mem_flatMap.2 ⟨c', hc', List.mem_map.2 ⟨_, mem_allPerms _, rfl⟩⟩
    · rw [comps_big (by omega)] at hacc'
      obtain ⟨s, hs, -⟩ := hacc'
      simp [VA.empty] at hs


end FourColor.Sym.Quot
