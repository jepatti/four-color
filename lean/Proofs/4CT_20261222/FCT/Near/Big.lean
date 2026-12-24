module

public import FCT.Near.Use
public import FCT.Big

@[expose] public section

/-!
# Placements beside a hub of large degree

A configuration that does not contain the hub and touches less than eleven of its spokes is laid out by `dev` without
using the degree of the hub. So its letters never occur at any hub of a minimal counterexample.
-/
namespace FCT.Near
open FCT.Dred FCT.Map FCT.Cap FCT.LD Function

theorem big_par {p : ℕ} (h : p < 56) : get bigA.par p = stdPar 11 p := by
  simp [Dred.get, bigA, List.getD_eq_getElem?_getD, h]

theorem big_poff {p : ℕ} (h : p < 56) : zget bigA.poff p = bigOff p := by
  simp [zget, bigA, List.getD_eq_getElem?_getD, h]

theorem big_tab : ∀ r < 11, ∀ p < 56, p ≠ 0 → rotP 11 r p < 56 ∧ rotP 11 r p ≠ 0 ∧ stdPar 11 (rotP 11 r p) < rotP 11 r p ∧
    stdPar 11 p < p ∧ (p ≤ 11 → stdPar 11 (rotP 11 r p) = 0) ∧
    (11 < p → (stdPar 11 p ≠ 0 ∧ stdPar 11 p ≤ 11) ∧ stdPar 11 (rotP 11 r p) = rotP 11 r (stdPar 11 p) ∧
      bigOff (rotP 11 r p) = stdOff 11 p) := by
  have h : (List.range 11).all (fun r => (List.range 56).all (fun p => p == 0 || (decide (rotP 11 r p < 56) && rotP 11 r p != 0 &&
      decide (stdPar 11 (rotP 11 r p) < rotP 11 r p) && decide (stdPar 11 p < p) &&
      (bif Nat.ble p 11 then stdPar 11 (rotP 11 r p) == 0 else
        (stdPar 11 p != 0 && decide (stdPar 11 p ≤ 11)) && stdPar 11 (rotP 11 r p) == rotP 11 r (stdPar 11 p) &&
          decide (bigOff (rotP 11 r p) = stdOff 11 p))))) = true := by decide +kernel
  intro r hr p hp h0
  have := List.all_eq_true.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr)) p (List.mem_range.mpr hp)
  simp only [Bool.or_eq_true, beq_iff_eq, h0, false_or, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := this
  refine ⟨a, b, c, d, fun h => ?_, fun h => ?_⟩
  · rw [Nat.ble_eq.mpr h, Bool.cond_true] at e; simpa using e
  · rw [show Nat.ble p 11 = false by rw [← Bool.not_eq_true, Nat.ble_eq]; omega, Bool.cond_false] at e
    simpa [and_assoc] using e

/-- the spoke of position `p`, turned by `r`, lies `d` spokes further around the hub -/
def slot (r : ℕ) (d : ℤ) (p : ℕ) : Bool :=
  let s := bif Nat.ble p 11 then p else stdPar 11 p
  decide (bigOff (rotP 11 r s) = (s : ℤ) - 1 + d)

/-- the letters of a big hub, read from another spoke -/
theorem big_door {D : Type} [Finite D] {G : Map D} (y : D) {r : ℕ} (hr : r < 11) (d : ℤ) : ∀ p < 56, p ≠ 0 → slot r d p = true →
    door G y bigA (rotP 11 r p) = door G ((G.f ^ d) y) (stdA 11) p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp h0 hs'
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := big_tab r hr p hp h0
    obtain ⟨q, hq⟩ : ∃ q, rotP 11 r p = q + 1 := ⟨rotP 11 r p - 1, by omega⟩
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [hq] at h1 h3 h5 h6 ⊢
    rw [door_succ G y bigA (by rw [big_par h1]; exact h3), big_par h1, big_poff h1, door_std (n := 11) _ (by omega) h4]
    by_cases hs : p' + 1 ≤ 11
    · have a := h5 hs
      have b : bigOff (q + 1) = (p' : ℤ) + d := by
        simp only [slot, Nat.ble_eq.mpr hs, Bool.cond_true, decide_eq_true_eq, hq] at hs'
        rw [hs']; push_cast; ring
      have c : stdPar 11 (p' + 1) = 0 := by unfold stdPar; rw [ite_eq_left hs]
      have e : stdOff 11 (p' + 1) = (p' : ℤ) := by unfold stdOff; rw [ite_eq_right (by omega), ite_eq_left hs]; simp
      rw [a, b, c, e]
      simp only [door]
      congr 1
      show _ = (G.f ^ (p' : ℤ) * G.f ^ d) y
      rw [← zpow_add]
    · obtain ⟨⟨a, a'⟩, b, c⟩ := h6 (by omega)
      have hs2 : slot r d (stdPar 11 (p' + 1)) = true := by
        have e : Nat.ble (p' + 1) 11 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
        simp only [slot, e, Bool.cond_false] at hs'
        simp only [slot, Nat.ble_eq.mpr a', Bool.cond_true]; exact hs'
      rw [b, c, ih _ h4 (by omega) a hs2]

/-- one spoke further -/
def next (P : List (ℕ × ℕ)) : List (ℕ × ℕ) := P.map (fun c => (rotP 11 1 c.1, c.2))
/-- not at the last spoke -/
def inner (p : ℕ) : Bool := Nat.ble (bif Nat.ble p 11 then p else stdPar 11 p) 10

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem next_tab : ∀ p < 56, p ≠ 0 → inner p = true → rotP 11 1 p < 56 ∧ rotP 11 1 p ≠ 0 ∧ stdPar 11 (rotP 11 1 p) < rotP 11 1 p ∧
    stdPar 11 p < p ∧ (p ≤ 11 → stdPar 11 (rotP 11 1 p) = 0 ∧ stdOff 11 (rotP 11 1 p) = (p : ℤ)) ∧
    (11 < p → (stdPar 11 p ≠ 0 ∧ inner (stdPar 11 p) = true) ∧ stdPar 11 (rotP 11 1 p) = rotP 11 1 (stdPar 11 p) ∧
      stdOff 11 (rotP 11 1 p) = stdOff 11 p) := by
  decide +kernel

theorem next_door {D : Type} [Finite D] {G : Map D} (z : D) : ∀ p < 56, p ≠ 0 → inner p = true →
    door G z (stdA 11) (rotP 11 1 p) = door G (G.f z) (stdA 11) p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp h0 hi
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := next_tab p hp h0 hi
    obtain ⟨q, hq⟩ : ∃ q, rotP 11 1 p = q + 1 := ⟨rotP 11 1 p - 1, by omega⟩
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [hq] at h1 h3 h5 h6 ⊢
    rw [door_std (n := 11) z (by omega) h3, door_std (n := 11) _ (by omega) h4]
    by_cases hs : p' + 1 ≤ 11
    · obtain ⟨a, b⟩ := h5 hs
      have c : stdPar 11 (p' + 1) = 0 := by unfold stdPar; rw [ite_eq_left hs]
      have e : stdOff 11 (p' + 1) = (p' : ℤ) := by unfold stdOff; rw [ite_eq_right (by omega), ite_eq_left hs]; simp
      rw [a, b, c, e]
      simp only [door]
      congr 1
    · obtain ⟨⟨a, a'⟩, b, c⟩ := h6 (by omega)
      rw [b, c, ih _ h4 (by omega) a a']

theorem next_holds {D : Type} [Finite D] {G : Map D} {z : D} {P : List (ℕ × ℕ)}
    (h : ∀ c ∈ P, c.1 < 56 ∧ c.1 ≠ 0 ∧ inner c.1 = true) (H : Holds G 11 z (next P)) : Holds G 11 (G.f z) P := by
  intro c hc
  obtain ⟨h1, h2, h3⟩ := h c hc
  rw [← next_door z c.1 h1 h2 h3]
  exact H (rotP 11 1 c.1, c.2) (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- the hub is not in the configuration, which touches at most ten spokes -/
def beside (c : Fn) (h : ℕ) : Bool := Nat.blt (c.F h) c.k && Nat.ble (c.run h c.m h).length 11

theorem bigHolds {D : Type} [Finite D] {G : Map D} {y : D} {P : List (ℕ × ℕ)} (hP : okP 11 P = true) (h0 : P.all (fun c => !Nat.beq c.1 0) = true)
    {r : ℕ} (hr : r < 11) {d : ℤ} (hs : P.all (fun c => slot r d c.1) = true)
    (hf : (rotPat 11 r (pat P)).fits (fun p => letter G y bigA p) = true) : Holds G 11 ((G.f ^ d) y) P := by
  intro c hc
  simp only [okP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hP
  have h1 := hP.1 c hc
  have h2 : c.1 ≠ 0 := by
    have := List.all_eq_true.mp h0 c hc
    intro e; rw [e] at this; cases this
  simp only [Pat.fits, rotPat, pat, List.map_map, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, comp_apply, cfits, Bool.and_eq_true, decide_eq_true_eq] at hf
  have h3 := hf c hc
  rw [← big_door y hr d c.1 (by omega) h2 (List.all_eq_true.mp hs c hc)]
  exact per_of_letter h1.2 (by omega)

def entBig (c : Fn) (e : Ent) : Bool :=
  beside c e.h &&
  match c.dev 11 e.h with
  | none => false
  | some P => okP 11 P && P.all (fun c => !Nat.beq c.1 0) && e.A.all (fun Q => decide (Q = P)) &&
      e.B.all (fun Q => decide (Q = mir 11 (next P)) && (okP 11 Q && okP 11 (next P)) && Q.all (fun c => !Nat.beq c.1 0) &&
        P.all (fun c => inner c.1 && !Nat.beq (rotP 11 1 c.1) 22))

def useBig (cfgs : List Conf) (x : ℕ × List Ent) : Bool :=
  match cfgs[x.1]? with
  | none => false
  | some C => x.2.all (entBig (fnP C))

/-- the placements, starting at every spoke where they do not run around the hub -/
def patsBig (E : List (ℕ × List Ent)) : List Pat :=
  (List.range 11).flatMap (fun r : ℕ => [(r : ℤ), (r : ℤ) - 11].flatMap (fun d =>
    ((patsOf E).filter (fun P => P.2.all (fun c => slot r d c.1))).map (rotPat 11 r)))

theorem noFit_big {cfgs : List Conf} (hc : ∀ C ∈ cfgs, Usable C)
    {E : List (ℕ × List Ent)} (h : E.all (useBig cfgs) = true) : ∀ P ∈ patsBig E, NoFitB P := by
  intro P hP
  simp only [patsBig, patsOf, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_filter, List.mem_range] at hP
  obtain ⟨r, hr, d, -, _, ⟨⟨x, hx, e, he, Q, hQ, rfl⟩, hs⟩, rfl⟩ := hP
  replace hs : Q.all (fun c => slot r d c.1) = true := by
    rw [List.all_eq_true] at hs ⊢
    exact fun c hc => hs (c.1, _) (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have h1 := List.all_eq_true.mp h x hx
  unfold useBig at h1
  split at h1
  · cases h1
  rename_i C hC
  have hm : C ∈ cfgs := List.mem_of_getElem? hC
  have h2 := List.all_eq_true.mp h1 e he
  have h3 := And.intro (valid_of_validP (hc C hm).valid) (hc C hm).good
  simp only [good, Bool.and_eq_true] at h3
  obtain ⟨hv, hb, ht⟩ := h3
  have S := Conf.spec_of_valid C hv
  rw [fnP_eq S hb] at ht h2
  have T := thin_ok S ht
  simp only [entBig, Bool.and_eq_true] at h2
  obtain ⟨hbes, h2⟩ := h2
  simp only [beside, fnOf_F, fnOf_k, fnOf_m, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hbes
  split at h2
  · cases h2
  rename_i P0 hP0
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨⟨h4, h40⟩, h5⟩, h6⟩ := h2
  intro D _ _ G hG y
  cases hf : (rotPat 11 r (pat Q)).fits (fun p => letter G y bigA p)
  · rfl
  exfalso
  rcases hQ with hQ | hQ
  · rw [h5 Q hQ] at hf hs
    obtain ⟨o⟩ := dev_around S T hG (Or.inr hbes) hP0 (bigHolds h4 (List.all_eq_true.mpr h40) hr hs hf)
    exact (hc C hm).red D G hG o
  · obtain ⟨⟨⟨e1, e2, e2'⟩, e3⟩, e4⟩ := h6 Q hQ
    rw [e1] at e2 e3 hf hs
    have hM := good_mirror hG
    have H := bigHolds e2 (List.all_eq_true.mpr e3) hr hs hf
    have H1 := mir_holds hG.hp hG.hc (Or.inr (fun c hc e => by
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        have := (e4 c' hc').2
        simp only at e
        rw [e] at this; cases this)) (fun x => le_trans (by norm_num)
        (face_ge5 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc x)) e2' (List.all_eq_true.mpr e3) H
    have h4' := h4
    simp only [okP, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h4'
    obtain ⟨o⟩ := dev_around S T hM (Or.inr hbes) hP0 (next_holds (fun c hc => ⟨(h4'.1 c hc).1, (fun e => by
      have := h40 c hc; rw [e] at this; cases this), (e4 c hc).1⟩) H1)
    exact (hc C hm).red D G.mirror hM o
end FCT.Near
