module

public import FCT.Native
public import FCT.Wheel.Rows

@[expose] public section

/-!
# The check for a share rule as a second round

`settled_ok`: at a hub of degree `n`, start from the codes `S` of the lines that describe the sender; for each, `Sp.ok` settles all words that
it fits. The trees of the receiving patterns and of the placements are those of the one-round check.
-/
namespace FCT.Wheel
open FCT.LD FCT.Cap FCT.Map FCT.Near Finset Function

variable {D : Type} [DecidableEq D] [Fintype D] {G : Map D} {n : ℕ}

theorem recvs_append (a b : List (Option Cons × Option Cons)) : recvs n (a ++ b) = recvs n a ++ recvs n b := by
  simp only [recvs, tabPats_append, List.filter_append, List.map_append]

theorem sends_append (a b : List (Option Cons × Option Cons)) : sends n (a ++ b) = sends n a ++ sends n b := by
  simp only [sends, tabPats_append, List.filter_append, List.map_append]

theorem recvs_one (O : Cons) (o : Option Cons) : recvs n [(some O, o)] = [rotPat n 1 (1, O)] := by
  cases o <;> simp [recvs, tabPats, isRecv]

theorem sends_one (O : Cons) (o : Option Cons) : sends n [(o, some O)] = [rotPat n 1 (-1, O)] := by
  cases o <;> simp [sends, tabPats, isRecv]

/-- the letters of a pattern are read off at the next spoke -/
theorem fits_spoke (hG : Good G) {z : D} (hz : minimalPeriod G.f z = n) (h5 : 0 < n) (h12 : n ≤ 12) {r : ℕ} {v : ℤ} {O : Cons}
    (hp : O.all (fun o => decide (o.1 < 1 + 5 * n)) = true) (hg : goodP n (rotPat n 1 (v, O)) = true) :
    Fit (turn n r (cw (fun p => letter G z (stdA n) p))) (code 0 (rotPat n 1 (v, O))) ↔ ∀ o ∈ O, InRange (letter G ((G.f^[r + 1]) z) (stdA n) o.1) o := by
  rw [← cw_rot, fit_code (letters_rot h5 (letters_good hG hz h12) r) hg, fits_rotPat, ← patB_fits, patB_iff]
  refine forall₂_congr fun o ho => ?_
  have hq : o.1 < 1 + 5 * n := by simpa using List.all_eq_true.mp hp o ho
  show InRange (letter G z (stdA n) (rotP n r (rotP n 1 o.1))) o ↔ _
  rw [rotP_comp h5, letter_rot hz h5 (r + 1) hq]

/-- units received along `L`, counted by the patterns -/
theorem sent_le_fits (hG : Good G) {z : D} (hz : minimalPeriod G.f z = n) (h3 : 3 ≤ n) (h12 : n ≤ 12) (r : ℕ) : ∀ L : List Rule,
    posOK n (tabOf n L) = true → (recvs n (tabOf n L)).all (goodP n) = true →
    sent G (fun _ => True) L (G.e ((G.f^[r + 1]) z)) ≤ fits (turn n r (cw (fun p => letter G z (stdA n) p))) ((recvs n (tabOf n L)).map (code 0))
  | [], _, _ => by simp [sent, tabOf, recvs, tabPats, fits_nil]
  | R :: L, hp, hg => by
    classical
    have hv : ValidA D n R (recvT false n n R) := (tabOf_valid (D := D) h3 [R]).1.1
    have e : tabOf n (R :: L) = tabOf n [R] ++ tabOf n L := rfl
    rw [e, recvs_append, List.all_append, Bool.and_eq_true] at hg
    rw [e] at hp
    simp only [posOK, List.all_append, Bool.and_eq_true] at hp
    have ih := sent_le_fits hG hz h3 h12 r L hp.2 hg.2
    rw [e, recvs_append, List.map_append, fits_append]
    have e1 : sent G (fun _ => True) (R :: L) (G.e ((G.f^[r + 1]) z)) = (if ruleFits G R (G.e ((G.f^[r + 1]) z)) then 1 else 0) +
        sent G (fun _ => True) L (G.e ((G.f^[r + 1]) z)) := by
      unfold sent; rw [List.map_cons, List.sum_cons]; simp only [and_true]
    rw [e1]
    push_cast
    refine add_le_add ?_ ih
    split_ifs with hf
    swap
    · positivity
    have hee : G.e (G.e ((G.f^[r + 1]) z)) = (G.f^[r + 1]) z := (hG.hp _).1
    have h1 := hv G hG.hp hG.hc _ (by rw [hee, per_iter]; exact hz) hf
    have hp1 := hp.1
    simp only [tabOf, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp1
    have hg1 := hg.1
    change (recvs n [(recvT false n n R, sendT n R)]).all (goodP n) = true at hg1
    change (1 : ℤ) ≤ (fits _ ((recvs n [(recvT false n n R, sendT n R)]).map (code 0)) : ℤ)
    revert h1 hp1 hg1
    generalize recvT false n n R = o1
    generalize sendT n R = o2
    intro h1 hp1 hg1
    rcases o1 with _ | O
    · exact h1.elim
    rw [hee] at h1
    rw [recvs_one] at hg1 ⊢
    have hfit := (fits_spoke hG hz (by omega) h12 (r := r) hp1.1 (List.all_eq_true.mp hg1 _ (List.mem_singleton_self _))).mpr h1
    rw [List.map_cons, List.map_nil, fits_cons, fits_nil, ite_eq_left hfit]; norm_num

/-- a line that describes the sender is among the sending patterns -/
theorem sent_fits (hG : Good G) {z : D} (hz : minimalPeriod G.f z = n) (h3 : 3 ≤ n) (h12 : n ≤ 12) (r : ℕ) {L : List Rule}
    (hp : posOK n (tabOf n L) = true) (hg : (sends n (tabOf n L)).all (goodP n) = true)
    (hd : L.all (fun R => direct n R || R.cons.any (fun c => Nat.beq c.1 0 && !inR (Map.cap n) c)) = true) {R : Rule} (hR : R ∈ L)
    (hf : ruleFits G R ((G.f^[r + 1]) z)) :
    ∃ K ∈ (sends n (tabOf n L)).map (code 0), Fit (turn n r (cw (fun p => letter G z (stdA n) p))) K := by
  have hy : minimalPeriod G.f ((G.f^[r + 1]) z) = n := by rw [per_iter]; exact hz
  have h0 : R.cons.any (fun c => Nat.beq c.1 0 && !inR (Map.cap n) c) = false := by
    rw [List.any_eq_false]; intro c hc h1
    rw [Bool.and_eq_true, Nat.beq_eq] at h1
    have h2 := hf c hc
    simp only [letter, door, h1.1, hy] at h2
    simp [inR, h2.1, h2.2] at h1
  have hdir := List.all_eq_true.mp hd R hR
  rw [h0, Bool.or_false] at hdir
  have hs : sendT n R = some (R.cons.filter (fun c => !Nat.beq c.1 0)) := by unfold sendT; rw [h0, hdir]; rfl
  have hA : R.A = stdA n := by
    simp only [direct, Bool.and_eq_true, decide_eq_true_eq] at hdir
    cases hr : R.A; rw [hr] at hdir; simp only [stdA] at hdir ⊢; rw [hdir.1, hdir.2]
  set O := R.cons.filter (fun c => !Nat.beq c.1 0) with hO
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hR
  have e : tabOf n (a ++ R :: b) = tabOf n a ++ ([(recvT false n n R, some O)] ++ tabOf n b) := by
    simp only [tabOf, List.map_append, List.map_cons, hs, List.singleton_append]
  have hm : rotPat n 1 ((-1 : ℤ), O) ∈ sends n (tabOf n (a ++ R :: b)) := by
    rw [e, sends_append, sends_append, sends_one]; simp
  have hpo : O.all (fun o => decide (o.1 < 1 + 5 * n)) = true := by
    simp only [e, posOK, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hp
    exact hp.2.1.2
  refine ⟨_, List.mem_map_of_mem hm, (fits_spoke hG hz (by omega) h12 (r := r) hpo (List.all_eq_true.mp hg _ hm)).mpr fun o ho => ?_⟩
  have := hf o (List.mem_filter.mp ho).1
  rwa [hA] at this
/-! ### words and codes -/

/-- the charge of a word, counted by codes -/
theorem word_codes (hn : 0 < n) {tab : List (Option Cons × Option Cons)} {w : ℕ → ℕ} (hL : Letters n w) (gP : (recvs n tab).all (goodP n) = true)
    (gG : (sends n tab).all (goodP n) = true) : wordCharge n tab w = 10 * (6 - (n : ℤ)) +
      ∑ r ∈ range n, ((fits (turn n r (cw w)) ((recvs n tab).map (code 0)) : ℤ) - fits (turn n r (cw w)) ((sends n tab).map (code 0))) := by
  rw [List.all_eq_true] at gP gG
  rw [word_eq, ← sum_shift n (fun j => lsum (fun p => w (rotP n j p)) (tabPats tab)) (by
    have : ∀ p, rotP n n p = rotP n 0 p := fun p => by rw [← rotP_mod n n, Nat.mod_self]
    simp only [this])]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  have hLr := letters_rot hn hL r
  have e : (fun p => w (rotP n (r + 1) p)) = fun p => (fun q => w (rotP n r q)) (rotP n 1 p) := by
    funext p; simp only [rotP_comp hn]
  rw [e, ← lsum_filter _ isRecv, ← lsum_rot n 1 (fun q => w (rotP n r q)), ← lsum_rot n 1 (fun q => w (rotP n r q))]
  show lsum _ (recvs n tab) + lsum _ (sends n tab) = _
  rw [
    fits_codes hLr 1 _ (fun Q hQ => ⟨gP Q hQ, by
      obtain ⟨Q', h', rfl⟩ := List.mem_map.mp hQ
      have := (List.mem_filter.mp h').2; simpa [isRecv, rotPat] using this⟩),
    fits_codes hLr (-1) _ (fun Q hQ => ⟨gG Q hQ, by
      obtain ⟨Q', h', rfl⟩ := List.mem_map.mp hQ
      have h2 := List.mem_filter.mp h'
      rcases tabPats_val tab Q' h2.1 with h | h
      · have := h2.2; simp [isRecv, h] at this
      · exact h⟩), cw_rot]
  ring

theorem turn_turn (hn : 0 < n) (w : ℕ → ℕ) (r s : ℕ) : turn n s (turn n r (cw w)) = turn n ((r + s) % n) (cw w) := by
  rw [← cw_rot, ← cw_rot, ← cw_rot]
  congr 1; funext p; rw [rotP_comp hn, rotP_mod]

/-- a pattern in all its turns fits a word as often as the turned word -/
theorem fits_all_turns (hn : 0 < n) (w : ℕ → ℕ) (r : ℕ) {l : List ℕ} (hl : ∀ K ∈ l, K < 2 ^ (25 * n)) :
    (fits (turn n r (cw w)) (turns n n l) : ℤ) = ∑ s ∈ range n, (fits (turn n s (cw w)) l : ℤ) := by
  rw [fits_turns (c := turn n r (cw w)) (fun u => cw_lt w _) hl n le_rfl, Nat.cast_sum, ← sum_rot hn r (fun s => (fits (turn n s (cw w)) l : ℤ))]
  exact sum_congr rfl fun s _ => by rw [turn_turn hn]

omit [DecidableEq D] [Fintype D] in
theorem one_le_sent {L : List Rule} {R : Rule} (hR : R ∈ L) {y : D} (h : ruleFits G R y) : 1 ≤ sent G (fun _ => True) L y := by
  classical
  refine List.single_le_sum (l := L.map _) (fun x hx => ?_) 1 (List.mem_map.mpr ⟨R, hR, by simp [h]⟩)
  obtain ⟨R', _, rfl⟩ := List.mem_map.mp hx
  split_ifs <;> norm_num

omit [DecidableEq D] [Fintype D] in
/-- every dart of the hub is the next one of some other -/
theorem exists_next {z : D} (hz : minimalPeriod G.f z = n) {j : ℕ} (hj : j < n) : ∃ r < n, (G.f^[r + 1]) z = (G.f^[j]) z := by
  rcases Nat.eq_zero_or_pos j with rfl | h
  · refine ⟨n - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega), ← hz, iterate_minimalPeriod]; rfl
  · exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h]⟩

/-- the numbers `2 ^ (5 i)` for `i < k`, added up -/
noncomputable def grid (k : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i r => Nat.lor (Nat.pow 2 (Nat.mul 5 i)) r) k

theorem grid_bit : ∀ (k i : ℕ), (grid k).testBit i = true → 5 ∣ i
  | 0, i, h => by simp [grid] at h
  | k + 1, i, h => by
    change ((2 ^ (5 * k)) ||| grid k).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact ⟨k, by simpa using (of_decide_eq_true h).symm⟩
    · exact grid_bit k i h

/-- the codes of the added lines are what is left of the lists of the whole table -/
theorem split_codes {rules L : List Rule} {PL : List Pat} {P G' C : List ℕ} (h : Codes n (tabOf n (rules ++ L)) PL P G' C = true) {G0 : List ℕ}
    (hG : (sends n (tabOf n rules)).map (code 0) = G0) {k : ℕ} (hk : ((recvs n (tabOf n rules)).map (code 0)).length = k) :
    (recvs n (tabOf n L)).map (code 0) = P.drop k ∧ (sends n (tabOf n L)).map (code 0) = G'.drop G0.length := by
  simp only [Codes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨cP, cG⟩, -⟩, -⟩, -⟩, -⟩ := h
  have etab : tabOf n (rules ++ L) = tabOf n rules ++ tabOf n L := List.map_append
  rw [← cP, ← cG, ← hG, ← hk, etab, recvs_append, sends_append, List.map_append, List.map_append, List.drop_left, List.drop_left]
  exact ⟨rfl, rfl⟩

/-- **The check of the second round at one hub degree.** `W` lists the codes of the lines, each with the way its words are settled. -/
theorem settled_ok {rules L : List Rule} {PL : List Pat} (H : Checked n (tabOf n (rules ++ L)) PL) (hA : H.K.A = 0)
    (hpos : posOK n (tabOf n (rules ++ L)) = true) (h12 : Nat.ble n 12 = true) (hPL : ∀ P ∈ PL, NoFitR n P) {G0 R0 : List ℕ} {tG tR : Tr} {W : List (ℕ × Sp)}
    (hG : (sends n (tabOf n rules)).map (code 0) = G0) (hR : (recvs n (tabOf n L)).map (code 0) = R0)
    (hW : (sends n (tabOf n L)).map (code 0) = W.map Prod.fst) (eG : build (n - 1) (turns n n G0) = tG) (eR : build (n - 1) (turns n n R0) = tR)
    (hd : L.all (fun R => direct n R || R.cons.any (fun c => Nat.beq c.1 0 && !inR (Map.cap n) c)) = true)
    (hk : ∀ x ∈ W, x.2.ok (n - 1) (grid (4 * n + 1)) H.K.T tR H.tP tG H.tC x.1 = true) : Settled n rules L := by
  intro D _ _ G hGood z hz j hj R hRL hf
  subst hG; subst hR
  have hn := H.hn
  have hn0 : 0 < n := by omega
  have h12 := Nat.le_of_ble_eq_true h12
  have hT := H.hT
  have hc := H.codes
  simp only [Codes, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨cP, -⟩, cC⟩, gP⟩, gG⟩, gC⟩ := hc
  have etab : tabOf n (rules ++ L) = tabOf n rules ++ tabOf n L := List.map_append
  rw [etab] at gP gG hpos
  replace cP : (recvs n (tabOf n rules) ++ recvs n (tabOf n L)).map (code 0) = H.P := by rw [← recvs_append, ← etab]; exact cP
  rw [recvs_append] at gP
  rw [sends_append] at gG
  rw [List.all_append, Bool.and_eq_true] at gP gG
  simp only [posOK, List.all_append, Bool.and_eq_true] at hpos
  obtain ⟨r, hr, hrj⟩ := exists_next hz hj
  rw [← hrj] at hf
  obtain ⟨K, hK, hfit⟩ := sent_fits hGood hz (by omega) h12 r hpos.2 gG.2 hd hRL hf
  set w := fun p => letter G z (stdA n) p with hw
  have hL : Letters n w := letters_good hGood hz h12
  have lt : ∀ {l : List Pat}, l.all (goodP n) = true → ∀ K ∈ l.map (code 0), K < 2 ^ (25 * n) := fun hl K h => by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h; exact code_lt (List.all_eq_true.mp hl Q hQ)
  have hcl : ∀ u, turn n r (cw w) u < 5 := fun u => cw_lt _ _
  have hC : ¬ H.tC.Hit (n - 1) (turn n r (cw w)) := by
    rw [← H.eC]
    refine hit_buildC _ _ hcl _ ?_
    have := fits_all_turns hn0 w r (cC ▸ lt gC)
    have h0 : ∑ s ∈ range n, (fits (turn n s (cw w)) H.C : ℤ) = 0 := by
      refine sum_eq_zero fun s hs => ?_
      rw [← cC, ← cw_rot, Nat.cast_eq_zero]
      unfold fits
      rw [List.countP_eq_zero]
      intro K hK
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hK
      have := hPL Q hQ D G hGood z hz s (mem_range.mp hs)
      rw [fits_rotPat] at this
      simp only [decide_eq_true_eq]
      rw [fit_code (letters_rot hn0 hL s) (List.all_eq_true.mp gC Q hQ), this]; simp
    rw [h0] at this; exact_mod_cast this
  rw [hW] at hK
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hK
  have key := Sp.ok_sound (grid_bit _) hcl hC x.2 x.1 hfit (hk x hx)
  rw [← eR, ← eG, ← H.eP, hA, cnt_build _ _ hcl, cnt_build _ _ hcl, cnt_build _ _ hcl] at key
  have sR := fits_all_turns hn0 w r (lt gP.2)
  have sG := fits_all_turns hn0 w r (lt gG.1)
  have sP := fits_all_turns hn0 w r (l := H.P) (fun K hK => by
    rw [← cP, List.map_append, List.mem_append] at hK
    exact hK.elim (lt gP.1 K) (lt gP.2 K))
  have hle := fun s => sent_le_fits hGood hz (by omega) h12 s L hpos.2 gP.2
  rcases key with h0 | h0
  · left
    intro i hi R' hR' hf'
    obtain ⟨s, hs, hsi⟩ := exists_next hz hi
    rw [← hsi] at hf'
    rw [h0] at sR
    have := (sum_eq_zero_iff_of_nonneg (fun s _ => Nat.cast_nonneg _)).mp sR.symm s (mem_range.mpr hs)
    have h1 := hle s
    have h2 := one_le_sent hR' hf'
    rw [this] at h1; omega
  · right
    have h1 := hub_le_word (allValid_len (tabOf_valid (D := D) (by omega) rules)) hpos.1 (allValid_get (tabOf_valid (by omega) rules)) hGood.hp hGood.hc hz hn0
    rw [word_codes hn0 hL gP.1 gG.1] at h1
    have h2 : ∑ i ∈ range n, sent G (fun _ => True) L (G.e ((G.f^[i]) z)) ≤ ∑ s ∈ range n, (fits (turn n s (cw w)) ((recvs n (tabOf n L)).map (code 0)) : ℤ) := by
      rw [← sum_shift n (fun i => sent G (fun _ => True) L (G.e ((G.f^[i]) z))) (by
        rw [show (G.f^[n]) z = z by rw [← hz, iterate_minimalPeriod]]; rfl)]
      exact sum_le_sum fun s _ => hle s
    have h3 : (fits (turn n r (cw w)) (turns n n H.P) : ℤ) = ∑ s ∈ range n, (fits (turn n s (cw w)) ((recvs n (tabOf n rules)).map (code 0)) : ℤ) +
        ∑ s ∈ range n, (fits (turn n s (cw w)) ((recvs n (tabOf n L)).map (code 0)) : ℤ) := by
      rw [sP, ← cP, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by rw [List.map_append, fits_append, Nat.cast_add]
    have h4 : (fits (turn n r (cw w)) (turns n n H.P) : ℤ) ≤ fits (turn n r (cw w)) (turns n n ((sends n (tabOf n rules)).map (code 0))) + H.K.T := by
      exact_mod_cast h0
    rw [sum_sub_distrib] at h1
    have h5 : (H.K.T : ℤ) + 60 = 10 * n + H.K.A := by exact_mod_cast hT
    rw [hA] at h5; push_cast at h5
    linarith
end FCT.Wheel
