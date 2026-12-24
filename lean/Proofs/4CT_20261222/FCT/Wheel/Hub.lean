module

public import FCT.Wheel.Walk
public import FCT.Wheel.Code
public import FCT.Cap.Tree
public import FCT.Cap.Rot

@[expose] public section

/-!
# A whole hub

A hub check has two parts. `caps` bounds what goes through one spoke; `walk` runs through the spoke classes and
may be cut into independent ranges, joined by `Part.join`. `hub_bound` turns both into the statement about hub
words: no word without a listed placement has positive charge.
-/
namespace FCT.Wheel
open FCT.LD FCT.Cap FCT.Map Finset

/-- the letter classes of a hub word -/
def cw (w : ℕ → ℕ) : ℕ → ℕ := fun u => cl (w (1 + u))

theorem cw_lt (w : ℕ → ℕ) (u : ℕ) : cw w u < 5 := by unfold cw cl; omega

theorem rotP_rotL (n j u : ℕ) : rotP n j (1 + u) = 1 + rotL n j u := by
  unfold rotP rotL
  by_cases h1 : u < n
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1, Nat.add_sub_cancel_left]
  by_cases h2 : u < 2 * n
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2, Nat.add_sub_cancel_left]; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, Nat.add_sub_cancel_left]; ring

theorem cw_rot (n j : ℕ) (w : ℕ → ℕ) : cw (fun p => w (rotP n j p)) = turn n j (cw w) := by
  funext u; unfold cw turn; simp only [rotP_rotL]

theorem fit_code {n : ℕ} {w : ℕ → ℕ} (hL : Letters n w) {P : Pat} (hg : goodP n P = true) :
    Fit (cw w) (code 0 P) ↔ P.fits w = true := by
  simp only [goodP, List.all_eq_true] at hg
  constructor
  · intro h
    simp only [Pat.fits, List.all_eq_true]
    intro k hk
    rcases goodC_spec (hg k hk) with ⟨h0, h1, h2⟩ | ⟨h1, h2, _⟩
    · simp only [cfits, Bool.and_eq_true, decide_eq_true_eq, h0, hL.1]; exact ⟨h1, h2⟩
    · have hw := hL.2 k.1 (by omega)
      have e := h (k.1 - 1)
      rw [code_testBit 0 P _ _ (cw_lt w _)] at e
      have := List.any_eq_false.mp e k hk
      simp only [Bool.and_eq_true, beq_iff_eq, not_and] at this
      have := this (by omega)
      unfold cw at this
      rw [show 1 + (k.1 - 1) = k.1 by omega, exb_cl (hg k hk) h1 hw.1 hw.2] at this
      simpa [cfits] using this
  · intro h u
    simp only [Pat.fits, List.all_eq_true] at h
    rw [code_testBit 0 P _ _ (cw_lt w _), List.any_eq_false]
    intro k hk
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro hu
    have h1 := h k hk
    rcases goodC_spec (hg k hk) with ⟨h0, _⟩ | ⟨h1', h2, _⟩
    · omega
    · have hw := hL.2 k.1 (by omega)
      unfold cw
      rw [show 1 + u = k.1 by omega, exb_cl (hg k hk) h1' hw.1 hw.2]
      simpa [cfits] using h1

theorem code_lt {n : ℕ} {P : Pat} (hg : goodP n P = true) : code 0 P < 2 ^ (25 * n) := by
  simp only [goodP, List.all_eq_true] at hg
  apply Nat.lt_pow_two_of_testBit
  intro t ht
  rw [show t = 5 * (t / 5) + t % 5 by omega, code_testBit 0 P _ _ (Nat.mod_lt _ (by norm_num)), List.any_eq_false]
  intro k hk
  simp only [Bool.and_eq_true, beq_iff_eq, not_and]
  intro hu
  rcases goodC_spec (hg k hk) with ⟨h0, _⟩ | ⟨_, h2, _⟩ <;> omega

theorem fits_codes {n : ℕ} {w : ℕ → ℕ} (hL : Letters n w) (v : ℤ) : ∀ ps : List Pat, (∀ P ∈ ps, goodP n P = true ∧ P.1 = v) →
    lsum w ps = v * (fits (cw w) (ps.map (code 0)) : ℤ)
  | [], _ => by simp [lsum, fits_nil]
  | P :: ps, h => by
    classical
    have hP := h P (List.mem_cons_self ..)
    rw [lsum, fits_codes hL v ps (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)), List.map_cons, fits_cons, hP.2]
    by_cases hf : P.fits w = true
    · rw [ite_eq_left hf, ite_eq_left ((fit_code hL hP.1).mpr hf)]; push_cast; ring
    · rw [ite_eq_right hf, ite_eq_right (fun h' => hf ((fit_code hL hP.1).mp h'))]; push_cast; ring

/-! ### the data of a hub -/

def isRecv (P : Pat) : Bool := P.1 == 1

/-- the receiving patterns of a rule table, for the charge through the second spoke -/
def recvs (n : ℕ) (tab : List (Option Cons × Option Cons)) : List Pat := (((tabPats tab).filter isRecv).map (rotPat n 1))
def sends (n : ℕ) (tab : List (Option Cons × Option Cons)) : List Pat := (((tabPats tab).filter (fun P => !isRecv P)).map (rotPat n 1))

theorem lsum_filter (w : ℕ → ℕ) (f : Pat → Bool) : ∀ ps : List Pat,
    lsum w (ps.filter f) + lsum w (ps.filter (fun P => !f P)) = lsum w ps
  | [] => rfl
  | P :: ps => by
    have ih := lsum_filter w f ps
    rw [List.filter_cons, List.filter_cons, lsum]
    cases f P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, lsum] <;> linarith

/-- the codes `P`, `G`, `C` are those of the rule table and of the placements -/
def Codes (n : ℕ) (tab : List (Option Cons × Option Cons)) (PL : List Pat) (P G C : List ℕ) : Bool :=
  decide ((recvs n tab).map (code 0) = P) && decide ((sends n tab).map (code 0) = G) && decide (PL.map (code 0) = C) &&
    (recvs n tab).all (goodP n) && (sends n tab).all (goodP n) && PL.all (goodP n)

theorem sum_shift (n : ℕ) (f : ℕ → ℤ) (h : f n = f 0) : ∑ j ∈ range n, f (j + 1) = ∑ j ∈ range n, f j := by
  have h1 := sum_range_succ f n
  have h2 := sum_range_succ' f n
  linarith

/-- `A` extra patterns that always fit -/
noncomputable def pad (A : ℕ) (l : List ℕ) : List ℕ := Nat.rec (motive := fun _ => List ℕ) l (fun _ r => 0 :: r) A

theorem fits_pad (c : ℕ → ℕ) (l : List ℕ) : ∀ A, fits c (pad A l) = fits c l + A
  | 0 => rfl
  | A + 1 => by
    classical
    show fits c (0 :: pad A l) = _
    rw [fits_cons, fits_pad c l A, ite_eq_left (fit_zero c)]; omega

theorem mem_pad {l : List ℕ} {K : ℕ} : ∀ {A : ℕ}, K ∈ pad A l → K = 0 ∨ K ∈ l
  | 0, h => Or.inr h
  | A + 1, h => by
    rcases List.mem_cons.mp (show K ∈ 0 :: pad A l from h) with h | h
    · exact Or.inl h
    · exact mem_pad h

/-! ### parts of a walk -/

/-- the words whose first `p` classes read between `lo` and `hi` are bounded; `P`, `G`, `C` are trees over the first `n - 1` spokes -/
def Part (n : ℕ) (K : Task) (P G C : Tr) (lo hi : ℕ) : Prop :=
  ∀ c, WOK n { K with lo := lo, hi := hi } c (P.cnt (n - 1) c) (G.cnt (n - 1) c) → ¬ C.Hit (n - 1) c →
    P.cnt (n - 1) c ≤ G.cnt (n - 1) c + K.T

theorem Part.join {n : ℕ} {K : Task} {P G C : Tr} {a b d : ℕ} (h1 : Part n K P G C a b) (h2 : Part n K P G C b d) :
    Part n K P G C a d := by
  intro c H hC
  by_cases h : num c K.p < b
  · exact h1 c ⟨H.cls, H.canon, H.win, H.sum, H.lo, h⟩ hC
  · exact h2 c ⟨H.cls, H.canon, H.win, H.sum, not_lt.mp h, H.hi⟩ hC

/-- the codes at the bottom of the trees use the last spoke, the hats and the fans only -/
def Low (n : ℕ) (P G C : Tr) : Prop :=
  P.Lt (2 ^ (5 * (4 * n + 1))) (n - 1) ∧ G.Lt (2 ^ (5 * (4 * n + 1))) (n - 1) ∧ C.Lt (2 ^ (5 * (4 * n + 1))) (n - 1)

theorem Part.of_walk {n : ℕ} {K : Task} (hU : K.uss.all (Layout (4 * n + 1)) = true) (hn : 5 ≤ n) {P G C : Tr} {lo hi : ℕ}
    (hb : Low n P G C) (h : walk { K with lo := lo, hi := hi } (n - 1) 0 0 K.A [P] [G] [C] = true) :
    Part n K P G C lo hi := by
  intro c H hC
  have s0 : shift c 0 = c := by funext u; unfold shift; rw [Nat.zero_add]
  have h1 : ∀ t : Tr, cntF [t] (n - 1) (shift c 0) = t.cnt (n - 1) c := fun t => by rw [s0]; simp [cntF]
  have h2 : ∀ {t : Tr}, t.Lt (2 ^ (5 * (4 * n + 1))) (n - 1) → LtF (2 ^ (5 * (4 * n + 1))) [t] (n - 1) := fun h x hx => by
    rw [List.mem_singleton.mp hx]; exact h
  exact walk_ok (K := { K with lo := lo, hi := hi }) hU H hn (n - 1) 0 K.A [P] [G] [C] (by omega)
    (h2 hb.1) (h2 hb.2.1) (h2 hb.2.2) (h1 P) (h1 G) (fun t ht => by rw [List.mem_singleton.mp ht, s0]; exact hC) (by simp) h

/-- only the forbidden patterns on the letters of `M` -/
noncomputable def within (M : ℕ) (C : List ℕ) : List ℕ := sel (fun K => Nat.beq (Nat.land K M) K) C

theorem within_fits (c : ℕ → ℕ) (M : ℕ) (C : List ℕ) (h : fits c C = 0) : fits c (within M C) = 0 := by
  unfold within; rw [sel_eq]
  exact Nat.le_zero.mp (h ▸ (List.filter_sublist (l := C)).countP_le)

theorem exists_canon {n : ℕ} (hn : 0 < n) (c : ℕ → ℕ) : ∃ j < n, Canon n (turn n j c) := by
  obtain ⟨j, hj, hm⟩ := exists_max_image (range n) (fun j => num (turn n j c) n) ⟨0, mem_range.mpr hn⟩
  refine ⟨j, mem_range.mp hj, fun i _ => ?_⟩
  have e : num (turn n i (turn n j c)) n = num (turn n ((i + j) % n) c) n := by
    apply num_congr; intro u hu
    rw [turn_spoke hu, turn_spoke (Nat.mod_lt _ hn), turn_spoke hu]
    congr 1; rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  rw [e]; exact hm _ (mem_range.mpr (Nat.mod_lt _ hn))

theorem low_build {n A : ℕ} (hn : 5 ≤ n) {P G C : List ℕ} (hP : ∀ K ∈ P, K < 2 ^ (25 * n)) (hG : ∀ K ∈ G, K < 2 ^ (25 * n))
    (hC : ∀ K ∈ C, K < 2 ^ (25 * n)) :
    Low n (build (n - 1) (pad A (turns n n P))) (build (n - 1) (turns n n G)) (buildC (n - 1) (turns n n C)) := by
  have e : 2 ^ (5 * (4 * n + 1)) * 2 ^ (5 * (n - 1)) = 2 ^ (25 * n) := by rw [← pow_add]; congr 1; omega
  refine ⟨lt_build _ (fun K hK => ?_), lt_build _ (fun K hK => ?_), lt_buildC _ (fun K hK => ?_)⟩ <;> rw [e]
  · rcases mem_pad hK with rfl | h
    · positivity
    · exact turns_lt hP n le_rfl K h
  · exact turns_lt hG n le_rfl K hK
  · exact turns_lt hC n le_rfl K hK

/-- **A checked hub bounds the charge of every hub word that contains no listed placement.** -/
theorem hub_bound {n : ℕ} {tab : List (Option Cons × Option Cons)} {PL : List Pat} {P G C : List ℕ} {K : Task} {N j M : ℕ} {us' : List ℕ}
    (hn : 5 ≤ n) (hT : K.T + 60 = 10 * n + K.A) (hc : Codes n tab PL P G C = true)
    (hN : N + j + 3 = 5 * n) (hU : Layout N us' = true)
    (hcap : caps us' K.D K.Ft j P G (within M (turns n n C)) = true)
    (hw : Part n K (build (n - 1) (pad K.A (turns n n P))) (build (n - 1) (turns n n G)) (buildC (n - 1) (turns n n C)) 0 (5 ^ K.p))
    {w : ℕ → ℕ} (hL : Letters n w) (hf : ∀ P ∈ PL, ∀ r < n, (rotPat n r P).fits w = false) : wordCharge n tab w ≤ 0 := by
  have hn0 : 0 < n := by omega
  simp only [Codes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, gP⟩, gG⟩, gC⟩ := hc
  -- start at the spoke where the classes read largest
  obtain ⟨j0, hj0, hcan⟩ := exists_canon hn0 (cw w)
  rw [← word_rot hn0 tab w j0]
  have hL' := letters_rot hn0 hL j0
  have hf' : ∀ P ∈ PL, ∀ r, P.fits (fun p => w (rotP n j0 (rotP n r p))) = false := by
    intro P hP r
    simp only [rotP_comp hn0]
    have := hf P hP ((j0 + r) % n) (Nat.mod_lt _ hn0)
    rw [fits_rotPat] at this
    simpa only [rotP_mod] using this
  rw [← cw_rot] at hcan
  generalize hw' : (fun p => w (rotP n j0 p)) = w' at hL' hcan ⊢
  have hf2 : ∀ P ∈ PL, ∀ r, P.fits (fun p => w' (rotP n r p)) = false := by
    intro P hP r; rw [← hw']; exact hf' P hP r
  have ltP : ∀ K ∈ (recvs n tab).map (code 0), K < 2 ^ (25 * n) := fun K h => by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h; exact code_lt (gP Q hQ)
  have ltG : ∀ K ∈ (sends n tab).map (code 0), K < 2 ^ (25 * n) := fun K h => by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h; exact code_lt (gG Q hQ)
  have ltC : ∀ K ∈ PL.map (code 0), K < 2 ^ (25 * n) := fun K h => by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h; exact code_lt (gC Q hQ)
  have hcl := cw_lt w'
  have hv : ∀ P ∈ tabPats tab, P.1 = 1 ∨ P.1 = -1 := tabPats_val tab
  -- the charge through the spoke after `r`
  have hr : ∀ r, lsum (fun p => w' (rotP n (r + 1) p)) (tabPats tab) =
      (fits (turn n r (cw w')) ((recvs n tab).map (code 0)) : ℤ) - fits (turn n r (cw w')) ((sends n tab).map (code 0)) := by
    intro r
    have hLr := letters_rot hn0 hL' r
    have e : (fun p => w' (rotP n (r + 1) p)) = fun p => (fun q => w' (rotP n r q)) (rotP n 1 p) := by
      funext p; simp only [rotP_comp hn0]
    rw [e, ← lsum_filter _ isRecv, ← lsum_rot n 1 (fun q => w' (rotP n r q)), ← lsum_rot n 1 (fun q => w' (rotP n r q))]
    show lsum _ (recvs n tab) + lsum _ (sends n tab) = _
    rw [
      fits_codes hLr 1 _ (fun Q hQ => ⟨gP Q hQ, by
        obtain ⟨Q', h', rfl⟩ := List.mem_map.mp hQ
        have := (List.mem_filter.mp h').2; simpa [isRecv, rotPat] using this⟩),
      fits_codes hLr (-1) _ (fun Q hQ => ⟨gG Q hQ, by
        obtain ⟨Q', h', rfl⟩ := List.mem_map.mp hQ
        have h2 := List.mem_filter.mp h'
        rcases hv Q' h2.1 with h | h
        · have := h2.2; simp [isRecv, h] at this
        · exact h⟩), cw_rot]
    show 1 * (fits _ ((recvs n tab).map (code 0)) : ℤ) + -1 * (fits _ ((sends n tab).map (code 0)) : ℤ) = _
    ring
  -- no placement fits, however the word is turned
  have hCg : ∀ v : ℕ → ℕ, Letters n v → (∀ P ∈ PL, ∀ r, P.fits (fun p => v (rotP n r p)) = false) →
      fits (cw v) (turns n n (PL.map (code 0))) = 0 := by
    intro v hLv hv
    rw [fits_turns (cw_lt _) ltC n le_rfl]
    apply sum_eq_zero
    intro s _
    rw [← cw_rot]
    have hLs := letters_rot hn0 hLv s
    unfold fits
    rw [List.countP_eq_zero]
    intro K hK
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hK
    simp only [decide_eq_true_eq]
    rw [fit_code hLs (gC Q hQ), hv Q hQ s]; simp
  have hC : ∀ r, fits (turn n r (cw w')) (turns n n (PL.map (code 0))) = 0 := by
    intro r
    rw [← cw_rot]
    refine hCg _ (letters_rot hn0 hL' r) (fun P hP s => ?_)
    have := hf2 P hP (r + s)
    simpa only [rotP_comp hn0] using this
  have hC0 : fits (cw w') (turns n n (PL.map (code 0))) = 0 := hCg w' hL' hf2
  have hlt5 : ∀ K ∈ (recvs n tab).map (code 0) ++ ((sends n tab).map (code 0) ++ within M (turns n n (PL.map (code 0)))), K < 2 ^ (5 * (N + j + 3)) := by
    rw [hN, show 5 * (5 * n) = 25 * n by ring]
    intro K hK
    rcases List.mem_append.mp hK with h | h
    · exact ltP K h
    · rcases List.mem_append.mp h with h | h
      · exact ltG K h
      · unfold within at h; rw [sel_eq] at h; exact turns_lt ltC n le_rfl K (List.mem_filter.mp h).1
  -- one spoke
  have hone : ∀ r < n, fits (turn n r (cw w')) ((recvs n tab).map (code 0)) ≤
      fits (turn n r (cw w')) ((sends n tab).map (code 0)) + win n K.Ft (cw w') r := by
    intro r _
    have := caps_ok hU hcap hlt5 (c := turn n r (cw w')) (fun u => hcl _) (within_fits _ _ _ (hC r))
    rw [turn_spoke (by omega), turn_spoke (by omega), turn_spoke (by omega)] at this
    unfold win
    rw [show (0 + r) = r by omega, show 1 + r = r + 1 by omega, show 2 + r = r + 2 by omega] at this
    exact this
  have hP := fits_turns hcl ltP n le_rfl
  have hG := fits_turns hcl ltG n le_rfl
  have hD := caps_le hcap
  have H : WOK n { K with lo := 0, hi := 5 ^ K.p } (cw w') (fits (cw w') (pad K.A (turns n n ((recvs n tab).map (code 0))))) (fits (cw w') (turns n n ((sends n tab).map (code 0)))) := by
    refine ⟨hcl, hcan, fun r => ?_, ?_, Nat.zero_le _, num_lt hcl _⟩
    · apply hD
      have := hcl (r % n); have := hcl ((r + 1) % n); have := hcl ((r + 2) % n); omega
    · rw [fits_pad, hP, hG]
      have := sum_le_sum (fun r hr => hone r (mem_range.mp hr))
      rw [sum_add_distrib] at this
      show _ ≤ _ + (K.A + ∑ r ∈ range n, win n K.Ft (cw w') r)
      omega
  have hmain := hw (cw w') (by rw [cnt_build _ _ hcl, cnt_build _ _ hcl]; exact H) (hit_buildC _ _ hcl _ hC0)
  rw [cnt_build _ _ hcl, cnt_build _ _ hcl] at hmain
  rw [fits_pad, hP, hG] at hmain
  rw [word_eq, ← sum_shift n (fun j => lsum (fun p => w' (rotP n j p)) (tabPats tab)) (by
    have : ∀ p, rotP n n p = rotP n 0 p := fun p => by rw [← rotP_mod n n, Nat.mod_self]
    simp only [this])]
  simp only [hr, sum_sub_distrib]
  have h1 : ((∑ r ∈ range n, fits (turn n r (cw w')) ((recvs n tab).map (code 0)) : ℕ) : ℤ) + K.A ≤
    (∑ r ∈ range n, fits (turn n r (cw w')) ((sends n tab).map (code 0)) : ℕ) + K.T := by exact_mod_cast hmain
  push_cast at h1
  have h2 : (K.T : ℤ) + 60 = 10 * n + K.A := by exact_mod_cast hT
  linarith
end FCT.Wheel
