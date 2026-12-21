-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Bulk.HybridT
import FourColor.Lean632.BulkLift

/-!
# The hybrid certificate without the four-edge cap

`cfCoclosure_of_hybridT` is the port's `cfReducible_of_hybridT`
(Bulk/HybridT.lean) copied with only the contract part changed, exactly as
`cfCoclosure_of_bulkChecks` (BulkLift.lean) changes `cfReducible_of_bulkChecks`:
`contractCheckHLift` drops the `validCtrm` conjunct, the contract's ring size
comes from `cprsize_cfctr_replicate`, and the conclusion is the coclosure half
`CfCoclosure`, to be paired with a separate contract-safety proof.
-/

namespace FourColor
namespace Bulk

open Color

/-- `contractCheckH` without the `validCtrm` conjunct. -/
def contractCheckHLift (cf : Config) (m : ℕ) (R : List ℕ) (resMask : ℕ) : Bool :=
  match cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) with
  | some cpc =>
      (bulkFinal cpc &&& ((2 ^ 3 ^ m - 1) ^^^ (knownMask m R ||| permClose m resMask))) == 0
  | none => false

/-- **C-reducibility from the bulk certificate and a chord-aware residual walk,
read through the packed index table.** -/
theorem cfCoclosure_of_hybridT (cf : Config) (hcfg : ConfigProg cf.prog) (m : ℕ) (hcf : cprsize cf.prog = m + 1)
    (R H C : List ℕ) (hlenH : R.length = H.length) (hClen : m < 2 ^ C.length)
    (hH : H = minPerm m R) (hgood : goodCheck m R cf.prog = true)
    (hchoice : choiceCheck m R C = true) (hpairs : allPairs m R H C = true)
    -- the residual walk
    (ms : Masks) (hlen : ms.len = m + 1) (hchk : ms.consistentCheck = true)
    (certMask goodMask : ℕ) (wl : List (ℕ × List (EdgePerm × ℕ)))
    (rps : RankPairs) (hrps : rps = Masks.buildRank goodMask wl)
    (hlwchk : rps.all (fun q => q.2 &&& ms.full == q.2) = true)
    (ok : ℕ → ℕ → ℕ)
    (hwalk : ms.walkC ok rps (List.range ms.len) [] ms.full certMask = true)
    -- the packed table
    (L : ℕ) (hL : L < 40) (hw : ms.width ≤ 2 ^ L) (hm : 2 * 3 ^ m < 2 ^ 32)
    (T : ℕ) (hT : T = packIdx ms m L) (k : ℕ) (hk : ms.width ≤ k * lanesPerPiece)
    (P : List ℕ) (hP : P = lanePieces T k) (hlast : lastAll ms m = true)
    -- the free witnesses
    (chunk nch : ℕ) (hchunk : 0 < chunk) (hcov : ms.width ≤ nch * chunk)
    (hfree : ∀ i, i < nch → freeCheckT ms m P (knownMask m R) goodMask (i * chunk) chunk = true)
    -- the entries, by level
    (EL : List (List (ℕ × ℕ))) (hEL : EL.length = wl.length)
    (E : List (ℕ × ℕ)) (hEdef : E = EL.flatten)
    (hE : resCheckT ms certMask P E = true)
    (hU : certMask = levelUnion wl)
    -- the residual rank planes
    (R' H' : List ℕ) (hH' : H' = minPerm m R') (htop : wl.length + 1 < rankTop R')
    (hlev : ∀ r, r < wl.length → levelCheck ms m R' wl EL r = true)
    (wlL : List (ℕ × List (EdgePerm × List ℕ))) (hwl : wl = wlOf ms wlL)
    (hwitB : ∀ r, r < wl.length → witCheckL ms m P wlL EL r = true)
    (hzero : (zeroMask m R' &&& ((2 ^ 3 ^ m - 1) ^^^ knownMask m R)) == 0)
    (hnz : (nonZero m R' &&&
      ((2 ^ 3 ^ m - 1) ^^^ buildMask (resPieces E (pieceCount m)))) == 0)
    (S : ℕ → ℕ → List ℕ) (hok : allOkT ms m P certMask ok S R' H' = true)
    (hctr : contractCheckHLift cf m R (buildMask (resPieces E (pieceCount m))) = true) :
    CfCoclosure cf := by
  set P₀ := (cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1) with hP₀
  have hknown := known_coclosure cf m hcf R H C hlenH hClen hH hgood hchoice hpairs
  have hc : ms.Consistent := ms.consistent_of_check hchk
  subst hEdef
  set E := EL.flatten with hEdef
  -- the table
  have hlane : ∀ j, j < ms.width → laneP P j = bigOf ms m j := by
    intro j hj
    rw [hP, laneP_lanePieces _ _ _ (lt_of_lt_of_le hj hk), hT,
      lane_packIdx ms hc hL hm (by omega) hw hj]
  have hlastOk : ∀ j, j < ms.width → lastOk ms m j = true :=
    fun j hj => lastOk_of_lastAll ms hc hlen hlast hj
  have htrace : ∀ j, j < ms.width → traceOf m (bigOf ms m j) = ms.traceOf j :=
    fun j hj => traceOf_bigOf ms hc hlen hj (hlastOk j hj)
  -- free witnesses are in the co-closure
  have hgoodP : ∀ j, j < ms.width → goodMask.testBit j = true → KempeCoclosure P₀ (ms.traceOf j) := by
    intro j hj hgj
    have hi : j / chunk < nch := by
      rw [Nat.div_lt_iff_lt_mul hchunk]; omega
    have h := hfree (j / chunk) hi
    unfold freeCheckT at h
    rw [List.all_eq_true] at h
    have hmem : j ∈ List.range' (j / chunk * chunk) chunk := by
      rw [List.mem_range'_1]
      have := Nat.div_add_mod j chunk
      have := Nat.mod_lt j hchunk
      constructor <;> nlinarith [Nat.div_mul_le_self j chunk]
    have := h j hmem
    simp only [hgj, Bool.not_true, Bool.false_or, hlane j hj] at this
    rw [memPiece_pieces _ _ _ (lt_pieceCount_mul (bigOf_lt ms m j))] at this
    rw [← htrace j hj]
    exact hknown _ (bigOf_lt ms m j) this
  -- what the entry list says of an entry
  have hentry : ∀ e ∈ E, e.1 < ms.width ∧ certMask.testBit e.1 = true ∧
      bigOf ms m e.1 = e.2 ∧ traceOf m e.2 = ms.traceOf e.1 := by
    intro e he
    unfold resCheckT at hE
    rw [List.all_eq_true] at hE
    have := hE e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    obtain ⟨⟨hew, hecert⟩, hebig⟩ := this
    rw [hlane e.1 hew] at hebig
    exact ⟨hew, hecert, hebig, by rw [← hebig]; exact htrace e.1 hew⟩
  -- a certified index has a level, and is an entry of it
  have hlevel : ∀ i, i < ms.width → certMask.testBit i = true →
      ∃ r, r < wl.length ∧ (wl.getD r (0, [])).1.testBit i = true := by
    intro i hi hci
    rw [hU, testBit_levelUnion] at hci
    obtain ⟨ent, hent, hb⟩ := hci
    obtain ⟨r, hr, hget⟩ := exists_getD_of_mem (0, []) wl ent hent
    exact ⟨r, hr, by rw [hget]; exact hb⟩
  have hlevelE : ∀ r, r < wl.length → ∀ i, (wl.getD r (0, [])).1.testBit i = true →
      i < ms.width → ∃ e ∈ EL.getD r [], e.1 = i := by
    intro r hr i hb hi
    have hl := hlev r hr
    unfold levelCheck at hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    rw [hl.1] at hb
    unfold smallMask at hb
    obtain ⟨e', he', hei⟩ :=
      mem_of_testBit_buildMask_resPieces (lt_smallPieceCount_mul ms hi) hb
    rw [List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    exact ⟨e, he, hei⟩
  have hsub : ∀ r, r < wl.length → ∀ e ∈ EL.getD r [], e ∈ E := by
    intro r hr e he
    rw [hEdef, List.mem_flatten]
    exact ⟨EL.getD r [], getD_mem [] EL r (by omega), he⟩
  -- the rank of an entry of level `r` is `r + 1`
  have hval : ∀ r, r < wl.length → ∀ e ∈ EL.getD r [], val R' e.2 = r + 1 := by
    intro r hr e he
    have hl := hlev r hr
    unfold levelCheck at hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    have hbig : e.2 < 3 ^ m := by
      rw [← (hentry e (hsub r hr e he)).2.2.1]; exact bigOf_lt ms m e.1
    have hbit := testBit_buildMask_resPieces_of_mem he (lt_pieceCount_mul hbig)
    have h0 := congrArg (fun x => x.testBit e.2) hl.2
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit,
      hbit, hbig, decide_true, Bool.true_and, Bool.true_xor, testBit_valMask m R' _ _ hbig] at h0
    simpa using h0
  -- the rank function
  set rank : List Color → ℕ := rankOf m R' with hrank
  have hrankE : ∀ e ∈ E, rank (ms.traceOf e.1) = val R' e.2 := by
    intro e he
    obtain ⟨-, -, hbig, htr⟩ := hentry e he
    rw [hrank, ← htr, rankOf_traceOf m R' (by rw [← hbig]; exact bigOf_lt ms m e.1)]
  have hgoodAllPerm : ∀ (g : EdgePerm) (j : ℕ), j < 3 ^ m →
      (knownMask m R).testBit (permIdx g m j) = (knownMask m R).testBit j :=
    fun g j hj => permClose_permIdx m _ g j hj
  have hzero' : zeroMask m R' &&& ((2 ^ 3 ^ m - 1) ^^^ knownMask m R) = 0 := by
    simpa using hzero
  -- the hypotheses of the chord-aware walk
  have hlw := ms.hlw_of_check rps hlwchk
  have hwit := ms.hwit_of_buildRank certMask goodMask (P := KempeCoclosure P₀) wl hgoodP
    (fun ent hent gm hgm i hi hb => by
      obtain ⟨r, hr, hget⟩ := exists_getD_of_mem (0, []) wl ent hent
      have hl := hlev r hr
      unfold levelCheck at hl
      simp only [Bool.and_eq_true, beq_iff_eq] at hl
      rw [← hget]
      -- the witness check of level `r`
      have hrL : r < wlL.length := by rw [hwl, wlOf, List.length_map] at hr; exact hr
      have hgetL : (wl.getD r (0, [])).2 =
          (wlL.getD r (0, [])).2.map fun gjs => (gjs.1, smallMaskIdx ms gjs.2) := by
        rw [hwl, getD_wlOf ms wlL hrL]
      have hgm' : gm ∈ (wlL.getD r (0, [])).2.map fun gjs => (gjs.1, smallMaskIdx ms gjs.2) := by
        rw [← hgetL, hget]; exact hgm
      rw [List.mem_map] at hgm'
      obtain ⟨gjs, hgjs, rfl⟩ := hgm'
      simp only at hb
      have hiS : i ∈ gjs.2 := mem_of_testBit_smallMaskIdx ms hi hb
      have h := hwitB r hr
      unfold witCheckL at h
      rw [List.all_eq_true] at h
      have h := h gjs hgjs
      rw [List.all_eq_true] at h
      have h := h i hiS
      simp only [Bool.and_eq_true, decide_eq_true_eq, hlane i hi] at h
      obtain ⟨-, h⟩ := h
      have hpl : permIdx gjs.1 m (bigOf ms m i) < 3 ^ m := permIdx_lt _ (bigOf_lt ms m i)
      rw [memPiece_pieces _ _ _ (lt_pieceCount_mul hpl)] at h
      obtain ⟨e, he, hej⟩ := mem_of_testBit_buildMask_resPieces (lt_pieceCount_mul hpl) h
      obtain ⟨hew, hecert, -, htr⟩ := hentry e (hsub r hr e he)
      refine ⟨e.1, hew, hecert, ?_, ?_⟩
      · rw [hl.1]
        unfold smallMask
        have hmem' : e.swap ∈ (EL.getD r []).map Prod.swap := List.mem_map_of_mem he
        exact testBit_buildMask_resPieces_of_mem hmem' (by
          show e.1 < smallPieceCount ms * pieceBits
          exact lt_smallPieceCount_mul ms hew)
      · rw [← htr, hej, traceOf_permIdx, htrace i hi])
  rw [← hrps] at hwit
  have hlvl : ∀ (pre : RankPairs) (q : ℕ × ℕ) (post : RankPairs), rps = pre ++ q :: post →
      ∀ i, i < ms.width → certMask.testBit i = true → q.1.testBit i = true →
        rank (ms.traceOf i) = pre.length + 1 := by
    intro pre q post hsplit i hi hci hb
    have hr : pre.length < wl.length := by
      have := congrArg List.length hsplit
      rw [hrps, length_buildRank] at this
      simp at this; omega
    have hq : q.1 = (wl.getD pre.length (0, [])).1 := by
      rw [← getD_buildRank_fst goodMask wl pre.length, ← hrps, hsplit,
        Masks.getD_append_length]
    rw [hq] at hb
    obtain ⟨e, he, rfl⟩ := hlevelE pre.length hr i hb hi
    rw [hrankE e (hsub _ hr e he), hval _ hr e he]
  have hcovL : ∀ i, i < ms.width → certMask.testBit i = true → ∃ q ∈ rps, q.1.testBit i = true := by
    intro i hi hci
    obtain ⟨r, hr, hb⟩ := hlevel i hi hci
    refine ⟨rps.getD r (0, 0), getD_mem _ _ _ (by rw [hrps, length_buildRank]; exact hr), ?_⟩
    rw [hrps, getD_buildRank_fst]; exact hb
  have hokW : ∀ q p i, i < ms.width → certMask.testBit i = true → (ok q p).testBit i = true →
      ∀ (w : Chromogram) (cs : List (ℕ × ℕ)), matchg [] (ms.traceOf i) w = true →
        chords w = some cs → (q, p) ∈ cs →
        ∃ et', matchg [] et' w = true ∧
          (KempeCoclosure P₀ et' ∨ ∃ g : EdgePerm, ms.Cert certMask (et'.map g) ∧
            rank (et'.map g) < rank (ms.traceOf i)) := by
    intro q p i hi hci hokb w cs hmw hcs hqp
    have hbiglt : bigOf ms m i < 3 ^ m := bigOf_lt ms m i
    have htr := htrace i hi
    -- the chord is a pair
    have hchord := chord_facts (by rw [← htr] at hmw; exact hmw) hcs hqp
    have hqlt : q < p := hchord.1
    have hpm : p ≤ m := by have := hchord.2.1; rw [length_traceOf] at this; omega
    -- the settling mask maps into the bulk one
    have hokB : (okBig m q p R' H').testBit (bigOf ms m i) = true := by
      unfold allOkT at hok
      rw [List.all_eq_true] at hok
      have h := hok (q, p) (mem_pairList.mpr ⟨hqlt, hpm⟩)
      unfold okCheckT at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hS, hall⟩ := h
      rw [hS] at hokb
      have hj := mem_of_testBit_smallMaskIdx ms hi hokb
      rw [List.all_eq_true] at hall
      have h := hall i hj
      simp only [Bool.and_eq_true, decide_eq_true_eq, hlane i hi] at h
      rw [memPiece_pieces _ _ _ (lt_pieceCount_mul hbiglt)] at h
      exact h.2
    -- the trace ranks at its level
    obtain ⟨r, hr, hb⟩ := hlevel i hi hci
    obtain ⟨e, he, rfl⟩ := hlevelE r hr i hb hi
    have heE := hsub r hr e he
    obtain ⟨-, -, hbig, -⟩ := hentry e heE
    have hvtop : val R' (bigOf ms m e.1) < rankTop R' := by rw [hbig, hval r hr e he]; omega
    -- the witness, in the bulk space
    obtain ⟨et', hmet', hw'⟩ := witness_of_chord hH' (by rw [hH', length_minPerm]) hzero'
      hgoodAllPerm hbiglt hvtop (by rw [← htr] at hmw; exact hmw) hcs hqp hokB
    refine ⟨et', hmet', ?_⟩
    rcases hw' with ⟨j, hj, hkj, rfl⟩ | ⟨g, ⟨j, hj, hpos, hjtop, hje⟩, hlt⟩
    · exact Or.inl (hknown j hj hkj)
    · refine Or.inr ⟨g, ?_, ?_⟩
      · have hnzj : (nonZero m R').testBit j = true := by
          rw [testBit_nonZero R' hj]; simp [hpos, hjtop]
        have hnz' : nonZero m R' &&&
            ((2 ^ 3 ^ m - 1) ^^^ buildMask (resPieces E (pieceCount m))) = 0 := by
          simpa using hnz
        have h0 := congrArg (fun x => x.testBit j) hnz'
        simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
          Nat.zero_testBit, hnzj, hj, decide_true, Bool.true_and, Bool.true_xor] at h0
        have hbj : (buildMask (resPieces E (pieceCount m))).testBit j = true := by
          cases h : (buildMask (resPieces E (pieceCount m))).testBit j
          · rw [h] at h0; exact absurd h0 (by simp)
          · rfl
        obtain ⟨e', he', hej⟩ := mem_of_testBit_buildMask_resPieces (lt_pieceCount_mul hj) hbj
        obtain ⟨hew', hecert', -, htr'⟩ := hentry e' he'
        refine ⟨e'.1, hew', hecert', ?_⟩
        rw [← htr', hej, hje]
      · rw [htr] at hlt
        exact hlt
  -- the residual walk certifies its traces, with the co-closure as the base predicate
  have hco := ms.coclosure_of_walkC hc certMask ok rps rank hlw hlvl hcovL hwit hokW hwalk
    (fun _ hi => ms.testBit_full hi)
  have hres : ∀ et, ms.Cert certMask et → KempeCoclosure P₀ et := fun et h =>
    kempeCoclosure_trans (fun _ h' => h') (hco et h)
  -- the contract
  unfold contractCheckHLift at hctr
  cases hcpc : cfctr cf.prog (List.replicate (cprsize cf.prog) false) (cfcontractMask cf) with
  | none => rw [hcpc] at hctr; exact absurd hctr (by simp)
  | some cpc =>
    rw [hcpc] at hctr
    have hcov : (bulkFinal cpc &&& ((2 ^ 3 ^ m - 1) ^^^
        (knownMask m R ||| permClose m (buildMask (resPieces E (pieceCount m)))))) = 0 := by
      simpa using hctr
    have hcm : (cfcontractMask cf).length = ctrmsize cf.prog := by
      rw [cfcontractMask, length_ctrmask]
    have hsize : cprsize cpc = cprsize cf.prog := cprsize_cfctr_replicate hcm hcpc
    have hsize' : cprsize cpc = m + 1 := by rw [hsize, hcf]
    refine cfCoclosure_of_tree hcfg hcpc ?_
    intro es hes
    obtain ⟨j, hjlt, hbit, g, hg⟩ := contract_mem_bulk hsize' hes
    have hkn : (knownMask m R ||| permClose m (buildMask (resPieces E (pieceCount m)))).testBit j
        = true := by
      have := congrArg (fun x => x.testBit j) hcov
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit,
        hbit, hjlt, decide_true, Bool.true_and, Bool.true_xor] at this
      cases h : (knownMask m R ||| permClose m (buildMask (resPieces E (pieceCount m)))).testBit j
      · rw [h] at this; exact absurd this (by simp)
      · rfl
    rw [Nat.testBit_or, Bool.or_eq_true] at hkn
    rw [hg]
    apply kempeCoclosure_map g
    rcases hkn with hkn | hkn
    · exact hknown j hjlt hkn
    · obtain ⟨g', hg'⟩ := (testBit_permClose m _ j hjlt).mp hkn
      have hgj := permIdx_lt g' hjlt
      obtain ⟨e, heE, hej⟩ := mem_of_testBit_buildMask_resPieces (lt_pieceCount_mul hgj) hg'
      obtain ⟨hew, hecert, -, htr⟩ := hentry e heE
      have hco' : KempeCoclosure P₀ (traceOf m (permIdx g' m j)) := by
        rw [← hej, htr]
        exact hres _ ⟨e.1, hew, hecert, rfl⟩
      rw [traceOf_permIdx] at hco'
      exact kempeCoclosure_of_map g' hco'

end Bulk
end FourColor
