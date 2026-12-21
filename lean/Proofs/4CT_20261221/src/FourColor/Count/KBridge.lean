import FourColor.Count.Chunk
import FourColor.Count.Gen
import FourColor.Bulk.Reducible
import FourColor.Bulk.Index

/-!
# Kempe co-closure from the port's bulk certificate

`count_check_sound` needs: every trace of the ring size less one that is absent from the tree `T`
completes to a trace in the Kempe co-closure.  `T` need not be the port's `kempeTree`: here the
co-closure comes from a bulk rank-plane certificate (`Bulk.known_coclosure`, no contract check), and
a decidable coverage check ties it to `T`.  The kernel then never evaluates the Kempe closure loop,
whose single evaluation needs more memory than a build machine has at rings 11 and up.
-/

namespace FourColor
namespace Count

open Lean Elab Command Meta in
/-- `gen_nat n := e`: a natural number computed at build time, stored as a literal. -/
elab "gen_nat " id:ident " := " val:term : command => do
  let n := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let ty := mkConst ``Nat
    let e ← Term.elabTermEnsuringType val ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let r ← unsafe evalExpr Nat ty e
    let d : DefinitionVal :=
      { name := n, levelParams := [], type := ty, value := mkNatLit r, hints := .regular 0,
        safety := .safe }
    addDecl (Declaration.defnDecl d) (forceExpose := true)  -- keep the literal body visible to importers (module system)

/-- A check over all traces of length `n`, split by prefixes of length `k`. -/
theorem allT_of_prefixes {n : ℕ} (k : ℕ) (hk : k ≤ n) (f : List Color → Bool)
    (h : (allT k).all (fun p => (tracesFrom n p).all f) = true) : (allT n).all f = true := by
  rw [List.all_eq_true]
  intro e he
  obtain ⟨hl, hz⟩ := (mem_allT_iff _ _).mp he
  have hp : e.take k ∈ allT k := (mem_allT_iff _ _).mpr
    ⟨by simp [List.length_take, hl]; omega, fun c hc => hz c (List.mem_of_mem_take hc)⟩
  have := List.all_eq_true.mp h (e.take k) hp
  refine List.all_eq_true.mp this e (List.mem_map.mpr ⟨e.drop k, ?_, List.take_append_drop k e⟩)
  refine (mem_allT_iff _ _).mpr ⟨?_, fun c hc => hz c (List.mem_of_mem_drop hc)⟩
  simp [List.length_drop, List.length_take, hl]; omega

/-- The coverage test: a trace is in `T`, or its completion is not a coloring trace, or its index
is in the known mask. -/
def covPred (m : ℕ) (T : Ctree) (KM : ℕ) (e : List Color) : Bool :=
  Ctree.mem T (evenize e) || decide (e.sum = 0) || KM.testBit (Bulk.indexOf m e)

/-- The tree of the traces the known mask leaves open: the build-time choice of `T`
(any tree is sound; this one makes the coverage check hold). -/
def planesTree (m KM : ℕ) : Ctree :=
  (allT m).foldl (fun t e =>
    if !KM.testBit (Bulk.indexOf m e) && !decide (e.sum = 0) then t.union (Ctree.ofTrace (evenize e))
    else t) .empty

/-- **The bridge.**  A bulk certificate whose known mask covers every trace absent from `T`. -/
theorem coclosure_of_bulk {cf : Config} {m : ℕ} (hcf : cprsize cf.prog = m + 1)
    (R H C : List ℕ) (hlenH : R.length = H.length) (hClen : m < 2 ^ C.length)
    (hH : H = Bulk.minPerm m R) (hgood : Bulk.goodCheck m R cf.prog = true)
    (hchoice : Bulk.choiceCheck m R C = true) (hpairs : Bulk.allPairs m R H C = true)
    {T : Ctree} {KM : ℕ} (hkm : Bulk.knownMask m R = KM)
    (hcov : (allT m).all (covPred m T KM) = true) :
    ∀ e : List Color, e.length = cprsize cf.prog - 1 → Ctree.mem T (evenize e) = false →
      KempeCoclosure ((cfmap cf).map.RingTrace ((cfmap cf).cpring.rotate 1)) (completeTrace e) := by
  intro e hl hm
  have hlm : e.length = m := by omega
  by_cases hz : (0 : Color) ∈ completeTrace e
  · intro P' hP' hPe
    obtain ⟨-, w, hw, -⟩ := hP' _ hPe
    exact absurd hz (matchg_notMem_zero _ _ w hw)
  · have h0 : (0 : Color) ∉ e := fun h => hz (List.mem_append_left _ h)
    have hs : e.sum ≠ 0 := fun h => hz (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self _))
    have he : e ∈ allT m := (mem_allT_iff _ _).mpr ⟨hlm, fun c hc h => h0 (by subst h; exact hc)⟩
    have hc := List.all_eq_true.mp hcov e he
    simp only [covPred, hm, hs, decide_false, Bool.false_or] at hc
    rw [← hkm] at hc
    have hk := Bulk.known_coclosure cf m hcf R H C hlenH hClen hH hgood hchoice hpairs
      (Bulk.indexOf m e) (Bulk.indexOf_lt m e) hc
    rwa [Bulk.traceOf, Bulk.partialOf_indexOf hlm h0] at hk

end Count
end FourColor
