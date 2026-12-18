import FourColorGeometry.F7Kempe.F7JoinJ
/-!
# The even heptagon family: from an all-V word-level co-closure to `JEKempe V` (V >= 3)

`VallJ` (31 states, 59 edges) accepts every `CompatJ` ring word of length >= 17 that starts `c0 c1` (both orders of
c2/c3, no canonical split). `jeKempe_of`: if every proper `VallJ` trace is in the Kempe co-closure of `GoodTr G0`
(the shape `Sym.Levels.coclosure_levels` delivers), then `JEKempe V` holds for every V >= 3.
-/
namespace FourColor.Sym.F7Link
open FourColor Color FourColor.Sym

def VallJE : Edges := [(0, c0, 1), (1, c1, 2), (2, c0, 3), (2, c2, 3), (2, c3, 3), (3, c1, 4), (4, c0, 5), (4, c2, 5), (4, c3, 5), (5, c1, 6), (6, c0, 7), (6, c2, 7), (6, c3, 7), (7, c1, 8), (8, c0, 9), (8, c0, 10), (8, c2, 9), (8, c2, 11), (8, c3, 9), (8, c3, 12), (9, c1, 8), (10, c2, 13), (10, c3, 13), (11, c0, 13), (11, c3, 13), (12, c0, 13), (12, c2, 13), (13, c1, 14), (14, c0, 15), (14, c2, 16), (14, c3, 17), (15, c1, 18), (15, c2, 18), (15, c3, 18), (16, c0, 19), (16, c1, 19), (16, c3, 19), (17, c0, 20), (17, c1, 20), (17, c2, 20), (18, c0, 21), (19, c2, 22), (20, c3, 23), (21, c1, 24), (21, c2, 24), (21, c3, 24), (22, c0, 25), (22, c1, 25), (22, c3, 25), (23, c0, 26), (23, c1, 26), (23, c2, 26), (24, c0, 27), (25, c2, 28), (26, c3, 29), (27, c2, 30), (27, c3, 30), (28, c3, 30), (29, c2, 30)]
def VallJ : VA := ⟨VallJE, [0], [30]⟩

/-! ## Every normalised CompatJ word with V >= 3 is accepted by VallJ -/

def ix : Color → ℕ
  | .c0 => 0 | .c1 => 0 | .c2 => 1 | .c3 => 2

theorem eY0 : ∀ y : Color, y ≠ c1 → (2, y, 3) ∈ VallJE := by decide
theorem eY1 : ∀ y : Color, y ≠ c1 → (4, y, 5) ∈ VallJE := by decide
theorem eY2 : ∀ y : Color, y ≠ c1 → (6, y, 7) ∈ VallJE := by decide
theorem eY3 : ∀ y : Color, y ≠ c1 → (8, y, 9) ∈ VallJE := by decide
theorem eC : ∀ c : Color, c ≠ c1 → (8, c, 10 + ix c) ∈ VallJE := by decide
theorem eD : ∀ c d : Color, c ≠ c1 → d ≠ c → d ≠ c1 → (10 + ix c, d, 13) ∈ VallJE := by decide
theorem eX : ∀ x : Color, x ≠ c1 → (14, x, 15 + ix x) ∈ VallJE := by decide
theorem eT1 : ∀ x t : Color, x ≠ c1 → t ≠ x → (15 + ix x, t, 18 + ix x) ∈ VallJE := by decide
theorem eX2 : ∀ x : Color, x ≠ c1 → (18 + ix x, x, 21 + ix x) ∈ VallJE := by decide
theorem eT3 : ∀ x t : Color, x ≠ c1 → t ≠ x → (21 + ix x, t, 24 + ix x) ∈ VallJE := by decide
theorem eX3 : ∀ x : Color, x ≠ c1 → (24 + ix x, x, 27 + ix x) ∈ VallJE := by decide
theorem eT5 : ∀ x t : Color, x ≠ c1 → t ≠ x → t ≠ c0 → t ≠ c1 → (27 + ix x, t, 30) ∈ VallJE := by
  intro x t; cases x <;> cases t <;> decide

theorem loop8 : ∀ ys : List Color, (∀ y ∈ ys, y ≠ c1) → Run VallJE 8 (ys.flatMap fun y => [y, c1]) 8
  | [], _ => rfl
  | y :: ys, h => ⟨9, eY3 y (h y (by simp)), 8, by decide, loop8 ys (fun z hz => h z (by simp [hz]))⟩

theorem tail_run {c d x t1 t3 t5 : Color} (h3 : c ≠ c1) (h4 : d ≠ c) (h5 : d ≠ c1) (h6 : x ≠ c1) (h7 : t1 ≠ x)
    (h8 : t3 ≠ x) (h9 : t5 ≠ x) (h10 : t5 ≠ c0) (h11 : t5 ≠ c1) :
    Run VallJE 8 [c, d, c1, x, t1, x, t3, x, t5] 30 :=
  ⟨_, eC c h3, _, eD c d h3 h4 h5, 14, by decide, _, eX x h6, _, eT1 x t1 h6 h7, _, eX2 x h6, _, eT3 x t3 h6 h8,
    _, eX3 x h6, _, eT5 x t5 h6 h9 h10 h11, rfl⟩

theorem vallJ_acc {w : List Color} (hw : CompatJ w) (ha : w.head? = some c0) (hb : w.tail.head? = some c1)
    (hl : 17 ≤ w.length) : VallJ.Acc w := by
  obtain ⟨a, b, c, d, x, t1, t3, t5, ys, rfl, -, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hw
  simp only [List.cons_append, List.head?_cons, Option.some.injEq, List.tail_cons] at ha hb
  subst ha; subst hb
  match ys, h2, hl with
  | y1 :: y2 :: y3 :: ys, h2, _ =>
    have r : Run VallJE 8 ((ys.flatMap fun y => [y, c1]) ++ [c, d, c1, x, t1, x, t3, x, t5]) 30 :=
      (run_append _ _ _ _).2 ⟨8, loop8 ys (fun z hz => h2 z (by simp [hz])), tail_run h3 h4 h5 h6 h7 h8 h9 h10 h11⟩
    refine ⟨0, by simp [VallJ], 30, by simp [VallJ], ?_⟩
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at r ⊢
    exact ⟨1, by decide, 2, by decide, 3, eY0 y1 (h2 y1 (by simp)), 4, by decide, 5, eY1 y2 (h2 y2 (by simp)),
      6, by decide, 7, eY2 y3 (h2 y3 (by simp)), 8, by decide, r⟩
  | [], _, hl => simp at hl
  | [_], _, hl => simp at hl
  | [_, _], _, hl => simp at hl

/-! ## Normalising a CompatJ word -/

theorem compatJ_map {f : Color → Color} (hf : Function.Injective f) {w : List Color} (h : CompatJ w) :
    CompatJ (w.map f) := by
  obtain ⟨a, b, c, d, x, t1, t3, t5, ys, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨f a, f b, f c, f d, f x, f t1, f t3, f t5, ys.map f, ?_, hf.ne h1, ?_, hf.ne h3, hf.ne h4, hf.ne h5,
    hf.ne h6, hf.ne h7, hf.ne h8, hf.ne h9, hf.ne h10, hf.ne h11⟩
  · simp [List.map_flatMap, List.flatMap_map]
  · intro y hy; obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy; exact hf.ne (h2 y' hy')

theorem compatJ_chain {w : List Color} (hw : CompatJ w) (ha : w.head? = some c0) :
    ∃ l, w = c0 :: l ∧ Chain c0 l ∧ l.getLastD c0 ≠ c0 := by
  obtain ⟨a, b, c, d, x, t1, t3, t5, ys, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hw
  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ha
  subst ha
  simp only [List.cons_append]
  have htl : Chain b [c, d, b, x, t1, x, t3, x, t5] := by
    simp only [Chain]
    exact ⟨h3.symm, h4.symm, h5, h6.symm, h7.symm, h7, h8.symm, h8, h9.symm, trivial⟩
  refine ⟨_, rfl, (show c0 ≠ b ∧ Chain b _ from ⟨h1, chain_flat htl ys h2⟩), ?_⟩
  have : (b :: ((ys.flatMap fun y => [y, b]) ++ [c, d, b, x, t1, x, t3, x, t5])) =
      (b :: (ys.flatMap fun y => [y, b]) ++ [c, d, b, x, t1, x, t3, x]) ++ [t5] := by simp
  rw [this, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by simp)]; simpa using h10

theorem normaliseJ {w : List Color} (hw : CompatJ w) :
    ∃ (φ : Color → Color) (g : EdgePerm), Function.Injective φ ∧ (w.map φ).head? = some c0 ∧
      (w.map φ).tail.head? = some c1 ∧ trace (w.map φ) = (trace w).map g := by
  obtain ⟨a, b, c, d, x, t1, t3, t5, ys, rfl, h1, -⟩ := hw
  have hab : a + b ≠ 0 := by
    intro h; apply h1; have := congrArg (a + ·) h; exact (by simpa [← add_assoc] using this : b = a).symm
  refine ⟨fun c => EdgePerm.rotTo (a + b) (a + c), EdgePerm.rotTo (a + b), ?_, by simp, ?_, ?_⟩
  · intro c d h
    have := EdgePerm.apply_injective _ h
    simpa using congrArg (a + ·) this
  · simp only [List.cons_append, List.map_cons, List.tail_cons, List.head?_cons]
    exact congrArg some (EdgePerm.rotTo_apply_self hab)
  · rw [show (fun c => EdgePerm.rotTo (a + b) (a + c)) = (EdgePerm.rotTo (a + b)) ∘ (a + ·) from rfl,
      ← List.map_map, trace_map, trace_map_add]

/-! ## The link -/

/-- **Even heptagon, V >= 3, from the all-V word-level co-closure.** -/
theorem jeKempe_of (H : ∀ et, WordTr VallJ et → KempeCoclosure (GoodTr G0F7.V0) et) (V : ℕ) (hV : 3 ≤ V) :
    JEKempe V := by
  intro w hw hlen
  obtain ⟨φ, g, hφ, ha, hb, htr⟩ := normaliseJ hw
  have hw1 := compatJ_map hφ hw
  obtain ⟨l, hl, hch, hlast⟩ := compatJ_chain hw1 ha
  have hacc := vallJ_acc hw1 ha hb (by rw [List.length_map]; omega)
  have key : KempeCoclosure (GoodTr G0F7.V0) (trace w) := by
    have := H _ ⟨l, hl ▸ hacc, hch, hlast, by rw [← hl]⟩
    rw [htr] at this
    exact kempeCoclosure_of_map g this
  refine coclosure_mono ?_ (coclosure_len key)
  rintro e ⟨he, hl'⟩
  obtain ⟨g', w', hext, rfl⟩ := goodTr_ext he
  exact ⟨g', w', by simpa using hl', hext, rfl⟩

end FourColor.Sym.F7Link

