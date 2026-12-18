import FourColorGeometry.H6.H6Compat


/-! # Contract-word automata of H6 and the coclosure assembly

`VO` (odd hub, contract O1) and `VE` (even hub, contract E2) accept exactly the contract-compatible
frame words with first two colors `c0 c1` (CHECKED against brute force at hubs 9-13: check_vall.py).
`h6_coclosure_of` reduces the coclosure field of `cfH6 j` to ONE statement per parity:
`HO : ∀ et, WordTr VO et → KempeCoclosure (GoodTr G0H6.V0) et` (and `HE` for `VE`), the statement the
certificate build proves. -/

namespace FourColor.Sym.H6Link
open FourColor Color FourColor.Sym

def VOE : Edges := [(0, c0, 1), (1, c1, 2), (2, c0, 3), (3, c1, 4), (3, c2, 4), (3, c3, 4), (4, c0, 5), (5, c1, 6), (5, c1, 11), (5, c2, 6), (5, c2, 12), (5, c3, 6), (5, c3, 13), (6, c0, 5), (11, c2, 16), (11, c3, 17), (12, c1, 15), (12, c3, 17), (13, c1, 15), (13, c2, 16), (15, c2, 20), (15, c3, 21), (16, c1, 19), (16, c3, 21), (17, c1, 19), (17, c2, 20), (19, c0, 23), (19, c2, 23), (19, c3, 23), (20, c0, 24), (20, c1, 24), (20, c3, 24), (21, c0, 25), (21, c1, 25), (21, c2, 25), (23, c1, 27), (24, c2, 28), (25, c3, 29), (27, c0, 31), (27, c2, 31), (27, c3, 31), (28, c0, 32), (28, c1, 32), (28, c3, 32), (29, c0, 33), (29, c1, 33), (29, c2, 33), (31, c1, 35), (32, c2, 36), (33, c3, 37), (35, c2, 38), (35, c3, 38), (36, c1, 38), (36, c3, 38), (37, c1, 38), (37, c2, 38)]
def VO : VA := ⟨VOE, [0], [38]⟩
def VEE : Edges := [(0, c0, 1), (1, c1, 2), (2, c0, 3), (2, c2, 3), (2, c3, 3), (3, c1, 4), (4, c0, 5), (4, c0, 10), (4, c2, 5), (4, c2, 12), (4, c3, 5), (4, c3, 13), (5, c1, 4), (10, c2, 16), (10, c3, 17), (12, c0, 14), (12, c3, 17), (13, c0, 14), (13, c2, 16), (14, c2, 18), (14, c3, 18), (16, c0, 18), (16, c3, 18), (17, c0, 18), (17, c2, 18), (18, c1, 22), (22, c0, 26), (22, c2, 28), (22, c3, 29), (26, c2, 32), (26, c3, 33), (28, c0, 30), (28, c3, 33), (29, c0, 30), (29, c2, 32), (30, c2, 34), (30, c3, 34), (32, c0, 34), (32, c3, 34), (33, c0, 34), (33, c2, 34), (34, c1, 38)]
def VE : VA := ⟨VEE, [0], [38]⟩

/-! ### A Boolean runner -/

def stepR (E : Edges) (S : List ℕ) (c : Color) : List ℕ :=
  E.filterMap fun e => if S.contains e.1 && decide (e.2.1 = c) then some e.2.2 else none

def runR (E : Edges) : List ℕ → List Color → List ℕ
  | S, [] => S
  | S, c :: w => runR E (stepR E S c) w

theorem run_of_runR {E : Edges} : ∀ (w : List Color) (S : List ℕ) (f : ℕ), f ∈ runR E S w →
    ∃ s ∈ S, Run E s w f
  | [], S, f, h => ⟨f, h, rfl⟩
  | c :: w, S, f, h => by
    obtain ⟨m, hm, hr⟩ := run_of_runR w _ f h
    simp only [stepR, List.mem_filterMap] at hm
    obtain ⟨e, he, hif⟩ := hm
    split_ifs at hif with hc
    · simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
      simp only [Option.some.injEq] at hif
      subst hif
      exact ⟨e.1, hc.1, e.2.2, by rw [← hc.2]; exact he, hr⟩

theorem run_of_mem {E : Edges} {s f : ℕ} {w : List Color} (h : f ∈ runR E [s] w) : Run E s w f := by
  obtain ⟨s', hs, hr⟩ := run_of_runR w [s] f h
  simp only [List.mem_singleton] at hs; subst hs; exact hr

/-! ### Odd hub -/

theorem loopO : ∀ zs : List Color, (∀ r ∈ zs, r ≠ c0) → Run VOE 5 (zs.flatMap fun r => [r, c0]) 5
  | [], _ => rfl
  | r :: zs, h => by
    rw [List.flatMap_cons, run_append]
    refine ⟨5, run_of_mem ?_, loopO zs (fun x hx => h x (by simp [hx]))⟩
    have := h r (by simp)
    cases r <;> first | exact absurd rfl this | decide

theorem tailO : ∀ p0 p1 X p3 p5 p7 : Color, p0 ≠ c0 → p1 ≠ c0 → p1 ≠ X → p0 ≠ p1 → X ≠ c0 → p3 ≠ X →
    p5 ≠ X → p7 ≠ c0 → p7 ≠ X → 38 ∈ runR VOE [5] [p0, p1, X, p3, X, p5, X, p7] := by
  decide +kernel

theorem chain_flat6 {b : Color} {tl : List Color} (htl : Chain b tl) :
    ∀ ys : List Color, (∀ y ∈ ys, y ≠ b) → Chain b ((ys.flatMap fun y => [y, b]) ++ tl)
  | [], _ => by simpa using htl
  | y :: ys, hy => by
    have h0 : y ≠ b := hy y (by simp)
    exact (show b ≠ y ∧ y ≠ b ∧ Chain b _ from ⟨h0.symm, h0, chain_flat6 htl ys (fun z hz => hy z (by simp [hz]))⟩)

/-- the odd-hub word, regrouped: `H a₁ H (a H)* tail` -/
theorem compatO_form {w : List Color} (hw : CompatO w) : ∃ (H a1 p0 p1 X p3 p5 p7 : Color) (zs : List Color),
    w = H :: a1 :: H :: ((zs.flatMap fun r => [r, H]) ++ [p0, p1, X, p3, X, p5, X, p7]) ∧
    a1 ≠ H ∧ (∀ r ∈ zs, r ≠ H) ∧ p0 ≠ H ∧ p1 ≠ H ∧ p1 ≠ X ∧ p0 ≠ p1 ∧ X ≠ H ∧ p3 ≠ X ∧ p5 ≠ X ∧
    p7 ≠ H ∧ p7 ≠ X := by
  obtain ⟨H, z, p0, p1, X, p3, p5, p7, ys, rfl, hys, hz, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hw
  have key : ∀ (ys : List Color) (z : Color), (∀ r ∈ ys, r ≠ H) → z ≠ H →
      ∃ (a1 : Color) (zs : List Color), (ys.flatMap fun r => [H, r]) ++ [H, z, H] = H :: a1 :: H :: (zs.flatMap fun r => [r, H]) ∧
        a1 ≠ H ∧ ∀ r ∈ zs, r ≠ H := by
    intro ys
    induction ys with
    | nil => intro z _ hz; exact ⟨z, [], rfl, hz, by simp⟩
    | cons y ys ih =>
      intro z hys hz
      obtain ⟨a1, zs, he, ha, hzs⟩ := ih z (fun r hr => hys r (by simp [hr])) hz
      refine ⟨y, a1 :: zs, ?_, hys y (by simp), ?_⟩
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append] at he ⊢
        rw [he]
      · intro r hr; simp only [List.mem_cons] at hr; rcases hr with rfl | hr; exact ha; exact hzs r hr
  obtain ⟨b1, zs, he, hb, hzs⟩ := key ys z hys hz
  refine ⟨H, b1, p0, p1, X, p3, p5, p7, zs, ?_, hb, hzs, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  have : (ys.flatMap fun r => [H, r]) ++ [H, z, H, p0, p1, X, p3, X, p5, X, p7] =
      ((ys.flatMap fun r => [H, r]) ++ [H, z, H]) ++ [p0, p1, X, p3, X, p5, X, p7] := by simp
  rw [this, he]; simp

theorem a2O_mem : ∀ a : Color, a ≠ c0 → 5 ∈ runR VOE [3] [a, c0] := by decide

/-- odd hub, at least two run letters (hub ≥ 11; the length is `2 * zs.length + 11`) -/
theorem compatO_wordTr {w : List Color} (hw : CompatO w) (ha : w.head? = some c0)
    (hb : w.tail.head? = some c1) (hl : 13 ≤ w.length) : WordTr VO (trace w) := by
  obtain ⟨H, a1, p0, p1, X, p3, p5, p7, zs0, rfl, h1, hzs0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ :=
    compatO_form hw
  obtain ⟨a2, zs, rfl⟩ : ∃ a2 zs, zs0 = a2 :: zs := by
    cases zs0 with
    | nil => simp at hl
    | cons a zs => exact ⟨a, zs, rfl⟩
  have h2 := hzs0 a2 (by simp)
  have hzs : ∀ r ∈ zs, r ≠ H := fun r hr => hzs0 r (by simp [hr])
  simp only [List.head?_cons, Option.some.injEq, List.tail_cons] at ha hb
  subst ha hb
  refine ⟨_, ⟨0, by simp [VO], 38, by simp [VO], ?_⟩, ?_, ?_, rfl⟩
  · show Run VOE 0 (c0 :: c1 :: c0 :: (((a2 :: zs).flatMap fun r => [r, c0]) ++ [p0, p1, X, p3, X, p5, X, p7])) 38
    rw [show c0 :: c1 :: c0 :: (((a2 :: zs).flatMap fun r => [r, c0]) ++ [p0, p1, X, p3, X, p5, X, p7]) =
      [c0, c1, c0] ++ ([a2, c0] ++ ((zs.flatMap fun r => [r, c0]) ++ [p0, p1, X, p3, X, p5, X, p7])) by simp,
      run_append]
    refine ⟨3, run_of_mem (by decide), ?_⟩
    rw [run_append]
    refine ⟨5, run_of_mem (a2O_mem a2 h2), ?_⟩
    rw [run_append]
    exact ⟨5, loopO zs hzs, run_of_mem (tailO p0 p1 X p3 p5 p7 b1 b2 b3 b4 b5 b6 b7 b8 b9)⟩
  · have htl : Chain c0 [p0, p1, X, p3, X, p5, X, p7] :=
      ⟨Ne.symm b1, b4, b3, Ne.symm b6, b6, Ne.symm b7, b7, Ne.symm b9, trivial⟩
    exact ⟨by decide, by decide, chain_flat6 htl (a2 :: zs) hzs0⟩
  · show (c1 :: c0 :: (((a2 :: zs).flatMap fun r => [r, c0]) ++ [p0, p1, X, p3, X, p5, X, p7])).getLastD c0 ≠ c0
    have : c1 :: c0 :: (((a2 :: zs).flatMap fun r => [r, c0]) ++ [p0, p1, X, p3, X, p5, X, p7]) =
      (c1 :: c0 :: (((a2 :: zs).flatMap fun r => [r, c0]) ++ [p0, p1, X, p3, X, p5, X])) ++ [p7] := by simp
    rw [this, List.getLastD_concat]; exact b8

/-! ### Even hub -/

theorem loopE : ∀ zs : List Color, (∀ r ∈ zs, r ≠ c1) → Run VEE 4 (zs.flatMap fun r => [r, c1]) 4
  | [], _ => rfl
  | r :: zs, h => by
    rw [List.flatMap_cons, run_append]
    refine ⟨4, run_of_mem ?_, loopE zs (fun x hx => h x (by simp [hx]))⟩
    have := h r (by simp)
    cases r <;> first | exact absurd rfl this | decide

theorem tailE : ∀ p0 p1 p2 p4 Y p6 : Color, p0 ≠ c1 → p1 ≠ c1 → p2 ≠ c1 → p0 ≠ p1 → p1 ≠ p2 →
    p4 ≠ c1 → Y ≠ c1 → p4 ≠ Y → p6 ≠ Y → p6 ≠ c1 →
    38 ∈ runR VEE [4] [p0, p1, p2, c1, p4, Y, p6, c1] := by
  decide +kernel

theorem a2_mem : ∀ a : Color, a ≠ c1 → 4 ∈ runR VEE [2] [a, c1] := by decide

/-- the even-hub word, regrouped: `a₁ H a₂ H (a H)* tail` -/
theorem compatE_form {w : List Color} (hw : CompatE w) : ∃ (H a1 a2 p0 p1 p2 p4 Y p6 : Color) (zs : List Color),
    w = a1 :: H :: a2 :: H :: ((zs.flatMap fun r => [r, H]) ++ [p0, p1, p2, H, p4, Y, p6, H]) ∧
    a1 ≠ H ∧ a2 ≠ H ∧ (∀ r ∈ zs, r ≠ H) ∧ p0 ≠ H ∧ p1 ≠ H ∧ p2 ≠ H ∧ p0 ≠ p1 ∧ p1 ≠ p2 ∧ p4 ≠ H ∧
    Y ≠ H ∧ p4 ≠ Y ∧ p6 ≠ Y ∧ p6 ≠ H := by
  obtain ⟨H, z, p0, p1, p2, p4, Y, p6, ys, hne, rfl, hys, hz, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hw
  obtain ⟨y1, ys1, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨y2, zs, he⟩ : ∃ y2 zs, ys1 ++ [z] = y2 :: zs := by
    cases ys1 with
    | nil => exact ⟨z, [], rfl⟩
    | cons y ys => exact ⟨y, ys ++ [z], rfl⟩
  have hall : ∀ r ∈ y1 :: (ys1 ++ [z]), r ≠ H := by
    intro r hr; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | hr | rfl
    · exact hys r (by simp)
    · exact hys r (by simp [hr])
    · exact hz
  rw [he] at hall
  refine ⟨H, y1, y2, p0, p1, p2, p4, Y, p6, zs, ?_, hall y1 (by simp), hall y2 (by simp),
    fun r hr => hall r (by simp [hr]), a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  have : ((y1 :: ys1).flatMap fun r => [r, H]) ++ [z, H, p0, p1, p2, H, p4, Y, p6, H] =
      ((y1 :: (ys1 ++ [z])).flatMap fun r => [r, H]) ++ [p0, p1, p2, H, p4, Y, p6, H] := by simp
  rw [this, he]; simp

theorem compatE_wordTr {w : List Color} (hw : CompatE w) (ha : w.head? = some c0)
    (hb : w.tail.head? = some c1) : WordTr VE (trace w) := by
  obtain ⟨H, a1, a2, p0, p1, p2, p4, Y, p6, zs, rfl, h1, h2, hzs, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ :=
    compatE_form hw
  simp only [List.head?_cons, Option.some.injEq, List.tail_cons] at ha hb
  subst ha hb
  refine ⟨_, ⟨0, by simp [VE], 38, by simp [VE], ?_⟩, ?_, ?_, rfl⟩
  · show Run VEE 0 (c0 :: c1 :: a2 :: c1 :: ((zs.flatMap fun r => [r, c1]) ++ [p0, p1, p2, c1, p4, Y, p6, c1])) 38
    rw [show c0 :: c1 :: a2 :: c1 :: ((zs.flatMap fun r => [r, c1]) ++ [p0, p1, p2, c1, p4, Y, p6, c1]) =
      [c0, c1] ++ ([a2, c1] ++ ((zs.flatMap fun r => [r, c1]) ++ [p0, p1, p2, c1, p4, Y, p6, c1])) from rfl,
      run_append]
    refine ⟨2, run_of_mem (by decide), ?_⟩
    rw [run_append]
    refine ⟨4, run_of_mem (a2_mem a2 h2), ?_⟩
    rw [run_append]
    exact ⟨4, loopE zs hzs, run_of_mem (tailE p0 p1 p2 p4 Y p6 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10)⟩
  · have htl : Chain c1 [p0, p1, p2, c1, p4, Y, p6, c1] :=
      ⟨Ne.symm b1, b4, b5, b3, Ne.symm b6, b8, Ne.symm b9, b10, trivial⟩
    exact ⟨by decide, Ne.symm h2, h2, chain_flat6 htl zs hzs⟩
  · show (c1 :: a2 :: c1 :: ((zs.flatMap fun r => [r, c1]) ++ [p0, p1, p2, c1, p4, Y, p6, c1])).getLastD c0 ≠ c0
    have : c1 :: a2 :: c1 :: ((zs.flatMap fun r => [r, c1]) ++ [p0, p1, p2, c1, p4, Y, p6, c1]) =
      (c1 :: a2 :: c1 :: ((zs.flatMap fun r => [r, c1]) ++ [p0, p1, p2, c1, p4, Y, p6])) ++ [c1] := by simp
    rw [this, List.getLastD_concat]; decide

/-! ### Color renaming -/

theorem compatO_map {f : Color → Color} (hf : Function.Injective f) {w : List Color} (h : CompatO w) :
    CompatO (w.map f) := by
  obtain ⟨H, z, p0, p1, X, p3, p5, p7, ys, rfl, hys, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  refine ⟨f H, f z, f p0, f p1, f X, f p3, f p5, f p7, ys.map f, ?_, ?_, hf.ne a1, hf.ne a2, hf.ne a3,
    hf.ne a4, hf.ne a5, hf.ne a6, hf.ne a7, hf.ne a8, hf.ne a9, hf.ne a10⟩
  · simp [List.map_flatMap, List.flatMap_map]
  · intro y hy; obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy; exact hf.ne (hys y' hy')

theorem compatE_map {f : Color → Color} (hf : Function.Injective f) {w : List Color} (h : CompatE w) :
    CompatE (w.map f) := by
  obtain ⟨H, z, p0, p1, p2, p4, Y, p6, ys, hne, rfl, hys, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  refine ⟨f H, f z, f p0, f p1, f p2, f p4, f Y, f p6, ys.map f, by simpa using hne, ?_, ?_, hf.ne a1,
    hf.ne a2, hf.ne a3, hf.ne a4, hf.ne a5, hf.ne a6, hf.ne a7, hf.ne a8, hf.ne a9, hf.ne a10, hf.ne a11⟩
  · simp [List.map_flatMap, List.flatMap_map]
  · intro y hy; obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy; exact hf.ne (hys y' hy')

/-- the canonical renaming of a word with two distinct leading colors -/
theorem normalise6 {a b : Color} {l : List Color} (hab : a ≠ b) :
    ∃ (φ : Color → Color) (g : EdgePerm), Function.Injective φ ∧ ((a :: b :: l).map φ).head? = some c0 ∧
      ((a :: b :: l).map φ).tail.head? = some c1 ∧ trace ((a :: b :: l).map φ) = (trace (a :: b :: l)).map g := by
  have hab' : a + b ≠ 0 := by
    intro h; apply hab; have := congrArg (a + ·) h; exact (by simpa [← add_assoc] using this : b = a).symm
  refine ⟨fun c => EdgePerm.rotTo (a + b) (a + c), EdgePerm.rotTo (a + b), ?_, by simp, ?_, ?_⟩
  · intro c d h
    have := EdgePerm.apply_injective _ h
    simpa using congrArg (a + ·) this
  · simp only [List.map_cons, List.tail_cons, List.head?_cons]
    exact congrArg some (EdgePerm.rotTo_apply_self hab')
  · have : (a :: b :: l).map (fun c => EdgePerm.rotTo (a + b) (a + c)) =
        ((a :: b :: l).map (a + ·)).map (EdgePerm.rotTo (a + b)) := by rw [List.map_map]; rfl
    rw [this, trace_map, trace_map_add]

end FourColor.Sym.H6Link

