import Heesch.Dis.Patch

/-!
# View programs (stage 3, part 1)

A *view program* `Q α` asks for arities at words from a base dart and computes a value.  Run on
the oracle of a dart of `G` it always answers; run on the partial oracle of a sound patch it may
fail, and when it answers, the answer is the one `G` gives (`Q.run_mono`, `run_patch`).
-/

namespace FourColor.WinnMayer.Heesch.Dis

open FourColor FourColor.Hypermap

inductive Q (α : Type) where
  | pure : α → Q α
  | ask : List L3 → (ℕ → Q α) → Q α

def Q.bind {α β : Type} : Q α → (α → Q β) → Q β
  | .pure a, f => f a
  | .ask w k, f => .ask w fun n => (k n).bind f

instance : Monad Q where
  pure := .pure
  bind := Q.bind

def askQ (w : List L3) : Q ℕ := .ask w .pure

def Q.run {α : Type} (O : List L3 → Option ℕ) : Q α → Option α
  | .pure a => some a
  | .ask w k => (O w).bind fun n => (k n).run O

/-- Ask everything relative to the dart reached by `p`. -/
def Q.shift {α : Type} (p : List L3) : Q α → Q α
  | .pure a => .pure a
  | .ask w k => .ask (p ++ w) fun n => (k n).shift p

theorem Q.run_mono {α : Type} {O₁ O₂ : List L3 → Option ℕ}
    (hO : ∀ w a, O₁ w = some a → O₂ w = some a) (q : Q α) {v : α} (h : q.run O₁ = some v) :
    q.run O₂ = some v := by
  induction q with
  | pure a => exact h
  | ask w k ih =>
    simp only [Q.run] at h ⊢
    obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp h
    rw [hO w n hn]
    exact ih n hk

theorem Q.run_shift {α : Type} (O : List L3 → Option ℕ) (p : List L3) (q : Q α) :
    (q.shift p).run O = q.run fun w => O (p ++ w) := by
  induction q with
  | pure a => rfl
  | ask w k ih => simp only [Q.shift, Q.run, ih]

theorem Q.run_bind {α β : Type} (O : List L3 → Option ℕ) (q : Q α) (f : α → Q β) :
    (q.bind f).run O = (q.run O).bind fun a => (f a).run O := by
  induction q with
  | pure a => rfl
  | ask w k ih =>
    simp only [Q.bind, Q.run, Option.bind_assoc, ih]

/-- A total oracle never fails. -/
theorem Q.run_total {α : Type} (O : List L3 → Option ℕ) (hO : ∀ w, (O w).isSome) (q : Q α) :
    (q.run O).isSome := by
  induction q with
  | pure a => rfl
  | ask w k ih =>
    simp only [Q.run]
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hO w)
    rw [hn]; exact ih n

section Oracle
variable {D : Type} [Finite D] (G : Hypermap D)

/-- The oracle of a dart of `G`: the arity at the end of each word. -/
noncomputable def OG (x : D) (w : List L3) : Option ℕ := some (G.arity (permW G w x))

/-- The value of a view program at a dart of `G`. -/
noncomputable def Q.at {α : Type} [Inhabited α] (q : Q α) (x : D) : α := ((q.run (OG G x)).getD default)

theorem Q.run_OG {α : Type} [Inhabited α] (q : Q α) (x : D) : q.run (OG G x) = some (q.at G x) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Q.run_total (OG G x) (fun _ => rfl) q)
  simp [Q.at, hv]

theorem OG_append (x : D) (p w : List L3) : OG G x (p ++ w) = OG G (permW G p x) w := by
  simp [OG, permW_append]

theorem Q.at_shift {α : Type} [Inhabited α] (q : Q α) (p : List L3) (x : D) :
    (q.shift p).at G x = q.at G (permW G p x) := by
  have h := Q.run_OG G (q.shift p) x
  rw [Q.run_shift] at h
  simp only [OG_append] at h
  rw [Q.run_OG] at h
  exact (Option.some.inj h).symm

end Oracle

/-- The oracle of a patch dart: walk, then read a known arity. -/
def OP (t : Tab) (d : ℕ) (w : List L3) : Option ℕ := (walk t w (find t d)).bind (arOf t)

section PatchOracle
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D} {t : Tab} {φ : ℕ → D}

theorem OP_sound (hp : G.Plain) (h : Inv G x0 t φ) {d : ℕ} (hd : d < t.n) (w : List L3) (a : ℕ)
    (hw : OP t d w = some a) : OG G (φ d) w = some a := by
  obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨h1, h2⟩ := find_sound h hd
  obtain ⟨h3, -⟩ := walk_sound hp h h2 hy
  obtain ⟨h4, -⟩ := arOf_sound h ha
  simp only [OG, ← h1, h3, h4]

/-- **Patch evaluation is exact when it answers.** -/
theorem run_patch (hp : G.Plain) (h : Inv G x0 t φ) {d : ℕ} (hd : d < t.n) {α : Type} [Inhabited α]
    (q : Q α) {v : α} (hq : q.run (OP t d) = some v) : q.at G (φ d) = v := by
  have := Q.run_mono (OP_sound hp h hd) q hq
  rw [Q.run_OG] at this
  exact Option.some.inj this

end PatchOracle

end FourColor.WinnMayer.Heesch.Dis
