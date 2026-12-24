module

public import Bernhart.Entry

@[expose] public section

/-!
# Kempe steps between classes given by color automata

A class is the set of tagged ring colorings (lists; place 0 has the color `0` and no tag) that an automaton `Auto` reads.
`wokB`: a finite table `W` contains every accepting run of a source automaton. `gokB`: every run of the target table `G` is a run of the wheel
automaton or of one of the listed components; a state of `G` carries a set of component states. `auto_step` turns a certificate (`cert_soundD`)
into a step between classes. The tables are found by a search and checked by the kernel.
-/

namespace Bernhart
open List Fam Fam.Color Fam.Sym

/-- a color automaton on natural keys, start key `0` -/
structure Auto where
  step : ℕ → Color → Bool → List ℕ
  acc : ℕ → Bool

abbrev CL := List (Color × Bool)

/-- accepting run from key `k` -/
def Auto.Run (A : Auto) : ℕ → CL → Prop
  | k, [] => A.acc k = true
  | k, (c, t) :: L => ∃ k' ∈ A.step k c t, A.Run k' L

/-- the class: colorings `0 L` -/
def Auto.Lang (A : Auto) (L : CL) : Prop := A.Run 0 ((c0, false) :: L)

/-- the tagged trace of `0 … x L`, closed at color `0` -/
def tr' : Color → CL → List TL
  | x, [] => [(x, false)]
  | x, (y, t) :: L => (x + y, t) :: tr' y L

/-- neighbors differ, the last color is not `0` -/
def Prp : Color → CL → Prop
  | x, [] => x ≠ c0
  | x, (y, _) :: L => x ≠ y ∧ Prp y L

/-- the tags of the trace -/
def tgs (L : CL) : List Bool := L.map Prod.snd

theorem tr'_snd : ∀ (x : Color) (L : CL), (tr' x L).map Prod.snd = tgs L ++ [false]
  | _, [] => rfl
  | x, (y, t) :: L => by simp [tr', tgs]; exact tr'_snd y L

theorem tr'_steps : ∀ (x : Color) (L : CL), (tr' x L).map Prod.fst = steps x (L.map Prod.fst ++ [c0])
  | x, [] => by cases x <;> rfl
  | x, (y, t) :: L => by
    simp only [tr', map_cons, cons_append, steps]; rw [tr'_steps y L]

/-- the colors of the trace -/
theorem tr'_trace (L : CL) : (tr' c0 L).map Prod.fst = trace (c0 :: L.map Prod.fst) := tr'_steps c0 L

theorem prp_map (g : Ren) (g0 : g c0 = c0) : ∀ (x : Color) (L : CL), Prp x L → Prp (g x) (L.map fun d => (g d.1, d.2))
  | _, [], h => fun e => h (Ren.apply_injective g (e.trans g0.symm))
  | _, (y, _) :: L, h => ⟨fun e => h.1 (Ren.apply_injective g e), prp_map g g0 y L h.2⟩

/-! ### Source tables -/

noncomputable def ceq (a b : Color) : Bool := Nat.beq (Color.casesOn a 0 1 2 3) (Color.casesOn b 0 1 2 3)
theorem ceq_iff {a b : Color} : ceq a b = true ↔ a = b := by cases a <;> cases b <;> simp [ceq]
noncomputable def beqB (a b : Bool) : Bool := cond a b (cond b false true)
theorem beqB_iff {a b : Bool} : beqB a b = true ↔ a = b := by cases a <;> cases b <;> simp [beqB]
def cn : Color → ℕ | c0 => 0 | c1 => 1 | c2 => 2 | c3 => 3
theorem cn_lt (c : Color) : cn c < 4 := by cases c <;> simp [cn]
theorem cn_inj {a b : Color} (h : cn a = cn b) : a = b := by cases a <;> cases b <;> simp_all [cn]


/-- edges with letter `(c, t)`, one bit `j * m + i` each -/
noncomputable def eW (m : ℕ) (W : TEdges) (c : Color) (t : Bool) : ℕ :=
  orL (fun e => cond (ceq e.2.1.1 c && beqB e.2.1.2 t) (Nat.pow 2 (Nat.add (Nat.mul e.2.2 m) e.1)) 0) W

theorem eW_mem {m : ℕ} {W : TEdges} (hW : allL (fun e => Nat.blt e.1 m) W = true) {c : Color} {t : Bool} {i j : ℕ} (hi : i < m)
    (h : tb (eW m W c t) (Nat.add (Nat.mul j m) i) = true) : (i, (c, t), j) ∈ W := by
  obtain ⟨⟨a, ⟨c', t'⟩, b⟩, he, hb⟩ := orL_sound (tb_iff.1 h)
  have ha := blt_iff.1 (allL_iff.1 hW _ he)
  simp only at hb ha
  cases h1 : ceq c' c && beqB t' t with
  | false => rw [h1] at hb; simp at hb
  | true =>
    rw [h1] at hb
    have h6 : (2 ^ (b * m + a)).testBit (j * m + i) = true := hb
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h6
    obtain ⟨rfl, rfl⟩ := pair_inj ha hi h6
    rw [Bool.and_eq_true, ceq_iff, beqB_iff] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact he

noncomputable def CS : List Color := [c0, c1, c2, c3]
theorem mem_CS (c : Color) : c ∈ CS := by cases c <;> simp [CS]
noncomputable def BS : List Bool := [false, true]
theorem mem_BS (b : Bool) : b ∈ BS := by cases b <;> simp [BS]

/-- where the key `k` with last color `c` goes: `1` dead, `i + 2` state `i` -/
noncomputable def sk (k : ℕ) (c : Color) : ℕ := Nat.add (Nat.mul k 4) (cn c)
noncomputable def okS (B : ℕ) (k : ℕ) (c : Color) : Bool := tb B (sk k c)

/-- the check of a source table: `ks` lists the reached (key, last color, value), `T` the same as a lookup tree, `B` as bits -/
noncomputable def wokB (A : Auto) (m : ℕ) (W : TEdges) (Ws : List ℕ) (Wf : ℕ) (T : TR) (B : ℕ) (ks : List (ℕ × Color × ℕ))
    (wl : Color → Bool → ℕ) : Bool :=
  allL (fun c => allL (fun t => Nat.beq (wl c t) (eW m W c t)) BS) CS && (
  allL (fun e => Nat.blt e.1 m) W &&
  Nat.beq B (orL (fun e => Nat.pow 2 (sk e.1 e.2.1)) ks) &&
  allL (fun e => Nat.beq (T.get (sk e.1 e.2.1)) e.2.2 && (Nat.beq e.2.2 1 || Nat.blt (Nat.sub e.2.2 2) m)) ks &&
  allL (fun k => tb B (sk k c0) && (Nat.beq (T.get (sk k c0)) 1 ||
    (Nat.blt 1 (T.get (sk k c0)) && tb (orL (Nat.pow 2) Ws) (Nat.sub (T.get (sk k c0)) 2)))) (A.step 0 c0 false) &&
  allL (fun e => allL (fun c => ceq c e.2.1 || allL (fun t => allL (fun k => tb B (sk k c) &&
      (Nat.beq (T.get (sk k c)) 1 || (Nat.blt 1 (T.get (sk k c)) && (Nat.blt 1 e.2.2 &&
        tb (wl (e.2.1 + c) t) (Nat.add (Nat.mul (Nat.sub (T.get (sk k c)) 2) m) (Nat.sub e.2.2 2))))))
      (A.step e.1 c t)) BS) CS &&
    (cond (A.acc e.1) (ceq e.2.1 c0 || (Nat.blt 1 e.2.2 && tb (wl e.2.1 false) (Nat.add (Nat.mul Wf m) (Nat.sub e.2.2 2)))) true)) ks)

section
variable {A : Auto} {m : ℕ} {W : TEdges} {Ws : List ℕ} {Wf : ℕ} {T : TR} {B : ℕ} {ks : List (ℕ × Color × ℕ)} {wl : Color → Bool → ℕ}

theorem wl_eq (h : wokB A m W Ws Wf T B ks wl = true) (c : Color) (t : Bool) : wl c t = eW m W c t := by
  rw [wokB, Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true (allL_iff.1 (allL_iff.1 h.1 c (mem_CS c)) t (mem_BS t))

theorem ks_of (h : wokB A m W Ws Wf T B ks wl = true) {k : ℕ} {c : Color} (hb : tb B (sk k c) = true) :
    (k, c, T.get (sk k c)) ∈ ks := by
  simp only [wokB, Bool.and_eq_true] at h
  obtain ⟨-, ⟨⟨⟨-, h1⟩, h2⟩, -⟩, -⟩ := h
  rw [Nat.eq_of_beq_eq_true h1] at hb
  obtain ⟨⟨k', c', v⟩, he, hb⟩ := orL_sound (tb_iff.1 hb)
  have hb : (2 ^ (k' * 4 + cn c')).testBit (k * 4 + cn c) = true := hb
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
  have a1 := cn_lt c; have a2 := cn_lt c'
  have e1 : k' = k := by omega
  have e2 : c' = c := cn_inj (by omega)
  subst e1; subst e2
  have h3 := allL_iff.1 h2 _ he
  rw [Bool.and_eq_true] at h3
  have h4 : T.get (sk k' c') = v := Nat.eq_of_beq_eq_true h3.1
  rw [h4]; exact he

/-- every accepting run of the source automaton is in the table -/
theorem w_complete (h : wokB A m W Ws Wf T B ks wl = true) : ∀ (L : CL) {k : ℕ} {x : Color}, tb B (sk k x) = true →
    A.Run k L → Prp x L → 1 < T.get (sk k x) ∧ RunT W (T.get (sk k x) - 2) (tr' x L) Wf
  | [], k, x, hb, hr, hx => by
    have hm := ks_of h hb
    have hw := wl_eq h
    simp only [wokB, Bool.and_eq_true] at h
    obtain ⟨-, ⟨⟨⟨h0, h1⟩, h2⟩, -⟩, h5⟩ := h
    have h6 := allL_iff.1 h5 _ hm
    have h7 := allL_iff.1 h2 _ hm
    rw [Bool.and_eq_true] at h6 h7
    have hacc : A.acc k = true := hr
    have h8 := h6.2
    simp only [hacc, Bool.cond_true, Bool.or_eq_true, Bool.and_eq_true, ceq_iff] at h8
    rcases h8 with h8 | ⟨h8, h9⟩
    · exact absurd h8 hx
    · have h8 := blt_iff.1 h8
      refine ⟨h8, Wf, eW_mem h0 ?_ (by rw [← hw]; exact h9), rfl⟩
      have h7 := h7.2
      rw [Bool.or_eq_true] at h7
      rcases h7 with h7 | h7
      · have : T.get (sk k x) = 1 := Nat.eq_of_beq_eq_true h7
        omega
      · exact blt_iff.1 h7
  | (c, t) :: L, k, x, hb, ⟨k', hk', hr⟩, hx => by
    have hm := ks_of h hb
    have h' := h
    simp only [wokB, Bool.and_eq_true] at h'
    obtain ⟨-, ⟨⟨⟨h0, h1⟩, h2⟩, -⟩, h5⟩ := h'
    have hw := wl_eq h
    have h6 := allL_iff.1 h5 _ hm
    have h7 := allL_iff.1 h2 _ hm
    rw [Bool.and_eq_true] at h6 h7
    have h8 := allL_iff.1 h6.1 c (mem_CS c)
    rw [Bool.or_eq_true] at h8
    have h8 := h8.resolve_left fun e => hx.1 (ceq_iff.1 e).symm
    have h9 := allL_iff.1 (allL_iff.1 h8 t (mem_BS t)) k' hk'
    rw [Bool.and_eq_true] at h9
    obtain ⟨i1, i2⟩ := w_complete h L h9.1 hr hx.2
    have h10 := h9.2
    rw [Bool.or_eq_true] at h10
    rcases h10 with h10 | h10
    · have := Nat.eq_of_beq_eq_true h10; omega
    · simp only [Bool.and_eq_true] at h10
      have h11 := blt_iff.1 h10.2.1
      refine ⟨h11, _, eW_mem h0 ?_ (by rw [← hw]; exact h10.2.2), i2⟩
      have h7 := h7.2
      rw [Bool.or_eq_true] at h7
      rcases h7 with h7 | h7
      · have : T.get (sk k x) = 1 := Nat.eq_of_beq_eq_true h7
        omega
      · exact blt_iff.1 h7

theorem w_start (h : wokB A m W Ws Wf T B ks wl = true) {L : CL} (hl : A.Lang L) (hx : Prp c0 L) :
    ∃ p ∈ Ws, RunT W p (tr' c0 L) Wf := by
  obtain ⟨k, hk, hr⟩ := hl
  have h' := h
  simp only [wokB, Bool.and_eq_true] at h'
  have h4 := allL_iff.1 h'.2.1.2 k hk
  rw [Bool.and_eq_true] at h4
  obtain ⟨i1, i2⟩ := w_complete h L h4.1 hr hx
  have h5 := h4.2
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h5
  rcases h5 with h5 | h5
  · have := Nat.eq_of_beq_eq_true h5; omega
  · obtain ⟨p, hp, hb⟩ := orL_sound (tb_iff.1 h5.2)
    have hb : (2 ^ p).testBit (T.get (sk k c0) - 2) = true := hb
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
    subst hb
    exact ⟨_, hp, i2⟩
end

/-! ### Target tables -/

/-! ### The wheel automaton

It reads the colors of the ring with one tag for each ring place: `true` at the middle place of a hexagon, `false` at a place where two
neighbors of the hub meet. It guesses the color `h` of the hub and those of the neighbors one after the other; `f0` is the color of the last
neighbor, `k0` the first ring color, `f` the color of the neighbor that is being read, and `np` says that its middle place was read. -/
structure US where
  h : Color
  f0 : Color
  k0 : Color
  f : Color
  np : Bool
deriving DecidableEq, Repr

def UStepP (s : US) (c : Color) (t : Bool) (s' : US) : Prop :=
  s.f ≠ c ∧ s'.h = s.h ∧ s'.f0 = s.f0 ∧ s'.k0 = s.k0 ∧
  (t = true → s.np = false ∧ s'.f = s.f ∧ s'.np = true) ∧
  (t = false → s'.np = false ∧ s'.f ≠ s.h ∧ s'.f ≠ s.f ∧ s'.f ≠ c)
instance (s : US) (c : Color) (t : Bool) (s' : US) : Decidable (UStepP s c t s') := by unfold UStepP; infer_instance
/-- the end: the last neighbor touches the first ring place and the first neighbor -/
def UAccP (s : US) : Prop := s.f ≠ s.k0 ∧ s.f ≠ s.f0
instance (s : US) : Decidable (UAccP s) := by unfold UAccP; infer_instance

/-- the steps; `none` is the start -/
def ustepB : Option US → Color → Bool → Option US → Bool
  | none, c, t, some s' => !t && decide (s'.k0 = c ∧ s'.f = s'.f0 ∧ s'.np = false ∧ s'.f0 ≠ s'.h ∧ s'.f0 ≠ c)
  | some s, c, t, some s' => decide (UStepP s c t s')
  | _, _, _, none => false
def uaccB : Option US → Bool
  | none => false
  | some s => decide (UAccP s)

/-- a run of the wheel automaton: the coloring extends to the wheel -/
def URun : Option US → CL → Prop
  | s, [] => uaccB s = true
  | s, (c, t) :: L => ∃ s', ustepB s c t s' = true ∧ URun s' L

/-- keys of the wheel automaton -/
def natCol (n : ℕ) : Color := match n with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3
def udK (k : ℕ) : Option US :=
  match k with
  | 0 => none
  | k + 1 => some ⟨natCol (k % 4), natCol (k / 4 % 4), natCol (k / 16 % 4), natCol (k / 64 % 4), Nat.beq (k / 256) 1⟩

/-- a component: a class with its colors renamed -/
abbrev Cp := Ren × Auto

def nthC : List Cp → ℕ → Cp
  | [], _ => (.same, ⟨fun _ _ _ => [], fun _ => false⟩)
  | a :: _, 0 => a
  | _ :: l, i + 1 => nthC l i

noncomputable def anyL {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => cond (f a) true ih) l
theorem anyL_iff {α : Type} {f : α → Bool} : ∀ {l : List α}, anyL f l = true ↔ ∃ a ∈ l, f a = true
  | [] => by simp [anyL]
  | a :: l => by
    have e : anyL f (a :: l) = cond (f a) true (anyL f l) := rfl
    rw [e]; cases h : f a <;> simp [h, anyL_iff (l := l)]

/-- target states: (component, key); component `0` is the wheel automaton -/
def stepG (cs : List Cp) (a : ℕ × ℕ) (c : Color) (t : Bool) (b : ℕ × ℕ) : Bool :=
  match a.1 with
  | 0 => Nat.beq b.1 0 && ustepB (udK a.2) c t (udK b.2)
  | i + 1 => Nat.beq b.1 (i + 1) && ((nthC cs i).2.step a.2 ((nthC cs i).1⁻¹ c) t).any (Nat.beq b.2)
def accG (cs : List Cp) (a : ℕ × ℕ) : Bool :=
  match a.1 with
  | 0 => uaccB (udK a.2)
  | i + 1 => (nthC cs i).2.acc a.2

/-! Successors on numbers -/
noncomputable def I4' : List ℕ := [0, 1, 2, 3]
noncomputable def anyU (k : ℕ) (c : ℕ) (t : Bool) (P : ℕ → Bool) : Bool :=
  Nat.rec (cond t false (anyL (fun h => anyL (fun f => cond (Nat.beq f h || Nat.beq f c) false
      (P (Nat.succ (Nat.add h (Nat.add (Nat.mul 4 f) (Nat.add (Nat.mul 16 c) (Nat.mul 64 f))))))) I4') I4'))
    (fun m _ => cond (Nat.beq (Nat.mod (Nat.div m 64) 4) c) false (cond t
      (cond (Nat.beq (Nat.div m 256) 1) false (P (Nat.succ (Nat.add (Nat.mod m 256) 256))))
      (anyL (fun g => cond (Nat.beq g (Nat.mod m 4) || (Nat.beq g (Nat.mod (Nat.div m 64) 4) || Nat.beq g c)) false
        (P (Nat.succ (Nat.add (Nat.mod m 64) (Nat.mul 64 g))))) I4'))) k
theorem natCol_cn' (c : Color) : natCol (cn c) = c := by cases c <;> rfl
theorem natCol_ne {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : Nat.beq a b = false) : natCol a ≠ natCol b := by
  revert h; have : ∀ a < 4, ∀ b < 4, Nat.beq a b = false → natCol a ≠ natCol b := by decide
  exact this a ha b hb
theorem mem_I4' {i : ℕ} (h : i ∈ I4') : i < 4 := by simp only [I4', mem_cons, not_mem_nil, or_false] at h; omega
theorem cond_f {b x : Bool} (h : cond b false x = true) : b = false ∧ x = true := by cases b <;> simp_all
theorem anyU_sound {k : ℕ} {c : Color} {t : Bool} {P : ℕ → Bool} (h : anyU k (cn c) t P = true) :
    ∃ l, ustepB (udK k) c t (udK l) = true ∧ P l = true := by
  have hc := cn_lt c
  cases k with
  | zero =>
    obtain ⟨rfl, h⟩ := cond_f h
    have h := show anyL (fun h => anyL (fun f => cond (Nat.beq f h || Nat.beq f (cn c)) false
      (P (Nat.succ (Nat.add h (Nat.add (Nat.mul 4 f) (Nat.add (Nat.mul 16 (cn c)) (Nat.mul 64 f))))))) I4') I4' = true from h
    obtain ⟨x, hx, h⟩ := anyL_iff.1 h
    obtain ⟨f, hf, h⟩ := anyL_iff.1 h
    obtain ⟨h1, h⟩ := cond_f h
    have hx := mem_I4' hx; have hf := mem_I4' hf
    rw [Bool.or_eq_false_iff] at h1
    have n1 := natCol_ne hf hx h1.1; have n2 := natCol_ne hf hc h1.2
    rw [natCol_cn'] at n2
    refine ⟨_, ?_, h⟩
    have e : udK (Nat.succ (x + (4 * f + (16 * cn c + 64 * f)))) = some ⟨natCol x, natCol f, c, natCol f, false⟩ := by
      have e1 : (x + (4 * f + (16 * cn c + 64 * f))) % 4 = x := by omega
      have e2 : (x + (4 * f + (16 * cn c + 64 * f))) / 4 % 4 = f := by omega
      have e3 : (x + (4 * f + (16 * cn c + 64 * f))) / 16 % 4 = cn c := by
        have : (x + (4 * f + (16 * cn c + 64 * f))) / 16 = cn c + 4 * f := by omega
        omega
      have e4 : (x + (4 * f + (16 * cn c + 64 * f))) / 64 % 4 = f := by
        have : (x + (4 * f + (16 * cn c + 64 * f))) / 64 = f := by omega
        omega
      have e5 : (x + (4 * f + (16 * cn c + 64 * f))) / 256 = 0 := by omega
      simp only [udK, e1, e2, e3, e4, e5, natCol_cn']; rfl
    show ustepB none c false (udK (Nat.succ (x + (4 * f + (16 * cn c + 64 * f))))) = true
    rw [e]
    show (!false && decide _) = true
    rw [Bool.not_false, Bool.true_and]; exact decide_eq_true ⟨rfl, rfl, rfl, n1, n2⟩
  | succ m =>
    obtain ⟨h1, h⟩ := cond_f h
    have h1 : Nat.beq (m / 64 % 4) (cn c) = false := h1
    have n1 := natCol_ne (by omega) hc h1
    rw [natCol_cn'] at n1
    cases t with
    | true =>
      obtain ⟨h2, h⟩ := cond_f h
      have h2 : Nat.beq (m / 256) 1 = false := h2
      refine ⟨_, ?_, h⟩
      have e : udK (Nat.succ (m % 256 + 256)) = some ⟨natCol (m % 4), natCol (m / 4 % 4), natCol (m / 16 % 4), natCol (m / 64 % 4), true⟩ := by
        have e1 : (m % 256 + 256) % 4 = m % 4 := by omega
        have e2 : (m % 256 + 256) / 4 % 4 = m / 4 % 4 := by omega
        have e3 : (m % 256 + 256) / 16 % 4 = m / 16 % 4 := by omega
        have e4 : (m % 256 + 256) / 64 % 4 = m / 64 % 4 := by omega
        have e5 : (m % 256 + 256) / 256 = 1 := by omega
        simp only [udK, e1, e2, e3, e4, e5]; rfl
      show ustepB _ c true (udK (Nat.succ (m % 256 + 256))) = true
      rw [e]
      exact decide_eq_true (show UStepP _ _ _ _ from ⟨n1, rfl, rfl, rfl, fun _ => ⟨h2, rfl, rfl⟩, fun h => absurd h (by decide)⟩)
    | false =>
      have h := show anyL (fun g => cond (Nat.beq g (Nat.mod m 4) || (Nat.beq g (Nat.mod (Nat.div m 64) 4) || Nat.beq g (cn c))) false
        (P (Nat.succ (Nat.add (Nat.mod m 64) (Nat.mul 64 g))))) I4' = true from h
      obtain ⟨g, hg, h⟩ := anyL_iff.1 h
      obtain ⟨h2, h⟩ := cond_f h
      have hg := mem_I4' hg
      rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h2
      have h3 : Nat.beq g (m % 4) = false := h2.1
      have h4 : Nat.beq g (m / 64 % 4) = false := h2.2.1
      have n2 := natCol_ne hg (by omega) h3; have n3 := natCol_ne hg (by omega) h4; have n4 := natCol_ne hg hc h2.2.2
      rw [natCol_cn'] at n4
      refine ⟨_, ?_, h⟩
      have e : udK (Nat.succ (m % 64 + 64 * g)) = some ⟨natCol (m % 4), natCol (m / 4 % 4), natCol (m / 16 % 4), natCol g, false⟩ := by
        have e1 : (m % 64 + 64 * g) % 4 = m % 4 := by omega
        have e2 : (m % 64 + 64 * g) / 4 % 4 = m / 4 % 4 := by omega
        have e3 : (m % 64 + 64 * g) / 16 % 4 = m / 16 % 4 := by omega
        have e4 : (m % 64 + 64 * g) / 64 % 4 = g := by omega
        have e5 : (m % 64 + 64 * g) / 256 = 0 := by omega
        simp only [udK, e1, e2, e3, e4, e5]; rfl
      show ustepB _ c false (udK (Nat.succ (m % 64 + 64 * g))) = true
      rw [e]
      exact decide_eq_true (show UStepP _ _ _ _ from ⟨n1, rfl, rfl, rfl, fun h => absurd h (by decide), fun _ => ⟨rfl, n2, n3, n4⟩⟩)

/-- some successor of `a` is listed in `l` -/
noncomputable def inL (l : List (ℕ × ℕ)) (j k : ℕ) : Bool := anyL (fun b => cond (Nat.beq b.2 k) (Nat.beq b.1 j) false) l
noncomputable def stepIn (cs : List Cp) (a : ℕ × ℕ) (c : Color) (t : Bool) (l : List (ℕ × ℕ)) : Bool :=
  match a.1 with
  | 0 => anyU a.2 (cn c) t (inL l 0)
  | i + 1 => anyL (inL l (Nat.succ i)) ((nthC cs i).2.step a.2 ((nthC cs i).1⁻¹ c) t)
theorem inL_sound {l : List (ℕ × ℕ)} {j k : ℕ} (h : inL l j k = true) : (j, k) ∈ l := by
  obtain ⟨⟨x, y⟩, hb, h⟩ := anyL_iff.1 h
  cases h2 : Nat.beq y k with
  | false => simp only [h2] at h; exact absurd h (by simp)
  | true =>
    simp only [h2, Bool.cond_true] at h
    have q1 := Nat.eq_of_beq_eq_true h2
    have q2 := Nat.eq_of_beq_eq_true h
    rw [← q1, ← q2]; exact hb
theorem stepIn_sound {cs : List Cp} {a : ℕ × ℕ} {c : Color} {t : Bool} {l : List (ℕ × ℕ)} (h : stepIn cs a c t l = true) :
    ∃ b ∈ l, stepG cs a c t b = true := by
  obtain ⟨i, k⟩ := a
  cases i with
  | zero =>
    obtain ⟨k', h1, h2⟩ := anyU_sound h
    exact ⟨_, inL_sound h2, by simp only [stepG, Nat.beq_refl, Bool.true_and]; exact h1⟩
  | succ i =>
    obtain ⟨k', h1, h2⟩ := anyL_iff.1 h
    exact ⟨_, inL_sound h2, by simp only [stepG, Nat.succ_eq_add_one, Nat.beq_refl, Bool.true_and]; exact List.any_eq_true.2 ⟨k', h1, Nat.beq_refl _⟩⟩

/-- lookup tree for label sets -/
inductive LT
  | leaf : List (ℕ × ℕ) → LT
  | node : LT → LT → LT
noncomputable def LT.get (t : LT) : ℕ → List (ℕ × ℕ) :=
  LT.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun v _ => v)
    (fun _ _ fl fr k => cond (Nat.beq (Nat.mod k 2) 0) (fl (Nat.div k 2)) (fr (Nat.div k 2))) t

/-- the check of a target table: `col` the last color of a state, `lb` its component states -/
noncomputable def gokB (cs : List Cp) (G : GT) (Gs : List ℕ) (Gf : ℕ) (col : TR) (lb : LT) : Bool :=
  allL (fun i => (!(Nat.beq i Gf) && Nat.beq (col.get i) 0) && anyL (fun a => stepIn cs (a.1, 0) c0 false (lb.get i)) (lb.get i)) Gs &&
  allL (fun c => allL (fun t => allL (fun r => cond (Nat.beq r.1 Gf) (List.rec true (fun _ _ _ => false) r.2)
      (allL (fun j => cond (Nat.beq j Gf)
        (ceq (natCol (col.get r.1) + c) c0 && (!t && allL (accG cs) (lb.get r.1)))
        (ceq (natCol (col.get j)) (natCol (col.get r.1) + c) &&
          allL (fun a => stepIn cs a (natCol (col.get j)) t (lb.get j)) (lb.get r.1))) r.2)) (G c t).rows) BS) CS

/-- a run of a component state -/
def RunC (cs : List Cp) (a : ℕ × ℕ) (L : CL) : Prop :=
  match a.1 with
  | 0 => URun (udK a.2) L
  | i + 1 => (nthC cs i).2.Run a.2 (L.map fun d => ((nthC cs i).1⁻¹ d.1, d.2))

theorem runC_cons {cs : List Cp} {a b : ℕ × ℕ} {c : Color} {t : Bool} {L : CL} (h : stepG cs a c t b = true) (hr : RunC cs b L) :
    RunC cs a ((c, t) :: L) := by
  obtain ⟨i, k⟩ := a; obtain ⟨j, l⟩ := b
  cases i with
  | zero =>
    simp only [stepG, Bool.and_eq_true] at h
    obtain rfl : j = 0 := Nat.eq_of_beq_eq_true h.1
    exact ⟨_, h.2, hr⟩
  | succ i =>
    simp only [stepG, Bool.and_eq_true, List.any_eq_true] at h
    obtain rfl : j = i + 1 := Nat.eq_of_beq_eq_true h.1
    obtain ⟨l', h1, h2⟩ := h.2
    obtain rfl : l = l' := Nat.eq_of_beq_eq_true h2
    exact ⟨l, h1, hr⟩

theorem g_sound {cs : List Cp} {G : GT} {Gs : List ℕ} {Gf : ℕ} {col : TR} {lb : LT} (h : gokB cs G Gs Gf col lb = true) :
    ∀ (ls : List TL) {i : ℕ} {a : ℕ × ℕ}, i ≠ Gf → a ∈ lb.get i → RunGT G i ls Gf →
      ∃ L, tr' (natCol (col.get i)) L = ls ∧ RunC cs a L
  | [], i, _, hi, _, hr => absurd hr hi
  | (c, t) :: ls, i, a, hi, ha, ⟨m, hm, hr⟩ => by
    obtain ⟨js, hrow, hj⟩ := ST.mem_rows_of_mem hm
    have h1 := h
    simp only [gokB, Bool.and_eq_true] at h1
    have h2 := allL_iff.1 (allL_iff.1 (allL_iff.1 h1.2 c (mem_CS c)) t (mem_BS t)) _ hrow
    have e1 : Nat.beq i Gf = false := by
      cases e : Nat.beq i Gf with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true e) hi
    simp only [e1, Bool.cond_false] at h2
    have h3 := allL_iff.1 h2 m hj
    by_cases hmf : m = Gf
    · subst hmf
      have e2 : Nat.beq m m = true := Nat.beq_refl m
      simp only [e2, Bool.cond_true, Bool.and_eq_true, Bool.not_eq_true', ceq_iff] at h3
      obtain ⟨h4, h5, h6⟩ := h3
      cases ls with
      | nil =>
        have e : ∀ a b : Color, a + b = c0 → a = b := by decide
        refine ⟨[], by simp [tr', h5, e _ _ h4], ?_⟩
        have h7 := allL_iff.1 h6 a ha
        obtain ⟨j, k⟩ := a
        cases j <;> exact h7
      | cons d ls =>
        obtain ⟨m', hm', -⟩ := hr
        obtain ⟨js', hrow', hj'⟩ := ST.mem_rows_of_mem hm'
        have h8 := allL_iff.1 (allL_iff.1 (allL_iff.1 h1.2 d.1 (mem_CS _)) d.2 (mem_BS _)) _ hrow'
        simp only [e2, Bool.cond_true] at h8
        cases js' with
        | nil => simp at hj'
        | cons _ _ => simp at h8
    · have e2 : Nat.beq m Gf = false := by
        cases e : Nat.beq m Gf with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true e) hmf
      simp only [e2, Bool.cond_false, Bool.and_eq_true, ceq_iff] at h3
      obtain ⟨b, hb, hs⟩ := stepIn_sound (allL_iff.1 h3.2 a ha)
      obtain ⟨L, hL, hrL⟩ := g_sound h ls hmf hb hr
      refine ⟨(natCol (col.get m), t) :: L, ?_, runC_cons hs hrL⟩
      have e : ∀ a b : Color, a + (a + b) = b := by decide
      simp only [tr', hL]
      rw [h3.1, e]

theorem prp_of_letters : ∀ (x : Color) (L : CL), (∀ d ∈ tr' x L, d.1 ≠ c0) → Prp x L
  | x, [], h => h (x, false) (by simp [tr'])
  | x, (y, t) :: L, h => by
    refine ⟨fun e => h (x + y, t) (by simp [tr']) (by rw [e]; exact add_self y), prp_of_letters y L fun d hd => h d (by simp [tr', hd])⟩

theorem runGT_letters {G : GT} (hG0 : ∀ t, G c0 t = .nil) : ∀ {ls : List TL} {i j : ℕ}, RunGT G i ls j → ∀ d ∈ ls, d.1 ≠ c0
  | [], _, _, _ => by simp
  | (c, t) :: ls, i, j, ⟨m, hm, hr⟩ => by
    intro d hd
    rcases mem_cons.1 hd with rfl | hd
    · rintro rfl
      simp only [hG0] at hm
      obtain ⟨cs, h, -⟩ := ST.mem_rows_of_mem hm
      simp [ST.rows] at h
    · exact runGT_letters hG0 hr d hd

/-! ### The step -/

/-- a generated certificate: every coloring of class `A` answers with one that extends or lies in a component -/
structure AStep (A : Auto) (cs : List Cp) : Prop where
  ex : ∃ (W : TEdges) (G : GT) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf m : ℕ) (T : TR) (B : ℕ) (ks : List (ℕ × Color × ℕ)) (col : TR) (lb : LT) (wl : Color → Bool → ℕ),
    (∀ {ls : List TL} {p : ℕ}, p ∈ Ws → RunT W p ls Wf → ∀ {w : Shape}, MS (ls.map Prod.fst) w →
      ∃ ls' : List TL, MS (ls'.map Prod.fst) w ∧ ls'.map Prod.snd = ls.map Prod.snd ∧ ∃ i ∈ Gs, RunGT G i ls' Gf) ∧
    wokB A m W Ws Wf T B ks wl = true ∧ gokB cs G Gs Gf col lb = true ∧ ∀ t, G c0 t = .nil

theorem auto_step {A : Auto} {cs : List Cp} (h : AStep A cs) {L : CL} (hL : A.Lang L) (hx : Prp c0 L) {w : Shape}
    (hw : MS (trace (c0 :: L.map Prod.fst)) w) :
    ∃ L', MS (trace (c0 :: L'.map Prod.fst)) w ∧ tgs L' = tgs L ∧ Prp c0 L' ∧
      (URun none ((c0, false) :: L') ∨ ∃ p ∈ cs, p.2.Lang (L'.map fun d => (p.1⁻¹ d.1, d.2))) := by
  obtain ⟨W, G, Ws, Wf, Gs, Gf, m, T, B, ks, col, lb, wl, hs, h1, h2, h3⟩ := h.ex
  obtain ⟨p, hp, hr⟩ := w_start h1 hL hx
  obtain ⟨ls', a1, a2, i, hi, a3⟩ := hs hp hr (w := w) (by rw [tr'_trace]; exact hw)
  have h4 := h2
  simp only [gokB, Bool.and_eq_true] at h4
  have h5 := allL_iff.1 h4.1 i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h5
  obtain ⟨⟨h6, h7⟩, h8⟩ := h5
  obtain ⟨⟨j, k0⟩, -, h8⟩ := anyL_iff.1 h8
  obtain ⟨a, ha, hst⟩ := stepIn_sound h8
  have hif : i ≠ Gf := by rintro rfl; rw [Nat.beq_refl] at h6; exact absurd h6 (by decide)
  obtain ⟨L', b1, b2⟩ := g_sound h2 ls' hif ha a3
  have hc : natCol (col.get i) = c0 := by rw [Nat.eq_of_beq_eq_true h7]; rfl
  rw [hc] at b1
  subst b1
  refine ⟨L', by rw [← tr'_trace]; exact a1, ?_, prp_of_letters _ _ (runGT_letters h3 a3), ?_⟩
  · rw [tr'_snd, tr'_snd] at a2; exact List.append_cancel_right a2
  · have b3 := runC_cons hst b2
    cases j with
    | zero => exact Or.inl b3
    | succ j =>
      right
      have b3 : (nthC cs j).2.Run 0 ((c0, false) :: L' |>.map fun d => ((nthC cs j).1⁻¹ d.1, d.2)) := b3
      have g0 : (nthC cs j).1⁻¹ c0 = c0 := by cases (nthC cs j).1 <;> rfl
      simp only [map_cons, g0] at b3
      have hn : ∀ (cs : List Cp) (j : ℕ) (L : CL), (nthC cs j).2.Run 0 L → L ≠ [] → nthC cs j ∈ cs := by
        intro cs
        induction cs with
        | nil => intro j L h hne; cases L with
          | nil => exact absurd rfl hne
          | cons d L => obtain ⟨k', hk, -⟩ := h; simp [nthC] at hk
        | cons a cs ih => intro j L h hne; cases j with
          | zero => exact List.mem_cons_self
          | succ j => exact List.mem_cons_of_mem _ (ih j L h hne)
      exact ⟨_, hn cs j _ b3 (by simp), b3⟩

end Bernhart
