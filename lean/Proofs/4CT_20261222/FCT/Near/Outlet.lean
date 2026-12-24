module

public import FCT.Near.Sound
public import FCT.Near.Mir
public import FCT.Near.Big
public import FCT.WordCharge

@[expose] public section

/-!
# What a rule asks for around a hub, computed

A rule names its faces by a walk from its sender. `walk` renames each of them as a letter of the hub atlas, by the three
relations of a cubic map, once with the receiver at the hub (`recvOf`) and once with the sender (`sendOf`). `tabOf_valid`:
the table made this way is valid for every list of rules, so no rule needs a certificate of its own.
-/
namespace FCT.Near
open FCT.Dred FCT.Map FCT.Cap Function Equiv

/-- `a = b` and `a ≤ b`, quick to compute in the kernel -/
def iq : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false
def il : ℤ → ℤ → Bool
  | .ofNat a, .ofNat b => Nat.ble a b
  | .negSucc a, .negSucc b => Nat.ble b a
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
theorem iq_iff {a b : ℤ} : iq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp only [iq, Nat.beq_eq, Bool.false_eq_true, Int.ofNat_eq_natCast, Int.negSucc_eq] <;>
    first | omega | exact ⟨fun h => h.elim, fun h => by omega⟩ | exact ⟨fun _ => by omega, fun _ => trivial⟩
theorem il_iff {a b : ℤ} : il a b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp only [il, Nat.ble_eq, Bool.false_eq_true, Int.ofNat_eq_natCast, Int.negSucc_eq] <;>
    first | omega | exact ⟨fun h => h.elim, fun h => by omega⟩ | exact ⟨fun _ => by omega, fun _ => trivial⟩

/-- a dart: `f ^ b` applied to the door of letter `a` -/
abbrev Nm := ℕ × ℤ

/-- the spoke at offset `k`; around a hub of unknown degree only the offsets `-2, …, 8` have a letter -/
def sp (big : Bool) (n : ℕ) (k : ℤ) : Option ℕ :=
  bif big then (bif il (-2) k && il k 8 then some (bif il k (-1) then (k + 12).toNat else (k + 1).toNat) else none)
  else some ((k % (n : ℤ)).toNat + 1)
/-- the offset of spoke `p` -/
def so (big : Bool) (p : ℕ) : ℤ := bif big && Nat.ble 10 p then (p : ℤ) - 12 else (p : ℤ) - 1
def hat (n p : ℕ) : ℕ := n + 1 + (p + n - 2) % n
def fan (n p j : ℕ) : ℕ := 2 * n + 1 + 3 * (p - 1) + j

/-- an offset, made small when the degree `d` is known -/
def red (d : ℕ) (k : ℤ) : ℤ :=
  bif Nat.beq d 0 then k else
    let r := k % (d : ℤ)
    bif il r 2 then r else bif il ((d : ℤ) - 2) r then r - d else r

def turn (t : ℤ) (x : Nm) : Nm := (x.1, x.2 + t)

/-- across the side `k` of spoke `p` -/
def crossS (big : Bool) (n : ℕ) (L : List (ℕ × ℕ)) (p : ℕ) (k : ℤ) : Option Nm :=
  let r := red (look p L) k
  bif iq r 0 then some (0, so big p) else
  bif iq r 1 then (sp big n (so big p - 1)).map (fun q => (q, -1)) else
  bif iq r 2 then some (hat n p, 0) else
  bif iq r (-1) then (sp big n (so big p + 1)).map (fun q => (q, 1)) else
  bif iq r (-2) then (sp big n (so big p + 1)).map (fun q => (hat n q, 1)) else
  bif il 3 r && il r 5 then some (fan n p (r.toNat - 3), 0) else none

/-- across the side `k` of the face of letter `q` -/
def cross (big : Bool) (n : ℕ) (L : List (ℕ × ℕ)) (q : ℕ) (k : ℤ) : Option Nm :=
  bif Nat.beq q 0 then (sp big n k).map (fun p => (p, 0)) else
  bif Nat.ble q n then crossS big n L q k else
  let r := red (look q L) k
  bif Nat.ble q (2 * n) then
    let p := 1 + (q - n) % n
    bif iq r 0 then some (p, 2) else
    bif iq r 1 then (sp big n (so big p - 1)).map (fun q => (q, -2)) else
    bif iq r (-1) then (crossS big n L p 3).map (turn 1) else
    bif iq r 2 then ((sp big n (so big p - 1)).bind (fun s => crossS big n L s (-3))).map (turn (-1)) else none
  else bif !Nat.blt q (1 + 5 * n) then none else
    let p := 1 + (q - 1 - 2 * n) / 3
    let j : ℤ := ((3 + (q - 1 - 2 * n) % 3 : ℕ) : ℤ)
    bif iq r 0 then some (p, j) else
    bif iq r 1 then (crossS big n L p (j - 1)).map (turn (-1)) else
    bif iq r (-1) then (crossS big n L p (j + 1)).map (turn 1) else none

/-- the exact degree a rule asks for at its position `p`; `0` if there is none -/
def exact' (p : ℕ) : Cons → ℕ
  | [] => 0
  | c :: l => bif Nat.beq c.1 p && (Nat.beq c.2.1 c.2.2 && Nat.blt c.2.1 12) then c.2.1 else exact' p l

def learn (cs : Cons) (p : ℕ) (x : Option Nm) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match x with
  | none => L
  | some (a, _) => bif Nat.beq a 0 || (Nat.beq (exact' p cs) 0 || !Nat.beq (look a L) 0) then L else (a, exact' p cs) :: L

/-- the name of position `p`, from a list of positions with their names -/
def nameAt : List (ℕ × Nm) → ℕ → Option Nm
  | [], _ => none
  | c :: l, p => bif Nat.beq c.1 p then some c.2 else nameAt l p

/-- the positions on the way to `p`, and then `l`; the first number is only a bound for their number -/
def way (par : List ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, l => l
  | k + 1, p, l => bif Nat.beq p 0 then l else way par k (get par p) (p :: l)

/-- the name of position `p` of the frame `A`, if it is a new one -/
def step (big : Bool) (n : ℕ) (A : Atlas) (N : List (ℕ × Nm)) (L : List (ℕ × ℕ)) (p : ℕ) : Option Nm :=
  bif (nameAt N p).isSome || !Nat.blt (get A.par p) p then none else
    (nameAt N (get A.par p)).bind (fun x => cross big n L x.1 (x.2 + zget A.poff p))

/-- the names of some positions, with the degrees met on the way -/
def walk (big : Bool) (n : ℕ) (cs : Cons) (A : Atlas) : List ℕ → List (ℕ × Nm) → List (ℕ × ℕ) → List (ℕ × Nm) × List (ℕ × ℕ)
  | [], N, L => (N, L)
  | p :: l, N, L =>
    match step big n A N L p with
    | none => walk big n cs A l N L
    | some x => walk big n cs A l ((p, x) :: N) (learn cs p (some x) L)

/-- the names of the positions that a rule asks about -/
def names (big : Bool) (n : ℕ) (R : Rule) (root : Nm) : List (ℕ × Nm) × List (ℕ × ℕ) :=
  walk big n R.cons R.A (R.cons.flatMap (fun c => way R.A.par c.1 c.1 [])) [(0, root)] (learn R.cons 0 (some root) [])

/-- a condition on the hub itself fails at degree `h` -/
def offHub (h : ℕ) (cs : Cons) (N : List (ℕ × Nm)) : Bool :=
  cs.any (fun c => match nameAt N c.1 with | some (0, _) => !inR (cap h) c | _ => false)

def asked (cs : Cons) (N : List (ℕ × Nm)) : Cons :=
  cs.filterMap (fun c => match nameAt N c.1 with | some (a + 1, _) => some (a + 1, c.2) | _ => none)

/-- what the rule asks for when its receiver is the hub -/
def recvOf (big : Bool) (n : ℕ) (R : Rule) : Option Cons :=
  let N := (names big n R (1, 0)).1
  bif offHub (bif big then 12 else n) R.cons N then none else some (asked R.cons N)

/-- every condition of the rule has a letter -/
def named (cs : Cons) (N : List (ℕ × Nm)) : Bool := cs.all (fun c => (nameAt N c.1).isSome)

/-- what suffices for the rule when its sender is the hub -/
def sendOf (n : ℕ) (R : Rule) : Option Cons :=
  let x := names false n R (0, 0)
  bif offHub n R.cons x.1 || !(named R.cons x.1 && x.2.all (fun c => Nat.blt c.2 12)) then none else some (x.2.map (fun c => (c.1, c.2, c.2)) ++ asked R.cons x.1)

/-- `recvOf`, asking first whether the receiver may have degree `d` at all -/
def recvT (big : Bool) (n d : ℕ) (R : Rule) : Option Cons := bif exA d R then none else recvOf big n R

/-- the rule is written in the letters around a sender of degree `n` -/
def direct (n : ℕ) (R : Rule) : Bool := decide (R.A.par = (stdA n).par) && decide (R.A.poff = (stdA n).poff)

/-- `sendOf`, with two short cuts: the sender's degree is wrong, or the rule is written in the letters of the hub -/
def sendT (n : ℕ) (R : Rule) : Option Cons :=
  bif R.cons.any (fun c => Nat.beq c.1 0 && !inR (cap n) c) then none else
  bif direct n R then some (R.cons.filter (fun c => !Nat.beq c.1 0)) else sendOf n R

/-- the table of a list of rules around hubs of degree `n` -/
def tabOf (n : ℕ) (rs : List Rule) : List (Option Cons × Option Cons) := rs.map (fun R => (recvT false n n R, sendT n R))
/-- the same for all hubs of degree at least 12 -/
def tabBig (rs : List Rule) : List (Option Cons) := rs.map (recvT true 11 12)

/-! ### The proof -/
variable {D : Type} [Finite D] {G : Map D} {n : ℕ}

/-- `δ p` is the dart of letter `p` around the hub of `z` -/
structure Frame (G : Map D) (big : Bool) (n : ℕ) (z : D) (δ : ℕ → D) : Prop where
  pos : 3 ≤ n
  hub : δ 0 = z
  spoke : ∀ p, 1 ≤ p → p ≤ n → δ p = G.e ((G.f ^ so big p) z)
  sp : ∀ k p, sp big n k = some p → (1 ≤ p ∧ p ≤ n) ∧ (G.f ^ so big p) z = (G.f ^ k) z
  hat : ∀ p, 1 ≤ p → p ≤ n → δ (hat n p) = G.e ((G.f ^ (2 : ℤ)) (δ p))
  fan : ∀ p j, 1 ≤ p → p ≤ n → j < 3 → δ (fan n p j) = G.e ((G.f ^ ((3 + j : ℕ) : ℤ)) (δ p))

theorem beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h
theorem bleF {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases h' : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true h') h

theorem zadd (a b : ℤ) (x : D) : (G.f ^ a) ((G.f ^ b) x) = (G.f ^ (a + b)) x := by rw [← Perm.mul_apply, ← zpow_add]

/-- the relation of a cubic map: twice across the next side -/
theorem ef (hp : G.Plain) (hc : G.Cubic) (x : D) : G.e (G.f (G.e (G.f x))) = (G.f ^ (-1 : ℤ)) (G.e x) := by
  classical
  have hf : ∀ x, G.f x = G.n.symm (G.e x) := G.f_eq_n_inv_e hp
  have he : ∀ x, G.e (G.e x) = x := fun x => (hp x).1
  have h3 : ∀ x, G.n.symm (G.n.symm x) = G.n x := fun x => by
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]; exact (hc x).symm
  rw [zpow_neg_one, Perm.eq_inv_iff_eq, hf (G.e (G.f (G.e (G.f x)))), he, hf (G.e (G.f x)), he, hf x, h3, Equiv.apply_symm_apply]

theorem ef1 (hp : G.Plain) (hc : G.Cubic) (x : D) : G.e ((G.f ^ (1 : ℤ)) (G.e x)) = (G.f ^ (-1 : ℤ)) (G.e ((G.f ^ (-1 : ℤ)) x)) := by
  have := ef hp hc ((G.f ^ (-1 : ℤ)) x)
  rw [← this, show G.f ((G.f ^ (-1 : ℤ)) x) = x by
    rw [← zpow_one G.f, ← zpow_mul, zadd]; norm_num, zpow_one]

theorem ef2 (hp : G.Plain) (hc : G.Cubic) (x : D) : G.e ((G.f ^ (-1 : ℤ)) (G.e x)) = (G.f ^ (1 : ℤ)) (G.e ((G.f ^ (1 : ℤ)) x)) := by
  rw [← ef hp hc x, (hp _).1, zpow_one]

theorem ef22 (hp : G.Plain) (hc : G.Cubic) (y : D) :
    G.e ((G.f ^ (2 : ℤ)) (G.e y)) = (G.f ^ (-1 : ℤ)) (G.e ((G.f ^ (-2 : ℤ)) (G.e ((G.f ^ (-1 : ℤ)) y)))) := by
  have h := ef2 hp hc ((G.f ^ (-1 : ℤ)) y)
  rw [zadd, show (1 : ℤ) + -1 = 0 by norm_num, zpow_zero, Perm.one_apply] at h
  rw [show (2 : ℤ) = 1 + 1 by norm_num, ← zadd, ← h, ef1 hp hc, zadd]; norm_num

theorem red_ok {d : ℕ} {x : D} (h : d ≠ 0 → minimalPeriod G.f x = d) (k : ℤ) : (G.f ^ red d k) x = (G.f ^ k) x := by
  unfold red
  by_cases h0 : d = 0
  · subst h0; rfl
  have hd := h h0
  rw [beqF h0, Bool.cond_false]
  have h1 := zpow_mod_per hd k
  have h2 : (G.f ^ (k % (d : ℤ) - d)) x = (G.f ^ k) x := by
    rw [← h1, ← zpow_mod_per hd (k % (d : ℤ) - d), ← zpow_mod_per hd (k % (d : ℤ)), Int.sub_emod_right]
  simp only [Bool.cond_eq_ite]
  split_ifs <;> first | exact h1 | exact h2

/-- the degrees known so far are right -/
def Known (G : Map D) (δ : ℕ → D) (L : List (ℕ × ℕ)) : Prop := ∀ a, look a L ≠ 0 → minimalPeriod G.f (δ a) = look a L
/-- `x` is the name of the dart `d` -/
def Is (G : Map D) (_n : ℕ) (δ : ℕ → D) (x : Nm) (d : D) : Prop := (G.f ^ x.2) (δ x.1) = d

theorem is_turn {n : ℕ} {δ : ℕ → D} {x : Nm} {d : D} (h : Is G n δ x d) (t : ℤ) : Is G n δ (turn t x) ((G.f ^ t) d) := by
  unfold Is turn at *; rw [← h, zadd, add_comm]

section
variable {big : Bool} {n : ℕ} {z : D} {δ : ℕ → D} {L : List (ℕ × ℕ)}

theorem prev_ok (hp : G.Plain) (hc : G.Cubic) (F : Frame G big n z δ) {p s : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ n)
    (h : sp big n (so big p - 1) = some s) : (1 ≤ s ∧ s ≤ n) ∧ G.e ((G.f ^ (1 : ℤ)) (δ p)) = (G.f ^ (-1 : ℤ)) (δ s) := by
  obtain ⟨⟨q1, q2⟩, q3⟩ := F.sp _ _ h
  exact ⟨⟨q1, q2⟩, by rw [F.spoke p h1 h2, ef1 hp hc, zadd, F.spoke s q1 q2, q3, show -1 + so big p = so big p - 1 by ring]⟩

theorem crossS_ok (hp : G.Plain) (hc : G.Cubic) (F : Frame G big n z δ) (hL : Known G δ L) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ n) {k : ℤ}
    {x : Nm} (h : crossS big n L p k = some x) : Is G n δ x (G.e ((G.f ^ k) (δ p))) := by
  have he : ∀ x, G.e (G.e x) = x := fun x => (hp x).1
  have hr := red_ok (hL p) k
  rw [← hr]
  unfold crossS at h
  dsimp only at h
  generalize red (look p L) k = r at h hr ⊢
  simp only [Bool.cond_eq_ite, iq_iff, il_iff, Bool.and_eq_true] at h
  split_ifs at h with a0 a1 a2 a3 a4 a5
  · cases h; subst a0
    simp only [Is, F.hub, F.spoke p h1 h2, zpow_zero, Perm.one_apply, he]
  · subst a1
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (prev_ok hp hc F h1 h2 hq).2.symm
  · cases h; subst a2
    simp only [Is, F.hat p h1 h2, zpow_zero, Perm.one_apply]
  · subst a3
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨q1, q2⟩, q3⟩ := F.sp _ _ hq
    simp only [Is]
    rw [F.spoke p h1 h2, ef2 hp hc, zadd, F.spoke q q1 q2, q3, add_comm 1]
  · subst a4
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨q1, q2⟩, q3⟩ := F.sp _ _ hq
    simp only [Is]
    rw [F.hat q q1 q2, F.spoke p h1 h2, show (2 : ℤ) = 1 + 1 by norm_num, ← zadd 1 1, ← ef2 hp hc ((G.f ^ (1 : ℤ)) (δ q)),
      F.spoke q q1 q2, q3, ef1 hp hc, zadd, zadd, show -1 + (so big p + 1) = so big p by ring]; rfl
  · cases h
    simp only [Is, zpow_zero, Perm.one_apply]
    rw [F.fan p _ h1 h2 (by omega)]
    congr 3; omega

theorem cross_ok (hp : G.Plain) (hc : G.Cubic) (F : Frame G big n z δ) (hL : Known G δ L) {q : ℕ} {k : ℤ}
    {x : Nm} (h : cross big n L q k = some x) : Is G n δ x (G.e ((G.f ^ k) (δ q))) := by
  have he : ∀ x, G.e (G.e x) = x := fun x => (hp x).1
  have hn := F.pos
  unfold cross at h
  by_cases q0 : q = 0
  · subst q0
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true] at h
    obtain ⟨p, h', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨q1, q2⟩, q3⟩ := F.sp _ _ h'
    simp only [Is, zpow_zero, Perm.one_apply]
    rw [F.spoke p q1 q2, q3, F.hub]
  rw [beqF q0, Bool.cond_false] at h
  by_cases q1 : q ≤ n
  · rw [Nat.ble_eq.mpr q1, Bool.cond_true] at h
    exact crossS_ok hp hc F hL (by omega) q1 h
  rw [bleF q1, Bool.cond_false] at h
  have hr := red_ok (hL q) k
  rw [← hr]
  dsimp only at h
  generalize red (look q L) k = r at h hr ⊢
  by_cases q2 : q ≤ 2 * n
  · rw [Nat.ble_eq.mpr q2, Bool.cond_true] at h
    have p1 : (q - n) % n < n := Nat.mod_lt _ (by omega)
    have e : δ q = G.e ((G.f ^ (2 : ℤ)) (δ (1 + (q - n) % n))) := by
      rw [← F.hat _ (by omega) (by omega)]; congr 1
      unfold FCT.Near.hat
      rcases Nat.lt_or_ge (q - n) n with c | c
      · rw [Nat.mod_eq_of_lt c]
        have : (1 + (q - n) + n - 2) % n = q - n - 1 := by
          rw [show 1 + (q - n) + n - 2 = q - n - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : q = 2 * n := by omega
        subst this
        rw [show 2 * n - n = n by omega, Nat.mod_self, show 1 + 0 + n - 2 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
    have b1 : 1 ≤ 1 + (q - n) % n := by omega
    have b2 : 1 + (q - n) % n ≤ n := by omega
    generalize 1 + (q - n) % n = p at h e b1 b2
    simp only [Bool.cond_eq_ite, iq_iff] at h
    split_ifs at h with a0 a1 a2 a3
    · cases h; subst a0
      simp only [Is, zpow_zero, Perm.one_apply, e, he]
    · subst a1
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, h3⟩ := prev_ok hp hc F b1 b2 hs
      simp only [Is]
      rw [e, ef1 hp hc, zadd, show (-1 : ℤ) + 2 = 1 by norm_num, h3, zadd]; norm_num
    · subst a2
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      have := is_turn (crossS_ok hp hc F hL b1 b2 hs) 1
      rw [e, ef2 hp hc, zadd]; exact this
    · subst a3
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨t, ht, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨⟨t1, t2⟩, h3⟩ := prev_ok hp hc F b1 b2 ht
      have := is_turn (crossS_ok hp hc F hL t1 t2 hs) (-1)
      rw [e, ef22 hp hc, zadd, show (-1 : ℤ) + 2 = 1 by norm_num, h3, zadd, show (-2 : ℤ) + -1 = -3 by norm_num]; exact this
  · rw [bleF q2, Bool.cond_false] at h
    cases hq : Nat.blt q (1 + 5 * n) with
    | false => rw [hq] at h; cases h
    | true =>
    rw [hq, Bool.not_true, Bool.cond_false] at h
    rw [Nat.blt_eq] at hq
    have p1 : (q - 1 - 2 * n) / 3 < n := by omega
    have e : δ q = G.e ((G.f ^ ((3 + (q - 1 - 2 * n) % 3 : ℕ) : ℤ)) (δ (1 + (q - 1 - 2 * n) / 3))) := by
      rw [← F.fan _ _ (by omega) (by omega) (Nat.mod_lt _ (by norm_num))]; congr 1
      unfold FCT.Near.fan; omega
    have b1 : 1 ≤ 1 + (q - 1 - 2 * n) / 3 := by omega
    have b2 : 1 + (q - 1 - 2 * n) / 3 ≤ n := by omega
    generalize 1 + (q - 1 - 2 * n) / 3 = p at h e b1 b2
    generalize ((3 + (q - 1 - 2 * n) % 3 : ℕ) : ℤ) = j at h e
    simp only [Bool.cond_eq_ite, iq_iff] at h
    split_ifs at h with a0 a1 a2
    · cases h; subst a0
      simp only [Is, zpow_zero, Perm.one_apply, e, he]
    · subst a1
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      have := is_turn (crossS_ok hp hc F hL b1 b2 hs) (-1)
      rw [e, ef1 hp hc, zadd, show -1 + j = j - 1 by ring]; exact this
    · subst a2
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
      have := is_turn (crossS_ok hp hc F hL b1 b2 hs) 1
      rw [e, ef2 hp hc, zadd, show 1 + j = j + 1 by ring]; exact this
end

/-- `d` is named right wherever it is named -/
def OkN (G : Map D) (n : ℕ) (δ : ℕ → D) (d : ℕ → D) (N : List (ℕ × Nm)) : Prop := ∀ i x, nameAt N i = some x → Is G n δ x (d i)

theorem learn_mono {cs : Cons} {p : ℕ} {x : Option Nm} {L : List (ℕ × ℕ)} {a : ℕ} (h : look a L ≠ 0) :
    look a (learn cs p x L) = look a L := by
  unfold learn
  split
  · rfl
  · rename_i b _
    rw [Bool.cond_eq_ite]
    split_ifs with h1
    · rfl
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h1
    have hb : look b L = 0 := Nat.eq_of_beq_eq_true h1.2.2
    have hba : b ≠ a := fun e => h (by rw [← e]; exact hb)
    rw [look, beqF hba, Bool.cond_false]

theorem walk_mono {big : Bool} {n : ℕ} {cs : Cons} {A : Atlas} : ∀ {l : List ℕ} {N : List (ℕ × Nm)} {L : List (ℕ × ℕ)} {a : ℕ},
    look a L ≠ 0 → look a (walk big n cs A l N L).2 = look a L
  | [], _, _, _, _ => rfl
  | p :: l, N, L, a, h => by
    unfold walk
    split
    · exact walk_mono h
    · rename_i x _
      have := learn_mono (cs := cs) (p := p) (x := some x) h
      rw [← this]
      exact walk_mono (by rw [this]; exact h)

theorem learn_known {δ : ℕ → D} {cs : Cons} {p : ℕ} {x : Option Nm} {L : List (ℕ × ℕ)} (hL : Known G δ L)
    (h : ∀ y, x = some y → exact' p cs ≠ 0 → minimalPeriod G.f (δ y.1) = exact' p cs) : Known G δ (learn cs p x L) := by
  unfold learn
  split
  · exact hL
  · rename_i b c
    rw [Bool.cond_eq_ite]
    split_ifs with h1
    · exact hL
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h1
    intro a ha
    unfold look at ha ⊢
    cases e : Nat.beq b a with
    | true =>
      rw [Bool.cond_true]
      have := Nat.eq_of_beq_eq_true e; subst this
      exact h _ rfl (fun e => h1.2.1 (by rw [e]; rfl))
    | false =>
      simp only [e, Bool.cond_false] at ha ⊢
      exact hL a ha

section
variable {big : Bool} {n : ℕ} {z : D} {δ : ℕ → D}

/-- the names are right, if the degrees met are: either they are right in the end, or the rule itself tells them -/
theorem walk_ok (hp : G.Plain) (hc : G.Cubic) (F : Frame G big n z δ) {w : D} {A : Atlas} {cs : Cons} :
    ∀ {l : List ℕ} {N : List (ℕ × Nm)} {L : List (ℕ × ℕ)}, OkN G n δ (door G w A) N → Known G δ L →
      (Known G δ (walk big n cs A l N L).2 ∨
        ∀ p x, Is G n δ x (door G w A p) → exact' p cs ≠ 0 → minimalPeriod G.f (δ x.1) = exact' p cs) →
      OkN G n δ (door G w A) (walk big n cs A l N L).1 ∧ Known G δ (walk big n cs A l N L).2
  | [], N, L, hN, hL, _ => ⟨hN, hL⟩
  | p :: l, N, L, hN, hL, H => by
    unfold walk at H ⊢
    split at H <;> rename_i hs
    · exact walk_ok hp hc F hN hL H
    rename_i y
    have hy : Is G n δ y (door G w A p) := by
      unfold step at hs
      cases hq : (nameAt N p).isSome || !Nat.blt (get A.par p) p with
      | true => rw [hq] at hs; cases hs
      | false =>
      rw [hq, Bool.cond_false] at hs
      obtain ⟨x, hx, hs⟩ := Option.bind_eq_some_iff.mp hs
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.blt_eq] at hq
      obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
      have := cross_ok hp hc F hL hs
      rw [door_succ G w A hq.2, ← hN _ x hx, zadd, add_comm]; exact this
    refine walk_ok hp hc F ?_ ?_ H
    · intro i x hx
      unfold nameAt at hx
      cases e : Nat.beq p i with
      | true => rw [e] at hx; cases hx; rw [← Nat.eq_of_beq_eq_true e]; exact hy
      | false => rw [e] at hx; exact hN i x hx
    · rcases H with H | H
      · intro a ha
        have := walk_mono (big := big) (n := n) (cs := cs) (A := A) (l := l) (N := (p, y) :: N) ha
        rw [← this] at ha ⊢; exact H a ha
      · exact learn_known hL (fun x hx => by cases hx; exact H p y hy)

theorem names_ok (hp : G.Plain) (hc : G.Cubic) (F : Frame G big n z δ) {w : D} {R : Rule} {root : Nm} (hr : Is G n δ root w)
    (H : Known G δ (names big n R root).2 ∨
      ∀ p x, Is G n δ x (door G w R.A p) → exact' p R.cons ≠ 0 → minimalPeriod G.f (δ x.1) = exact' p R.cons) :
    OkN G n δ (door G w R.A) (names big n R root).1 ∧ Known G δ (names big n R root).2 := by
  have h0 : door G w R.A 0 = w := by simp [door]
  refine walk_ok hp hc F ?_ ?_ H
  · intro i y hy
    unfold nameAt at hy
    cases e : Nat.beq 0 i with
    | true => rw [e] at hy; cases hy; rw [← Nat.eq_of_beq_eq_true e, h0]; exact hr
    | false => rw [e] at hy; cases hy
  · rcases H with H | H
    · intro a ha
      have := walk_mono (big := big) (n := n) (cs := R.cons) (A := R.A) (l := R.cons.flatMap (fun c => way R.A.par c.1 c.1 [])) (N := [(0, root)]) ha
      rw [← this] at ha ⊢; exact H a ha
    · exact learn_known (fun a ha => absurd rfl ha) (fun y hy => by cases hy; exact H 0 root (by rw [h0]; exact hr))

theorem letter_is {w : D} {A : Atlas} {p : ℕ} {x : Nm} (h : Is G n δ x (door G w A p)) :
    letter G w A p = FCT.Map.cap (minimalPeriod G.f (δ x.1)) := by
  unfold letter; rw [← h, mp_zpow]

theorem exact_mem {p : ℕ} : ∀ {cs : Cons}, exact' p cs ≠ 0 → (p, exact' p cs, exact' p cs) ∈ cs ∧ exact' p cs < 12
  | [], h => absurd rfl h
  | c :: l, h => by
    unfold exact' at h ⊢
    cases e : (Nat.beq c.1 p && (Nat.beq c.2.1 c.2.2 && Nat.blt c.2.1 12)) with
    | false => rw [e, Bool.cond_false] at h; rw [Bool.cond_false]; exact ⟨List.mem_cons_of_mem _ (exact_mem h).1, (exact_mem h).2⟩
    | true =>
      rw [Bool.cond_true]
      simp only [Bool.and_eq_true, Nat.blt_eq] at e
      have e1 := Nat.eq_of_beq_eq_true e.1; have e2 := Nat.eq_of_beq_eq_true e.2.1
      refine ⟨?_, e.2.2⟩
      obtain ⟨a, b, c⟩ := c
      simp only at e1 e2
      subst e1; subst e2; exact List.mem_cons_self

/-- the rule tells the degrees when it fits -/
theorem told {w : D} {R : Rule} (hR : ruleFits G R w) (p : ℕ) (x : Nm) (h : Is G n δ x (door G w R.A p)) (he : exact' p R.cons ≠ 0) :
    minimalPeriod G.f (δ x.1) = exact' p R.cons := by
  obtain ⟨h1, h2⟩ := exact_mem he
  have := hR _ h1
  simp only [InRange, letter_is h, FCT.Map.cap] at this
  omega

/-- what `recvOf` returns holds around the receiver -/
theorem recv_ok (hp : G.Plain) (hc : G.Cubic) (F : Frame G big n z δ) {w : D} (hw : w = δ 1) {R : Rule} (hR : ruleFits G R w)
    (hz : FCT.Map.cap (minimalPeriod G.f z) = FCT.Map.cap (bif big then 12 else n)) :
    match recvOf big n R with
    | none => False
    | some O => ∀ o ∈ O, InRange (FCT.Map.cap (minimalPeriod G.f (δ o.1))) o := by
  obtain ⟨hN, -⟩ := names_ok hp hc F (R := R) (root := (1, 0)) (w := w) (by simp [Is, hw]) (Or.inr (told hR))
  unfold recvOf
  dsimp only
  generalize (names big n R (1, 0)).1 = N at hN ⊢
  cases h : offHub (bif big then 12 else n) R.cons N with
  | true =>
    simp only [Bool.cond_true]
    obtain ⟨c, hcR, h⟩ := List.any_eq_true.mp h
    split at h
    · rename_i b hb
      have := hR c hcR
      rw [letter_is (hN _ _ hb), F.hub, hz] at this
      simp only [inR, InRange, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h this
      omega
    · cases h
  | false =>
    simp only [Bool.cond_false]
    intro o ho
    obtain ⟨c, hcR, h⟩ := List.mem_filterMap.mp ho
    split at h
    · rename_i a b hb
      cases h
      have := hR c hcR
      rw [letter_is (hN _ _ hb)] at this
      exact this
    · cases h

/-- the rule fits at the sender when the letters are as `sendOf` asks -/
theorem send_ok (hp : G.Plain) (hc : G.Cubic) (F : Frame G false n z δ) {R : Rule} {O : Cons} (h : sendOf n R = some O)
    (hz : minimalPeriod G.f z = n) (hO : ∀ o ∈ O, InRange (FCT.Map.cap (minimalPeriod G.f (δ o.1))) o) : ruleFits G R z := by
  unfold sendOf at h
  dsimp only at h
  have key := names_ok hp hc F (R := R) (root := (0, 0)) (w := z) (by simp [Is, F.hub])
  generalize names false n R (0, 0) = x at h key
  rw [Bool.cond_eq_ite] at h
  split_ifs at h with h1
  cases h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  have hL : Known G δ x.2 := by
    intro a ha
    have hm := look_mem rfl (Nat.pos_of_ne_zero ha)
    have := hO (a, look a x.2, look a x.2) (List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩))
    have h12 := List.all_eq_true.mp h3 _ hm
    rw [Nat.blt_eq] at h12
    simp only [InRange, FCT.Map.cap] at this h12
    omega
  obtain ⟨hN, -⟩ := key (Or.inl hL)
  intro c hcR
  obtain ⟨⟨a, b⟩, hb⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h2 c hcR)
  rw [letter_is (hN _ _ hb)]
  rcases a with _ | a
  · rw [F.hub, hz]
    have := List.any_eq_false.mp h1 c hcR
    rw [hb] at this
    simpa [inR, InRange] using this
  · exact hO (a + 1, c.2) (List.mem_append_right _ (List.mem_filterMap.mpr ⟨c, hcR, by rw [hb]⟩))
end

/-! ### The two frames -/

theorem frame_std (hn : 3 ≤ n) {z : D} (hz : minimalPeriod G.f z = n) : Frame G false n z (door G z (stdA n)) where
  pos := hn
  hub := by simp [door]
  spoke p h1 h2 := by
    obtain ⟨i, rfl⟩ : ∃ i, p = 1 + i := ⟨p - 1, by omega⟩
    rw [FCT.Near.door_spoke z (by omega), show so false (1 + i) = (i : ℤ) by simp [so], iter_zpow]
  sp k p h := by
    simp only [sp, Bool.cond_false, Option.some.injEq] at h
    have h0 := Int.emod_nonneg k (show (n : ℤ) ≠ 0 by omega)
    have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < n by omega)
    refine ⟨by omega, ?_⟩
    rw [← zpow_mod_per hz k]; congr 2
    simp only [so, Bool.false_and, Bool.cond_false]; omega
  hat p h1 h2 := by
    have hi : (p + n - 2) % n < n := Nat.mod_lt _ (by omega)
    have : ((p + n - 2) % n + 1) % n = p - 1 := by
      rw [Nat.mod_add_mod, show p + n - 2 + 1 = p - 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨i, rfl⟩ : ∃ i, p = 1 + i := ⟨p - 1, by omega⟩
    unfold FCT.Near.hat
    rw [FCT.Near.door_hat z hi, this, FCT.Near.door_spoke z (by omega), show 1 + i - 1 = i by omega]; rfl
  fan p j h1 h2 hj := by
    obtain ⟨i, rfl⟩ : ∃ i, p = 1 + i := ⟨p - 1, by omega⟩
    unfold FCT.Near.fan
    rw [show 1 + i - 1 = i by omega, FCT.Near.door_fan z (by omega) hj, FCT.Near.door_spoke z (by omega), iter_zpow]

theorem direct_ok {R : Rule} (h1 : R.cons.any (fun c => Nat.beq c.1 0 && !inR (FCT.Map.cap n) c) = false) (h2 : direct n R = true)
    {z : D} (hz : minimalPeriod G.f z = n)
    (hO : ∀ o ∈ R.cons.filter (fun c => !Nat.beq c.1 0), InRange (letter G z (stdA n) o.1) o) : ruleFits G R z := by
  obtain ⟨⟨par, poff⟩, cs⟩ := R
  simp only [direct, Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  intro c hc
  change InRange (letter G z (stdA n) c.1) c
  cases h0 : Nat.beq c.1 0 with
  | false => exact hO c (List.mem_filter.mpr ⟨hc, by rw [h0]; rfl⟩)
  | true =>
    have := List.any_eq_false.mp h1 c hc
    rw [Nat.eq_of_beq_eq_true h0]
    simp only [letter, door, hz]
    simpa [h0, inR, InRange] using this

/-- the table computed from the rules is valid at every hub of degree `n` -/
theorem tabOf_valid (hn : 3 ≤ n) : ∀ rs : List Rule, AllValid D n rs (tabOf n rs)
  | [] => trivial
  | R :: rs => by
    refine ⟨⟨?_, ?_⟩, tabOf_valid hn rs⟩
    · show ValidA D n R (recvT false n n R)
      unfold recvT
      cases hx : exA n R with
      | true => exact validA_none hx
      | false =>
      rw [Bool.cond_false]
      intro G hp hc w hw hR
      have hd : door G (G.e w) (stdA n) (1 + 0) = w := by rw [FCT.Near.door_spoke _ (by omega)]; exact (hp w).1
      exact recv_ok hp hc (frame_std hn hw) hd.symm hR (by rw [hw]; rfl)
    · show ValidB D n R (sendT n R)
      unfold sendT
      cases h1 : R.cons.any (fun c => Nat.beq c.1 0 && !inR (FCT.Map.cap n) c) with
      | true => trivial
      | false =>
      cases h2 : direct n R with
      | true => exact fun G _ _ z hz hO => direct_ok h1 h2 hz hO
      | false =>
      rw [Bool.cond_false, Bool.cond_false]
      unfold ValidB
      split
      · trivial
      · rename_i O h
        exact fun G hp hc z hz hO => send_ok hp hc (frame_std hn hz) h hz hO

theorem frame_big (y : D) : Frame G true 11 y (door G y bigA) where
  pos := by norm_num
  hub := by simp [door]
  spoke p h1 h2 := by
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
    have h : stdPar 11 (i + 1) = 0 := by unfold stdPar; rw [ite_eq_left h2]
    rw [door_succ G y bigA (by rw [big_par (by omega), h]; omega), big_par (by omega), big_poff (by omega), h]
    have : bigOff (i + 1) = so true (i + 1) := by
      have hi : i < 11 := by omega
      interval_cases i <;> decide
    rw [this]; simp [door]
  sp k p h := by
    unfold sp at h
    rw [Bool.cond_true] at h
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, il_iff] at h
    split_ifs at h with h1 h2
    all_goals
      cases h
      refine ⟨by omega, ?_⟩
      congr 2
      obtain ⟨h3, h4⟩ := h1
      interval_cases k <;> first | rfl | omega
  hat p h1 h2 := by
    have : ∀ p, 1 ≤ p → p ≤ 11 → hat 11 p = (hat 11 p - 1) + 1 ∧ hat 11 p < 56 ∧ stdPar 11 (hat 11 p) = p ∧ p < hat 11 p ∧ bigOff (hat 11 p) = 2 := by
      intro p h1 h2; interval_cases p <;> decide
    obtain ⟨a, b, c, d, e⟩ := this p h1 h2
    generalize hat 11 p = q at a b c d e ⊢
    rw [a] at b c d e ⊢
    rw [door_succ G y bigA (by rw [big_par b, c]; exact d), big_par b, big_poff b, c, e]
  fan p j h1 h2 hj := by
    have : ∀ p j, 1 ≤ p → p ≤ 11 → j < 3 → fan 11 p j = (fan 11 p j - 1) + 1 ∧ fan 11 p j < 56 ∧ stdPar 11 (fan 11 p j) = p ∧ p < fan 11 p j ∧
        bigOff (fan 11 p j) = ((3 + j : ℕ) : ℤ) := by
      intro p j h1 h2 h3; interval_cases p <;> interval_cases j <;> decide
    obtain ⟨a, b, c, d, e⟩ := this p j h1 h2 hj
    generalize fan 11 p j = q at a b c d e ⊢
    rw [a] at b c d e ⊢
    rw [door_succ G y bigA (by rw [big_par b, c]; exact d), big_par b, big_poff b, c, e]

/-- the table for big hubs is valid -/
theorem tabBig_valid {D : Type} [Finite D] : ∀ rs : List Rule, AllValidB D rs (tabBig rs)
  | [] => trivial
  | R :: rs => by
    refine ⟨?_, tabBig_valid rs⟩
    show ValidAb D R (recvT true 11 12 R)
    unfold recvT
    cases hx : exA 12 R with
    | true => classical exact (@validAb_none D _ (Fintype.ofFinite D) R hx :)
    | false =>
    rw [Bool.cond_false]
    intro G hp hc w hw hR
    have F := frame_big (G := G) (G.e w)
    have hd : door G (G.e w) bigA 1 = w := by
      rw [F.spoke 1 (by norm_num) (by norm_num), show so true 1 = 0 by decide]; exact (hp w).1
    exact recv_ok hp hc F hd.symm hR (by simp only [FCT.Map.cap, Bool.cond_true]; omega)
end FCT.Near
