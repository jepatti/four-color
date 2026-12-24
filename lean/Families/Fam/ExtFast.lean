module

public import Fam.Ext
public import Fam.Cert

@[expose] public section

/-!
# The check of an extension automaton, on numbers

`ExtOK` speaks about colors. Here the same check runs on the numbers 0 to 3, row by row through the edge table, which is what the
kernel is fast at.
-/

namespace Fam

open _root_.List Color Fam.Sym

def neN (x y : ℕ) : Bool := !Nat.beq (x % 4) (y % 4)

theorem neN_sound {x y : ℕ} (h : neN x y = true) : ofn x ≠ ofn y := by
  intro e
  have := congrArg cn e
  rw [cn_ofn, cn_ofn] at this
  simp [neN, this] at h

def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && eqL xs ys
  | _, _ => false

theorem eqL_sound : ∀ {xs ys : List ℕ}, eqL xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_sound h.2]
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h

/-- the power of 4 at the place of the name `y`, and 0 if there is none -/
def pw : List ℕ → ℕ → ℕ
  | [], _ => 0
  | n :: ns, y => bif Nat.beq y n then 1 else 4 * pw ns y

theorem digs_length : ∀ n k, (digs n k).length = n
  | 0, _ => rfl
  | n + 1, k => by simp [digs, digs_length n]

theorem ofn_mod (k : ℕ) : ofn (k % 4) = ofn k := by simp [ofn]

theorem pw_spec : ∀ (ns : List ℕ) (k y : ℕ), ofn (k / pw ns y) = lk ns ((digs ns.length k).map ofn) y
  | [], k, _ => by simp only [pw, Nat.div_zero]; rfl
  | n :: ns, k, y => by
    simp only [pw, length_cons, digs, map_cons, lk]
    by_cases h : y = n
    · subst h; simp [ofn_mod]
    · have : Nat.beq y n = false := by
        cases hb : Nat.beq y n with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
      rw [this, ite_eq_right h, Bool.cond_false, ← Nat.div_div_eq_div_mul]; exact pw_spec ns (k / 4) y

theorem digs_add (j b : ℕ) : ∀ n a : ℕ, digs (n + j) (a % 4 ^ n + 4 ^ n * b) = digs n a ++ digs j b
  | 0, a => by simp [digs, Nat.mod_one]
  | n + 1, a => by
    have e : n + 1 + j = (n + j) + 1 := by omega
    have h1 : (a % 4 ^ (n + 1) + 4 ^ (n + 1) * b) % 4 = a % 4 := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_mul_right_mod]
    have h2 : (a % 4 ^ (n + 1) + 4 ^ (n + 1) * b) / 4 = a / 4 % 4 ^ n + 4 ^ n * b := by
      rw [Nat.pow_succ', Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide), Nat.mod_mul_right_div_self]
    rw [e, digs, h1, h2, digs_add j b n, digs, cons_append]

/-- the names `ys` have in `k` the colors that `b` lists -/
def liveN (K : List ℕ) (k : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | y :: ys, b => Nat.beq (k / pw K y % 4) (b % 4) && liveN K k ys (b / 4)

theorem liveN_sound {K : List ℕ} {k : ℕ} : ∀ {ys : List ℕ} {b : ℕ}, liveN K k ys b = true →
    ys.map (lk K ((digs K.length k).map ofn)) = (digs ys.length b).map ofn
  | [], _, _ => rfl
  | y :: ys, b, h => by
    simp only [liveN, Bool.and_eq_true] at h
    simp only [map_cons, length_cons, digs, liveN_sound h.2]
    rw [← pw_spec, ← Nat.eq_of_beq_eq_true h.1, ofn_mod]

theorem mem_vecs : ∀ v : List Color, v ∈ vecs v.length
  | [] => by simp [vecs]
  | c :: v => by
    simp only [vecs, length_cons, mem_flatMap, mem_map]
    exact ⟨c, by cases c <;> decide, v, mem_vecs v, rfl⟩

/-- the names `K` have the colors `k`: the pairs `st.cons` differ, and the faces still needed get the colors `b` -/
def stepN (K : List ℕ) (st : TStep) (k b : ℕ) : Bool :=
  (st.cons.all fun q => neN (k / pw K q.1) (k / pw K q.2)) && liveN K k st.live b

theorem stepN_sound {ns : List ℕ} {st : TStep} {a c m b : ℕ}
    (h : stepN (ns ++ st.x :: st.new) st (a % 4 ^ ns.length + 4 ^ ns.length * (c + 4 * m)) b = true) (hc : c < 4) :
    stepOK ns st ((digs ns.length a).map ofn) (ofn c) ((digs st.live.length b).map ofn) = true := by
  simp only [stepN, Bool.and_eq_true, all_eq_true] at h
  obtain ⟨h2, h3⟩ := h
  have e : (digs (ns ++ st.x :: st.new).length (a % 4 ^ ns.length + 4 ^ ns.length * (c + 4 * m))).map ofn =
      (digs ns.length a).map ofn ++ ofn c :: (digs st.new.length m).map ofn := by
    rw [length_append, digs_add, map_append, length_cons, digs]
    congr 2
    · simp only [map_cons]
      congr 1
      · rw [Nat.add_mul_mod_self_left, ofn_mod]
      · congr 2; omega
  simp only [stepOK, any_eq_true, Bool.and_eq_true, all_eq_true, decide_eq_true_eq]
  refine ⟨(digs st.new.length m).map ofn, by simpa [digs_length] using mem_vecs ((digs st.new.length m).map ofn), fun q hq => ?_, ?_⟩
  · rw [← e, ← pw_spec, ← pw_spec]; exact neN_sound (h2 q hq)
  · rw [← e]; exact liveN_sound h3

/-- an edge along the run, from the state with label `a` by the letter `c` to the state with label `b` -/
def runN (p : ℕ) (a : List ℕ) (c : ℕ) (b : List ℕ) : Bool :=
  match a, b with
  | 0 :: _, 1 :: f :: h :: f' :: z :: [] => Nat.beq p 1 && (Nat.beq f' f && (Nat.beq z c && (neN h f && neN f z)))
  | 1 :: f :: vs, 1 :: g :: vt => eqL vt vs && (neN c f && (neN g (vs.headD 0) && (neN g f && neN g c)))
  | 1 :: f :: vs, 2 :: vt => eqL vt (f :: vs ++ [c]) && neN c f
  | _, _ => false

theorem runN_sound {l p : ℕ} {steps : List TStep} {lab : ℕ → ℕ × List Color} {i j c s t : ℕ} {a b : List ℕ}
    (hs : lab s = (i, a.map ofn)) (ht : lab t = (j, b.map ofn)) (h : runN p (i :: a) c (j :: b) = true) :
    edgeOK l p steps lab (s, ofn c, t) = true := by
  unfold runN at h
  split at h
  · rename_i e1 e2
    obtain ⟨rfl, rfl⟩ := cons.inj e1
    obtain ⟨rfl, rfl⟩ := cons.inj e2
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true h2
    obtain rfl := Nat.eq_of_beq_eq_true h3
    simp [edgeOK, hs, ht, Nat.eq_of_beq_eq_true h1, neN_sound h4, neN_sound h5]
  · rename_i f vs g vt e1 e2
    obtain ⟨rfl, rfl⟩ := cons.inj e1
    obtain ⟨rfl, rfl⟩ := cons.inj e2
    simp only [Bool.and_eq_true] at h
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    obtain rfl := eqL_sound h0
    have h2 := neN_sound h2
    have e : ofn (vt.headD 0) = (vt.map ofn).headD 0 := by cases vt <;> rfl
    rw [e] at h2
    simp only [edgeOK, hs, ht, map_cons, decide_eq_true_eq]
    exact ⟨trivial, neN_sound h1, h2, neN_sound h3, neN_sound h4⟩
  · rename_i e1 e2
    obtain ⟨rfl, rfl⟩ := cons.inj e1
    obtain ⟨rfl, rfl⟩ := cons.inj e2
    simp only [Bool.and_eq_true] at h
    obtain rfl := eqL_sound h.1
    simp [edgeOK, hs, ht, neN_sound h.2]
  · simp at h

/-- one edge, between rows of the table of labels; the digits of `m` color the faces that this letter adds -/
def edgeN (l p : ℕ) (steps : List TStep) (a : List ℕ) (c : ℕ) (b : List ℕ) (m : ℕ) : Bool :=
  match a, b with
  | i :: n :: k :: _, j :: n' :: k' :: _ =>
    match i with
    | q + 2 => Nat.beq j (q + 3) &&
      match steps[q]? with
      | some st =>
        let ns := bif Nat.beq q 0 then names0 l p else steps[q - 1]?.elim [] TStep.live
        Nat.beq n ns.length && (Nat.beq n' st.live.length &&
          stepN (ns ++ st.x :: st.new) st (k % 4 ^ ns.length + 4 ^ ns.length * (c + 4 * m)) k')
      | none => false
    | _ => runN p (i :: digs n k) c (j :: digs n' k')
  | _, _ => false

theorem edgeN_sound {l p : ℕ} {steps : List TStep} {L : ST} {c s t m : ℕ} (hc : c < 4)
    (h : edgeN l p steps (L.cols s) c (L.cols t) m = true) : edgeOK l p steps (labOf L) (s, ofn c, t) = true := by
  unfold edgeN at h
  split at h
  · rename_i i n k _ j n' k' _ ea eb
    have hs : labOf L s = (i, (digs n k).map ofn) := by simp [labOf, ea, labL]
    have ht : labOf L t = (j, (digs n' k').map ofn) := by simp [labOf, eb, labL]
    split at h
    · rename_i q
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain rfl := Nat.eq_of_beq_eq_true h1
      split at h2
      · rename_i st hst
        have e : (bif Nat.beq q 0 then names0 l p else steps[q - 1]?.elim [] TStep.live)
            = if q = 0 then names0 l p else steps[q - 1]?.elim [] TStep.live := by cases q <;> rfl
        simp only [Bool.and_eq_true] at h2
        rw [e] at h2
        obtain ⟨h3, h4, h5⟩ := h2
        simp only [edgeOK, hs, ht, hst, Bool.and_eq_true, decide_eq_true_eq, length_map, digs_length, true_and]
        refine ⟨Nat.eq_of_beq_eq_true h3, ?_⟩
        rw [Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4]
        exact stepN_sound h5 hc
      · simp at h2
    · exact runN_sound hs ht h
  · simp at h

/-- the edges into the states `ts`, with the colors `ms` of the new faces -/
def rowN (l p : ℕ) (steps : List TStep) (L : ST) (r : List ℕ) (c : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | t :: ts, m :: ms => edgeN l p steps r c (L.cols t) m && rowN l p steps L r c ts ms
  | _ :: _, [] => false

/-- all edges of the table `G`; the table `W` has the colors of the new faces -/
def edgesN (l p : ℕ) (steps : List TStep) (L W G : ST) : Bool :=
  G.all fun k ts => rowN l p steps L (L.cols (k / 4)) (k % 4) ts (W.cols k)

theorem rowN_sound {l p : ℕ} {steps : List TStep} {L : ST} {s c : ℕ} (hc : c < 4) : ∀ {ts ms : List ℕ},
    rowN l p steps L (L.cols s) c ts ms = true → ∀ t ∈ ts, edgeOK l p steps (labOf L) (s, ofn c, t) = true
  | t :: ts, m :: ms, h, u, hu => by
    simp only [rowN, Bool.and_eq_true] at h
    rcases mem_cons.1 hu with rfl | hu
    · exact edgeN_sound hc h.1
    · exact rowN_sound hc h.2 u hu
  | _ :: _, [], h, _, _ => by simp [rowN] at h

theorem edgesN_sound {l p : ℕ} {steps : List TStep} {L G : ST} (W : ST) (h : edgesN l p steps L W G = true) :
    ∀ ed ∈ edgesOf G, edgeOK l p steps (labOf L) ed = true := by
  intro ed hed
  simp only [edgesOf, mem_flatMap, mem_map] at hed
  obtain ⟨a, ha, t, ht, rfl⟩ := hed
  rw [← ofn_mod]
  exact rowN_sound (Nat.mod_lt _ (by decide)) (ST.all_rows h a ha) t ht

/-- a table is a table of its own edges -/
theorem ckG0_edgesOf (G : ST) (s f : List ℕ) : ckG0 G ⟨edgesOf G, s, f⟩ = true := by
  refine all_eq_true.2 fun a ha => all_eq_true.2 fun t ht => edgeB_iff.2 ?_
  exact mem_flatMap.2 ⟨a, ha, mem_map.2 ⟨t, ht, rfl⟩⟩

end Fam
