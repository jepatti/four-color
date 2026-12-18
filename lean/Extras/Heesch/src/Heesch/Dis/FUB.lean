import Heesch.Dis.Fit
import Heesch.Dis.FTab

/-!
# Leaf tests on fast patches

The upper bound of the final charge (`c5ub`) and the configuration fits (`fitP`) of `UB.lean` and
`Fit.lean`, read off a fast patch (`FTab.lean`).  Same definitions and proofs; the patch is only
consulted through `ffind`, `fwalk` and `farOf`.
-/

namespace FourColor.WinnMayer.Heesch.Dis.F

open FourColor FourColor.Hypermap FourColor.WinnMayer.Heesch FourColor.WinnMayer.Heesch.Dis

/-- The oracle of a patch dart: walk, then read a known arity. -/
def OP (t : FT) (d : ℕ) (w : List L3) : Option ℕ := (fwalk t w (ffind t d)).bind (farOf t)

section PatchOracle
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D} {t : FT} {φ : ℕ → D}

theorem OP_sound (h : FInv G x0 t φ) {d : ℕ} (hd : d < t.n) (w : List L3) (a : ℕ)
    (hw : OP t d w = some a) : OG G (φ d) w = some a := by
  obtain ⟨y, hy, ha⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨h1, h2⟩ := ffind_sound h hd
  obtain ⟨h3, h3'⟩ := fwalk_sound h h2 hy
  have h4 := farOf_sound h h3' ha
  simp only [OG, ← h1, h3, h4]

theorem run_patch (h : FInv G x0 t φ) {d : ℕ} (hd : d < t.n) {α : Type} [Inhabited α]
    (q : Q α) {v : α} (hq : q.run (OP t d) = some v) : q.at G (φ d) = v := by
  have := Q.run_mono (OP_sound h hd) q hq
  rw [Q.run_OG] at this
  exact Option.some.inj this

end PatchOracle

def qrun {α : Type} (t : FT) (d : ℕ) (q : Q α) : Option α := q.run (OP t d)
def walkD (t : FT) (d : ℕ) (w : List L3) : Option ℕ := fwalk t w (ffind t d)
def arQ (t : FT) (d : ℕ) : Option ℕ := qrun t d (askQ [])

def pU (t : FT) (y : ℕ) : ℕ :=
  ((List.range 3).filter fun k => match walkD t y (wA k) with
    | none => true
    | some z => qrun t z posQ != some false).length

def c0P (a : ℕ) : ℚ := if a = 5 then 42 else -30

def c1step (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : Option ℚ :=
  match walkD t y (invRev (wA k)) with
  | none => some v
  | some z => if qrun t z tri777Q = some true then some (v - 30 / (pU t z : ℚ)) else some v

/-- Upper bound of `c1` at a dart that is not a corner of a 777 triangle. -/
def c1ub (t : FT) (y : ℕ) : Option ℚ :=
  if qrun t y tri777Q = some false then
    match arQ t y with
    | none => none
    | some a =>
      if qrun t y posQ = some true then (List.range 3).foldlM (c1step t y) (c0P a)
      else some (c0P a)
  else none

def mcntQ : Q ℕ := do
  let a ← askQ (nW 1); let b ← askQ (nW 2)
  pure ((if a = 5 then 1 else 0) + (if b = 5 then 1 else 0))

def c2step (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : Option ℚ := do
  let z ← walkD t y (invRev (nW (k + 1)))
  let a ← arQ t z
  if a = 7 then
    let m ← qrun t z mcntQ
    let u ← c1ub t z
    pure (v + u / (m : ℚ))
  else pure v

/-- Upper bound of `c2` at a dart of a 5-face. -/
def c2ub (t : FT) (y : ℕ) : Option ℚ := do
  let a ← arQ t y
  if a = 5 then
    let v ← c1ub t y
    (List.range 2).foldlM (c2step t y) v
  else none

def avstep (f : FT → ℕ → Option ℚ) (t : FT) (y : ℕ) (v : ℚ) (k : ℕ) : Option ℚ := do
  let z ← walkD t y (invRev (List.replicate (k + 1) .f))
  let u ← f t z
  pure (v + u / 5)

def c3ub (t : FT) (y : ℕ) : Option ℚ := do
  let v ← c2ub t y
  (List.range 4).foldlM (avstep c2ub t y) (v / 5)

/-- `some false` if a known face on the inverse route is not a 5, `some true` if all are 5s. -/
def invFive (t : FT) (y : ℕ) (r : List L3) : Option Bool :=
  (List.range (r.length + 1)).foldlM (fun b j => if b then
      (qrun t y (askQ ((invRev r).take j))).map (· == 5) else some false) true

def guardQ (r : List L3) : Q Bool := do
  if ← isQ [] 5 then
    if ← allFiveQ r then
      let R ← routesQ
      pure (r ∈ R)
    else pure false
  else pure false

def c4step (t : FT) (y : ℕ) (v : ℚ) (r : List L3) : Option ℚ := do
  let ok ← invFive t y r
  if ok then
    let z ← walkD t y (invRev r)
    let g ← qrun t z (guardQ r)
    if g then
      let Rz ← qrun t z routesQ
      let u ← c3ub t z
      pure (v + u / (Rz.length : ℚ))
    else pure v
  else pure v

def c4ub (t : FT) (y : ℕ) : Option ℚ := do
  let R ← qrun t y routesQ
  let gs ← fam.mapM fun r => qrun t y (guardQ r)
  if R ≠ [] ∧ (gs.filter id).length = R.length then fam.foldlM (c4step t y) 0 else none

def c5ub (t : FT) (y : ℕ) : Option ℚ := do
  let v ← c4ub t y
  (List.range 4).foldlM (avstep c4ub t y) (v / 5)


/-! ## Soundness -/

theorem foldlM_bound {α : Type} (f : ℚ → α → Option ℚ) (T : α → ℚ) (l : List α)
    (hf : ∀ a ∈ l, ∀ u u', f u a = some u' → T a + u ≤ u') :
    ∀ (v0 v : ℚ), l.foldlM f v0 = some v → v0 + (l.map T).sum ≤ v := by
  induction l with
  | nil => intro v0 v h; simp only [List.foldlM, pure] at h; cases h; simp
  | cons a l ih =>
    intro v0 v h
    simp only [List.foldlM, bind] at h
    obtain ⟨u, hu, hl⟩ := Option.bind_eq_some_iff.mp h
    have h1 := hf a List.mem_cons_self v0 u hu
    have h2 := ih (fun b hb => hf b (List.mem_cons_of_mem a hb)) u v hl
    simp only [List.map_cons, List.sum_cons]
    linarith

section Sound
variable {D : Type} [Finite D] {G : Hypermap D} {x0 : D} {t : FT} {φ : ℕ → D}

theorem qrun_sound (hp : G.Plain) (h : FInv G x0 t φ) {α : Type} [Inhabited α] {q : Q α} {d : ℕ}
    (hd : d < t.n) {v : α} (hq : qrun t d q = some v) : q.at G (φ d) = v :=
  run_patch h hd q hq

theorem walkD_sound (hp : G.Plain) (h : FInv G x0 t φ) {d : ℕ} (hd : d < t.n) {w : List L3} {z : ℕ}
    (hw : walkD t d w = some z) : permW G w (φ d) = φ z ∧ z < t.n := by
  obtain ⟨h1, h2⟩ := ffind_sound h hd
  obtain ⟨h3, h4⟩ := fwalk_sound h h2 hw
  rw [h1] at h3; exact ⟨h3, h4⟩

theorem walkD_inv (hp : G.Plain) (h : FInv G x0 t φ) {d : ℕ} (hd : d < t.n) {w : List L3} {z : ℕ}
    (hw : walkD t d (invRev w) = some z) : (permWP G w).symm (φ d) = φ z ∧ z < t.n := by
  obtain ⟨h1, h2⟩ := ffind_sound h hd
  obtain ⟨h3, h4⟩ := fwalk_invRev hp h h2 hw
  rw [h1] at h3
  refine ⟨?_, h4⟩
  rw [← h3, ← permWP_apply, Equiv.symm_apply_apply]

theorem askQ_at (w : List L3) (x : D) : (askQ w).at G x = G.arity (permW G w x) := by
  simp [askQ, Q.at, Q.run, OG]

theorem arQ_sound (hp : G.Plain) (h : FInv G x0 t φ) {d a : ℕ} (hd : d < t.n) (ha : arQ t d = some a) :
    G.arity (φ d) = a := by
  have := qrun_sound hp h hd ha
  rwa [askQ_at] at this


theorem sum_range_list (T : ℕ → ℚ) (n : ℕ) : ((List.range n).map T).sum = ∑ k ∈ Finset.range n, T k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem length_filter_mono {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a → q a) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [List.filter_cons]
    by_cases hpa : p a <;> by_cases hqa : q a <;> simp [hpa, hqa] <;> try omega
    exact absurd (h a (List.mem_cons_self) hpa) (by simp [hqa])

theorem τA_nonpos (k : ℕ) (z : D) : τA G k z ≤ 0 := by
  unfold τA; split_ifs
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
  · exact le_refl 0

theorem pcnt_le_pU (hp : G.Plain) (h : FInv G x0 t φ) {zz : ℕ} (hz : zz < t.n) :
    pcnt G (φ zz) ≤ pU t zz := by
  unfold pcnt pU
  apply length_filter_mono
  intro k _ hk
  split
  · rfl
  · rename_i w hw
    obtain ⟨h1, h2⟩ := walkD_sound hp h hz hw
    cases hq : qrun t w posQ with
    | none => simp
    | some b =>
      have := qrun_sound hp h h2 hq
      rw [← h1] at this
      simp only [posD] at hk
      rw [hk] at this
      subst this; simp

theorem c1step_bound (hp : G.Plain) (h : FInv G x0 t φ) {y : ℕ} (hy : y < t.n)
    (hpos : posD G (φ y) = true) (k : ℕ) (hk : k < 3) (u u' : ℚ) (hs : c1step t y u k = some u') :
    τA G k ((permWP G (wA k)).symm (φ y)) + u ≤ u' := by
  unfold c1step at hs
  split at hs
  · cases hs; linarith [τA_nonpos (G := G) k ((permWP G (wA k)).symm (φ y))]
  · rename_i z hz
    obtain ⟨h1, h2⟩ := walkD_inv hp h hy hz
    rw [h1]
    split_ifs at hs with ht
    · cases hs
      have htri := qrun_sound hp h h2 ht
      have hpz : posD G (permW G (wA k) (φ z)) = true := by
        rw [← h1, permW_symm]; exact hpos
      have hle := pcnt_le_pU hp h h2
      have hge : 1 ≤ pcnt G (φ z) := by
        unfold pcnt
        apply List.length_pos_of_mem (a := k)
        rw [List.mem_filter]
        exact ⟨List.mem_range.mpr hk, hpz⟩
      have hτ : τA G k (φ z) = -30 / (pcnt G (φ z) : ℚ) := by
        unfold τA; rw [if_pos ⟨htri, hpz⟩]
      rw [hτ]
      have h1' : (1 : ℚ) ≤ pcnt G (φ z) := by exact_mod_cast hge
      have h2' : (pcnt G (φ z) : ℚ) ≤ pU t z := by exact_mod_cast hle
      have : (30 : ℚ) / pU t z ≤ 30 / pcnt G (φ z) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) h2'
      have e1 : -30 / (pcnt G (φ z) : ℚ) = -(30 / pcnt G (φ z)) := by ring
      rw [e1]; linarith
    · cases hs; linarith [τA_nonpos (G := G) k (φ z)]

theorem c0_eq (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7) {x : D} {a : ℕ} (ha : G.arity x = a) :
    c0 G x = c0P a := by
  subst ha
  rcases h57 x with h5 | h7
  · simp [c0, c0P, dartCharge, h5]
  · simp [c0, c0P, dartCharge, h7]

theorem c1ub_sound (hp : G.Plain) (h : FInv G x0 t φ) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {y : ℕ} (hy : y < t.n) {v : ℚ} (hv : c1ub t y = some v) : c1 G (φ y) ≤ v := by
  unfold c1ub at hv
  by_cases ht : qrun t y tri777Q = some false
  swap
  · rw [if_neg ht] at hv; cases hv
  rw [if_pos ht] at hv
  have htri : tri777D G (φ y) = false := qrun_sound hp h hy ht
  have hout : ∀ k ∈ Finset.range 3, τA G k (φ y) = 0 := by
    intro k _; unfold τA; rw [if_neg]; rintro ⟨h1, -⟩; rw [htri] at h1; exact absurd h1 (by simp)
  unfold c1 stage
  rw [Finset.sum_eq_zero hout, sub_zero]
  rcases ha : arQ t y with _ | a
  · simp only [ha] at hv; cases hv
  · simp only [ha] at hv
    rw [c0_eq h57 (arQ_sound hp h hy ha)]
    by_cases hps : qrun t y posQ = some true
    · rw [if_pos hps] at hv
      have hpos : posD G (φ y) = true := qrun_sound hp h hy hps
      have := foldlM_bound (fun u k => c1step t y u k)
        (fun k => τA G k ((permWP G (wA k)).symm (φ y))) (List.range 3)
        (fun k hk u u' hs => c1step_bound hp h hy hpos k (List.mem_range.mp hk) u u' hs) (c0P a) v hv
      rw [sum_range_list] at this
      exact this
    · rw [if_neg hps] at hv
      cases hv
      have : ∑ k ∈ Finset.range 3, τA G k ((permWP G (wA k)).symm (φ y)) ≤ 0 :=
        Finset.sum_nonpos fun k _ => τA_nonpos k _
      linarith

theorem mcntQ_at (x : D) : mcntQ.at G x = mcnt G x := by
  unfold mcntQ mcnt
  simp only [bind, pure]
  rw [Q.at_bind, askQ_at, Q.at_bind, askQ_at, Q.at_pure]
  have hr : List.range 2 = [0, 1] := rfl
  rw [hr]
  simp only [List.filter_cons, List.filter_nil, zero_add]
  by_cases h1 : G.arity (permW G (nW 1) x) = 5 <;> by_cases h2 : G.arity (permW G (nW 2) x) = 5 <;>
    simp [h1, h2]

theorem c2step_bound (hp : G.Plain) (h : FInv G x0 t φ) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {y : ℕ} (hy : y < t.n) (hy5 : G.arity (φ y) = 5) (k : ℕ) (u u' : ℚ)
    (hs : c2step t y u k = some u') :
    τB G k ((permWP G (nW (k + 1))).symm (φ y)) + u ≤ u' := by
  unfold c2step at hs
  simp only [bind] at hs
  obtain ⟨z, hz, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨h1, h2⟩ := walkD_inv hp h hy hz
  rw [h1]
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  have har := arQ_sound hp h h2 ha
  have hback : G.arity (permW G (nW (k + 1)) (φ z)) = 5 := by rw [← h1, permW_symm, hy5]
  split_ifs at hs with h7
  · obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨u1, hu1, hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    have hmm : mcnt G (φ z) = m := by rw [← mcntQ_at]; exact qrun_sound hp h h2 hm
    have hc1 := c1ub_sound hp h h57 h2 hu1
    have hτ : τB G k (φ z) = c1 G (φ z) / (m : ℚ) := by
      unfold τB; rw [if_pos ⟨by rw [har, h7], hback⟩, hmm]
    rw [hτ]
    have : c1 G (φ z) / (m : ℚ) ≤ u1 / (m : ℚ) := div_le_div_of_nonneg_right hc1 (Nat.cast_nonneg _)
    linarith
  · cases hs
    have hτ : τB G k (φ z) = 0 := by
      unfold τB; rw [if_neg]; rintro ⟨h7', -⟩; exact h7 (har ▸ h7')
    rw [hτ]; simp

theorem c2ub_sound (hp : G.Plain) (h : FInv G x0 t φ) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {y : ℕ} (hy : y < t.n) {v : ℚ} (hv : c2ub t y = some v) :
    G.arity (φ y) = 5 ∧ c2 G (φ y) ≤ v := by
  unfold c2ub at hv
  simp only [bind] at hv
  obtain ⟨a, ha, hv⟩ := Option.bind_eq_some_iff.mp hv
  have har := arQ_sound hp h hy ha
  split_ifs at hv with h5
  obtain ⟨v1, hv1, hv⟩ := Option.bind_eq_some_iff.mp hv
  have hy5 : G.arity (φ y) = 5 := har.trans h5
  refine ⟨hy5, ?_⟩
  have hout : ∀ k ∈ Finset.range 2, τB G k (φ y) = 0 := by
    intro k _; unfold τB; rw [if_neg]; rintro ⟨h7, -⟩; rw [hy5] at h7; exact absurd h7 (by norm_num)
  unfold c2 stage
  rw [Finset.sum_eq_zero hout, sub_zero]
  have := foldlM_bound (fun u k => c2step t y u k)
    (fun k => τB G k ((permWP G (nW (k + 1))).symm (φ y))) (List.range 2)
    (fun k _ u u' hs => c2step_bound hp h h57 hy hy5 k u u' hs) v1 v hv
  rw [sum_range_list] at this
  have hc1 := c1ub_sound hp h h57 hy hv1
  linarith

theorem avg_sound (hp : G.Plain) (h : FInv G x0 t φ) (c : D → ℚ) (f : FT → ℕ → Option ℚ)
    (hf : ∀ z u, z < t.n → f t z = some u → c (φ z) ≤ u)
    {y : ℕ} (hy : y < t.n) (hy5 : G.arity (φ y) = 5) {v0 v : ℚ} (hv0 : c (φ y) ≤ v0)
    (hv : (List.range 4).foldlM (avstep f t y) (v0 / 5) = some v) :
    stage G (Finset.range 4) (fun k => List.replicate (k + 1) .f) (τF G c) c (φ y) ≤ v := by
  have hout : ∀ k ∈ Finset.range 4, τF G c k (φ y) = c (φ y) / 5 := by
    intro k _; simp [τF, hy5]
  have := foldlM_bound (fun u k => avstep f t y u k)
    (fun k => τF G c k ((permWP G (List.replicate (k + 1) .f)).symm (φ y))) (List.range 4)
    (fun k _ u u' hs => by
      unfold avstep at hs
      simp only [bind] at hs
      obtain ⟨z, hz, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨u1, hu1, hs⟩ := Option.bind_eq_some_iff.mp hs
      cases hs
      obtain ⟨h1, h2⟩ := walkD_inv hp h hy hz
      rw [h1]
      have h5 : G.arity (φ z) = 5 := by rw [← h1, arity_symm_f, hy5]
      have := hf z u1 h2 hu1
      simp only [τF, h5, if_true]
      linarith) (v0 / 5) v hv
  rw [sum_range_list] at this
  unfold stage
  rw [Finset.sum_congr rfl hout]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith

theorem c3ub_sound (hp : G.Plain) (h : FInv G x0 t φ) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {y : ℕ} (hy : y < t.n) {v : ℚ} (hv : c3ub t y = some v) :
    G.arity (φ y) = 5 ∧ c3 G (φ y) ≤ v := by
  unfold c3ub at hv
  simp only [bind] at hv
  obtain ⟨v1, hv1, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨hy5, hc2⟩ := c2ub_sound hp h h57 hy hv1
  exact ⟨hy5, avg_sound hp h (c2 G) c2ub (fun z u hz hu => (c2ub_sound hp h h57 hz hu).2) hy hy5 hc2 hv⟩

theorem permW_invRev_cancel (hp : G.Plain) (s : List L3) (w : D) :
    permW G (invRev s) (permW G s w) = w := by
  induction s generalizing w with
  | nil => rfl
  | cons a s ih =>
    have : invRev (a :: s) = invRev s ++ [a.inv] := by simp [invRev]
    rw [this, permW_append]
    simp only [permW]
    rw [ih, perm3_inv G hp]

theorem permW_take_invRev (hp : G.Plain) (r : List L3) (z : D) (j : ℕ) :
    permW G ((invRev r).take j) (permW G r z) = permW G (r.take (r.length - j)) z := by
  have h1 : (invRev r).take j = invRev (r.drop (r.length - j)) := by
    simp [invRev, ← List.map_take, List.take_reverse]
  have h2 : permW G r z = permW G (r.drop (r.length - j)) (permW G (r.take (r.length - j)) z) := by
    rw [← permW_append, List.take_append_drop]
  rw [h2, h1, permW_invRev_cancel hp]

theorem guardQ_at (r : List L3) (x : D) :
    (guardQ r).at G x = true ↔ G.arity x = 5 ∧ allFiveD G r x = true ∧ r ∈ routesD G x := by
  unfold guardQ
  simp only [bind, pure]
  rw [Q.at_bind, isQ_at]
  by_cases h5 : G.arity (permW G [] x) = 5
  · have h5' : G.arity x = 5 := h5
    simp only [h5, beq_self_eq_true, if_true]
    rw [Q.at_bind]
    cases ha : (allFiveQ r).at G x
    · simp only [Bool.false_eq_true, if_false, Q.at_pure]
      simp [allFiveD, ha]
    · simp only [if_true]
      rw [Q.at_bind, Q.at_pure]
      simp [allFiveD, ha, routesD, h5']
  · have h5' : ¬ G.arity x = 5 := h5
    have : (G.arity (permW G [] x) == 5) = false := by simpa using h5
    rw [this]
    simp [Q.at_pure, h5']

theorem τC_eq (r : List L3) (x : D) :
    τC G r x = if (guardQ r).at G x = true then c3 G x / ((routesD G x).length : ℚ) else 0 := by
  unfold τC
  by_cases hg : (guardQ r).at G x = true
  · rw [if_pos hg, if_pos ((guardQ_at r x).mp hg)]
  · rw [if_neg hg, if_neg (fun h' => hg ((guardQ_at r x).mpr h'))]

theorem invFive_false_aux (t : FT) (y : ℕ) (r : List L3) (l : List ℕ) (b0 : Bool)
    (h : l.foldlM (fun b j => if b then
      (qrun t y (askQ ((invRev r).take j))).map (· == 5) else some false) b0 = some false) :
    b0 = false ∨ ∃ j ∈ l, ∃ a, qrun t y (askQ ((invRev r).take j)) = some a ∧ a ≠ 5 := by
  induction l generalizing b0 with
  | nil => simp only [List.foldlM, pure] at h; cases h; left; rfl
  | cons j l ih =>
    simp only [List.foldlM, bind] at h
    obtain ⟨b1, hb1, hl⟩ := Option.bind_eq_some_iff.mp h
    rcases ih b1 hl with rfl | ⟨k, hk, hk'⟩
    · cases b0
      · left; rfl
      · right
        simp only [if_true] at hb1
        obtain ⟨a, ha, hab⟩ := Option.map_eq_some_iff.mp hb1
        exact ⟨j, List.mem_cons_self, a, ha, by simpa using hab⟩
    · right; exact ⟨k, List.mem_cons_of_mem _ hk, hk'⟩

theorem allFiveD_prefix {r : List L3} {z : D} (h : allFiveD G r z = true) {k : ℕ} (hk : k ≤ r.length) :
    G.arity (permW G (r.take k) z) = 5 := by
  have := (allQ_at G _ _ z).mp h k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [isQ_at] at this
  simpa using this

theorem c4step_bound (hp : G.Plain) (h : FInv G x0 t φ) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {y : ℕ} (hy : y < t.n) (r : List L3) (u u' : ℚ) (hs : c4step t y u r = some u') :
    τC G r ((permWP G r).symm (φ y)) + u ≤ u' := by
  unfold c4step at hs
  simp only [bind] at hs
  obtain ⟨ok, hok, hs⟩ := Option.bind_eq_some_iff.mp hs
  cases ok
  · simp only [Bool.false_eq_true, if_false, pure] at hs
    cases hs
    have hz : τC G r ((permWP G r).symm (φ y)) = 0 := by
      rw [τC_eq, if_neg]
      intro hg
      obtain ⟨-, hall, -⟩ := (guardQ_at r _).mp hg
      rcases invFive_false_aux t y r _ true hok with h' | ⟨j, hj, a, ha, ha5⟩
      · exact absurd h' (by simp)
      · have hj' : j ≤ r.length := Nat.le_of_lt_succ (List.mem_range.mp hj)
        have e1 := qrun_sound hp h hy ha
        rw [askQ_at] at e1
        have e2 := allFiveD_prefix hall (k := r.length - j) (Nat.sub_le _ _)
        rw [← permW_take_invRev hp, permW_symm] at e2
        exact ha5 (e1 ▸ e2)
    rw [hz]; simp
  · simp only [if_true] at hs
    obtain ⟨z, hz, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨h1, h2⟩ := walkD_inv hp h hy hz
    rw [h1]
    obtain ⟨g, hg, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hg' := qrun_sound hp h h2 hg
    cases g
    · simp only [Bool.false_eq_true, if_false, pure] at hs
      cases hs
      rw [τC_eq, if_neg (by rw [hg']; simp)]; simp
    · simp only [if_true] at hs
      obtain ⟨Rz, hRz, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨u1, hu1, hs⟩ := Option.bind_eq_some_iff.mp hs
      cases hs
      have hR : routesD G (φ z) = Rz := qrun_sound hp h h2 hRz
      have hc3 := (c3ub_sound hp h h57 h2 hu1).2
      rw [τC_eq, if_pos hg', hR]
      have : c3 G (φ z) / (Rz.length : ℚ) ≤ u1 / (Rz.length : ℚ) :=
        div_le_div_of_nonneg_right hc3 (Nat.cast_nonneg _)
      linarith

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α) (gs : List β), l.mapM f = some gs → (∀ a ∈ l, ∀ v, f a = some v → v = g a) →
      gs = l.map g := by
  intro l
  induction l with
  | nil => intro gs h _; simp only [List.mapM_nil, pure] at h; cases h; rfl
  | cons a l ih =>
    intro gs h hf
    simp only [List.mapM_cons, bind, pure] at h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, hvs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [hf a List.mem_cons_self v hv, ih vs hvs (fun b hb => hf b (List.mem_cons_of_mem a hb))]
    rfl

theorem fam_nodup : fam.Nodup := by decide

theorem c4ub_sound (hp : G.Plain) (h : FInv G x0 t φ) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {y : ℕ} (hy : y < t.n) {v : ℚ} (hv : c4ub t y = some v) : c4 G (φ y) ≤ v := by
  unfold c4ub at hv
  simp only [bind] at hv
  obtain ⟨R, hR, hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨gs, hgs, hv⟩ := Option.bind_eq_some_iff.mp hv
  split_ifs at hv with hc
  have hR' : routesD G (φ y) = R := qrun_sound hp h hy hR
  have hgs' := mapM_some _ (fun r => (guardQ r).at G (φ y)) fam gs hgs
    (fun r _ w hw => (qrun_sound hp h hy hw).symm)
  set g := fun r => (guardQ r).at G (φ y)
  have hout : ∑ r ∈ fam.toFinset, τC G r (φ y) = c3 G (φ y) := by
    rw [List.sum_toFinset _ fam_nodup]
    simp only [τC_eq, hR']
    have hcnt : (fam.filter g).length = R.length := by
      rw [← hc.2, hgs', List.filter_map]; simp [Function.comp_def, g]
    have key : ∀ l : List (List L3), (l.map fun r => if (guardQ r).at G (φ y) = true then
        c3 G (φ y) / (R.length : ℚ) else 0).sum = (l.filter g).length * (c3 G (φ y) / R.length) := by
      intro l; induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
        by_cases ha : (guardQ a).at G (φ y) = true
        · simp [ha, g]; ring
        · simp [ha, g]
    rw [key, hcnt]
    have : (R.length : ℚ) ≠ 0 := by
      have : R.length ≠ 0 := fun h0 => hc.1 (List.length_eq_zero_iff.mp h0)
      exact_mod_cast this
    rw [mul_div_cancel₀ _ this]
  unfold c4 stage
  rw [hout, sub_self, zero_add, List.sum_toFinset _ fam_nodup]
  have := foldlM_bound (fun u r => c4step t y u r) (fun r => τC G r ((permWP G (id r)).symm (φ y)))
    fam (fun r _ u u' hs => c4step_bound hp h h57 hy r u u' hs) 0 v hv
  simpa using this

theorem c5ub_sound (hp : G.Plain) (h : FInv G x0 t φ) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7)
    {y : ℕ} (hy : y < t.n) (hy5 : G.arity (φ y) = 5) {v : ℚ} (hv : c5ub t y = some v) :
    c5 G (φ y) ≤ v := by
  unfold c5ub at hv
  simp only [bind] at hv
  obtain ⟨v1, hv1, hv⟩ := Option.bind_eq_some_iff.mp hv
  exact avg_sound hp h (c4 G) c4ub (fun z u hz hu => c4ub_sound hp h h57 hz hu) hy hy5
    (c4ub_sound hp h h57 hy hv1) hv

end Sound

section
variable {D : Type} [Finite D] {G : Hypermap D}

/-- The patch answers the quiz exactly as it records. -/
def fitP (t : FT) (d : ℕ) (mir : Bool) (qz : Quiz) : Bool :=
  (qzwords (nodeW mir) (edgeW mir) [] qz).map (OP t d) == qz.flat.map some


theorem fitP_sound (hp : G.Plain) {x0 : D} {t : FT} {φ : ℕ → D} (h : FInv G x0 t φ) {d : ℕ}
    (hd : d < t.n) (mir : Bool) (qz : Quiz) (hf : fitP t d mir qz = true) :
    (if mir then G.mirror else G).Fitqz (φ d) qz := by
  set H := if mir then G.mirror else G
  have hN : ∀ y, H.node y = permW G (nodeW mir) y := by
    intro y; cases mir
    · simp [H, nodeW, permW, perm3, node_eq G hp]
    · exact node_mirror_word hp y
  have hE : ∀ y, H.edge y = permW G (edgeW mir) y := by
    intro y; cases mir
    · simp [H, edgeW, permW, perm3]
    · exact edge_mirror_word hp y
  have har : ∀ y, H.arity y = G.arity y := by
    intro y; cases mir
    · rfl
    · exact G.arity_mirror y
  unfold Hypermap.Fitqz Hypermap.walkqz
  have h1 := walkq_words H _ _ hN hE (φ d) qz.fst []
  have h2 := walkq_words H _ _ hN hE (φ d) qz.snd (edgeW mir)
  simp only [permW] at h1
  rw [← hE] at h2
  rw [h1, h2, ← List.map_append, List.map_map]
  have hf' := beq_iff_eq.mp hf
  unfold qzwords at hf'
  have key : ∀ (ws : List (List L3)) (l : List ℕ), ws.map (OP t d) = l.map some →
      l = ws.map (H.arity ∘ fun w => permW G w (φ d)) := by
    intro ws
    induction ws with
    | nil => intro l hl; cases l <;> simp_all
    | cons w ws ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a l =>
        simp only [List.map_cons, List.cons.injEq] at hl
        have := OP_sound h hd w a hl.1
        simp only [OG, Option.some.injEq] at this
        simp only [List.map_cons, Function.comp_apply, har, this, ih l hl.2]
  exact key _ _ hf'

end

/-- **A configuration fit on a sound patch of a minimal counter-example is impossible.** -/
theorem fitP_false {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample)
    {x0 : D} {t : FT} {φ : ℕ → D} (h : FInv G x0 t φ) {d : ℕ} (hd : d < t.n) {i : ℕ} (hi : i < 19)
    (mir : Bool) (hf : fitP t d mir (quizAt i) = true) : False := by
  have := fitP_sound hmin.plain h hd mir _ hf
  cases mir
  · exact (not_fitqz_quizAt hmin hi _).1 this
  · exact (not_fitqz_quizAt hmin hi _).2 this

end FourColor.WinnMayer.Heesch.Dis.F
