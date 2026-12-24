module

public import Fam.Contract

@[expose] public section

/-!
# Faces of a configuration stay apart in a minimal counterexample

`o` is an occurrence of the configuration `C` in a minimal counterexample `G`. Two faces `a` and `b` of `C` that are joined by
a chain of at most four kernel faces have different images, if they are different faces of `C`. For a chain of four one
exception must be ruled out: a pentagon of `C` that touches `a`, all four, and `b`.
-/

namespace FCT.Map

open Equiv Function FCT.Dred

/-- Darts with one face label are joined by steps along the face. -/
def _root_.FCT.Dred.Conf.Conn (C : Conf) : Prop := ∀ y < C.m, ∀ z < C.m, C.face y = C.face z →
  Relation.EqvGen (fun a b => a < C.m ∧ C.inner a = true ∧ b = C.fC a) y z

/-- The kernel face of `p` shares the edge at `p` with the face of `a`. -/
def _root_.FCT.Dred.Conf.Lk (C : Conf) (p a : ℕ) : Prop := p < C.m ∧ C.k ≤ C.face p ∧ a < C.m ∧ C.face (C.eC p) = C.face a

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D} {C : Conf} (hG : Good G) (S : C.Spec) (hC : C.Conn) (o : Occ C G)
include hG S o

theorem f_occ {y : ℕ} (hy : y < C.m) (h : C.inner y = true) : G.f (o.φ y) = o.φ (C.fC y) := f_phi hG.hp S o hy h

omit hG S in
theorem e_occ (S : C.Spec) {p : ℕ} (hp : p < C.m) (hk : C.k ≤ C.face p) : G.e (o.φ p) = o.φ (C.eC p) := o.he _ hp (kernel_inner S hp hk)

/-- A dart of `G` on the image of a kernel face is the image of a dart. -/
theorem seen {p : ℕ} (hp : p < C.m) (hk : C.k ≤ C.face p) {d : D} (h : G.f.SameCycle (o.φ p) d) :
    ∃ y < C.m, C.face y = C.face p ∧ o.φ y = d := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  obtain ⟨y, h1, h2, h3⟩ := kernel_orbit hG.hp S o i hp hk
  exact ⟨y, h1, h2, h3 ▸ hi⟩

/-- The face at one end of an edge between two faces, the first one a kernel face -/
theorem ends {s : ℕ} (hs : s < C.m) (hk : C.k ≤ C.face s) : ∃ z, C.face z = C.face s ∧ C.Lk z (C.nC s) ∧ C.eC z = C.nC s := by
  have h : G.f.SameCycle (o.φ s) (G.e (G.n (o.φ s))) := by
    have := e_sc (G := G) (G.n (o.φ s)); rw [symm_apply_apply] at this; exact this.symm
  obtain ⟨z, hz, h1, h2⟩ := seen hG S o hs hk h
  have hkz : C.k ≤ C.face z := h1 ▸ hk
  have e : C.eC z = C.nC s := by
    refine o.inj _ (S.eC_lt _ hz) _ (S.nC_lt _ hs) ?_
    rw [← e_occ o S hz hkz, h2, ee' hG, o.hn _ hs]
  exact ⟨z, h1, ⟨hz, hkz, S.nC_lt _ hs, by rw [e]⟩, e⟩

/-- The same face seen from the other side of the edge -/
theorem ends' {s : ℕ} (hs : s < C.m) (hk : C.k ≤ C.face s) (hk' : C.k ≤ C.face (C.eC s)) :
    ∃ z, C.face z = C.face (C.eC s) ∧ C.Lk z (C.nC s) := by
  have h : G.f.SameCycle (o.φ (C.eC s)) (G.n.symm (o.φ s)) := by rw [← e_occ o S hs hk]; exact e_sc _
  obtain ⟨z, hz, h1, h2⟩ := seen hG S o (S.eC_lt _ hs) hk' h
  have hkz : C.k ≤ C.face z := h1 ▸ hk'
  have hi := kernel_inner S hz hkz
  have hiz : C.inner (C.eC z) = true := inner_eC S hz hi
  have e : C.fC (C.eC z) = C.nC s := by
    refine o.inj _ (S.ni_lt _ (S.eC_lt _ (S.eC_lt _ hz))) _ (S.nC_lt _ hs) ?_
    change o.φ (C.fC (C.eC z)) = _
    rw [← f_occ hG S o (S.eC_lt _ hz) hiz, ← e_occ o S hz hkz, h2, f_e', ninv2 hG.hc, o.hn _ hs]
  exact ⟨z, h1, hz, hkz, S.nC_lt _ hs, by rw [← e, S.face_f _ (S.eC_lt _ hz) hiz]⟩

include hC in
theorem same {y z : ℕ} (hy : y < C.m) (hz : z < C.m) (h : C.face y = C.face z) : G.f.SameCycle (o.φ y) (o.φ z) := by
  have := hC y hy z hz h
  clear h
  have key : ∀ {u v}, Relation.EqvGen (fun a b => a < C.m ∧ C.inner a = true ∧ b = C.fC a) u v → (u < C.m ↔ v < C.m) := by
    intro u v h
    induction h with
    | rel a b h => obtain ⟨h1, _, rfl⟩ := h; exact ⟨fun _ => S.ni_lt _ (S.eC_lt _ h1), fun _ => h1⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  induction this with
  | rel a b h =>
    obtain ⟨h1, h2, rfl⟩ := h
    rw [← f_occ hG S o h1 h2]; exact sc_f _
  | refl a => exact .refl _ _
  | symm a b _ ih => exact (ih hz hy).symm
  | trans a b c h1 h2 ih1 ih2 => exact (ih1 hy ((key h1).1 hy)).trans (ih2 ((key h1).1 hy) hz)

theorem apart1 {p q : ℕ} (hp : p < C.m) (hkp : C.k ≤ C.face p) (hq : q < C.m) (hkq : C.k ≤ C.face q)
    (h1 : G.f.SameCycle (o.φ p) (o.φ q)) (h2 : G.f.SameCycle (o.φ (C.eC p)) (o.φ (C.eC q))) : p = q :=
  o.inj _ hp _ hq (oneE hG h1 (by rw [e_occ o S hp hkp, e_occ o S hq hkq]; exact h2))

include hC

/-- Across an edge the image of the face changes. -/
theorem across {p a : ℕ} (h : C.Lk p a) {d : D} (hd : G.f.SameCycle (o.φ p) d) : ¬ G.f.SameCycle d (o.φ a) := fun h' => by
  obtain ⟨hp, hk, ha, e⟩ := h
  refine hG.hb (o.φ p) (hd.trans (h'.trans ?_))
  rw [e_occ o S hp hk]
  exact same hG S hC o ha (S.eC_lt _ hp) e.symm

/-- the two darts of a link, in `G` -/
theorem step {p a : ℕ} (h : C.Lk p a) : G.f.SameCycle (G.e (o.φ p)) (o.φ a) := by
  rw [e_occ o S h.1 h.2.1]; exact same hG S hC o (S.eC_lt _ h.1) h.2.2.1 h.2.2.2

omit hC in
/-- A shared edge of the image, seen from the kernel face -/
theorem chord {p : ℕ} (hp : p < C.m) (hk : C.k ≤ C.face p) {d : D} (h : G.f.SameCycle (o.φ p) d) :
    ∃ y, C.face y = C.face p ∧ C.Lk y (C.eC y) ∧ o.φ (C.eC y) = G.e d := by
  obtain ⟨y, hy, h1, rfl⟩ := seen hG S o hp hk h
  have hk' : C.k ≤ C.face y := h1 ▸ hk
  exact ⟨y, h1, ⟨hy, hk', S.eC_lt _ hy, rfl⟩, (e_occ o S hy hk').symm⟩

/-- **One kernel face between** `a` and `b` -/
theorem near2 {p q a b : ℕ} (h1 : C.Lk p a) (h2 : C.Lk q b) (hpq : C.face p = C.face q)
    (h : G.f.SameCycle (o.φ a) (o.φ b)) : C.face a = C.face b := by
  have := apart1 hG S o h1.1 h1.2.1 h2.1 h2.2.1 (same hG S hC o h1.1 h2.1 hpq) (by
    rw [← e_occ o S h1.1 h1.2.1, ← e_occ o S h2.1 h2.2.1]
    exact (step hG S hC o h1).trans (h.trans (step hG S hC o h2).symm))
  rw [← h1.2.2.2, ← h2.2.2.2, this]

omit [Finite D] [DecidableEq D] hG o hC in
/-- The link read from the other side -/
theorem _root_.FCT.Dred.Conf.Lk.back {p a : ℕ} (h : C.Lk p a) (hk : C.k ≤ C.face a) : C.Lk (C.eC p) p :=
  ⟨S.eC_lt _ h.1, h.2.2.2 ▸ hk, h.1, by rw [S.ee _ h.1]⟩

/-- **Two kernel faces between** `a` and `b` -/
theorem near3 {p s q a b : ℕ} (h1 : C.Lk p a) (hs : C.Lk s q) (h2 : C.Lk q b) (hps : C.face s = C.face p)
    (h : G.f.SameCycle (o.φ a) (o.φ b)) : C.face a = C.face b := by
  have st : ∀ {p a}, C.Lk p a → G.f.SameCycle (G.e (o.φ p)) (o.φ a) := fun h => step hG S hC o h
  have hs1 : C.Lk (C.eC s) s := hs.back S h2.2.1
  have sm : ∀ {y z}, y < C.m → z < C.m → C.face y = C.face z → G.f.SameCycle (o.φ y) (o.φ z) := fun h1 h2 h3 => same hG S hC o h1 h2 h3
  have sp := sm hs.1 h1.1 hps
  rcases tri3 (a := G.e (o.φ p)) (x := o.φ s) (b := o.φ q) hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc (by rw [ee' hG]; exact sp.symm)
    (st hs) ((st h2).trans (h.symm.trans (st h1).symm))
    (fun e => across hG S hC o h1 sp.symm (e.symm.trans (st h1))) (across hG S hC o hs (.refl _ _))
    (fun e => across hG S hC o h2 (.refl _ _) (e.trans ((st h1).trans h))) with e | e
  · rw [o.hn _ hs.1] at e
    obtain ⟨z, z1, z2, -⟩ := ends hG S o hs.1 hs.2.1
    obtain ⟨z', z1', z2'⟩ := ends' hG S o hs.1 hs.2.1 hs1.2.1
    have ha := (st h1).symm.trans e
    exact (near2 hG S hC o h1 z2 (hps.symm.trans z1.symm) ha).trans
      (near2 hG S hC o z2' h2 (z1'.trans hs.2.2.2) (ha.symm.trans h))
  · rw [e_occ o S hs.1 hs.2.1, o.hn _ hs1.1] at e
    obtain ⟨z, z1, z2, -⟩ := ends hG S o hs1.1 hs1.2.1
    obtain ⟨z', z1', z2'⟩ := ends' hG S o hs1.1 hs1.2.1 (by rw [S.ee _ hs.1]; exact hs.2.1)
    rw [S.ee _ hs.1] at z1'
    have ha := (st h1).symm.trans e
    exact (near2 hG S hC o h1 z2' (hps.symm.trans z1'.symm) ha).trans
      (near2 hG S hC o z2 h2 (z1.trans hs.2.2.2) (ha.symm.trans h))

/-- **Three kernel faces between** `a` and `b` -/
theorem near4 {p s t q a b : ℕ} (h1 : C.Lk p a) (hs : C.Lk s t) (ht : C.Lk t q) (h2 : C.Lk q b) (hps : C.face s = C.face p)
    (h : G.f.SameCycle (o.φ a) (o.φ b)) : C.face a = C.face b := by
  have st : ∀ {p a}, C.Lk p a → G.f.SameCycle (G.e (o.φ p)) (o.φ a) := fun h => step hG S hC o h
  have n2 := fun {p q a b} => near2 hG S hC o (p := p) (q := q) (a := a) (b := b)
  have n3 := fun {p s q a b} => near3 hG S hC o (p := p) (s := s) (q := q) (a := a) (b := b)
  have sm : ∀ {y z}, y < C.m → z < C.m → C.face y = C.face z → G.f.SameCycle (o.φ y) (o.φ z) := fun h1 h2 h3 => same hG S hC o h1 h2 h3
  have hs1 := hs.back S ht.2.1
  have ht1 := ht.back S h2.2.1
  have sp := sm hs.1 h1.1 hps
  by_cases d02 : G.f.SameCycle (o.φ a) (o.φ t)
  · have e := n2 h1 hs hps.symm d02
    exact e.trans (n2 ht1 h2 ht.2.2.2 (d02.symm.trans h))
  by_cases d13 : G.f.SameCycle (o.φ s) (o.φ q)
  · have e := n2 hs1 ht hs.2.2.2 d13
    exact n2 h1 h2 (hps.symm.trans e) h
  let xs : ℕ → D | 0 => G.e (o.φ p) | 1 => o.φ s | 2 => o.φ t | _ => o.φ q
  have d01 : ¬ G.f.SameCycle (G.e (o.φ p)) (o.φ s) := fun e => across hG S hC o h1 sp.symm (e.symm.trans (st h1))
  have d12 := across hG S hC o hs (.refl _ _)
  have d23 := across hG S hC o ht (.refl _ _)
  have d30 : ¬ G.f.SameCycle (o.φ q) (G.e (o.φ p)) := fun e => across hG S hC o h2 (.refl _ _) (e.trans ((st h1).trans h))
  have d02' : ¬ G.f.SameCycle (G.e (o.φ p)) (o.φ t) := fun e => d02 ((st h1).symm.trans e)
  have hF : ∀ i j, i < 4 → j < 4 → G.f.SameCycle (xs i) (xs j) → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> first
      | rfl
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
  have hR : ∀ i, i < 4 → G.f.SameCycle (G.e (xs i)) (xs ((i + 1) % 4)) := by
    intro i hi
    interval_cases i
    · change G.f.SameCycle (G.e (G.e _)) _; rw [ee' hG]; exact sp.symm
    · exact st hs
    · exact st ht
    · exact (st h2).trans (h.symm.trans (st h1).symm)
  rcases quad4 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc hF hR with ⟨d, a1, b1⟩ | ⟨d, a1, b1⟩
  · obtain ⟨y, y1, y2, y3⟩ := chord hG S o hs.2.2.1 ht.2.1 b1
    rw [ee' hG] at y3
    have ha : G.f.SameCycle (o.φ a) (o.φ (C.eC y)) := by rw [y3]; exact (st h1).symm.trans a1
    have hsy : C.Lk s y := ⟨hs.1, hs.2.1, y2.1, hs.2.2.2.trans y1.symm⟩
    exact (n3 h1 hsy y2 hps ha).trans (n3 y2 ht h2 y1.symm (ha.symm.trans h))
  · obtain ⟨y, y1, y2, y3⟩ := chord hG S o hs.1 hs.2.1 a1
    have e : C.face (C.eC y) = C.face q := n3 y2 hs ht y1.symm (by rw [y3]; exact b1.symm)
    exact n3 h1 ⟨y2.1, y2.2.1, h2.1, e⟩ h2 (y1.trans hps) h

/-- **Four kernel faces between** `a` and `b`: the exception is a pentagon inside the ring. -/
theorem near5 {p s t r q a b : ℕ} (h1 : C.Lk p a) (hs : C.Lk s t) (ht : C.Lk t r) (hr : C.Lk r q) (h2 : C.Lk q b)
    (hps : C.face s = C.face p)
    (hx : ¬ (C.fC (C.nC s) = C.nC (C.eC p) ∧ C.fC (C.nC t) = C.nC s ∧ C.fC (C.nC r) = C.nC t ∧ C.fC (C.nC q) = C.nC r))
    (hy : ¬ (C.fC (C.nC p) = C.nC (C.eC s) ∧ C.fC (C.nC (C.eC s)) = C.nC (C.eC t) ∧ C.fC (C.nC (C.eC t)) = C.nC (C.eC r) ∧
      C.fC (C.nC (C.eC r)) = C.nC (C.eC q)))
    (h : G.f.SameCycle (o.φ a) (o.φ b)) : C.face a = C.face b := by
  have st : ∀ {p a}, C.Lk p a → G.f.SameCycle (G.e (o.φ p)) (o.φ a) := fun h => step hG S hC o h
  have n2 := fun {p q a b} => near2 hG S hC o (p := p) (q := q) (a := a) (b := b)
  have n3 := fun {p s q a b} => near3 hG S hC o (p := p) (s := s) (q := q) (a := a) (b := b)
  have n4 := fun {p s t q a b} => near4 hG S hC o (p := p) (s := s) (t := t) (q := q) (a := a) (b := b)
  have sm : ∀ {y z}, y < C.m → z < C.m → C.face y = C.face z → G.f.SameCycle (o.φ y) (o.φ z) := fun h1 h2 h3 => same hG S hC o h1 h2 h3
  have hs1 := hs.back S ht.2.1
  have ht1 := ht.back S hr.2.1
  have hr1 := hr.back S h2.2.1
  have sp := sm hs.1 h1.1 hps
  by_cases d02 : G.f.SameCycle (o.φ a) (o.φ t)
  · exact (n2 h1 hs hps.symm d02).trans (n3 ht1 hr h2 ht.2.2.2.symm (d02.symm.trans h))
  by_cases d03 : G.f.SameCycle (o.φ a) (o.φ r)
  · exact (n3 h1 hs ht hps d03).trans (n2 hr1 h2 hr.2.2.2 (d03.symm.trans h))
  by_cases d13 : G.f.SameCycle (o.φ s) (o.φ r)
  · exact n3 h1 hr h2 ((n2 hs1 ht hs.2.2.2 d13).symm.trans hps) h
  by_cases d14 : G.f.SameCycle (o.φ s) (o.φ q)
  · exact n2 h1 h2 (hps.symm.trans (n3 hs1 ht hr hs.2.2.2.symm d14)) h
  by_cases d24 : G.f.SameCycle (o.φ t) (o.φ q)
  · exact n3 h1 ⟨hs.1, hs.2.1, h2.1, hs.2.2.2.trans (n2 ht1 hr ht.2.2.2 d24)⟩ h2 hps h
  let xs : ℕ → D | 0 => G.e (o.φ p) | 1 => o.φ s | 2 => o.φ t | 3 => o.φ r | _ => o.φ q
  have d01 : ¬ G.f.SameCycle (G.e (o.φ p)) (o.φ s) := fun e => across hG S hC o h1 sp.symm (e.symm.trans (st h1))
  have d12 := across hG S hC o hs (.refl _ _)
  have d23 := across hG S hC o ht (.refl _ _)
  have d34 := across hG S hC o hr (.refl _ _)
  have d40 : ¬ G.f.SameCycle (o.φ q) (G.e (o.φ p)) := fun e => across hG S hC o h2 (.refl _ _) (e.trans ((st h1).trans h))
  have d02' : ¬ G.f.SameCycle (G.e (o.φ p)) (o.φ t) := fun e => d02 ((st h1).symm.trans e)
  have d03' : ¬ G.f.SameCycle (G.e (o.φ p)) (o.φ r) := fun e => d03 ((st h1).symm.trans e)
  have hF : ∀ i j, i < 5 → j < 5 → G.f.SameCycle (xs i) (xs j) → i = j := by
    intro i j hi hj h
    interval_cases i <;> interval_cases j <;> first
      | rfl
      | exact absurd h (by assumption)
      | exact absurd h.symm (by assumption)
  have hR : ∀ i, i < 5 → G.f.SameCycle (G.e (xs i)) (xs ((i + 1) % 5)) := by
    intro i hi
    interval_cases i
    · change G.f.SameCycle (G.e (G.e _)) _; rw [ee' hG]; exact sp.symm
    · exact st hs
    · exact st ht
    · exact st hr
    · exact (st h2).trans (h.symm.trans (st h1).symm)
  -- the darts beside the ring are images of darts of `C`
  have fn : ∀ {s x}, C.Lk s x → G.f (G.n (o.φ s)) = o.φ (C.fC (C.nC s)) := fun {s x} hs => by
    obtain ⟨z, -, z2, z3⟩ := ends hG S o hs.1 hs.2.1
    rw [o.hn _ hs.1, f_occ hG S o (S.nC_lt _ hs.1)]
    rw [← z3]; exact inner_eC S z2.1 (kernel_inner S z2.1 z2.2.1)
  have en : ∀ {s x}, C.Lk s x → G.e (o.φ s) = o.φ (C.eC s) := fun hs => e_occ o S hs.1 hs.2.1
  have ij : ∀ {y z}, y < C.m → z < C.m → o.φ (C.fC (C.nC y)) = o.φ (C.nC z) → C.fC (C.nC y) = C.nC z := fun hy hz e =>
    o.inj _ (S.ni_lt _ (S.eC_lt _ (S.nC_lt _ hy))) _ (S.nC_lt _ hz) e
  rcases five_ring hG hF hR with (⟨d, a1, b1⟩ | ⟨d, a1, b1⟩ | ⟨d, a1, b1⟩ | ⟨d, a1, b1⟩ | ⟨d, a1, b1⟩) | e | e
  · obtain ⟨y, y1, y2, y3⟩ := chord hG S o ht.1 ht.2.1 b1
    rw [ee' hG] at y3
    have ha : G.f.SameCycle (o.φ a) (o.φ (C.eC y)) := by rw [y3]; exact (st h1).symm.trans a1
    exact (n3 h1 ⟨hs.1, hs.2.1, y2.1, hs.2.2.2.trans y1.symm⟩ y2 hps ha).trans (n4 y2 ht hr h2 y1.symm (ha.symm.trans h))
  · obtain ⟨y, y1, y2, y3⟩ := chord hG S o hr.1 hr.2.1 b1
    rw [ee' hG] at y3
    have ha : G.f.SameCycle (o.φ a) (o.φ (C.eC y)) := by rw [y3]; exact (st h1).symm.trans a1
    exact (n4 h1 hs ⟨ht.1, ht.2.1, y2.1, ht.2.2.2.trans y1.symm⟩ y2 hps ha).trans (n3 y2 hr h2 y1.symm (ha.symm.trans h))
  · obtain ⟨y, y1, y2, y3⟩ := chord hG S o hs.1 hs.2.1 a1
    have e : C.face (C.eC y) = C.face r := n3 y2 hs ht y1.symm (by rw [y3]; exact b1.symm)
    exact n4 h1 ⟨y2.1, y2.2.1, hr.1, e⟩ hr h2 (y1.trans hps) h
  · obtain ⟨y, y1, y2, y3⟩ := chord hG S o hs.1 hs.2.1 a1
    have e : C.face (C.eC y) = C.face q := n4 y2 hs ht hr y1.symm (by rw [y3]; exact b1.symm)
    exact n3 h1 ⟨y2.1, y2.2.1, h2.1, e⟩ h2 (y1.trans hps) h
  · obtain ⟨y, y1, y2, y3⟩ := chord hG S o ht.1 ht.2.1 a1
    have e : C.face (C.eC y) = C.face q := n3 y2 ht hr y1.symm (by rw [y3]; exact b1.symm)
    exact n4 h1 ⟨hs.1, hs.2.1, y2.1, hs.2.2.2.trans y1.symm⟩ ⟨y2.1, y2.2.1, h2.1, e⟩ h2 hps h
  · refine absurd ⟨?_, ?_, ?_, ?_⟩ hx
    · have := e 0 (by omega); change G.f (G.n (o.φ s)) = G.n (G.e (o.φ p)) at this
      rw [fn hs, en h1, o.hn _ (S.eC_lt _ h1.1)] at this; exact ij hs.1 (S.eC_lt _ h1.1) this
    · have := e 1 (by omega); change G.f (G.n (o.φ t)) = G.n (o.φ s) at this
      rw [fn ht, o.hn _ hs.1] at this; exact ij ht.1 hs.1 this
    · have := e 2 (by omega); change G.f (G.n (o.φ r)) = G.n (o.φ t) at this
      rw [fn hr, o.hn _ ht.1] at this; exact ij hr.1 ht.1 this
    · have := e 3 (by omega); change G.f (G.n (o.φ q)) = G.n (o.φ r) at this
      rw [fn h2, o.hn _ hr.1] at this; exact ij h2.1 hr.1 this
  · refine absurd ⟨?_, ?_, ?_, ?_⟩ hy
    · have := e 0 (by omega); change G.f (G.n (G.e (G.e (o.φ p)))) = G.n (G.e (o.φ s)) at this
      rw [ee' hG, fn h1, en hs, o.hn _ hs1.1] at this; exact ij h1.1 hs1.1 this
    · have := e 1 (by omega); change G.f (G.n (G.e (o.φ s))) = G.n (G.e (o.φ t)) at this
      rw [en hs, fn hs1, en ht, o.hn _ ht1.1] at this; exact ij hs1.1 ht1.1 this
    · have := e 2 (by omega); change G.f (G.n (G.e (o.φ t))) = G.n (G.e (o.φ r)) at this
      rw [en ht, fn ht1, en hr, o.hn _ hr1.1] at this; exact ij ht1.1 hr1.1 this
    · have := e 3 (by omega); change G.f (G.n (G.e (o.φ r))) = G.n (G.e (o.φ q)) at this
      rw [en hr, fn hr1, en h2, o.hn _ (S.eC_lt _ h2.1)] at this; exact ij hr1.1 (S.eC_lt _ h2.1) this

end FCT.Map
