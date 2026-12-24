module

public import RP.Pillow

@[expose] public section

/-!
# Coloring a labeled grid

`grid_coloring`: label the pixels of a `W × H` grid so that each label class is connected
through side-adjacent pixels. Then (from `FourColorStatement`) the labels can be four-colored
so that side-adjacent pixels with different labels get different colors.

Proof: the pixels are the front faces of the pillow (`RP.pillow`, planar). Greedily pick a
forest of same-label front edges (an edge is taken when its two faces are not yet glued) and
delete it (`RP.delForest`). Faces glued along the forest carry one color; faces of different
labels are never glued, so every edge between different labels has two colors.
-/

namespace RP

open Equiv Function FCT FCT.Map Classical

variable {W H : ℕ}

/-- Two pixels share a side. -/
def SideAdj (p q : Fin W × Fin H) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- A front dart crosses from `p` into a side-adjacent `q`. -/
theorem adj_dart {p q : Fin W × Fin H} (h : SideAdj p q) :
    ∃ k : Fin 4, pe ((false, p.1, p.2, k) : Dart W H) = (false, q.1, q.2, k + 2) := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  have hpx := px.2; have hpy := py.2; have hqx := qx.2; have hqy := qy.2
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> simp only at h1 h2 <;> subst h1
  · refine ⟨2, ?_⟩
    have : py.val + 1 < H := by omega
    simp [pe, this]; ext; simp; omega
  · refine ⟨0, ?_⟩
    have : 0 < py.val := by omega
    simp [pe, this]; ext; simp; omega
  · refine ⟨1, ?_⟩
    have : px.val + 1 < W := by omega
    simp [pe, this]; ext; simp; omega
  · refine ⟨3, ?_⟩
    have : 0 < px.val := by omega
    simp [pe, this]; ext; simp; omega

theorem sc_iter (m : ℕ) (d : Dart W H) : (pf : Perm (Dart W H)).SameCycle d ((⇑pf)^[m] d) :=
  ⟨m, by rw [zpow_natCast, ← Perm.iterate_eq_pow]⟩

theorem sc_side0 (s : Bool) (x : Fin W) (y : Fin H) (k : Fin 4) :
    (pf : Perm (Dart W H)).SameCycle (s, x, y, k) (s, x, y, 0) := by
  fin_cases k <;> cases s
  · exact Perm.SameCycle.refl _ _
  · exact Perm.SameCycle.refl _ _
  · simpa [pf_apply] using sc_iter 3 (false, x, y, 1)
  · simpa [pf_apply] using sc_iter 1 (true, x, y, 1)
  · simpa [pf_apply] using sc_iter 2 (false, x, y, 2)
  · simpa [pf_apply] using sc_iter 2 (true, x, y, 2)
  · simpa [pf_apply] using sc_iter 1 (false, x, y, 3)
  · simpa [pf_apply] using sc_iter 3 (true, x, y, 3)

theorem sc_sides (s : Bool) (x : Fin W) (y : Fin H) (k j : Fin 4) :
    (pf : Perm (Dart W H)).SameCycle (s, x, y, k) (s, x, y, j) :=
  (sc_side0 s x y k).trans (sc_side0 s x y j).symm

/-! ### Greedy forest -/

section Greedy

variable {D : Type} [Finite D] [DecidableEq D] (G : Map D)

/-- Take an edge when its two faces are not glued yet. -/
noncomputable def greedy : (D → Prop) → List D → List D
  | _, [] => []
  | S, y :: C => if MRel G S y (G.e y) then greedy S C else y :: greedy (fun z => z = y ∨ S z) C

theorem keptS_of_not_mrel (hp : G.Plain) {S : D → Prop} {y : D} (h : ¬ MRel G S y (G.e y)) :
    KeptS G S y := by
  intro t ht
  refine ⟨fun e => h ?_, fun e => h ?_⟩
  · subst e; exact Relation.EqvGen.rel _ _ (Or.inr ⟨ht, rfl⟩)
  · subst e; rw [(hp t).1]
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨ht, rfl⟩))

theorem greedy_vdF (hp : G.Plain) : ∀ (C : List D) (S : D → Prop),
    (∀ y ∈ C, ¬ G.n.SameCycle y (G.e y)) → VdF G S (greedy G S C)
  | [], _, _ => trivial
  | y :: C, S, hC => by
    unfold greedy
    split_ifs with hm
    · exact greedy_vdF hp C S (fun z hz => hC z (by simp [hz]))
    · exact ⟨keptS_of_not_mrel G hp hm, hm, hC y (by simp),
        greedy_vdF hp C _ (fun z hz => hC z (by simp [hz]))⟩

theorem greedy_sub : ∀ (C : List D) (S : D → Prop), ∀ z ∈ greedy G S C, z ∈ C
  | [], _, z, hz => by simp [greedy] at hz
  | y :: C, S, z, hz => by
    unfold greedy at hz
    split_ifs at hz with hm
    · exact List.mem_cons_of_mem _ (greedy_sub C S z hz)
    · rcases List.mem_cons.1 hz with rfl | hz
      · simp
      · exact List.mem_cons_of_mem _ (greedy_sub C _ z hz)

theorem greedy_glue : ∀ (C : List D) (S : D → Prop), ∀ y ∈ C,
    MRel G (fun z => S z ∨ z ∈ greedy G S C) y (G.e y)
  | [], _, y, hy => by simp at hy
  | y :: C, S, z, hz => by
    unfold greedy
    split_ifs with hm
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact mrel_mono (fun t ht => Or.inl ht) hm
      · exact greedy_glue C S z hz
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨Or.inr (List.mem_cons_self), rfl⟩)
      · refine mrel_mono (fun t (ht : ((t = y ∨ S t) ∨ t ∈ greedy G (fun z => z = y ∨ S z) C)) => ?_)
          (greedy_glue C (fun z => z = y ∨ S z) z hz)
        rcases ht with (rfl | ht) | ht
        · exact Or.inr List.mem_cons_self
        · exact Or.inl ht
        · exact Or.inr (List.mem_cons_of_mem _ ht)

end Greedy

/-! ### The grid lemma -/

/-- **Coloring a labeled grid.** If each label class of the pixels is connected through
side-adjacent pixels, the labels can be four-colored with side-adjacent pixels of different
labels getting different colors. -/
theorem grid_coloring (h4 : FourColorStatement) (hW : 0 < W) (hH : 0 < H) {ι : Type}
    (ℓ : Fin W × Fin H → ι)
    (hconn : ∀ p q, ℓ p = ℓ q → Relation.ReflTransGen (fun a b => SideAdj a b ∧ ℓ a = ℓ b) p q) :
    ∃ c : ι → Fin 4, ∀ p q, SideAdj p q → ℓ p ≠ ℓ q → c (ℓ p) ≠ c (ℓ q) := by
  set G := pillow W H with hG
  have hp : G.Plain := pillow_plain
  -- class of a dart: the label on the front, the pixel itself on the back
  let cls : Dart W H → ι ⊕ (Fin W × Fin H) := fun d =>
    if d.1 = false then .inl (ℓ (d.2.1, d.2.2.1)) else .inr (d.2.1, d.2.2.1)
  have cls_f : ∀ d, cls (pf d) = cls d := fun d => rfl
  let Cand : List (Dart W H) :=
    (Finset.univ.filter (fun d : Dart W H => d.1 = false ∧ (pe d).1 = false ∧ cls d = cls (pe d))).toList
  have memC : ∀ d, d ∈ Cand ↔ (d.1 = false ∧ (pe d).1 = false ∧ cls d = cls (pe d)) := by
    intro d; simp [Cand]
  -- no candidate is a loop: its two ends are different grid points
  have noloop : ∀ y ∈ Cand, ¬ G.n.SameCycle y (G.e y) := by
    intro y hy hn
    have hc : corner y = corner (pe y) :=
      sameCycle_rec G.n (R := fun u w => corner u = corner w) ⟨fun _ => rfl, fun h => h.symm,
        fun h1 h2 => h1.trans h2⟩ (fun z => (corner_n z).symm) hn
    obtain ⟨h1, h2, -⟩ := (memC y).1 hy
    obtain ⟨s, x, yy, k⟩ := y
    simp only at h1; subst h1
    have hx := x.2; have hyy := yy.2
    fin_cases k <;> simp only [pe] at h2 hc ⊢ <;> split_ifs at h2 hc with hh <;>
      simp_all [corner, start] <;> omega
  set L := greedy G (fun _ => False) Cand with hL
  obtain ⟨c, hc1, hc2⟩ := delForest h4 L.length (Dart W H) G L rfl (pillow_planar hW hH) hp
    (greedy_vdF G hp Cand _ noloop)
  have mL : ∀ {u w}, MRel G (· ∈ L) u w ↔ MRel G (fun z => False ∨ z ∈ L) u w :=
    mrel_congr (fun z => by simp)
  -- glued darts have the same class
  have inv : ∀ {u w}, MRel G (· ∈ L) u w → cls u = cls w := by
    intro u w h
    induction h with
    | rel a b h =>
      rcases h with h | ⟨hs, rfl⟩
      · exact sameCycle_rec (pf : Perm (Dart W H)) (R := fun u w => cls u = cls w)
          ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun z => (cls_f z).symm) h
      · exact ((memC a).1 (greedy_sub G Cand _ a hs)).2.2
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  -- darts of one label class are glued
  have glue : ∀ (a : Fin W × Fin H) (k : Fin 4) (r : Fin W × Fin H),
      Relation.ReflTransGen (fun a b => SideAdj a b ∧ ℓ a = ℓ b) a r →
      ∀ j : Fin 4, MRel G (· ∈ L) (false, a.1, a.2, k) (false, r.1, r.2, j) := by
    intro a k r h
    induction h with
    | refl => intro j; exact mrel_of_sc (sc_sides false a.1 a.2 k j)
    | @tail r r' _ hst ih =>
      intro j
      obtain ⟨hadj, hl⟩ := hst
      obtain ⟨k', hk'⟩ := adj_dart hadj
      have hz : ((false, r.1, r.2, k') : Dart W H) ∈ Cand := by
        rw [memC, hk']; simp [cls, hl]
      have g1 : MRel G (· ∈ L) (false, r.1, r.2, k') (G.e (false, r.1, r.2, k')) :=
        mL.2 (greedy_glue G Cand _ _ hz)
      rw [pillow_e, hk'] at g1
      exact Relation.EqvGen.trans _ _ _ (ih k') (Relation.EqvGen.trans _ _ _ g1
        (mrel_of_sc (sc_sides false r'.1 r'.2 _ j)))
  -- kept darts across a label change
  have kept : ∀ y : Dart W H, cls y ≠ cls (pe y) → KeptS G (· ∈ L) y := by
    intro y hy t ht
    have := ((memC t).1 (greedy_sub G Cand _ t ht)).2.2
    refine ⟨fun e => hy (by rw [e]; exact this), fun e => hy ?_⟩
    rw [e, pillow_e, pe_pe]; exact this.symm
  let col : ι → Fin 4 := fun i =>
    if h : ∃ d, KeptS G (· ∈ L) d ∧ cls d = .inl i then c h.choose else 0
  have col_eq : ∀ d, KeptS G (· ∈ L) d → d.1 = false → col (ℓ (d.2.1, d.2.2.1)) = c d := by
    intro d hd hf
    have hcd : cls d = .inl (ℓ (d.2.1, d.2.2.1)) := by simp [cls, hf]
    have h : ∃ d', KeptS G (· ∈ L) d' ∧ cls d' = .inl (ℓ (d.2.1, d.2.2.1)) := ⟨d, hd, hcd⟩
    simp only [col, dite_eq_left h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    set d' := h.choose
    have hf' : d'.1 = false := by
      by_contra hne
      simp [cls, hne] at h2
    have hl' : ℓ (d'.2.1, d'.2.2.1) = ℓ (d.2.1, d.2.2.1) := by simpa [cls, hf'] using h2
    apply hc1 _ _ h1 hd
    obtain ⟨s', x', y', k'⟩ := d'
    obtain ⟨s, x, y, k⟩ := d
    simp only at hf hf' hl' ⊢
    subst hf hf'
    exact glue (x', y') k' (x, y) (hconn _ _ hl') k
  refine ⟨col, fun p q hpq hne => ?_⟩
  obtain ⟨k, hk⟩ := adj_dart hpq
  set y : Dart W H := (false, p.1, p.2, k)
  have hcls : cls y ≠ cls (pe y) := by
    rw [hk]; simpa [cls, y] using hne
  have ky := kept y hcls
  have kpy : KeptS G (· ∈ L) (pe y) := by
    apply kept; rw [pe_pe]; exact fun h => hcls h.symm
  have hne' : c (G.e y) ≠ c y := hc2 y ky (fun h => hcls (inv h))
  have e1 := col_eq y ky rfl
  have e2 := col_eq (pe y) kpy (by rw [hk])
  have e1' : col (ℓ p) = c y := by simpa [y] using e1
  have e2' : col (ℓ q) = c (pe y) := by
    have : ((pe y).2.1, (pe y).2.2.1) = q := by rw [hk]
    rw [this] at e2; exact e2
  rw [e1', e2']
  exact fun h => hne' h.symm

end RP
