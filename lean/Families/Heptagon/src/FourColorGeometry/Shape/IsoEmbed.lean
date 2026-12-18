import FourColorGeometry.Shape.StepIso

/-! # A pointed isomorphism carries embeddings of the kernel

`PIso.preembedding`: if `M ≅ M'` (pointed) and the kernel of `M` has a preembedding into `Gm`, so has the kernel
of `M'`. Hence "does not embed in a minimal counter-example" passes from one program to any program with a
pointed-isomorphic map (`PIso.notEmbed`). -/

namespace FourColor

open Hypermap

section
variable {D D' : Type} (e : D ≃ D')

theorem perm_zpow_map (f : Equiv.Perm D) (f' : Equiv.Perm D') (h : ∀ x, e (f x) = f' (e x)) (i : ℤ) (x : D) :
    e ((f ^ i) x) = (f' ^ i) (e x) := by
  have hn : ∀ (n : ℕ) (x : D), e ((f ^ n) x) = (f' ^ n) (e x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]
  cases i with
  | ofNat n => simpa using hn n x
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, eq_comm, Equiv.Perm.inv_eq_iff_eq, ← hn]
    simp

theorem sameCycle_map (f : Equiv.Perm D) (f' : Equiv.Perm D') (h : ∀ x, e (f x) = f' (e x)) {x y : D} :
    f.SameCycle x y ↔ f'.SameCycle (e x) (e y) := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (perm_zpow_map e f f' h i x).symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, e.injective ?_⟩
    rw [perm_zpow_map e f f' h]; exact hi

variable (G : Hypermap D) (G' : Hypermap D')

theorem arity_map (hf : ∀ x, e (G.face x) = G'.face (e x)) (x : D) : G'.arity (e x) = G.arity x := by
  unfold Hypermap.arity
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have hs : Function.Semiconj e G.face G'.face := fun x => hf x
  have := (hs.iterate_right n).eq x
  unfold Function.IsPeriodicPt Function.IsFixedPt
  rw [← this]
  exact e.apply_eq_iff_eq

/-- **A hypermap isomorphism carries a preembedding.** -/
theorem preembedding_map {Dm : Type} {Gm : Hypermap Dm} {h : D → Dm} {A : Set D} {A' : Set D'}
    (he : ∀ x, e (G.edge x) = G'.edge (e x)) (hn : ∀ x, e (G.node x) = G'.node (e x))
    (hf : ∀ x, e (G.face x) = G'.face (e x)) (hA : ∀ y, y ∈ A' ↔ e.symm y ∈ A)
    (hp : Preembedding G Gm h A) : Preembedding G' Gm (h ∘ e.symm) A' := by
  have es : ∀ y, e (e.symm y) = y := e.apply_symm_apply
  have hf' : ∀ y, e.symm (G'.face y) = G.face (e.symm y) := fun y => by rw [Equiv.symm_apply_eq, hf, es]
  have he' : ∀ y, e.symm (G'.edge y) = G.edge (e.symm y) := fun y => by rw [Equiv.symm_apply_eq, he, es]
  have hrl : ∀ a b, G.Rlink a b → G'.Rlink (e a) (e b) := fun a b hab => by
    show G'.face.SameCycle (G'.edge (e a)) (e b)
    rw [← he]; exact (sameCycle_map e G.face G'.face hf).mp hab
  have hc : ∀ y, EdgeCentral G' Gm (h ∘ e.symm) y → EdgeCentral G Gm h (e.symm y) := fun y hy => by
    show h (G.edge (e.symm y)) = Gm.edge (h (e.symm y))
    rw [← he']; exact hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    show h (e.symm (G'.face y)) = Gm.face (h (e.symm y))
    rw [hf']; exact hp.face _ ((hA y).mp hy)
  · intro y hy
    show Gm.arity (h (e.symm y)) = G'.arity y
    rw [hp.arity _ ((hA y).mp hy)]
    have := arity_map e G G' hf (e.symm y)
    rw [es] at this; exact this.symm
  · intro y hy
    obtain ⟨z, hz, hcz⟩ := hp.cover _ ((hA y).mp hy)
    refine ⟨e z, ?_, ?_⟩
    · have := (sameCycle_map e G.face G'.face hf).mp hz
      rwa [es] at this
    · show h (e.symm (G'.edge (e z))) = Gm.edge (h (e.symm (e z)))
      rw [← he, e.symm_apply_apply, e.symm_apply_apply]; exact hcz
  · rintro x ⟨hxA, hxc⟩ y ⟨hyA, hyc⟩
    obtain ⟨p, hch, hpA⟩ := hp.rlinked (e.symm x) ⟨(hA x).mp hxA, hc x hxc⟩ (e.symm y) ⟨(hA y).mp hyA, hc y hyc⟩
    refine ⟨p.map e, ?_, ?_⟩
    · have := List.isChain_map_of_isChain e hrl hch
      simpa [hn, hf, es] using this
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hwA, hwc⟩ := hpA w hw
      refine ⟨(hA _).mpr (by rwa [e.symm_apply_apply]), ?_⟩
      show h (e.symm (G'.edge (e w))) = Gm.edge (h (e.symm (e w)))
      rw [← he, e.symm_apply_apply, e.symm_apply_apply]; exact hwc

end

namespace PIso

variable {M M' : PointedMap} (φ : PIso M M')

theorem mem_cpring (x : M.Dart) : φ.e x ∈ M'.cpring ↔ x ∈ M.cpring := by
  unfold PointedMap.cpring
  rw [Hypermap.mem_cpring, Hypermap.mem_cpring, ← φ.point]
  exact (sameCycle_map φ.e M.map.node M'.map.node φ.node).symm

theorem kernel (y : M'.Dart) :
    M'.map.Kernel M'.cpring.reverse y ↔ M.map.Kernel M.cpring.reverse (φ.e.symm y) := by
  unfold Hypermap.Kernel Hypermap.Fband
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨w, hw, hc⟩
    refine ⟨φ.e.symm w, ?_, ?_⟩
    · rw [List.mem_reverse] at hw ⊢
      rw [← φ.mem_cpring, φ.e.apply_symm_apply]; exact hw
    · refine (sameCycle_map φ.e M.map.face M'.map.face φ.face).mpr ?_
      rw [φ.e.apply_symm_apply, φ.e.apply_symm_apply]
      exact hc
  · rintro ⟨v, hv, hc⟩
    refine ⟨φ.e v, ?_, ?_⟩
    · rw [List.mem_reverse] at hv ⊢
      rw [φ.mem_cpring]; exact hv
    · have := (sameCycle_map φ.e M.map.face M'.map.face φ.face).mp hc
      rwa [φ.e.apply_symm_apply] at this

/-- **A pointed isomorphism carries a preembedding of the kernel.** -/
theorem preembedding {Dm : Type} {Gm : Hypermap Dm} {h : M.Dart → Dm}
    (hp : Preembedding M.map Gm h {z | M.map.Kernel M.cpring.reverse z}) :
    Preembedding M'.map Gm (h ∘ φ.e.symm) {z | M'.map.Kernel M'.cpring.reverse z} :=
  preembedding_map (A := {z | M.map.Kernel M.cpring.reverse z}) φ.e M.map M'.map φ.edge φ.node φ.face
    (fun y => φ.kernel y) hp

/-- **Non-embedding passes along a pointed isomorphism**: if the kernel of `M'` never embeds in a minimal
counter-example, neither does the kernel of `M`. -/
theorem notEmbed (φ : PIso M M')
    (H : ∀ {Dm : Type} [Finite Dm] {Gm : Hypermap Dm} {h : M'.Dart → Dm}, Gm.MinimalCounterExample →
      Preembedding M'.map Gm h {z | M'.map.Kernel M'.cpring.reverse z} → False)
    {Dm : Type} [Finite Dm] {Gm : Hypermap Dm} {h : M.Dart → Dm} (hmin : Gm.MinimalCounterExample)
    (hp : Preembedding M.map Gm h {z | M.map.Kernel M.cpring.reverse z}) : False :=
  H hmin (PIso.preembedding φ hp)

end PIso

end FourColor

