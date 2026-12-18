import FourColorGeometry.Shape.Link
import FourColorGeometry.Shape.IsoEmbed

/-! # A hub link passes along a pointed isomorphism

`Shape.HubLink cp h n L run` names faces by number (`faces cp`: ring darts, then the kernel transversal), so it is
a statement about the program. Here it is carried to any program whose map is pointed-isomorphic: a pointed
isomorphism `φ : PIso (cpmap cp) (cpmap cp')` matches each face name `x` of `cp` with the one face name `y` of
`cp'` whose face holds `φ` of the face of `x` (`Corr`). The match is one-to-one onto the names of `cp'`
(`cpmap_cover`, `cface_faces`), sends ring faces to ring faces (`PIso.mem_cpring`), keeps kernel labels (arity,
`arity_map`) and keeps adjacency (`adj_sound` on both sides). So the hub, its neighbours and their labels go across
(`hubLink_iso`). -/

namespace FourColor.Shape

open Hypermap

theorem length_faces {cp : CProg} (hcp : ConfigProg cp) : (faces cp).length = cprsize cp + cpksize cp := by
  rw [faces, List.length_append, size_ring_cpmap, size_cpker hcp]

/-- Every dart lies in the face of some named face. -/
theorem exists_name {cp : CProg} (hcp : ConfigProg cp) (u : (cpmap cp).Dart) :
    ∃ (i : ℕ) (b : (cpmap cp).Dart), (faces cp)[i]? = some b ∧ (cpmap cp).map.CFace u b := by
  obtain ⟨y, hy, hc⟩ := cpmap_cover hcp u
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (show y ∈ faces cp from hy)
  exact ⟨i, y, hi, hc⟩

/-- A name is a ring name exactly when its dart is on the ring. -/
theorem lt_ring_iff {cp : CProg} (hcp : ConfigProg cp) {x : ℕ} {a : (cpmap cp).Dart}
    (ha : (faces cp)[x]? = some a) {c : (cpmap cp).Dart} (hc : (cpmap cp).map.CFace c a) :
    c ∈ (cpmap cp).cpring → x < cprsize cp := by
  intro hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hil : i < cprsize cp := by
    have := (List.getElem?_eq_some_iff.mp hi).1; rwa [size_ring_cpmap] at this
  have hfi : (faces cp)[i]? = some c := by
    rw [faces, List.getElem?_append_left (by rw [size_ring_cpmap]; exact hil)]; exact hi
  rw [← cface_faces hcp hfi ha hc]; exact hil

theorem mem_ring_of_lt {cp : CProg} {x : ℕ} {a : (cpmap cp).Dart}
    (ha : (faces cp)[x]? = some a) (hx : x < cprsize cp) : a ∈ (cpmap cp).cpring := by
  rw [faces, List.getElem?_append_left (by rw [size_ring_cpmap]; exact hx)] at ha
  exact List.mem_of_getElem? ha

/-! ### Adjacency of faces is kept by an isomorphism and does not depend on the chosen darts -/

section
variable {D D' : Type} (e : D ≃ D') (G : Hypermap D) (G' : Hypermap D')

theorem adj_map (he : ∀ x, e (G.edge x) = G'.edge (e x)) (hf : ∀ x, e (G.face x) = G'.face (e x)) (x y : D) :
    G.Adj x y ↔ G'.Adj (e x) (e y) := by
  unfold Hypermap.Adj Hypermap.Rlink
  constructor
  · rintro ⟨z, h1, h2⟩
    refine ⟨e z, (sameCycle_map e G.face G'.face hf).mp h1, ?_⟩
    rw [← he]; exact (sameCycle_map e G.face G'.face hf).mp h2
  · rintro ⟨z, h1, h2⟩
    refine ⟨e.symm z, ?_, ?_⟩
    · exact (sameCycle_map e G.face G'.face hf).mpr (by rw [e.apply_symm_apply]; exact h1)
    · exact (sameCycle_map e G.face G'.face hf).mpr (by rw [he, e.apply_symm_apply]; exact h2)

theorem adj_cface {x x' y y' : D} (hx : G.CFace x x') (hy : G.CFace y y') : G.Adj x y ↔ G.Adj x' y' := by
  unfold Hypermap.Adj Hypermap.Rlink
  constructor
  · rintro ⟨z, h1, h2⟩; exact ⟨z, hx.symm.trans h1, h2.trans hy⟩
  · rintro ⟨z, h1, h2⟩; exact ⟨z, hx.trans h1, h2.trans hy.symm⟩

end

/-! ### Matching face names -/

section
variable {cp cp' : CProg} (φ : PIso (cpmap cp) (cpmap cp'))

/-- Name `x` of `cp` and name `y` of `cp'` match: `φ` sends the face of `x` to the face of `y`. -/
def Corr (x y : ℕ) : Prop :=
  ∃ a b, (faces cp)[x]? = some a ∧ (faces cp')[y]? = some b ∧ (cpmap cp').map.CFace (φ.e a) b

variable {φ}

theorem Corr.lt {x y : ℕ} (h : Corr φ x y) (hcp : ConfigProg cp) (hcp' : ConfigProg cp') :
    x < cprsize cp + cpksize cp ∧ y < cprsize cp' + cpksize cp' := by
  obtain ⟨a, b, ha, hb, -⟩ := h
  rw [← length_faces hcp, ← length_faces hcp']
  exact ⟨(List.getElem?_eq_some_iff.mp ha).1, (List.getElem?_eq_some_iff.mp hb).1⟩

theorem Corr.exists (hcp : ConfigProg cp) (hcp' : ConfigProg cp') {x : ℕ} (hx : x < cprsize cp + cpksize cp) :
    ∃ y, Corr φ x y := by
  have hx' : x < (faces cp).length := by rw [length_faces hcp]; exact hx
  obtain ⟨y, b, hb, hc⟩ := exists_name hcp' (φ.e ((faces cp)[x]'hx'))
  exact ⟨y, _, b, List.getElem?_eq_getElem hx', hb, hc⟩

theorem Corr.surj (hcp : ConfigProg cp) (hcp' : ConfigProg cp') {y : ℕ} (hy : y < cprsize cp' + cpksize cp') :
    ∃ x, Corr φ x y := by
  have hy' : y < (faces cp').length := by rw [length_faces hcp']; exact hy
  obtain ⟨x, a, ha, hc⟩ := exists_name hcp (φ.e.symm ((faces cp')[y]'hy'))
  refine ⟨x, a, _, ha, List.getElem?_eq_getElem hy', ?_⟩
  have := (sameCycle_map φ.e _ _ φ.face).mp hc
  rw [φ.e.apply_symm_apply] at this
  exact this.symm

theorem Corr.func (hcp' : ConfigProg cp') {x y y' : ℕ} (h : Corr φ x y) (h' : Corr φ x y') : y = y' := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  obtain ⟨a', b', ha', hb', hc'⟩ := h'
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
  exact cface_faces hcp' hb hb' (hc.symm.trans hc')

theorem Corr.inj (hcp : ConfigProg cp) {x x' y : ℕ} (h : Corr φ x y) (h' : Corr φ x' y) : x = x' := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  obtain ⟨a', b', ha', hb', hc'⟩ := h'
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  exact cface_faces hcp ha ha' ((sameCycle_map φ.e _ _ φ.face).mpr (hc.trans hc'.symm))

theorem Corr.ring (hcp : ConfigProg cp) (hcp' : ConfigProg cp') {x y : ℕ} (h : Corr φ x y) :
    x < cprsize cp ↔ y < cprsize cp' := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  constructor
  · intro hx
    exact lt_ring_iff hcp' hb hc ((φ.mem_cpring a).mpr (mem_ring_of_lt ha hx))
  · intro hy
    have hm : φ.e.symm b ∈ (cpmap cp).cpring := by
      rw [← φ.mem_cpring, φ.e.apply_symm_apply]; exact mem_ring_of_lt hb hy
    refine lt_ring_iff hcp ha ?_ hm
    have := (sameCycle_map φ.e _ _ φ.face).mpr (show (cpmap cp').map.CFace (φ.e (φ.e.symm b)) (φ.e a) by
      rw [φ.e.apply_symm_apply]; exact hc.symm)
    exact this

theorem Corr.label (hcp : ConfigProg cp) (hcp' : ConfigProg cp') {x y : ℕ} (h : Corr φ x y) :
    label cp' y = label cp x := by
  have hr := h.ring hcp hcp'
  obtain ⟨a, b, ha, hb, hc⟩ := h
  by_cases hx : x < cprsize cp
  · unfold Shape.label; rw [if_pos hx, if_pos (hr.mp hx)]
  · have hy : ¬ y < cprsize cp' := fun hy => hx (hr.mpr hy)
    rw [label_sound hcp' hb (by omega), label_sound hcp ha (by omega),
      ← (cpmap cp').map.arity_cface hc, arity_map φ.e _ _ φ.face]

theorem Corr.adj (hcp : ConfigProg cp) (hcp' : ConfigProg cp') (hr : RYH cp) (hr' : RYH cp')
    {x y x' y' : ℕ} (h : Corr φ x y) (h' : Corr φ x' y') :
    adj (faceEdges cp') y y' = true ↔ adj (faceEdges cp) x x' = true := by
  obtain ⟨a, b, ha, hb, hc⟩ := h
  obtain ⟨a', b', ha', hb', hc'⟩ := h'
  rw [adj_sound hcp' hr' hb hb', adj_sound hcp hr ha ha',
    adj_map φ.e _ _ φ.edge φ.face, adj_cface _ hc hc']

end

/-- Both ends of an edge of `faceEdges cp` are face names. -/
theorem adj_lt {cp : CProg} {x y : ℕ} (h : adj (faceEdges cp) x y = true) :
    x < cprsize cp + cpksize cp ∧ y < cprsize cp + cpksize cp := by
  unfold adj at h
  obtain ⟨e, he, hxy⟩ := List.any_eq_true.mp h
  have hs := adjE_support cp (List.range (cprsize cp)) (List.range' (cprsize cp) (cpksize cp)) e.1 e.2 he
  have hm : ∀ z, z ∈ List.range (cprsize cp) ++ List.range' (cprsize cp) (cpksize cp) →
      z < cprsize cp + cpksize cp := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · have := List.mem_range.mp hz; omega
    · have := List.mem_range'_1.mp hz; omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hxy
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2; exact ⟨hm _ hs.1, hm _ hs.2⟩
  · subst h1 h2; exact ⟨hm _ hs.2, hm _ hs.1⟩

theorem getD_mem' {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_mem]

theorem getD_map' (f : ℕ → ℕ) {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- **A hub link passes along a pointed isomorphism**: if the maps of `cp` and `cp'` are pointed-isomorphic, a
kernel face of `cp` with `n` sides whose neighbours going round carry the labels `run` gives one of `cp'`. -/
theorem hubLink_iso {cp cp' : CProg} (φ : PIso (cpmap cp) (cpmap cp')) (hcp : ConfigProg cp)
    (hcp' : ConfigProg cp') (hr : RYH cp) (hr' : RYH cp') {h n : ℕ} {L run : List ℕ}
    (H : HubLink cp h n L run) : ∃ h' L', HubLink cp' h' n L' run := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  let σ : ℕ → ℕ := fun x => if hx : ∃ y, Corr φ x y then hx.choose else 0
  have hσ : ∀ x, x < cprsize cp + cpksize cp → Corr φ x (σ x) := fun x hx => by
    have e := Corr.exists (φ := φ) hcp hcp' hx
    rw [show σ x = e.choose from dif_pos e]; exact e.choose_spec
  have hLN : ∀ x ∈ L, x < cprsize cp + cpksize cp := fun x hx => (adj_lt ((h6 x).mpr hx)).2
  have hhN : h < cprsize cp + cpksize cp := h2
  have hh := hσ h hhN
  refine ⟨σ h, L.map σ, ?_⟩
  unfold HubLink
  refine ⟨?_, (hh.lt hcp hcp').2, ?_, by simp [h4], ?_, ?_, ?_, ?_⟩
  · by_contra hc
    have := (hh.ring hcp hcp').mpr (by omega)
    omega
  · rw [hh.label hcp hcp']; exact h3
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) h5
    exact Corr.inj hcp (hσ x (hLN x hx)) (by rw [hxy]; exact hσ y (hLN y hy))
  · intro x'
    constructor
    · intro hx'
      obtain ⟨x, hx⟩ := Corr.surj (φ := φ) hcp hcp' (adj_lt hx').2
      have e : σ x = x' := Corr.func hcp' (hσ x (hx.lt hcp hcp').1) hx
      exact List.mem_map.mpr ⟨x, (h6 x).mp ((Corr.adj hcp hcp' hr hr' hh hx).mp hx'), e⟩
    · intro hx'
      obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp hx'
      exact (Corr.adj hcp hcp' hr hr' hh (hσ x (hLN x hxL))).mpr ((h6 x).mpr hxL)
  · intro i j hi hj
    have hi' : i < L.length := by omega
    have hj' : j < L.length := by omega
    rw [getD_map' σ hi', getD_map' σ hj',
      Corr.adj hcp hcp' hr hr' (hσ _ (hLN _ (getD_mem' hi'))) (hσ _ (hLN _ (getD_mem' hj')))]
    exact h7 i j hi hj
  · rw [List.map_map, ← h8]
    exact List.map_congr_left fun x hx => (hσ x (hLN x hx)).label hcp hcp'

end FourColor.Shape
