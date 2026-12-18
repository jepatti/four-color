-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.CfQuiz

/-!
# A pairwise radius-two check for configuration kernels (Heesch R18)

`cpPairRad cp`: for every two kernel faces `i`, `j` some kernel face `w` has both at radius two
(the port's `cpadj` masks, applied twice from `w`). `pairRad_of_check`: when it succeeds, any two kernel
darts have a common kernel dart at radius two. This is the kernel condition of `EmbeddableD`
(Heesch/EmbedD.lean); the port's `cpradius2` is the special case of one `w` for all pairs.
The proof of `atRadius2_of_ball2` follows the port's `radius2_of_cpradius2`.
-/

namespace FourColor

open Hypermap

/-- The kernel faces at radius two of kernel face `w` (through kernel faces), as a mask. -/
def ball2 (cp : CProg) (w : ℕ) : List Bool :=
  (cpadj ⟨(cfmask1 cp w).ring, (cpadj (cfmask1 cp w) cp).kernel⟩ cp).kernel

/-- Every two kernel faces have a common kernel face at radius two. -/
def cpPairRad (cp : CProg) : Bool :=
  (List.range (cpksize cp)).all fun i => (List.range (cpksize cp)).all fun j =>
    (List.range (cpksize cp)).any fun w => (ball2 cp w).getD i false && (ball2 cp w).getD j false

theorem mem_listMask_of_getD {α : Type*} : ∀ (m : List Bool) (l : List α) (i : ℕ) (hi : i < l.length),
    m.getD i false = true → l[i] ∈ listMask m l := by
  intro m
  induction m with
  | nil => intro l i hi h; simp at h
  | cons b m ih =>
    intro l i hi h
    cases l with
    | nil => simp at hi
    | cons x l =>
      cases i with
      | zero =>
        cases b with
        | false => simp at h
        | true => simp [listMask]
      | succ i =>
        have hi' : i < l.length := by simpa using hi
        have h' : m.getD i false = true := by simpa using h
        cases b with
        | false => simpa [listMask] using ih l i hi' h'
        | true => simpa [listMask] using Or.inr (ih l i hi' h')

theorem atRadius2_of_ball2 {cp : CProg} (hcp : ConfigProg cp) {w i : ℕ} (hw : w < cpksize cp)
    (hi : i < cpksize cp) (hb : (ball2 cp w).getD i false = true) (x : (cpmap cp).Dart)
    (hx : (cpmap cp).map.CFace x ((cpker cp)[i]'(by rw [size_cpker hcp]; exact hi))) :
    (cpmap cp).map.AtRadius2 {x | (cpmap cp).map.Kernel (cpmap cp).cpring x}
      ((cpker cp)[w]'(by rw [size_cpker hcp]; exact hw)) x := by
  have hkerlen : (cpker cp).length = cpksize cp := size_cpker hcp
  have hcm0 : (cfmask1 cp w).Proper cp := properCfMask1 cp w
  have hcm1 : (CfMask.mk (cfmask1 cp w).ring (cpadj (cfmask1 cp w) cp).kernel).Proper cp :=
    ⟨hcm0.1, (cpadj_proper cp _ hcm0).2⟩
  have hx0 : cpmask (cfmask1 cp w) cp
      = [(cpker cp)[w]'(by rw [hkerlen]; exact hw)] := cpmask1 cp w hcp hw
  set x₀ := (cpker cp)[w]'(by rw [hkerlen]; exact hw) with hx₀def
  have hring1 : listMask (cfmask1 cp w).ring (cpmap cp).cpring = [] :=
    listMask_eq_nil _ _ fun b hb => List.eq_of_mem_replicate hb
  have hcm1mask :
      cpmask ⟨(cfmask1 cp w).ring, (cpadj (cfmask1 cp w) cp).kernel⟩ cp
        = listMask (cpadj (cfmask1 cp w) cp).kernel (cpker cp) := by
    rw [cpmask, hring1, List.nil_append]
  have hE1 := cpmask_adj hcp hcm0
  have hE2 := cpmask_adj hcp hcm1
  have hker := kernel_cpring_iff hcp
  have hmem : (cpker cp)[i]'(by rw [hkerlen]; exact hi) ∈
      listMask (cpadj ⟨(cfmask1 cp w).ring, (cpadj (cfmask1 cp w) cp).kernel⟩ cp).kernel (cpker cp) :=
    mem_listMask_of_getD _ _ i _ hb
  have hx2 : (cpmap cp).map.Fband
      (cpmask (cpadj ⟨(cfmask1 cp w).ring, (cpadj (cfmask1 cp w) cp).kernel⟩ cp) cp) x := by
    rw [cpmask]
    exact Hypermap.fband_append.mpr (Or.inr ⟨_, hmem, hx⟩)
  obtain ⟨y, hy, hxy⟩ := (hE2 x).mp hx2
  rw [hcm1mask] at hy
  have hyk : y ∈ cpker cp := mem_of_mem_listMask _ _ hy
  obtain ⟨z, hxz, hzy⟩ := hxy
  have hez : (cpmap cp).map.Fband (cpmask (cpadj (cfmask1 cp w) cp) cp)
      ((cpmap cp).map.edge z) := by
    rw [cpmask]
    exact Hypermap.fband_append.mpr (Or.inr ⟨y, hy, hzy⟩)
  have hadj0 : (cpmap cp).map.Adj ((cpmap cp).map.edge z) x₀ := by
    obtain ⟨u, hu, hadj⟩ := (hE1 _).mp hez
    rw [hx0, List.mem_singleton] at hu
    rw [← hu]
    exact hadj
  exact ⟨(cpmap cp).map.edge z, (hker _).mpr ⟨y, hyk, hzy⟩,
    (cpmap_plain hcp.cubicProg).adj_symm hadj0, ⟨z, hxz, Hypermap.rlink_edge z⟩⟩

/-- **The pairwise radius-two check is correct.** -/
theorem pairRad_of_check {cp : CProg} (hcp : ConfigProg cp) (h : cpPairRad cp = true) :
    ∀ x ∈ {x | (cpmap cp).map.Kernel (cpmap cp).cpring x},
    ∀ y ∈ {x | (cpmap cp).map.Kernel (cpmap cp).cpring x},
    ∃ w ∈ {x | (cpmap cp).map.Kernel (cpmap cp).cpring x},
      (cpmap cp).map.AtRadius2 {x | (cpmap cp).map.Kernel (cpmap cp).cpring x} w x ∧
      (cpmap cp).map.AtRadius2 {x | (cpmap cp).map.Kernel (cpmap cp).cpring x} w y := by
  have hkerlen : (cpker cp).length = cpksize cp := size_cpker hcp
  have hker := kernel_cpring_iff hcp
  intro x hx y hy
  obtain ⟨x', hx'm, hxx'⟩ := (hker x).mp hx
  obtain ⟨y', hy'm, hyy'⟩ := (hker y).mp hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx'm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy'm
  have hi' : i < cpksize cp := hkerlen ▸ hi
  have hj' : j < cpksize cp := hkerlen ▸ hj
  unfold cpPairRad at h
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hi')
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj')
  obtain ⟨w, hwm, hwb⟩ := List.any_eq_true.mp h2
  have hw : w < cpksize cp := List.mem_range.mp hwm
  rw [Bool.and_eq_true] at hwb
  refine ⟨(cpker cp)[w]'(by rw [hkerlen]; exact hw),
    (hker _).mpr (Hypermap.fband_of_mem (List.getElem_mem _)), ?_, ?_⟩
  · exact atRadius2_of_ball2 hcp hw hi' hwb.1 x hxx'
  · exact atRadius2_of_ball2 hcp hw hj' hwb.2 y hyy'

end FourColor
