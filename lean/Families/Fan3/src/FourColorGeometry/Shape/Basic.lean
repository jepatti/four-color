import FourColorGeometry.Fan.RingArity
import FourColorGeometry.Fan.AdjEdges

/-!
# The shape of a configuration, read off its map

A reader who wants to match a Lean family definition with its drawing should not have to trust the
construction-program encoding. This file computes, from a program `cp`, three things about the map
`cpmap cp`, each tied to the map by a kernel-checked theorem:

* `cprsize cp`: the ring size (the port's `size_ring_cpmap`: the length of `(cpmap cp).cpring`);
* `karity cp`: the number of sides of each kernel face, in the order of the port's kernel transversal
  `cpker cp` (`karity_sound` below: it is `(cpker cp).map arity`);
* `faceEdges cp`: the face-adjacency graph, ring faces named `0 … r-1` (in `cpring` order) and kernel
  faces `r … r+k-1` (in `cpker` order). `adj_sound` below: names `x`, `y` are adjacent in this graph exactly
  when the `x`-th and `y`-th faces of `faces cp` (the ring darts, then the kernel transversal) are adjacent
  in `cpmap cp`; `label_sound`: the label of a kernel face is its number of sides. (`adj_sound` joins
  `cpadj_eq_nbr` from `Fan/AdjEdges.lean` with the port's `cpmask_adj` and `cpmap_simple`.)

In the dual picture (configurations as near-triangulations) faces are vertices, the number of sides of a
kernel face is its degree, and ring faces are the ring vertices, whose degree is not fixed by the
configuration (they are labelled `0` here).

`hubAt cp h n run` checks that kernel face `h` has `n` sides and `n` distinct neighbours, that those
neighbours form an induced cycle (each has exactly two neighbours among them: no chord), and that the
labels met going round that cycle are `run`, up to rotation and reflection. `HasHub cp n run` says some
kernel face passes `hubAt`. The checks are plain `Bool` functions, so a shape lemma at a fixed size is one
`decide`; a wrong shape claim is refuted by `decide` the same way (the negative controls).
-/

namespace FourColor.Shape

open _root_.List

open private arity_icpY_of_not arity_icpH_of_point arity_icpH_of_not from FourColor.CfQuiz
open private cpmap_simple' cpmap_proper' from FourColor.CfMap

/-- Arities (numbers of sides) of the kernel faces of `cpmap cp`, in `cpker` order. A kernel face is
born at an `H` step from the second ring face, with one more side than that ring face had; later steps
do not touch it. (Same tracker as `kerAr` in `Fan/KerArity.lean`, kept here without that file's
heavier imports.) -/
def karity : CProg → List ℕ
  | [] => []
  | .R _ :: cp => karity cp
  | .Y :: cp => karity cp
  | .H :: cp => ((ringAr cp).getD 1 0 + 1) :: karity cp
  | _ :: _ => []

/-- **`karity` is right**: for every configuration program it lists the arities of the kernel
transversal of the map. -/
theorem karity_sound : ∀ cp : CProg, (cp = [] ∨ ConfigProg cp) →
    (cpker cp).map (cpmap cp).map.arity = karity cp := by
  intro cp
  induction cp with
  | nil => intro _; rfl
  | cons s cp ih =>
    intro hcp
    have hcfg : ConfigProg (s :: cp) := hcp.resolve_left (List.cons_ne_nil _ _)
    have hcp' : cp = [] ∨ ConfigProg cp := by
      by_cases he : cp = []
      · exact Or.inl he
      · exact Or.inr (hcfg.of_cons he)
    have IH := ih hcp'
    set M := cpmap cp with hM
    have hp : M.Proper := cpmap_proper' cp hcp'
    have hsimpL := cpmap_simple' cp hcp'
    have hring : M.cpring = M.map.node M.point :: M.point :: M.cpring.drop 2 :=
      Hypermap.head_proper_cpring hp
    have hoff : ∀ x ∈ cpker cp, ∀ z ∈ M.cpring, ¬ M.map.CFace x z := by
      intro x hx z hz hc
      have := (List.pairwise_append.mp hsimpL).2.2 z hz x hx
      exact this hc.symm
    cases s with
    | R n => exact IH
    | Y =>
      show ((cpker cp).map fun x => M.icpY x).map M.ecpY.map.arity = karity cp
      rw [← IH, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      exact arity_icpY_of_not M hp
        (hoff x hx _ (by rw [hring]; simp)) (hoff x hx _ (by rw [hring]; simp))
    | H =>
      have hne : cp ≠ [] := by
        rintro rfl; exact absurd hcfg.2 (by simp)
      have hlong : M.Long := cfmap_long (hcfg.of_cons hne)
      have hfe : M.map.face (M.map.edge M.point) = M.map.node⁻¹ M.point := by
        rw [Equiv.Perm.eq_inv_iff_eq]; exact M.map.edgeK _
      have hring3 : M.cpring = M.map.node M.point :: M.point :: M.map.node⁻¹ M.point ::
          M.cpring.drop 3 := by
        have := Hypermap.head_long_cpring hlong; rw [hfe] at this; exact this
      have hsimp : M.map.Simple M.cpring := (Hypermap.simple_append.mp hsimpL).1
      have hs := hsimp
      rw [hring3] at hs
      simp only [Hypermap.Simple, List.pairwise_cons, List.mem_cons] at hs
      obtain ⟨hat, hbt, -, -⟩ := hs
      have hab : ¬ M.map.CFace (M.map.node M.point) M.point := hat _ (Or.inl rfl)
      have hbc : ¬ M.map.CFace M.point (M.map.node⁻¹ M.point) := hbt _ (Or.inl rfl)
      have h1 : M.cpring[1]? = some M.point := by rw [hring3]; rfl
      have hker : cpker (.H :: cp) = (M.point :: cpker cp).map fun y => M.icpH y := by
        rw [cpker]
        split
        · next h => rw [h1] at h; cases h
        · next x h => rw [h1] at h; cases h; rfl
      have hra : (ringAr cp).getD 1 0 = M.map.arity M.point := by
        rw [← ringAr_sound cp hcp', hring3]; rfl
      show (cpker (.H :: cp)).map M.ecpH.map.arity = ((ringAr cp).getD 1 0 + 1) :: karity cp
      rw [hker, List.map_cons, List.map_cons, hra, ← IH, List.map_map]
      refine congrArg₂ _ ?_ ?_
      · exact arity_icpH_of_point M hp (fun h => hab h.symm) (Equiv.Perm.SameCycle.refl _ _) hbc
      · refine List.map_congr_left fun x hx => ?_
        exact arity_icpH_of_not M hp (hoff x hx _ (by rw [hring3]; simp))
          (hoff x hx _ (by rw [hring3]; simp)) (hoff x hx _ (by rw [hring3]; simp))
    | _ => exact absurd (hcfg.1 _ List.mem_cons_self) (by simp [CpStep.IsConfig])

/-- The face-adjacency graph of `cpmap cp`: ring faces `0 … r-1`, kernel faces `r … r+k-1`. -/
def faceEdges (cp : CProg) : List (ℕ × ℕ) :=
  adjE cp (range (cprsize cp)) (range' (cprsize cp) (cpksize cp))

/-- `x` and `y` are adjacent in the edge list `E`. -/
def adj (E : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  E.any fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x)

/-- The label of face `x`: `0` on a ring face, its number of sides on a kernel face. -/
def label (cp : CProg) (x : ℕ) : ℕ :=
  if x < cprsize cp then 0 else (karity cp).getD (x - cprsize cp) 0

/-- Walk round the neighbours `N`: from the head of `acc`, step to the first unvisited neighbour in `N`
adjacent to it (at most `fuel` steps). -/
def walk (E : List (ℕ × ℕ)) (N : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc.reverse
  | f + 1, [] => walk E N f []
  | f + 1, c :: acc =>
    match N.find? (fun y => adj E c y && !(c :: acc).contains y) with
    | some y => walk E N f (y :: c :: acc)
    | none => (c :: acc).reverse

/-- `l` and `m` are equal up to rotation and reflection. -/
def cycEq (l m : List ℕ) : Bool :=
  l.length == m.length && (range l.length).any fun k => l.rotate k == m || l.rotate k == m.reverse

/-- Face `h` of `cp` is a kernel face with `n` sides whose neighbours, going round, carry the labels
`run` (up to rotation and reflection). -/
def hubAt (cp : CProg) (h n : ℕ) (run : List ℕ) : Bool :=
  let E := faceEdges cp
  let N := (range (cprsize cp + cpksize cp)).filter (adj E h)
  let l := walk E N N.length (N.take 1)
  decide (cprsize cp ≤ h) && label cp h == n && N.length == n &&
    -- every neighbour has exactly two neighbours among the others: the link is an induced cycle
    N.all (fun x => (N.filter (adj E x)).length == 2) &&
    -- the walk visits every neighbour once, each step along an edge, and closes up
    l.length == n && decide l.Nodup && l.all (fun x => N.contains x) &&
    (range n).all (fun i => adj E (l.getD i 0) (l.getD ((i + 1) % n) 0)) &&
    cycEq (l.map (label cp)) run

/-- Some kernel face of `cp` has `n` sides and the neighbour labels `run` going round it. -/
def HasHub (cp : CProg) (n : ℕ) (run : List ℕ) : Bool :=
  (range' (cprsize cp) (cpksize cp)).any fun h => hubAt cp h n run

/-! ### The computed graph is the map's face adjacency -/

theorem mem_listMask {α : Type*} : ∀ (m : List Bool) (l : List α) (z : α),
    z ∈ listMask m l ↔ ∃ i : ℕ, m[i]? = some true ∧ l[i]? = some z
  | [], l, z => by simp [listMask]
  | b :: m, [], z => by cases b <;> simp [listMask]
  | true :: m, x :: l, z => by
    simp only [listMask, mem_cons, mem_listMask m l z]
    constructor
    · rintro (rfl | ⟨i, h1, h2⟩)
      · exact ⟨0, rfl, rfl⟩
      · exact ⟨i + 1, h1, h2⟩
    · rintro ⟨_ | i, h1, h2⟩
      · simp at h2; exact Or.inl h2.symm
      · exact Or.inr ⟨i, h1, h2⟩
  | false :: m, x :: l, z => by
    simp only [listMask, mem_listMask m l z]
    constructor
    · rintro ⟨i, h1, h2⟩; exact ⟨i + 1, h1, h2⟩
    · rintro ⟨_ | i, h1, h2⟩
      · simp at h1
      · exact ⟨i, h1, h2⟩

/-- The faces of `cpmap cp` in name order: ring darts `0 … r-1`, then the kernel transversal. -/
noncomputable def faces (cp : CProg) : List (cpmap cp).Dart := (cpmap cp).cpring ++ cpker cp

/-- A mask given by a predicate on face names selects exactly the named faces it holds for. -/
theorem mem_cpmask_names {cp : CProg} (hcp : ConfigProg cp) (S : ℕ → Bool) (z : (cpmap cp).Dart) :
    z ∈ cpmask ⟨(range (cprsize cp)).map S, (range' (cprsize cp) (cpksize cp)).map S⟩ cp ↔
      ∃ i, S i = true ∧ (faces cp)[i]? = some z := by
  have hR : (cpmap cp).cpring.length = cprsize cp := size_ring_cpmap cp
  have hK : (cpker cp).length = cpksize cp := size_cpker hcp
  simp only [cpmask, mem_append, mem_listMask, faces]
  constructor
  · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩)
    · have hi : i < cprsize cp := by
        by_contra h; rw [getElem?_eq_none (by simp; omega)] at h1; cases h1
      simp [hi] at h1
      exact ⟨i, h1, by rw [getElem?_append_left (by omega)]; exact h2⟩
    · have hi : i < cpksize cp := by
        by_contra h; rw [getElem?_eq_none (by simp; omega)] at h1; cases h1
      simp [hi] at h1
      refine ⟨cprsize cp + i, h1, ?_⟩
      rw [getElem?_append_right (by omega), hR, Nat.add_sub_cancel_left]; exact h2
  · rintro ⟨i, h1, h2⟩
    by_cases hi : i < cprsize cp
    · left; refine ⟨i, by simp [hi, h1], ?_⟩
      rw [getElem?_append_left (by omega)] at h2; exact h2
    · right
      rw [getElem?_append_right (by omega), hR] at h2
      have hk : i - cprsize cp < cpksize cp := by
        by_contra h; rw [getElem?_eq_none (by omega)] at h2; cases h2
      refine ⟨i - cprsize cp, ?_, h2⟩
      simp [hk, show cprsize cp + (i - cprsize cp) = i by omega, h1]

/-- Distinct names are distinct faces. -/
theorem cface_faces {cp : CProg} (hcp : ConfigProg cp) {i j : ℕ} {a b : (cpmap cp).Dart}
    (ha : (faces cp)[i]? = some a) (hb : (faces cp)[j]? = some b) (h : (cpmap cp).map.CFace a b) : i = j := by
  have hs : (faces cp).Pairwise fun x y => ¬ (cpmap cp).map.CFace x y := cpmap_simple hcp
  rw [List.pairwise_iff_getElem] at hs
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hs i j hi hj hlt h
  · exact hs j i hj hi hlt h.symm

/-- **The computed graph is the map's face adjacency**: faces named `x` and `y` are adjacent in `faceEdges cp`
exactly when, in the map `cpmap cp`, the face of the `x`-th dart of `faces cp` is adjacent to the `y`-th. -/
theorem adj_sound {cp : CProg} (hcp : ConfigProg cp) (hr : RYH cp) {x y : ℕ} {a b : (cpmap cp).Dart}
    (ha : (faces cp)[x]? = some a) (hb : (faces cp)[y]? = some b) :
    adj (faceEdges cp) x y = true ↔ (cpmap cp).map.Adj a b := by
  change adj (adjE cp (range (cprsize cp)) (range' (cprsize cp) (cpksize cp))) x y = true ↔ _
  set R := cprsize cp; set K := cpksize cp
  set S : ℕ → Bool := fun p => p == y
  have hnd : (range R ++ range' R K).Nodup := by
    have e : range R ++ range' R K = range' 0 (R + K) := by
      rw [range_eq_range']; simpa using (List.range'_append_1 (s := 0) (m := R) (n := K))
    rw [e]; exact nodup_range' 1 (by decide)
  have hadj := cpadj_eq_nbr cp (range R) (range' R K) S hr hnd (by simp [R]) (by simp [K])
  have hprop : (⟨(range R).map S, (range' R K).map S⟩ : CfMask).Proper cp := by
    constructor <;> simp [R, K]
  have key := cpmask_adj hcp hprop a
  rw [hadj] at key
  -- left side: the faces adjacent to `y` in the graph, through `a`
  have lhs : (cpmap cp).map.Fband (cpmask ⟨(range R).map (nbr (adjE cp (range R) (range' R K)) S),
      (range' R K).map (nbr (adjE cp (range R) (range' R K)) S)⟩ cp) a ↔ nbr (adjE cp (range R) (range' R K)) S x = true := by
    constructor
    · rintro ⟨z, hz, hc⟩
      obtain ⟨i, hi, hzi⟩ := (mem_cpmask_names hcp _ z).mp hz
      rw [cface_faces hcp ha hzi hc]; exact hi
    · intro h
      exact ⟨a, (mem_cpmask_names hcp _ a).mpr ⟨x, h, ha⟩, Equiv.Perm.SameCycle.refl _ _⟩
  have rhs : (∃ z ∈ cpmask ⟨(range R).map S, (range' R K).map S⟩ cp, (cpmap cp).map.Adj a z) ↔
      (cpmap cp).map.Adj a b := by
    constructor
    · rintro ⟨z, hz, hadj⟩
      obtain ⟨i, hi, hzi⟩ := (mem_cpmask_names hcp _ z).mp hz
      have : i = y := by simpa [S] using hi
      subst this; rw [hb] at hzi; cases hzi; exact hadj
    · intro h; exact ⟨b, (mem_cpmask_names hcp _ b).mpr ⟨y, by simp [S], hb⟩, h⟩
  have hn : nbr (adjE cp (range R) (range' R K)) S x = adj (adjE cp (range R) (range' R K)) x y := by
    simp only [nbr, adj, S]
    congr 1; funext e; cases e.1 == y <;> cases e.2 == x <;> simp
  rw [← hn, ← lhs, key, rhs]

/-- **The label of a kernel face is its number of sides in the map.** -/
theorem label_sound {cp : CProg} (hcp : ConfigProg cp) {x : ℕ} {a : (cpmap cp).Dart}
    (ha : (faces cp)[x]? = some a) (hx : cprsize cp ≤ x) : label cp x = (cpmap cp).map.arity a := by
  have hR : (cpmap cp).cpring.length = cprsize cp := size_ring_cpmap cp
  rw [faces, getElem?_append_right (by omega), hR] at ha
  rw [label, if_neg (by omega), ← karity_sound cp (Or.inr hcp), getD_eq_getElem?_getD, getElem?_map, ha]
  rfl

end FourColor.Shape

