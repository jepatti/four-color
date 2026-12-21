import FCT.Dred

/-!
# Configurations as kernel data

A configuration is given by its kernel darts `0..m-1` (the darts of its cubic nodes):
`nL` the node rotation and `niL` its inverse, `eL` the edge involution on inner darts (cut darts
are fixed), `faceL` a face name per dart (ring faces `0..k-1` in ring order, kernel faces after),
`ringL` the cut darts in ring order, `nF` the number of faces. `valid` checks every fact the
reduction argument uses, by evaluation. `goodV v` searches for a coloring of the kernel faces
with ring colors `v` (any answer `true` comes with a coloring, `goodV_sound`).

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Dred

structure Conf where
  m : ℕ
  nL : List ℕ
  niL : List ℕ
  eL : List ℕ
  faceL : List ℕ
  ringL : List ℕ
  nF : ℕ

namespace Conf

variable (C : Conf)

def k : ℕ := C.ringL.length
def nC (y : ℕ) : ℕ := get C.nL y
def ni (y : ℕ) : ℕ := get C.niL y
def eC (y : ℕ) : ℕ := get C.eL y
def face (y : ℕ) : ℕ := get C.faceL y
def ring (i : ℕ) : ℕ := get C.ringL i
def inner (y : ℕ) : Bool := C.eC y != y
def fC (y : ℕ) : ℕ := C.ni (C.eC y)

/-- Walk along the face from `z` while the darts are inner. -/
def walk : ℕ → ℕ → ℕ
  | 0, z => z
  | f + 1, z => if C.inner z then walk f (C.fC z) else z

/-- Face pairs across inner edges. -/
def pairs : List (ℕ × ℕ) :=
  ((List.range C.m).filter C.inner).map
    (fun y => (min (C.face y) (C.face (C.eC y)), max (C.face y) (C.face (C.eC y))))

def okNew (col : List ℕ) (j a : ℕ) : Bool :=
  C.pairs.all (fun pq => !(pq.2 == j) || (decide (pq.1 < j) && get col pq.1 != a))

def search : ℕ → List ℕ → Bool
  | 0, _ => true
  | f + 1, col => (List.range 4).any (fun a => C.okNew col col.length a && search f (col ++ [a]))

def initOK (v : List ℕ) : Bool :=
  C.pairs.all (fun pq => !(decide (pq.2 < v.length)) ||
    (decide (pq.1 < pq.2) && get v pq.1 != get v pq.2))

/-- The kernel faces can be colored around the ring colors `v`. -/
def goodV (v : List ℕ) : Bool := C.initOK v && C.search (C.nF - v.length) v

/-- All the structural facts, checked by evaluation. -/
def valid : Bool :=
  (List.range C.m).all (fun y => decide (C.nC y < C.m) && decide (C.ni y < C.m) &&
    C.nC (C.ni y) == y && C.ni (C.nC y) == y && decide (C.eC y < C.m) && C.eC (C.eC y) == y &&
    (!C.inner y || C.face (C.fC y) == C.face y) && decide (C.face y < C.nF) &&
    (C.inner y || (List.range C.k).any (fun i => C.ring i == y))) &&
  decide (C.k ≤ C.nF) && decide (0 < C.k) &&
  (List.range C.k).all (fun i => decide (C.ring i < C.m) && !C.inner (C.ring i) &&
    C.face (C.ring i) == i && C.walk C.m (C.ni (C.ring ((i + 1) % C.k))) == C.ring i) &&
  (List.range C.k).all (fun i => (List.range C.k).all (fun j => C.ring i != C.ring j || i == j)) &&
  (List.range C.m).any (fun y => C.inner y)

/-! ### Soundness of the color search -/

def PairsOK (col : List ℕ) : Prop :=
  ∀ pq ∈ C.pairs, pq.2 < col.length → pq.1 < pq.2 ∧ get col pq.1 ≠ get col pq.2

theorem get_append_lt {l : List ℕ} {j : ℕ} (t : List ℕ) (h : j < l.length) :
    get (l ++ t) j = get l j := by
  simp only [get, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem get_append_len (l : List ℕ) (a : ℕ) : get (l ++ [a]) l.length = a := by
  simp [get]

theorem search_sound : ∀ f col, C.search f col = true → C.PairsOK col → (∀ d ∈ col, d < 4) →
    ∃ ext : List ℕ, ext.length = f ∧ (∀ d ∈ col ++ ext, d < 4) ∧ C.PairsOK (col ++ ext) := by
  intro f
  induction f with
  | zero => intro col _ h1 h2; exact ⟨[], rfl, by simpa using h2, by simpa using h1⟩
  | succ f ih =>
    intro col hs hP h4
    simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hs
    obtain ⟨a, ha, hok, hs⟩ := hs
    have hP' : C.PairsOK (col ++ [a]) := by
      intro pq hpq hlt
      simp only [List.length_append, List.length_singleton] at hlt
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
      · obtain ⟨h1, h2⟩ := hP pq hpq h
        refine ⟨h1, ?_⟩
        rw [get_append_lt _ (by omega), get_append_lt _ h]; exact h2
      · simp only [okNew, List.all_eq_true] at hok
        have := hok pq hpq
        simp only [h, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq, bne_iff_ne, ne_eq] at this
        refine ⟨by omega, ?_⟩
        rw [get_append_lt _ this.1, h, get_append_len]; exact this.2
    obtain ⟨ext, hl, h4', hP''⟩ := ih (col ++ [a]) hs hP' (by
      intro d hd; simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact h4 d hd
      · exact ha)
    exact ⟨a :: ext, by simp [hl], by simpa using h4', by simpa using hP''⟩

theorem initOK_sound {v : List ℕ} (h : C.initOK v = true) : C.PairsOK v := by
  intro pq hpq hlt
  simp only [initOK, List.all_eq_true] at h
  have := h pq hpq
  simp only [hlt, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  exact this

/-- **A good ring vector comes with a kernel coloring.** -/
theorem goodV_sound {v : List ℕ} (h : C.goodV v = true) (h4 : ∀ d ∈ v, d < 4)
    (hk : v.length ≤ C.nF) :
    ∃ col : List ℕ, col.length = C.nF ∧ (∀ d ∈ col, d < 4) ∧
      (∀ i, i < v.length → get col i = get v i) ∧ C.PairsOK col := by
  simp only [goodV, Bool.and_eq_true] at h
  obtain ⟨ext, hl, h4', hP⟩ := C.search_sound _ v h.2 (C.initOK_sound h.1) h4
  refine ⟨v ++ ext, by simp [hl]; omega, h4', fun i hi => get_append_lt _ hi, hP⟩

/-! ### The walk -/

theorem walk_spec : ∀ f z, C.inner (C.walk f z) = false →
    ∃ j, (C.fC)^[j] z = C.walk f z ∧ ∀ i < j, C.inner ((C.fC)^[i] z) = true := by
  intro f
  induction f with
  | zero => intro z _; exact ⟨0, rfl, fun i hi => absurd hi (by omega)⟩
  | succ f ih =>
    intro z h
    by_cases hz : C.inner z = true
    · simp only [walk, hz, if_true] at h ⊢
      obtain ⟨j, hj, hI⟩ := ih _ h
      refine ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj, fun i hi => ?_⟩
      rcases i with _ | i
      · simpa using hz
      · rw [Function.iterate_succ_apply]; exact hI i (by omega)
    · simp only [walk, hz] at h ⊢
      exact ⟨0, rfl, fun i hi => absurd hi (by omega)⟩

end Conf

/-! ### Ring vectors -/

/-- Cyclically adjacent ring colors differ. -/
def properV (k : ℕ) (v : List ℕ) : Bool :=
  (List.range k).all (fun i => get v i != get v ((i + k - 1) % k))

/-- Initial bad set check on the codes `lo, …, lo+n-1`: proper and not good means bad. -/
def initChunk (C : Conf) (b0 lo n : ℕ) : Bool :=
  (List.range n).all (fun t => !properV C.k (dec C.k (lo + t)) || b0.testBit (lo + t) ||
    C.goodV (dec C.k (lo + t)))

theorem initChunk_add (C : Conf) (b0 lo n1 n2 : ℕ) :
    initChunk C b0 lo (n1 + n2) = (initChunk C b0 lo n1 && initChunk C b0 (lo + n1) n2) := by
  simp only [initChunk, List.range_add, List.all_append, List.all_map, Function.comp_def,
    Nat.add_assoc]

end FCT.Dred

namespace FCT.Dred

theorem initChunks (C : Conf) (b0 n : ℕ) :
    ∀ J, (∀ j < J, initChunk C b0 (j * n) n = true) → initChunk C b0 0 (J * n) = true := by
  intro J
  induction J with
  | zero => intro _; simp [initChunk]
  | succ J ih =>
    intro h
    rw [Nat.succ_mul, initChunk_add, ih (fun j hj => h j (by omega)), Bool.true_and,
      Nat.zero_add]
    exact h J (by omega)

/-- **D-reducibility of a configuration** (ring-vector level): some initial bad set covers every
proper ring vector that is not good, and no nonempty Kempe-closed set fits inside it. -/
def DRed (C : Conf) : Prop :=
  ∃ b0, initChunk C b0 0 (4 ^ C.k) = true ∧
    ∀ Λ : List ℕ → Prop, KClosed Λ → (∀ v, Λ v → v.length = C.k ∧ ∀ d ∈ v, d < 4) →
      Inv Λ b0 → ∀ v, ¬ Λ v

end FCT.Dred
