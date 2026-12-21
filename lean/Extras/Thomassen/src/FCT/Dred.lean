import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find

/-!
# D-reducibility checker on ring vectors (pilot version)

A ring vector is a list `v` of colors (`0..3`, Klein group under `^^^`), one per ring position.
For a color sum `c ∈ {1,2,3}`, an *admissible partition* `B` of the positions (`Adm`) is what
Kempe chains of sum `c` cut out of the ring (`FCT.Map.ringLink_*`): consecutive positions across
an edge of sum `c` are together, a block uses one color pair, blocks do not cross.
A set `Λ` of ring vectors is *Kempe closed* (`KClosed`) if for every `v ∈ Λ` and every `c` some
admissible partition has all its flips in `Λ`.

`dcheck` runs the classical fixpoint: start from the proper ring vectors that are not in the good
set `T` (bit mask over codes `enc v`), and remove a vector when for some `c` every admissible
partition (`gen`, pruned search) has a flip already removed or good. `dcheck_sound`: if it ends
with nothing left, every Kempe-closed set of proper vectors outside `T` is empty.

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Dred

/-- Entry `i` of a list (0 outside). -/
def get (v : List ℕ) (i : ℕ) : ℕ := v.getD i 0

theorem get_map_range {k i : ℕ} (g : ℕ → ℕ) (h : i < k) : get ((List.range k).map g) i = g i := by
  simp [get, h]

theorem get_take {l : List ℕ} {n j : ℕ} (h : j < n) : get (l.take n) j = get l j := by
  simp only [get, List.getD_eq_getElem?_getD, List.getElem?_take, h, if_true]

theorem get_append_last {l : List ℕ} {j : ℕ} (a : ℕ) (h : j < l.length) :
    get (l ++ [a]) j = get l j := by
  simp only [get, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- Flip `⊕ c` at the positions selected by `S`. -/
def flipL (v : List ℕ) (c : ℕ) (S : ℕ → Bool) : List ℕ :=
  (List.range v.length).map (fun i => if S i then get v i ^^^ c else get v i)

theorem flipL_length (v : List ℕ) (c : ℕ) (S : ℕ → Bool) : (flipL v c S).length = v.length := by
  simp [flipL]

theorem get_flipL {v : List ℕ} {c : ℕ} {S : ℕ → Bool} {i : ℕ} (h : i < v.length) :
    get (flipL v c S) i = if S i then get v i ^^^ c else get v i :=
  get_map_range _ h

/-- An admissible partition of the ring positions for color sum `c`. -/
structure Adm (v : List ℕ) (c : ℕ) (B : ℕ → ℕ → Prop) : Prop where
  equiv : Equivalence B
  edge : ∀ i, i + 1 < v.length → get v (i + 1) ^^^ get v i = c → B (i + 1) i
  wrap : 0 < v.length → get v 0 ^^^ get v (v.length - 1) = c → B 0 (v.length - 1)
  cls : ∀ i j, i < v.length → j < v.length → B i j →
    get v i ^^^ get v j = 0 ∨ get v i ^^^ get v j = c
  noncross : ∀ i j l m, i < j → j < l → l < m → m < v.length → B i l → B j m → B i j

/-- Kempe closed sets of ring vectors. -/
def KClosed (Λ : List ℕ → Prop) : Prop :=
  ∀ v, Λ v → ∀ c, 1 ≤ c → c ≤ 3 → ∃ B, Adm v c B ∧
    ∀ S : ℕ → Bool, (∀ i j, i < v.length → j < v.length → B i j → S i = S j) → Λ (flipL v c S)

/-! ### Codes -/

/-- Base-4 code of a ring vector. -/
def enc : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 4 * enc l

/-- Decode `k` base-4 digits. -/
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x % 4 :: dec k (x / 4)

theorem dec_enc : ∀ v : List ℕ, (∀ d ∈ v, d < 4) → dec v.length (enc v) = v
  | [], _ => rfl
  | d :: l, h => by
    have hd : d < 4 := h d (by simp)
    have hl := dec_enc l (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, dec, enc]
    rw [show (d + 4 * enc l) % 4 = d by omega, show (d + 4 * enc l) / 4 = enc l by omega, hl]

/-! ### Canonical labelling of a partition -/

section Canon

open Classical

variable (B : ℕ → ℕ → Prop) (hB : Equivalence B)

/-- Smallest position in the block of `i`. -/
noncomputable def canon (i : ℕ) : ℕ := Nat.find (⟨i, hB.refl i⟩ : ∃ j, B i j)

theorem canon_le (i : ℕ) : canon B hB i ≤ i := Nat.find_min' _ (hB.refl i)

theorem canon_rel (i : ℕ) : B i (canon B hB i) := Nat.find_spec (⟨i, hB.refl i⟩ : ∃ j, B i j)

theorem canon_eq_of {i j : ℕ} (h : B i j) : canon B hB i = canon B hB j := by
  apply le_antisymm
  · exact Nat.find_min' _ (hB.trans h (canon_rel B hB j))
  · exact Nat.find_min' _ (hB.trans (hB.symm h) (canon_rel B hB i))

theorem rel_of_canon_eq {i j : ℕ} (h : canon B hB i = canon B hB j) : B i j := by
  have h1 := canon_rel B hB i
  have h2 := canon_rel B hB j
  rw [h] at h1
  exact hB.trans h1 (hB.symm h2)

theorem canon_canon (i : ℕ) : canon B hB (canon B hB i) = canon B hB i :=
  (canon_eq_of B hB (canon_rel B hB i)).symm

end Canon

/-! ### The two color pairs, and labellings of the first pair -/

/-- Position `i` uses the color pair `{v₀, v₀ ⊕ c}` of position `0`. -/
def typ (v : List ℕ) (c i : ℕ) : Bool := get v i ^^^ get v 0 == 0 || get v i ^^^ get v 0 == c

theorem xor_pair_iff : ∀ x, x < 4 → ∀ y, y < 4 → ∀ z, z < 4 → ∀ c, c < 4 →
    (x ^^^ y = 0 ∨ x ^^^ y = c) → ((x ^^^ z = 0 ∨ x ^^^ z = c) ↔ (y ^^^ z = 0 ∨ y ^^^ z = c)) := by
  have H : ∀ x y z c : Fin 4, (x.val ^^^ y.val = 0 ∨ x.val ^^^ y.val = c.val) →
      ((x.val ^^^ z.val = 0 ∨ x.val ^^^ z.val = c.val) ↔
        (y.val ^^^ z.val = 0 ∨ y.val ^^^ z.val = c.val)) := by decide
  intro x hx y hy z hz c hc
  exact H ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨c, hc⟩

/-- Related positions have the same type. -/
theorem typ_eq {v : List ℕ} {c : ℕ} {B : ℕ → ℕ → Prop} (hA : Adm v c B) (hv : ∀ d ∈ v, d < 4)
    (hc : c < 4) {i j : ℕ} (hi : i < v.length) (hj : j < v.length) (h : B i j) :
    typ v c i = typ v c j := by
  have g : ∀ t, get v t < 4 := fun t => by
    unfold get; rw [List.getD_eq_getElem?_getD]
    cases h' : v[t]? with
    | none => simp
    | some d => simp only [Option.getD_some]; exact hv d (List.mem_of_getElem? h')
  have := xor_pair_iff _ (g i) _ (g j) _ (g 0) _ hc (hA.cls i j hi hj h)
  unfold typ
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq]
  exact this

/-- May position `pre.length` get label `L`? First-pair positions get a partition label,
second-pair positions their own index. -/
def okStep (v : List ℕ) (c : ℕ) (pre : List ℕ) (L : ℕ) : Bool :=
  let i := pre.length
  if typ v c i then
    (L == i || (List.range i).any (fun j => typ v c j && get pre j == L)) &&
    (i == 0 || !(get v i ^^^ get v (i - 1) == c) || L == get pre (i - 1)) &&
    (List.range i).all (fun a => (List.range i).all (fun b => (List.range i).all (fun l =>
      !(a < b && b < l && typ v c a && typ v c b && typ v c l) || !(get pre a == get pre l) ||
        !(L == get pre b) || get pre a == get pre b)))
  else L == i

/-- The wrap-around edge between the last and the first position. -/
def wrapOK (v : List ℕ) (c : ℕ) (lab : List ℕ) : Bool :=
  !(get v 0 ^^^ get v (v.length - 1) == c) || get lab 0 == get lab (v.length - 1)

def genAux (v : List ℕ) (c : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, pre => if wrapOK v c pre then [pre] else []
  | f + 1, pre => (List.range (pre.length + 1)).flatMap
      (fun L => if okStep v c pre L then genAux v c f (pre ++ [L]) else [])

/-- Candidate labellings of the first color pair. -/
def gen (v : List ℕ) (c : ℕ) : List (List ℕ) := genAux v c v.length []

/-- The labelling read off an admissible partition. -/
noncomputable def labOf (v : List ℕ) (c : ℕ) {B : ℕ → ℕ → Prop} (hA : Adm v c B) : List ℕ :=
  (List.range v.length).map (fun i => if typ v c i then canon B hA.equiv i else i)

/-- The labelling of an admissible partition is generated. -/
theorem mem_gen {v : List ℕ} {c : ℕ} {B : ℕ → ℕ → Prop} (hA : Adm v c B)
    (hv : ∀ d ∈ v, d < 4) (hc : c < 4) : labOf v c hA ∈ gen v c := by
  set k := v.length with hk
  set lab := labOf v c hA with hlab
  have hlen : lab.length = k := by simp [lab, labOf]; rfl
  have hget : ∀ i, i < k → get lab i = if typ v c i then canon B hA.equiv i else i :=
    fun i h => get_map_range _ h
  have ht0 : ∀ i j, i < k → j < k → B i j → typ v c i = typ v c j :=
    fun i j hi hj h => typ_eq hA hv hc hi hj h
  have hcan : ∀ i, i < k → typ v c i = true → canon B hA.equiv i < k ∧
      typ v c (canon B hA.equiv i) = true := by
    intro i hi ht
    have hlt : canon B hA.equiv i < k := lt_of_le_of_lt (canon_le _ _ i) hi
    exact ⟨hlt, (ht0 _ _ hi hlt (canon_rel B hA.equiv i)) ▸ ht⟩
  suffices H : ∀ f n, n + f = k → lab ∈ genAux v c f (lab.take n) by
    have := H k 0 (by omega); simpa [gen] using this
  intro f
  induction f with
  | zero =>
    intro n hn
    have : lab.take n = lab := List.take_of_length_le (by omega)
    rw [this]
    simp only [genAux]
    have hw : wrapOK v c lab = true := by
      unfold wrapOK
      by_cases hk0 : k = 0
      · simp [hk0, ← hk]
      by_cases hc' : get v 0 ^^^ get v (v.length - 1) = c
      · have hB := hA.wrap (by omega) hc'
        have e := ht0 _ _ (by omega) (by omega) hB
        have t0 : typ v c 0 = true := by simp [typ]
        rw [hget 0 (by omega), hget _ (by omega), ← e]
        simp [canon_eq_of B hA.equiv hB, t0]
      · simp [hc']
    simp [hw]
  | succ f ih =>
    intro n hn
    have hn' : n < k := by omega
    have htake : (lab.take n).length = n := by simp [hlen]; omega
    have gp : ∀ j, j < n → get (lab.take n) j = if typ v c j then canon B hA.equiv j else j :=
      fun j hj => by rw [get_take hj, hget j (by omega)]
    set L := if typ v c n then canon B hA.equiv n else n with hL
    simp only [genAux, List.mem_flatMap, List.mem_range]
    refine ⟨L, by
      rw [htake, hL]; split_ifs
      · exact Nat.lt_succ_of_le (canon_le _ _ n)
      · omega, ?_⟩
    have hok : okStep v c (lab.take n) L = true := by
      unfold okStep
      simp only [htake]
      by_cases hty : typ v c n = true
      · rw [if_pos hty]
        have hLn : L = canon B hA.equiv n := by rw [hL, if_pos hty]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
          List.any_eq_true, List.mem_range, Bool.not_eq_true', beq_eq_false_iff_ne]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rcases Nat.eq_or_lt_of_le (canon_le B hA.equiv n) with h | h
          · exact Or.inl (hLn.trans h)
          · right
            obtain ⟨-, htc⟩ := hcan n hn' hty
            refine ⟨canon B hA.equiv n, h, ?_⟩
            rw [htc, gp _ h, if_pos htc, canon_canon, hLn]; simp
        · by_cases h0 : n = 0
          · exact Or.inl (Or.inl h0)
          by_cases hc' : get v n ^^^ get v (n - 1) = c
          · right
            have := hA.edge (n - 1) (by omega) (by rwa [show n - 1 + 1 = n by omega])
            rw [show n - 1 + 1 = n by omega] at this
            have e := ht0 _ _ hn' (by omega) this
            rw [gp _ (by omega), ← e, if_pos hty, hLn]
            exact canon_eq_of B hA.equiv this
          · exact Or.inl (Or.inr hc')
        · intro a ha b hb l hl
          by_cases h1 : (a < b && b < l && typ v c a && typ v c b && typ v c l) = true
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            obtain ⟨⟨⟨⟨hab, hbl⟩, hta⟩, htb⟩, htl⟩ := h1
            rw [gp a ha, gp l hl, gp b hb, if_pos hta, if_pos htl, if_pos htb]
            by_cases h2 : canon B hA.equiv a = canon B hA.equiv l
            · by_cases h3 : L = canon B hA.equiv b
              · right
                rw [hLn] at h3
                exact canon_eq_of B hA.equiv (hA.noncross a b l n hab hbl hl hn'
                  (rel_of_canon_eq B hA.equiv h2) (rel_of_canon_eq B hA.equiv h3.symm))
              · exact Or.inl (Or.inr h3)
            · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inl (Or.inl (Or.inl (by simpa using h1)))
      · rw [if_neg hty]
        simp [hL, hty]
    rw [hok, if_pos rfl]
    have hgn : get lab n = L := by rw [hL]; exact hget n hn'
    have : lab.take n ++ [L] = lab.take (n + 1) := by
      rw [← hgn]
      simp only [get, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some, List.take_succ,
        List.getElem?_eq_getElem (by omega)]
      rfl
    rw [this]
    exact ih (n + 1) (by omega)

/-! ### Labels of the second color pair: not separated by a first-pair block -/

/-- Is the interval `(y₁, y₂)` cut by a first-pair block (one member inside, one outside)? -/
def cutBy (v : List ℕ) (c : ℕ) (lab : List ℕ) (y₁ y₂ : ℕ) : Bool :=
  (List.range v.length).any (fun a => (List.range v.length).any (fun b =>
    typ v c a && typ v c b && get lab a == get lab b && y₁ < a && a < y₂ && (b < y₁ || y₂ < b)))

def notSep (v : List ℕ) (c : ℕ) (lab : List ℕ) (y y' : ℕ) : Bool :=
  if y ≤ y' then !cutBy v c lab y y' else !cutBy v c lab y' y

def minL (init : ℕ) : List ℕ → ℕ
  | [] => init
  | a :: l => min a (minL init l)

theorem minL_le_init (init : ℕ) : ∀ l, minL init l ≤ init
  | [] => le_rfl
  | a :: l => le_trans (min_le_right _ _) (minL_le_init init l)

theorem minL_le_mem (init : ℕ) : ∀ l, ∀ x ∈ l, minL init l ≤ x
  | [], x, h => absurd h (by simp)
  | a :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (minL_le_mem init l x h)

/-- One round of minimum propagation over "not separated". -/
def kstep (v : List ℕ) (c : ℕ) (lab cur : List ℕ) : List ℕ :=
  (List.range v.length).map (fun y => if typ v c y then get lab y else
    minL (get cur y) (((List.range v.length).filter
      (fun y' => !typ v c y' && notSep v c lab y y')).map (get cur)))

/-- Final labels: first pair from `lab`, second pair by one propagation round. -/
def klab (v : List ℕ) (c : ℕ) (lab : List ℕ) : List ℕ :=
  kstep v c lab ((List.range v.length).map (fun y => if typ v c y then get lab y else y + v.length))

def kfix (v : List ℕ) (c : ℕ) (lab : List ℕ) : Bool := kstep v c lab (klab v c lab) == klab v c lab

/-- At a fixpoint, the labels are constant on "not separated" pairs of the second pair. -/
theorem klab_eq_of_fix {v : List ℕ} {c : ℕ} {lab : List ℕ} (hf : kfix v c lab = true)
    {y y' : ℕ} (hy : y < v.length) (hy' : y' < v.length) (ty : typ v c y = false)
    (ty' : typ v c y' = false) (hs : notSep v c lab y y' = true) :
    get (klab v c lab) y = get (klab v c lab) y' := by
  simp only [kfix, beq_iff_eq] at hf
  set K := klab v c lab
  have hsym : notSep v c lab y' y = true := by
    unfold notSep at hs ⊢
    rcases lt_trichotomy y y' with h | rfl | h
    · rw [if_neg (by omega)]; rwa [if_pos h.le] at hs
    · exact hs
    · rw [if_pos h.le]; rwa [if_neg (by omega)] at hs
  have le1 : ∀ u w, u < v.length → w < v.length → typ v c u = false → typ v c w = false →
      notSep v c lab u w = true → get K u ≤ get K w := by
    intro u w hu hw tu tw h
    have : get (kstep v c lab K) u = get K u := congrArg (fun l => get l u) hf
    rw [← this]
    unfold kstep
    rw [get_map_range _ hu, if_neg (by simp [tu])]
    apply minL_le_mem
    simp only [List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨w, ⟨hw, by simp [tw, h]⟩, rfl⟩
  exact le_antisymm (le1 _ _ hy hy' ty ty' hs) (le1 _ _ hy' hy ty' ty hsym)

theorem klab_typ {v : List ℕ} {c : ℕ} {lab : List ℕ} {y : ℕ} (hy : y < v.length)
    (ty : typ v c y = true) : get (klab v c lab) y = get lab y := by
  unfold klab kstep; rw [get_map_range _ hy, if_pos ty]

/-- Admissible partitions never relate second-pair positions across a first-pair block. -/
theorem notSep_of_rel {v : List ℕ} {c : ℕ} {B : ℕ → ℕ → Prop} (hA : Adm v c B)
    (hv : ∀ d ∈ v, d < 4) (hc : c < 4) {y y' : ℕ} (hy : y < v.length) (hy' : y' < v.length)
    (ty : typ v c y = false) (h : B y y') : notSep v c (labOf v c hA) y y' = true := by
  have key : ∀ u w, u < v.length → w < v.length → u ≤ w → typ v c u = false → B u w →
      cutBy v c (labOf v c hA) u w = false := by
    intro u w hu hw huw tu hB
    unfold cutBy
    rw [List.any_eq_false]; intro a ha; rw [List.mem_range] at ha
    intro hany
    obtain ⟨b, hb, hcond⟩ := List.any_eq_true.1 hany
    rw [List.mem_range] at hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hcond
    obtain ⟨⟨⟨⟨⟨ta, tb⟩, hab⟩, hua⟩, haw⟩, hbo⟩ := hcond
    simp only [labOf, get_map_range _ ha, get_map_range _ hb, if_pos ta, if_pos tb] at hab
    have hBab := rel_of_canon_eq B hA.equiv hab
    have hcross : B u a := by
      rcases hbo with hbu | hwb
      · -- b < u < a < w
        have := hA.noncross b u a w hbu hua haw hw (hA.equiv.symm hBab) hB
        have := typ_eq hA hv hc hb hu this
        rw [tb, tu] at this; exact absurd this (by simp)
      · exact hA.noncross u a w b hua haw hwb hb hB hBab
    have := typ_eq hA hv hc hu ha hcross
    rw [tu, ta] at this; exact absurd this (by simp)
  unfold notSep
  have ty' : typ v c y' = false := (typ_eq hA hv hc hy hy' h) ▸ ty
  split_ifs with hle
  · simp [key y y' hy hy' hle ty h]
  · simp [key y' y hy' hy (by omega) ty' (hA.equiv.symm h)]

/-! ### The fixpoint -/

/-- `v` can leave the bad set: for some `c`, every first-pair labelling has a flip (constant on
its blocks and on the second-pair classes) outside the bad set. -/
def removable (bad : ℕ) (v : List ℕ) : Bool :=
  (List.range 3).any fun c' =>
    (gen v (c' + 1)).all fun lab =>
      let K := klab v (c' + 1) lab
      let Ls := K.dedup
      kfix v (c' + 1) lab &&
      (List.range (2 ^ Ls.length)).any fun r =>
        !bad.testBit (enc (flipL v (c' + 1) (fun i => r.testBit (Ls.idxOf (get K i)))))

/-- One sweep over all codes below `4^k` (fuel), removing what can be removed. -/
def sweep (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, bad => bad
  | f + 1, x, bad =>
    sweep k f (x + 1) (if bad.testBit x && removable bad (dec k x) then bad ^^^ 2 ^ x else bad)

def rounds (k : ℕ) : ℕ → ℕ → ℕ
  | 0, bad => bad
  | r + 1, bad => rounds k r (sweep k (4 ^ k) 0 bad)

/-- **The D-reducibility check**: after `R` rounds nothing is left. -/
def dcheck (k bad0 R : ℕ) : Bool := rounds k R bad0 == 0

/-! ### Soundness -/

section Sound

variable (k : ℕ) (Λ : List ℕ → Prop)

/-- Every vector of `Λ` is still in the bad set. -/
def Inv (bad : ℕ) : Prop := ∀ v, Λ v → bad.testBit (enc v) = true

variable {k Λ}

theorem removable_sound (hK : KClosed Λ) (hlen : ∀ v, Λ v → v.length = k ∧ ∀ d ∈ v, d < 4)
    {bad : ℕ} (hI : Inv Λ bad) {v : List ℕ} (hv : Λ v) (hr : removable bad v = true) : False := by
  simp only [removable, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_true] at hr
  obtain ⟨c', hc', hall⟩ := hr
  obtain ⟨B, hA, hS⟩ := hK v hv (c' + 1) (by omega) (by omega)
  have h4 := (hlen v hv).2
  obtain ⟨hfix, r, -, hr⟩ := hall _ (mem_gen hA h4 (by omega))
  set lab := labOf v (c' + 1) hA
  set K := klab v (c' + 1) lab
  have hsat : ∀ i j, i < v.length → j < v.length → B i j →
      (fun i => r.testBit (K.dedup.idxOf (get K i))) i =
        (fun i => r.testBit (K.dedup.idxOf (get K i))) j := by
    intro i j hi hj hB
    have e : get K i = get K j := by
      have ht := typ_eq hA h4 (by omega) hi hj hB
      cases hti : typ v (c' + 1) i
      · exact klab_eq_of_fix hfix hi hj hti (ht ▸ hti)
          (notSep_of_rel hA h4 (by omega) hi hj hti hB)
      · rw [klab_typ hi hti, klab_typ hj (ht ▸ hti)]
        simp only [lab, labOf, get_map_range _ hi, get_map_range _ hj, if_pos hti,
          if_pos (ht ▸ hti)]
        exact canon_eq_of B hA.equiv hB
    simp only [e]
  have := hI _ (hS _ hsat)
  rw [this] at hr; exact absurd hr (by simp)

theorem testBit_xor_pow (bad x y : ℕ) :
    (bad ^^^ 2 ^ x).testBit y = (bad.testBit y ^^ decide (y = x)) := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : y = x
  · simp [h]
  · simp [h, Ne.symm h]

theorem sweep_inv (hK : KClosed Λ) (hlen : ∀ v, Λ v → v.length = k ∧ ∀ d ∈ v, d < 4) :
    ∀ f x bad, Inv Λ bad → Inv Λ (sweep k f x bad) := by
  intro f
  induction f with
  | zero => intro x bad h; exact h
  | succ f ih =>
    intro x bad h
    apply ih
    by_cases hx : (bad.testBit x && removable bad (dec k x)) = true
    · rw [if_pos hx]
      intro v hv
      rw [testBit_xor_pow, h v hv]
      have : enc v ≠ x := by
        intro e
        have hd := dec_enc v (hlen v hv).2
        rw [(hlen v hv).1, e] at hd
        simp only [Bool.and_eq_true] at hx
        rw [hd] at hx
        exact removable_sound hK hlen h hv hx.2
      simp [this]
    · rw [if_neg hx]; exact h

theorem rounds_inv (hK : KClosed Λ) (hlen : ∀ v, Λ v → v.length = k ∧ ∀ d ∈ v, d < 4) :
    ∀ R bad, Inv Λ bad → Inv Λ (rounds k R bad) := by
  intro R
  induction R with
  | zero => intro bad h; exact h
  | succ R ih => intro bad h; exact ih _ (sweep_inv hK hlen _ _ _ h)

/-- **Soundness of the D-check.** -/
theorem dcheck_sound {bad0 R : ℕ} (hc : dcheck k bad0 R = true) (hK : KClosed Λ)
    (hlen : ∀ v, Λ v → v.length = k ∧ ∀ d ∈ v, d < 4) (h0 : Inv Λ bad0) : ∀ v, ¬ Λ v := by
  intro v hv
  have := rounds_inv hK hlen R bad0 h0 v hv
  simp only [dcheck, beq_iff_eq] at hc
  rw [hc, Nat.zero_testBit] at this
  exact absurd this (by simp)

end Sound

end FCT.Dred

namespace FCT.Dred

/-! ### Certificate chains: the fixpoint split into independent small checks -/

/-- Remove the codes `xs` one by one from `b`, each removable at its turn, ending at `b'`. -/
def stepsOK (k : ℕ) : ℕ → List ℕ → ℕ → Bool
  | b, [], b' => b == b'
  | b, x :: xs, b' => (b.testBit x && removable b (dec k x)) && stepsOK k (b ^^^ 2 ^ x) xs b'

theorem stepsOK_inv {k : ℕ} {Λ : List ℕ → Prop} (hK : KClosed Λ)
    (hlen : ∀ v, Λ v → v.length = k ∧ ∀ d ∈ v, d < 4) :
    ∀ xs b b', stepsOK k b xs b' = true → Inv Λ b → Inv Λ b' := by
  intro xs
  induction xs with
  | nil => intro b b' h hI; simp only [stepsOK, beq_iff_eq] at h; subst h; exact hI
  | cons x xs ih =>
    intro b b' h hI
    simp only [stepsOK, Bool.and_eq_true] at h
    obtain ⟨⟨hb, hr⟩, hrest⟩ := h
    apply ih _ _ hrest
    intro v hv
    rw [testBit_xor_pow, hI v hv]
    have : enc v ≠ x := by
      intro e
      have hd := dec_enc v (hlen v hv).2
      rw [(hlen v hv).1, e] at hd
      rw [hd] at hr
      exact removable_sound hK hlen hI hv hr
    simp [this]

theorem inv_zero {Λ : List ℕ → Prop} (h : Inv Λ 0) : ∀ v, ¬ Λ v := by
  intro v hv; have := h v hv; simp at this

end FCT.Dred
