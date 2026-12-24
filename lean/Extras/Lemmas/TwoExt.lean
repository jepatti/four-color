module

public import Traces.Shapes
public import Traces.Table

@[expose] public section

/-!
# Stromquist's 2-extension theorem (trace layer), part 1: tail surgery

Generic facts about matching a trace `e ++ t` against a bracket word `u ++ v`
when the prefix `e` is replaced: the tail only sees the stack of open chords
left by the prefix.  Two surgeries on the tail word are needed:

* `flipW M`: flip the parity bits of the open chords marked in the mask `M`;
* `mergeA c k d`: two adjacent open chords (stack depth `d`, `d+1`) are joined
  into one chord running between their two tail ends.
-/

namespace Traces

theorem length_of_fits' : ∀ (w : Word) (lb : List Bool) (et : List Color),
    fits lb et w = true → w.length = et.length := fun w lb et h =>
  fits_length et lb w h

/-! ### Bit flips -/

def xorS : List Bool → List Bool → List Bool
  | m :: M, s :: S => xor m s :: xorS M S
  | _, _ => []

def flipW : List Bool → Word → Word
  | _, [] => []
  | M, .opn :: w => .opn :: flipW (false :: M) w
  | M, .skip :: w => .skip :: flipW M w
  | m :: M, .same :: w => (if m then .diff else .same) :: flipW M w
  | m :: M, .diff :: w => (if m then .same else .diff) :: flipW M w
  | [], s :: w => s :: w

theorem xorS_length : ∀ (M S : List Bool), M.length = S.length → (xorS M S).length = S.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | m :: M, s :: S, h => by simp [xorS, xorS_length M S (by simpa using h)]

theorem xorS_xorS : ∀ (M S : List Bool), M.length = S.length → xorS M (xorS M S) = S
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | m :: M, s :: S, h => by simp [xorS, xorS_xorS M S (by simpa using h)]

theorem fits_flipW : ∀ (w : Word) (M S : List Bool) (t : List Color),
    M.length = S.length → fits (xorS M S) t (flipW M w) = fits S t w := by
  intro w
  induction w with
  | nil =>
    intro M S t h
    cases t with
    | nil =>
      cases M <;> cases S <;> simp_all [xorS, flipW]
    | cons e t => simp [flipW]
  | cons s w ih =>
    intro M S t h
    cases t with
    | nil => cases s <;> cases M <;> simp [flipW]
    | cons e t =>
      cases s with
      | opn =>
        have h1 := ih (false :: M) (false :: S) t (by simp [h])
        have h2 := ih (false :: M) (true :: S) t (by simp [h])
        cases e <;> simp_all [flipW, step, xorS]
      | skip =>
        cases e <;> simp_all [flipW, step]
      | same =>
        cases M with
        | nil =>
          cases S with
          | nil => cases e <;> simp [flipW, step, xorS]
          | cons _ _ => simp at h
        | cons m M =>
          cases S with
          | nil => simp at h
          | cons b S =>
            have := ih M S t (by simpa using h)
            cases e <;> cases m <;> cases b <;> simp_all [flipW, step, xorS]
      | diff =>
        cases M with
        | nil =>
          cases S with
          | nil => cases e <;> simp [flipW, step, xorS]
          | cons _ _ => simp at h
        | cons m M =>
          cases S with
          | nil => simp at h
          | cons b S =>
            have := ih M S t (by simpa using h)
            cases e <;> cases m <;> cases b <;> simp_all [flipW, step, xorS]

/-! ### Joining two open chords -/

/-- Insert two entries at stack depth `d`. -/
def ins : ℕ → Bool → Bool → List Bool → List Bool
  | 0, x, y, S => x :: y :: S
  | d + 1, x, y, s :: S => s :: ins d x y S
  | _ + 1, x, y, [] => [x, y]

/-- Second phase: after the first joined end became a `opn`, fix the parity of the
pop that closes the second joined chord (`k` = chords opened in the tail since). -/
def mergeB (f : Bool) : ℕ → Word → Word
  | _, [] => []
  | k, .opn :: w => .opn :: mergeB f (k + 1) w
  | k, .skip :: w => .skip :: mergeB f k w
  | k + 1, .same :: w => .same :: mergeB f k w
  | k + 1, .diff :: w => .diff :: mergeB f k w
  | 0, .same :: w => (if f then .diff else .same) :: w
  | 0, .diff :: w => (if f then .same else .diff) :: w

/-- Join the open chords at stack depths `d` and `d + 1`: the pop closing the first
becomes a `opn`, and the pop closing the second now closes it. -/
def mergeA (c : Bool) : ℕ → ℕ → Word → Word
  | _, _, [] => [.opn]
  | k, d, .opn :: w => .opn :: mergeA c (k + 1) d w
  | k, d, .skip :: w => .skip :: mergeA c k d w
  | k + 1, d, .same :: w => .same :: mergeA c k d w
  | k + 1, d, .diff :: w => .diff :: mergeA c k d w
  | 0, d + 1, .same :: w => .same :: mergeA c 0 d w
  | 0, d + 1, .diff :: w => .diff :: mergeA c 0 d w
  | 0, 0, .same :: w => .opn :: mergeB c 0 w
  | 0, 0, .diff :: w => .opn :: mergeB (!c) 0 w

theorem fits_mergeB : ∀ (w : Word) (T : List Bool) (y z : Bool) (R : List Bool)
    (t : List Color),
    fits (T ++ z :: R) t (mergeB (xor y z) T.length w) = fits (T ++ y :: R) t w := by
  intro w
  induction w with
  | nil =>
    intro T y z R t
    cases t
    · cases T <;> rfl
    · simp [mergeB]
  | cons s w ih =>
    intro T y z R t
    cases t with
    | nil => cases s <;> cases T <;> simp [mergeB]
    | cons e t =>
      cases s with
      | opn =>
        have h1 := ih (false :: T) y z R t
        have h2 := ih (true :: T) y z R t
        cases e <;> simp_all [mergeB, step]
      | skip =>
        have h1 := ih T y z R t
        cases e <;> simp_all [mergeB, step]
      | same =>
        cases T with
        | nil => cases e <;> cases y <;> cases z <;> simp [mergeB, step]
        | cons b T =>
          have h1 := ih T y z R t
          cases e <;> cases b <;> simp_all [mergeB, step]
      | diff =>
        cases T with
        | nil => cases e <;> cases y <;> cases z <;> simp [mergeB, step]
        | cons b T =>
          have h1 := ih T y z R t
          cases e <;> cases b <;> simp_all [mergeB, step]

/-- The bit a color pushes. -/
def cbit : Color → Bool
  | .c3 => true
  | _ => false

theorem fits_mergeA : ∀ (w : Word) (c : Bool) (T : List Bool) (d : ℕ) (S : List Bool)
    (t : List Color), d ≤ S.length →
    (fits (T ++ S) t (mergeA c T.length d w) = true ↔
      ∃ x, fits (T ++ ins d x (xor x c) S) t w = true) := by
  intro w
  induction w with
  | nil =>
    intro c T d S t hd
    cases t with
    | nil =>
      simp only [mergeA, fits_nil_cons, fits_nil_nil, Bool.false_eq_true, false_iff,
        not_exists, List.isEmpty_iff, List.append_eq_nil_iff, not_and]
      intro x _
      cases d <;> cases S <;> simp [ins]
    | cons e t =>
      simp only [mergeA]
      cases t with
      | nil =>
        cases e <;> simp [step] <;> intro x <;> cases d <;> cases S <;> simp [ins]
      | cons e' t =>
        cases e <;> simp [step] <;> intro x <;> cases d <;> cases S <;> simp [ins]
  | cons s w ih =>
    intro c T d S t hd
    cases t with
    | nil =>
      cases s <;> cases T <;> cases d <;> simp [mergeA]
    | cons e t =>
      cases s with
      | opn =>
        have h1 := ih c (false :: T) d S t hd
        have h2 := ih c (true :: T) d S t hd
        cases e <;> simp_all [mergeA, step]
      | skip =>
        have h1 := ih c T d S t hd
        cases e <;> simp_all [mergeA, step]
      | same =>
        cases T with
        | cons b T =>
          have h1 := ih c T d S t hd
          cases e <;> cases b <;> simp_all [mergeA, step]
        | nil =>
          cases d with
          | succ d =>
            cases S with
            | nil => simp at hd
            | cons b S =>
              have h1 := ih c [] d S t (by simpa using hd)
              cases e <;> cases b <;> simp_all [mergeA, step, ins]
          | zero =>
            have key := fun z y => fits_mergeB w [] y z S t
            simp only [List.nil_append, List.length_nil] at key
            cases e
            · simp [mergeA, step]
            · simp [mergeA, step]
            · constructor
              · intro h
                refine ⟨false, ?_⟩
                have := key false (xor false c)
                cases c <;> simp_all [mergeA, step, ins]
              · rintro ⟨x, h⟩
                have := key false (xor x c)
                cases x <;> cases c <;> simp_all [mergeA, step, ins]
            · constructor
              · intro h
                refine ⟨true, ?_⟩
                have := key true (xor true c)
                cases c <;> simp_all [mergeA, step, ins]
              · rintro ⟨x, h⟩
                have := key true (xor x c)
                cases x <;> cases c <;> simp_all [mergeA, step, ins]
      | diff =>
        cases T with
        | cons b T =>
          have h1 := ih c T d S t hd
          cases e <;> cases b <;> simp_all [mergeA, step]
        | nil =>
          cases d with
          | succ d =>
            cases S with
            | nil => simp at hd
            | cons b S =>
              have h1 := ih c [] d S t (by simpa using hd)
              cases e <;> cases b <;> simp_all [mergeA, step, ins]
          | zero =>
            have key := fun z y => fits_mergeB w [] y z S t
            simp only [List.nil_append, List.length_nil] at key
            cases e
            · simp [mergeA, step]
            · simp [mergeA, step]
            · constructor
              · intro h
                refine ⟨true, ?_⟩
                have := key false (xor true c)
                cases c <;> simp_all [mergeA, step, ins]
              · rintro ⟨x, h⟩
                have := key false (xor x c)
                cases x <;> cases c <;> simp_all [mergeA, step, ins]
            · constructor
              · intro h
                refine ⟨false, ?_⟩
                have := key true (xor false c)
                cases c <;> simp_all [mergeA, step, ins]
              · rintro ⟨x, h⟩
                have := key true (xor x c)
                cases x <;> cases c <;> simp_all [mergeA, step, ins]

/-! ### Tail transforms: bit flips, optionally after joining two chords -/

structure Xf where
  M : List Bool
  mg : Option (ℕ × Bool)

def applyX (X : Xf) (v : Word) : Word :=
  match X.mg with
  | none => flipW X.M v
  | some (d, c) => flipW X.M (mergeA c 0 d v)

def bigStack (X : Xf) (S : List Bool) (x : Bool) : List Bool :=
  match X.mg with
  | none => xorS X.M S
  | some (d, c) => ins d x (xor x c) (xorS X.M S)

def stackOK (X : Xf) (S : List Bool) : Bool :=
  decide (X.M.length = S.length) &&
    (match X.mg with
     | none => true
     | some (d, _) => decide (d ≤ S.length))

theorem fits_flipW' (w : Word) (M S : List Bool) (t : List Color)
    (h : M.length = S.length) : fits S t (flipW M w) = fits (xorS M S) t w := by
  have := fits_flipW w M (xorS M S) t (by rw [xorS_length M S h]; exact h)
  rwa [xorS_xorS M S h] at this

theorem fits_applyX (X : Xf) (S : List Bool) (t : List Color) (v : Word)
    (hX : stackOK X S = true) :
    fits S t (applyX X v) = true ↔ ∃ x, fits (bigStack X S x) t v = true := by
  unfold stackOK at hX
  obtain ⟨M, mg⟩ := X
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hX
  obtain ⟨hM, hd⟩ := hX
  cases mg with
  | none =>
    simp only [applyX, bigStack]
    rw [fits_flipW' v M S t hM]
    exact ⟨fun h => ⟨false, h⟩, fun ⟨_, h⟩ => h⟩
  | some dc =>
    obtain ⟨d, c⟩ := dc
    simp only [applyX, bigStack] at hd ⊢
    rw [fits_flipW' _ M S t hM]
    have := fits_mergeA v c [] d (xorS M S) t (by rw [xorS_length M S hM]; exact decide_eq_true_eq.mp hd)
    simpa using this

/-! ### Finite prefix tables -/

def nzColors : List Color := [.c1, .c2, .c3]
def allSyms : List Sym := [.opn, .skip, .same, .diff]

def words : ℕ → List (List Color)
  | 0 => [[]]
  | k + 1 => nzColors.flatMap fun c => (words k).map (c :: ·)

def gwords : ℕ → List Word
  | 0 => [[]]
  | k + 1 => allSyms.flatMap fun s => (gwords k).map (s :: ·)

theorem mem_words : ∀ (k : ℕ) (e : List Color), e.length = k → (∀ c ∈ e, c ≠ 0) → e ∈ words k
  | 0, [], _, _ => by simp [words]
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, [], h, _ => by simp at h
  | k + 1, c :: e, h, hnz => by
    simp only [words, List.mem_flatMap, List.mem_map]
    refine ⟨c, ?_, e, mem_words k e (by simpa using h) (fun x hx => hnz x (by simp [hx])), rfl⟩
    have := hnz c (by simp)
    cases c <;> simp_all [nzColors]

theorem mem_gwords : ∀ (k : ℕ) (u : Word), u.length = k → u ∈ gwords k
  | 0, [], _ => by simp [gwords]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, s :: u, h => by
    simp only [gwords, List.mem_flatMap, List.mem_map]
    exact ⟨s, by cases s <;> simp [allSyms], u, mem_gwords k u (by simpa using h), rfl⟩

def caseOK (kB kS : ℕ) (rel : List Color → List Color → Bool)
    (eB eS : List Color) (uB uS : Word) (X : Xf) : Bool :=
  match run [] eB uB with
  | none => true
  | some SB =>
    decide (uS.length = kS) &&
    (match run [] eS uS with
     | none => false
     | some SS => stackOK X SS && [false, true].any (fun x => decide (bigStack X SS x = SB))) &&
    (words kS).all (fun eS2 => match run [] eS2 uS with
      | none => true
      | some SS2 => stackOK X SS2 && [false, true].all (fun x => (words kB).any
          (fun eB2 => rel eB2 eS2 && decide (run [] eB2 uB = some (bigStack X SS2 x)))))

def lookupWit (tbl : List ((List Color × List Color × Word) × (Word × Xf)))
    (eB eS : List Color) (uB : Word) : Word × Xf :=
  ((tbl.find? fun r => decide (r.1 = (eB, eS, uB))).map Prod.snd).getD ([], ⟨[], none⟩)

def FC (kB kS : ℕ) (rel : List Color → List Color → Bool)
    (tbl : List ((List Color × List Color × Word) × (Word × Xf))) : Bool :=
  (words kB).all fun eB => (words kS).all fun eS => !(rel eB eS) ||
    (gwords kB).all fun uB =>
      caseOK kB kS rel eB eS uB (lookupWit tbl eB eS uB).1 (lookupWit tbl eB eS uB).2

theorem run_length : ∀ (S : List Bool) (e : List Color) (u : Word) (S' : List Bool),
    run S e u = some S' → e.length = u.length
  | S, [], [], _, _ => rfl
  | S, [], _ :: _, _, h => by simp [run] at h
  | S, _ :: _, [], _, h => by simp [run] at h
  | S, e :: es, s :: u, S', h => by
    simp only [run] at h
    cases hs : step e s S with
    | none => simp [hs] at h
    | some S'' => simp [hs] at h; simp [run_length S'' es u S' h]

/-- **Prefix replacement lift.**  If the finite table check passes, every
bracket word of a big trace `eB ++ t` yields one of the related small trace
`eS ++ t`, all of whose matches are related to matches of the original. -/
theorem lift_prefix {kB kS : ℕ} {rel : List Color → List Color → Bool}
    {tbl : List ((List Color × List Color × Word) × (Word × Xf))}
    (hFC : FC kB kS rel tbl = true)
    (eB eS t : List Color) (hB : eB.length = kB) (hS : eS.length = kS)
    (hnzB : ∀ c ∈ eB, c ≠ 0) (hnzS : ∀ c ∈ eS, c ≠ 0) (hrel : rel eB eS = true)
    (w : Word) (hw : fits [] (eB ++ t) w = true) :
    ∃ w', fits [] (eS ++ t) w' = true ∧ ∀ κ, fits [] κ w' = true →
      ∃ eS' eB' t', κ = eS' ++ t' ∧ eS'.length = kS ∧ eB'.length = kB ∧
        rel eB' eS' = true ∧ fits [] (eB' ++ t') w = true := by
  have hlw := length_of_fits' w [] (eB ++ t) hw
  set uB := w.take kB
  set v := w.drop kB
  have hwuv : w = uB ++ v := (List.take_append_drop kB w).symm
  have huB : uB.length = kB := by simp [uB, List.length_take]; simp at hlw; omega
  rw [hwuv, fits_append [] eB t uB v (by rw [hB, huB])] at hw
  cases hSB : run [] eB uB with
  | none => rw [hSB] at hw; simp at hw
  | some SB =>
    rw [hSB] at hw
    simp only [Option.elim] at hw
    -- the table entry
    have hall := hFC
    simp only [FC, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
    have hcase := hall eB (mem_words _ _ hB hnzB) eS (mem_words _ _ hS hnzS)
    rcases hcase with hcase | hcase
    · rw [hrel] at hcase; simp at hcase
    have hc := hcase uB (mem_gwords _ _ huB)
    set uS := (lookupWit tbl eB eS uB).1
    set X := (lookupWit tbl eB eS uB).2
    simp only [caseOK, hSB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨huS, h1⟩, h2⟩ := hc
    cases hSS : run [] eS uS with
    | none => rw [hSS] at h1; simp at h1
    | some SS =>
      rw [hSS] at h1
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hok, x, -, hx⟩ := h1
      refine ⟨uS ++ applyX X v, ?_, ?_⟩
      · rw [fits_append [] eS t uS _ (by rw [hS, huS]), hSS]
        simp only [Option.elim]
        exact (fits_applyX X SS t v hok).mpr ⟨x, by rw [hx]; exact hw⟩
      · intro κ hκ
        have hlk := length_of_fits' _ [] κ hκ
        set eS2 := κ.take kS
        set t2 := κ.drop kS
        have hκ2 : κ = eS2 ++ t2 := (List.take_append_drop kS κ).symm
        have heS2 : eS2.length = kS := by
          simp [eS2, List.length_take]; simp at hlk; omega
        have hnz2 : ∀ c ∈ eS2, c ≠ 0 := by
          intro c hc h0
          exact notMem_zero hκ (h0 ▸ List.mem_of_mem_take hc)
        rw [hκ2, fits_append [] eS2 t2 uS _ (by rw [heS2, huS])] at hκ
        cases hSS2 : run [] eS2 uS with
        | none => rw [hSS2] at hκ; simp at hκ
        | some SS2 =>
          rw [hSS2] at hκ
          simp only [Option.elim] at hκ
          have h3 := h2 eS2 (mem_words _ _ heS2 hnz2)
          rw [hSS2] at h3
          simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
            decide_eq_true_eq] at h3
          obtain ⟨hok2, hx2⟩ := h3
          obtain ⟨x2, hm2⟩ := (fits_applyX X SS2 t2 v hok2).mp hκ
          obtain ⟨eB2, heB2, hrel2, hrun2⟩ := hx2 x2 (by cases x2 <;> simp)
          refine ⟨eS2, eB2, t2, hκ2, heS2, ?_, hrel2, ?_⟩
          · have := run_length _ _ _ _ hrun2
            rw [this, huB]
          · rw [hwuv, fits_append [] eB2 t2 uB v
              (by rw [run_length _ _ _ _ hrun2]), hrun2]
            exact hm2

/-! ### Relational co-closure transfer -/

/-- Co-closure moves from a small trace `s` to a related big trace `b` when every
bracket word of a big trace yields one of the related small trace whose matches are
all related to matches of the big one (`hlift`). -/
theorem leads_transfer_rel {P Q : List Color → Prop} (T : List Color → List Color → Prop)
    (hPQ : ∀ s b, T s b → P s → Q b)
    (hperm : ∀ (g : Ren) s b, T s b → T (s.map g) (b.map g))
    (hlift : ∀ s b, T s b → ∀ w, fits [] b w = true →
      ∃ w', fits [] s w' = true ∧ ∀ κ, fits [] κ w' = true →
        ∃ b', T κ b' ∧ fits [] b' w = true)
    {s b : List Color} (hT : T s b) (h : Leads P s) : Leads Q b := by
  intro P' hP' hPb
  have hcl : Closed (fun x => ∃ y, T x y ∧ P' y) := by
    intro x ⟨y, hxy, hy⟩
    obtain ⟨hpy, w, hm, hall⟩ := hP' y hy
    refine ⟨fun g => ⟨y.map g, hperm g x y hxy, hpy g⟩, ?_⟩
    obtain ⟨w', hw', hall'⟩ := hlift x y hxy w hm
    exact ⟨w', hw', fun κ hκ => by
      obtain ⟨b', hT', hm'⟩ := hall' κ hκ
      exact ⟨b', hT', hall b' hm'⟩⟩
  obtain ⟨s', hPs', y, hTy, hP'y⟩ := h _ hcl ⟨b, hT, hPb⟩
  exact ⟨y, hPQ s' y hTy hPs', hP'y⟩

/-- Small trace `s = eS ++ t` related to big trace `b = eB ++ t` through the prefixes. -/
def Trel (kB kS : ℕ) (rel : List Color → List Color → Bool) (s b : List Color) : Prop :=
  ∃ eS eB t, s = eS ++ t ∧ b = eB ++ t ∧ eS.length = kS ∧ eB.length = kB ∧ rel eB eS = true

theorem Trel_lift {kB kS : ℕ} {rel : List Color → List Color → Bool}
    {tbl : List ((List Color × List Color × Word) × (Word × Xf))}
    (hFC : FC kB kS rel tbl = true)
    (hnz : ∀ eB eS, rel eB eS = true → (∀ c ∈ eB, c ≠ 0) ∧ (∀ c ∈ eS, c ≠ 0))
    (s b : List Color) (hT : Trel kB kS rel s b) (w : Word) (hw : fits [] b w = true) :
    ∃ w', fits [] s w' = true ∧ ∀ κ, fits [] κ w' = true →
      ∃ b', Trel kB kS rel κ b' ∧ fits [] b' w = true := by
  obtain ⟨eS, eB, t, rfl, rfl, hS, hB, hr⟩ := hT
  obtain ⟨hnzB, hnzS⟩ := hnz eB eS hr
  obtain ⟨w', hw', hall⟩ := lift_prefix hFC eB eS t hB hS hnzB hnzS hr w hw
  refine ⟨w', hw', fun κ hκ => ?_⟩
  obtain ⟨eS', eB', t', rfl, h1, h2, h3, h4⟩ := hall κ hκ
  exact ⟨eB' ++ t', ⟨eS', eB', t', rfl, rfl, h1, h2, h3⟩, h4⟩

/-! ### The 2-extension

Ring of `A` (read from the extension spot): `v1, v0, v4, …`, trace `a :: b :: t`.
Ring of `B`: `v1, v2, v3, v4, …`, trace `p :: q :: r :: t`; `v0` is now interior,
adjacent to `v1 … v4`.  With colors read as offsets from `v1`
(`v1 = 0, v2 = p, v3 = p+q, v4 = p+q+r`, `v0 = a`), a coloring of `B`'s ring extends
to `B` iff `v0` can take a color `a` missing from `v1 … v4` and the resulting ring
coloring of `A` extends to `A`. -/

def r0 (a b p q r : Color) : Bool :=
  decide (a ≠ 0 ∧ b ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ a ≠ p ∧ a ≠ p + q ∧ a + b = p + q + r)

/-- The traces of `B` that extend, given the traces `P` of `A` that extend. -/
def ext2 (P : List Color → Prop) (β : List Color) : Prop :=
  ∃ a b p q r t, β = p :: q :: r :: t ∧ r0 a b p q r = true ∧ P (a :: b :: t)

/-- Stromquist's pentagon splice: `v1 v2 v3 v4 v5` (`v5 = a`) uses all four colors. -/
def p5 (a b p q r : Color) : Bool :=
  decide (a ≠ 0 ∧ b ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ a + b = p + q + r) &&
    [(0 : Color), .c1, .c2, .c3].all (fun c => decide (c ∈ [0, p, p + q, p + q + r, a]))

/-- Big = `A` (prefix `a b`), small = `B` (prefix `p q r`). -/
def rel1 : List Color → List Color → Bool
  | [a, b], [p, q, r] => p5 a b p q r
  | _, _ => false

/-- Big = `B` (prefix `p q r`), small = `A` (prefix `a b`). -/
def rel2 : List Color → List Color → Bool
  | [p, q, r], [a, b] => r0 a b p q r
  | _, _ => false

-- The tables are found by the search in `Gen.Tables` during the build; the theorems below check them.
/-- a row of a table, read as colors and symbols -/
meta def row : (List ℕ × List ℕ × List ℕ) × (List ℕ × List Bool × Option (ℕ × Bool)) →
    (List Color × List Color × Word) × (Word × List Bool × Option (ℕ × Bool))
  | ((x, y, u), (v, M)) => ((x.map color, y.map color, word u), (word v, M))

/-- the change of the stack in a row -/
def xf (r : (List Color × List Color × Word) × (Word × List Bool × Option (ℕ × Bool))) :
    (List Color × List Color × Word) × (Word × Xf) := (r.1, (r.2.1, ⟨r.2.2.1, r.2.2.2⟩))

def wit1Table := (eval% Gen.ext1.map row).map xf

def wit2Table := (eval% Gen.ext2.map row).map xf

theorem fc1 : FC 2 3 rel1 wit1Table = true := by decide +kernel
theorem fc2 : FC 3 2 rel2 wit2Table = true := by decide +kernel

/-! ### Finite facts about the prefixes -/

theorem perm_add (g : Ren) (a b : Color) : g (a + b) = g a + g b := by
  cases g <;> cases a <;> cases b <;> rfl

theorem perm_zero (g : Ren) : g (0 : Color) = 0 := by cases g <;> rfl

theorem sum_map_perm (g : Ren) : ∀ l : List Color, (l.map g).sum = g l.sum
  | [] => by simp
  | c :: l => by simp [sum_map_perm g l]

theorem p5_nz : ∀ a b p q r : Color, p5 a b p q r = true →
    a ≠ 0 ∧ b ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 := by
  intro a b p q r h
  simp only [p5, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

theorem r0_nz : ∀ a b p q r : Color, r0 a b p q r = true →
    a ≠ 0 ∧ b ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 := by
  intro a b p q r h
  simp only [r0, decide_eq_true_eq] at h
  tauto

theorem p5_perm : ∀ (g : Ren) (a b p q r : Color),
    p5 (g a) (g b) (g p) (g q) (g r) = p5 a b p q r := by decide +kernel

theorem r0_perm : ∀ (g : Ren) (a b p q r : Color),
    r0 (g a) (g b) (g p) (g q) (g r) = r0 a b p q r := by decide +kernel

/-- The disjointness step of Stromquist's proof: a color of `v0` that extends
into `B` is the unique color the pentagon splice leaves for `v5`. -/
theorem r0_p5_unique : ∀ a b a' b' p q r : Color, r0 a' b' p q r = true →
    p5 a b p q r = true → a' = a ∧ b' = b := by decide +kernel

theorem p5_exists : ∀ a b : Color, a ≠ 0 → b ≠ 0 → ∃ p q r : Color, p5 a b p q r = true := by
  decide +kernel

/-- `v1 … v4` are not all colored differently. -/
def nad (p q r : Color) : Bool := !decide ([(0 : Color), p, p + q, p + q + r].Nodup)

theorem r0_exists_of_nad : ∀ p q r : Color, p ≠ 0 → q ≠ 0 → r ≠ 0 → nad p q r = true →
    ∃ a b : Color, r0 a b p q r = true := by decide +kernel

theorem rel1_shape : ∀ eB eS : List Color, rel1 eB eS = true →
    ∃ a b p q r, eB = [a, b] ∧ eS = [p, q, r] ∧ p5 a b p q r = true := by
  intro eB eS h
  rcases eB with _ | ⟨a, _ | ⟨b, _ | ⟨c, eB⟩⟩⟩ <;>
    rcases eS with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨d, eS⟩⟩⟩⟩ <;> simp_all [rel1]

theorem rel2_shape : ∀ eB eS : List Color, rel2 eB eS = true →
    ∃ a b p q r, eB = [p, q, r] ∧ eS = [a, b] ∧ r0 a b p q r = true := by
  intro eB eS h
  rcases eB with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨d, eB⟩⟩⟩⟩ <;>
    rcases eS with _ | ⟨a, _ | ⟨b, _ | ⟨c, eS⟩⟩⟩ <;> simp_all [rel2]

theorem rel1_nz (eB eS : List Color) (h : rel1 eB eS = true) :
    (∀ c ∈ eB, c ≠ 0) ∧ (∀ c ∈ eS, c ≠ 0) := by
  obtain ⟨a, b, p, q, r, rfl, rfl, h⟩ := rel1_shape eB eS h
  have := p5_nz a b p q r h
  simp_all

theorem rel2_nz (eB eS : List Color) (h : rel2 eB eS = true) :
    (∀ c ∈ eB, c ≠ 0) ∧ (∀ c ∈ eS, c ≠ 0) := by
  obtain ⟨a, b, p, q, r, rfl, rfl, h⟩ := rel2_shape eB eS h
  have := r0_nz a b p q r h
  simp_all

theorem Trel1_perm (g : Ren) (s b : List Color) (h : Trel 2 3 rel1 s b) :
    Trel 2 3 rel1 (s.map g) (b.map g) := by
  obtain ⟨eS, eB, t, rfl, rfl, -, -, hr⟩ := h
  obtain ⟨a, b, p, q, r, rfl, rfl, hp⟩ := rel1_shape _ _ hr
  exact ⟨[g p, g q, g r], [g a, g b], t.map g, by simp, by simp, rfl, rfl,
    by simp [rel1, p5_perm, hp]⟩

theorem Trel2_perm (g : Ren) (s b : List Color) (h : Trel 3 2 rel2 s b) :
    Trel 3 2 rel2 (s.map g) (b.map g) := by
  obtain ⟨eS, eB, t, rfl, rfl, -, -, hr⟩ := h
  obtain ⟨a, b, p, q, r, rfl, rfl, hp⟩ := rel2_shape _ _ hr
  exact ⟨[g a, g b], [g p, g q, g r], t.map g, by simp, by simp, rfl, rfl,
    by simp [rel2, r0_perm, hp]⟩

/-! ### Stromquist's lemma: a nonempty open set has a coloring with `v1 … v4`
not all different (thesis p. 28) -/

theorem xorS_cancel : ∀ (A B : List Bool), A.length = B.length → xorS (xorS A B) B = A
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, b :: B, h => by simp [xorS, xorS_cancel A B (by simpa using h)]

/-- Flipping open chords: whatever the mask, some trace matches. -/
theorem fits_flip_exists : ∀ (v : Word) (M S : List Bool) (t : List Color),
    M.length = S.length → fits S t v = true → ∃ t', fits (xorS M S) t' v = true := by
  intro v
  induction v with
  | nil =>
    intro M S t hl h
    cases t with
    | nil =>
      refine ⟨[], ?_⟩
      cases M <;> cases S <;> simp_all [xorS]
    | cons e t => simp at h
  | cons s v ih =>
    intro M S t hl h
    cases t with
    | nil => simp at h
    | cons e t =>
      cases s with
      | opn =>
        cases e <;> simp [step] at h
        · obtain ⟨t', ht'⟩ := ih (false :: M) (false :: S) t (by simp [hl]) h
          exact ⟨.c2 :: t', by simpa [step, xorS] using ht'⟩
        · obtain ⟨t', ht'⟩ := ih (false :: M) (true :: S) t (by simp [hl]) h
          exact ⟨.c3 :: t', by simpa [step, xorS] using ht'⟩
      | skip =>
        cases e <;> simp [step] at h
        obtain ⟨t', ht'⟩ := ih M S t hl h
        exact ⟨.c1 :: t', by simpa [step] using ht'⟩
      | same =>
        cases M with
        | nil => cases S with
          | nil => cases e <;> simp [step] at h
          | cons _ _ => simp at hl
        | cons m M =>
          cases S with
          | nil => simp at hl
          | cons b S =>
            have hl' : M.length = S.length := by simpa using hl
            cases e <;> cases b <;> simp [step] at h <;>
              obtain ⟨t', ht'⟩ := ih M S t hl' h <;> cases m
            · exact ⟨.c2 :: t', by simpa [step, xorS] using ht'⟩
            · exact ⟨.c3 :: t', by simpa [step, xorS] using ht'⟩
            · exact ⟨.c3 :: t', by simpa [step, xorS] using ht'⟩
            · exact ⟨.c2 :: t', by simpa [step, xorS] using ht'⟩
      | diff =>
        cases M with
        | nil => cases S with
          | nil => cases e <;> simp [step] at h
          | cons _ _ => simp at hl
        | cons m M =>
          cases S with
          | nil => simp at hl
          | cons b S =>
            have hl' : M.length = S.length := by simpa using hl
            cases e <;> cases b <;> simp [step] at h <;>
              obtain ⟨t', ht'⟩ := ih M S t hl' h <;> cases m
            · exact ⟨.c2 :: t', by simpa [step, xorS] using ht'⟩
            · exact ⟨.c3 :: t', by simpa [step, xorS] using ht'⟩
            · exact ⟨.c3 :: t', by simpa [step, xorS] using ht'⟩
            · exact ⟨.c2 :: t', by simpa [step, xorS] using ht'⟩

/-- Finite core of Stromquist's lemma: for `v1 … v4` all different there is a color
pair (an edge permutation) for which every bracket word prefix has a match with
`v1 … v4` not all different and the same number of open chords. -/
def nadCheck : Bool :=
  (words 3).all fun e => match e with
    | [p, q, r] => nad p q r || allPerms.any fun g => (gwords 3).all fun u =>
        match run [] [g p, g q, g r] u with
        | none => true
        | some S => (words 3).any fun e2 => match e2 with
          | [p2, q2, r2] => nad p2 q2 r2 &&
              (match run [] [p2, q2, r2] u with
               | none => false
               | some S2 => decide (S2.length = S.length))
          | _ => false
    | _ => true

theorem nadCheck_true : nadCheck = true := by decide +kernel

theorem four_lemma {P' : List Color → Prop} (hP' : Closed P')
    (p q r : Color) (t : List Color) (hβ : P' (p :: q :: r :: t))
    (hnz : ∀ c ∈ p :: q :: r :: t, c ≠ 0) (hsum : (p :: q :: r :: t).sum = 0) :
    ∃ p' q' r' t', P' (p' :: q' :: r' :: t') ∧ nad p' q' r' = true ∧
      t'.length = t.length ∧ (∀ c ∈ p' :: q' :: r' :: t', c ≠ 0) ∧
      (p' :: q' :: r' :: t').sum = 0 := by
  by_cases hn : nad p q r = true
  · exact ⟨p, q, r, t, hβ, hn, rfl, hnz, hsum⟩
  have hc := nadCheck_true
  simp only [nadCheck, List.all_eq_true] at hc
  have hnzp : ∀ c ∈ [p, q, r], c ≠ 0 := fun c hc' => hnz c (by simp at hc' ⊢; tauto)
  have h1 := hc [p, q, r] (mem_words 3 _ rfl hnzp)
  simp only [hn, Bool.false_or, List.any_eq_true, List.all_eq_true] at h1
  obtain ⟨g, -, hg⟩ := h1
  have hβg := (hP' _ hβ).1 g
  obtain ⟨-, w, hm, hall⟩ := hP' _ hβg
  have hlw := length_of_fits' w [] _ hm
  set u := w.take 3
  set v := w.drop 3
  have hwuv : w = u ++ v := (List.take_append_drop 3 w).symm
  have hu : u.length = 3 := by simp [u, List.length_take]; simp at hlw; omega
  have hm' := hm
  rw [hwuv, show (p :: q :: r :: t).map g = [g p, g q, g r] ++ t.map g by simp,
    fits_append [] _ _ u v (by simp [hu])] at hm'
  have hgu := hg u (mem_gwords 3 u hu)
  cases hS : run [] [g p, g q, g r] u with
  | none => rw [hS] at hm'; simp at hm'
  | some S =>
    rw [hS] at hm' hgu
    simp only [Option.elim] at hm'
    simp only [List.any_eq_true] at hgu
    obtain ⟨e2, he2, hgood⟩ := hgu
    rcases e2 with _ | ⟨p2, _ | ⟨q2, _ | ⟨r2, _ | ⟨d, e2⟩⟩⟩⟩ <;> simp at hgood
    obtain ⟨hnad, hrun⟩ := hgood
    cases hS2 : run [] [p2, q2, r2] u with
    | none => rw [hS2] at hrun; simp at hrun
    | some S2 =>
      rw [hS2] at hrun
      simp only [decide_eq_true_eq] at hrun
      obtain ⟨t', ht'⟩ := fits_flip_exists v (xorS S2 S) S (t.map g)
        (by rw [xorS_length _ _ hrun]) hm'
      rw [xorS_cancel S2 S hrun] at ht'
      have hm2 : fits [] (p2 :: q2 :: r2 :: t') w = true := by
        rw [hwuv, show p2 :: q2 :: r2 :: t' = [p2, q2, r2] ++ t' by simp,
          fits_append [] _ _ u v (by simp [hu]), hS2]
        exact ht'
      have hl2 := length_of_fits' w [] _ hm2
      refine ⟨p2, q2, r2, t', hall _ hm2, hnad, ?_, ?_, ?_⟩
      · rw [hl2] at hlw; simpa using hlw
      · exact fun c hc h0 => notMem_zero hm2 (h0 ▸ hc)
      · rw [← sum_eq hm hm2, sum_map_perm, hsum, perm_zero]

/-! ### Stromquist's 2-extension theorem (trace layer) -/

/-- `B` D-reducible ⇒ `A` D-reducible (Stromquist's first half, by the pentagon splice). -/
theorem dred_of_dred_ext2 {P : List Color → Prop} {n : ℕ}
    (h : ∀ β, AllTr (n + 3) β → Leads (ext2 P) β) :
    ∀ α, AllTr (n + 2) α → Leads P α := by
  intro α ⟨hlen, hnz, hsum⟩
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, α = a :: b :: t := by
    rcases α with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hlen
    exact ⟨a, b, t, rfl⟩
  obtain ⟨p, q, r, hp⟩ := p5_exists a b (hnz a (by simp)) (hnz b (by simp))
  have hp' := p5_nz a b p q r hp
  have hpsum : a + b = p + q + r := by
    simp only [p5, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.2.2.2.2.2
  have hβ : AllTr (n + 3) (p :: q :: r :: t) := by
    refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      · exact hp'.2.2.1
      · exact hp'.2.2.2.1
      · exact hp'.2.2.2.2
      · exact hnz c (by simp [hc])
    · have e1 : (p :: q :: r :: t).sum = (a :: b :: t).sum := by
        simp only [List.sum_cons]
        rw [← add_assoc a, hpsum]; simp only [add_assoc]
      rw [e1]; exact hsum
  have hT : Trel 2 3 rel1 (p :: q :: r :: t) (a :: b :: t) :=
    ⟨[p, q, r], [a, b], t, rfl, rfl, rfl, rfl, by simp [rel1, hp]⟩
  refine leads_transfer_rel (Trel 2 3 rel1) ?_ Trel1_perm
    (Trel_lift fc1 rel1_nz) hT (h _ hβ)
  intro s b' hT' hs
  obtain ⟨eS, eB, t', rfl, rfl, -, -, hr⟩ := hT'
  obtain ⟨a1, b1, p1, q1, r1, rfl, rfl, hp1⟩ := rel1_shape _ _ hr
  obtain ⟨a', b', p', q', r', t'', he, hr0, hP⟩ := hs
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
  obtain ⟨h1, h2, h3, h4⟩ := he
  subst h1 h2 h3 h4
  obtain ⟨rfl, rfl⟩ := r0_p5_unique a1 b1 a' b' p1 q1 r1 hr0 hp1
  simpa using hP

/-- `A` D-reducible ⇒ `B` D-reducible (Stromquist's second half, by the fan splice and
the four-vertex lemma). -/
theorem dred_ext2_of_dred {P : List Color → Prop} {n : ℕ}
    (h : ∀ α, AllTr (n + 2) α → Leads P α) :
    ∀ β, AllTr (n + 3) β → Leads (ext2 P) β := by
  intro β ⟨hlen, hnz, hsum⟩ P' hP' hPβ
  obtain ⟨p, q, r, t, rfl⟩ : ∃ p q r t, β = p :: q :: r :: t := by
    rcases β with _ | ⟨p, _ | ⟨q, _ | ⟨r, t⟩⟩⟩ <;> simp at hlen
    exact ⟨p, q, r, t, rfl⟩
  obtain ⟨p', q', r', t', hP'1, hnad, htl, hnz1, hsum1⟩ := four_lemma hP' p q r t hPβ hnz hsum
  obtain ⟨a, b, hr⟩ := r0_exists_of_nad p' q' r' (hnz1 p' (by simp)) (hnz1 q' (by simp))
    (hnz1 r' (by simp)) hnad
  have hr' := r0_nz a b p' q' r' hr
  have hrsum : a + b = p' + q' + r' := by
    simp only [r0, decide_eq_true_eq] at hr; exact hr.2.2.2.2.2.2.2
  have hα : AllTr (n + 2) (a :: b :: t') := by
    refine ⟨by simp at hlen ⊢; omega, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · exact hr'.1
      · exact hr'.2.1
      · exact hnz1 c (by simp [hc])
    · have e1 : (a :: b :: t').sum = (p' :: q' :: r' :: t').sum := by
        simp only [List.sum_cons]
        rw [← add_assoc, hrsum]; simp only [add_assoc]
      rw [e1]; exact hsum1
  have hT : Trel 3 2 rel2 (a :: b :: t') (p' :: q' :: r' :: t') :=
    ⟨[a, b], [p', q', r'], t', rfl, rfl, rfl, rfl, by simp [rel2, hr]⟩
  have hK := leads_transfer_rel (Q := ext2 P) (Trel 3 2 rel2) ?_ Trel2_perm
    (Trel_lift fc2 rel2_nz) hT (h _ hα)
  · exact hK P' hP' hP'1
  intro s b' hT' hs
  obtain ⟨eS, eB, t2, rfl, rfl, -, -, hr2⟩ := hT'
  obtain ⟨a1, b1, p1, q1, r1, rfl, rfl, hp1⟩ := rel2_shape _ _ hr2
  exact ⟨a1, b1, p1, q1, r1, t2, rfl, hp1, by simpa using hs⟩

/-- **Stromquist's 2-extension theorem** (thesis, 1975, Thm 2):
if `B` is a 2-extension of `A`, then `B` is D-reducible iff `A` is.
`P` is the set of ring traces that extend into `A` (any set of traces works);
`ext2 P` is then the set of ring traces that extend into `B`. -/
theorem stromquist_two_extension (P : List Color → Prop) (n : ℕ) :
    (∀ α, AllTr (n + 2) α → Leads P α) ↔
      (∀ β, AllTr (n + 3) β → Leads (ext2 P) β) :=
  ⟨dred_ext2_of_dred, dred_of_dred_ext2⟩

end Traces
