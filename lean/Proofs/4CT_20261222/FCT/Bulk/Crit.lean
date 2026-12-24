module

public import FCT.Bulk.KitSound
public import FCT.Bulk.Tight
public import FCT.Bulk.GluePinch
public import FCT.ReduceM
public import FCT.MultiQuad
public import FCT.Flip
public import FCT.Place
public import FCT.Near.Sides
public import FCT.Near.Place

@[expose] public section

/-!
# When is a configuration reducible?

One criterion for a configuration and a set of edges to contract (`reducible_contract`), and one without contraction (`reducible_plain`):
start from the ring words that are no coloring of the configuration, take away what cannot come from a coloring of the remainder, step by
step, and nothing is left, or nothing that the contraction can color. A step may be a Kempe round or a counting step, or anything else that is `Sound`.
-/

namespace FCT.Bulk

open Dred Glue Map

/-- The ring edges between merged faces. -/
def ringR (mu : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map (fun i => (Dred.get mu i, Dred.get mu ((i + 1) % k)))

theorem ringVec_ne {n : ℕ} {v : List ℕ} (hv : RingVec n v) {i : ℕ} (hi : i ≤ n) :
    Dred.get v i ≠ Dred.get v ((i + 1) % (n + 1)) := by
  intro h
  rcases Nat.lt_or_ge i n with h' | h'
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    apply hv.2.2.1 (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel, h, Nat.xor_self]
  · have e : i = n := by omega
    subst e
    rw [Nat.mod_self] at h
    apply hv.2.2.2
    rw [h, Nat.xor_self]

/-- Sound steps from `L` to `M`: Kempe rounds, counting steps -/
inductive Steps (n : ℕ) : ℕ → ℕ → Prop
  | nil (L : ℕ) : Steps n L L
  | cons {f : ℕ → ℕ} (hf : Sound n f) {L M N : ℕ} (h : f L = M) (t : Steps n M N) : Steps n L N

/-- Gluing steps from `S` to `R` -/
inductive Runs (W : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Prop
  | nil (S : ℕ) : Runs W [] S S
  | cons {a b : List (ℕ × ℕ × ℕ)} {S M R : ℕ} (h : run W a S = M) (t : Runs W b M R) : Runs W (a ++ b) S R

/-- Exchanges of slots from `S` to `R` -/
inductive Swaps (W : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | nil (S : ℕ) : Swaps W [] S S
  | cons {a b : List (ℕ × ℕ)} {S M R : ℕ} (h : swaps W a S = M) (t : Swaps W b M R) : Swaps W (a ++ b) S R

/-- Gluing in phases from `S` to `R` -/
inductive Phases (W : ℕ) : List Phase → ℕ → ℕ → Prop
  | nil (S : ℕ) : Phases W [] S S
  | cons {pd : List (ℕ × ℕ × ℕ × ℕ)} {ops : List (ℕ × ℕ × ℕ)} {xs : List ℕ} {l : List Phase} {S M N R : ℕ} (h : pends W pd S = M)
      (h' : Runs W ops M N) (t : Phases W l N R) : Phases W ((pd, ops, xs) :: l) S R

theorem run_append (W : ℕ) : ∀ (a b : List (ℕ × ℕ × ℕ)) (S : ℕ), run W (a ++ b) S = run W b (run W a S)
  | [], _, _ => rfl
  | (_, _, _) :: a, b, _ => run_append W a b _

theorem swaps_append (W : ℕ) : ∀ (a b : List (ℕ × ℕ)) (S : ℕ), swaps W (a ++ b) S = swaps W b (swaps W a S)
  | [], _, _ => rfl
  | (_, _) :: a, b, _ => swaps_append W a b _

/-! The same steps with short numbers -/
theorem Runs.consT {W : ℕ} (ws : List ℕ) {a b : List (ℕ × ℕ × ℕ)} {S M R : ℕ} (h : runT W ws a S = M) (t : Runs W b M R) : Runs W (a ++ b) S R :=
  .cons (by rw [← h, runT_eq]) t
theorem Swaps.consT {W : ℕ} (ws : List ℕ) {a b : List (ℕ × ℕ)} {S M R : ℕ} (h : swapsT W ws a S = M) (t : Swaps W b M R) : Swaps W (a ++ b) S R :=
  .cons (by rw [← h, swapsT_eq]) t
theorem Phases.consT {W : ℕ} (ws : List ℕ) {pd : List (ℕ × ℕ × ℕ × ℕ)} {ops : List (ℕ × ℕ × ℕ)} {xs : List ℕ} {l : List Phase} {S M N R : ℕ}
    (h : pendsT W ws pd S = M) (h' : Runs W ops M N) (t : Phases W l N R) : Phases W ((pd, ops, xs) :: l) S R :=
  .cons (by rw [← h, pendsT_eq]) h' t

theorem Runs.eq {W : ℕ} {l : List (ℕ × ℕ × ℕ)} {S R : ℕ} (h : Runs W l S R) : run W l S = R := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [run_append, h, ih]

theorem Swaps.eq {W : ℕ} {l : List (ℕ × ℕ)} {S R : ℕ} (h : Swaps W l S R) : swaps W l S = R := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [swaps_append, h, ih]

theorem Phases.eq {W : ℕ} {l : List Phase} {S R : ℕ} (h : Phases W l S R) : runPh W l S = R := by
  induction h with
  | nil => rfl
  | cons h h' _ ih => rw [runPh, h, h'.eq, ih]

/-- The set after gluing: start with one triangle, glue the others, sort the slots. -/
theorem goodQ_eq {W k : ℕ} {st : List (ℕ × ℕ × ℕ)} {ph : List Phase} {sw : List (ℕ × ℕ)} {S₀ S₁ S₂ S₃ : ℕ} (h0 : init W = S₀)
    (h1 : Runs W st S₀ S₁) (h2 : Phases W ph S₁ S₂) (h3 : Swaps W sw S₂ S₃) : goodQ W k st ph sw = proj W (k - 1) S₃ := by
  rw [goodQ, h0, h1.eq, h2.eq, h3.eq]

theorem good_eq {W k : ℕ} {st : List (ℕ × ℕ × ℕ)} {sw : List (ℕ × ℕ)} {S₀ S₁ S₂ : ℕ} (h0 : init W = S₀)
    (h1 : Runs W st S₀ S₁) (h2 : Swaps W sw S₁ S₂) : good W k st sw = proj W (k - 1) S₂ := by
  rw [good, h0, h1.eq, h2.eq]

theorem Steps.sound {n : ℕ} {Λ : List ℕ → Prop} (hR : RingSet (n + 1) Λ) {L M : ℕ} (h : Steps n L M) :
    (∀ v, Λ v → L.testBit (dI v n) = true) → ∀ v, Λ v → M.testBit (dI v n) = true := by
  induction h with
  | nil => exact id
  | cons hf h _ ih => exact fun hL => ih (h ▸ hf Λ hR _ hL)

/-- The plan of a configuration: ring size `n + 1`, gluing, and the words left after the rounds -/
structure Left (C : Conf) (n : ℕ) (M : ℕ) : Prop where
  hk : C.k = n + 1
  keep : ∀ Λ : List ℕ → Prop, RingSet C.k Λ → (∀ v, Λ v → ¬ C.Good v) →
    ∀ v, Λ v → RingVec n v ∧ M.testBit (dI v n) = true

theorem left_of {C : Conf} {n W : ℕ} (hk : C.k = n + 1) (hkF : C.k ≤ C.nF) (hn : n ≤ 40)
    {st : List (ℕ × ℕ × ℕ)} {xs : List ℕ} {sw : List (ℕ × ℕ)} {prs : List (ℕ × ℕ)} (hpr : C.pairs = prs) (hplan : planOK prs W (n + 1) st xs sw = true)
    {S₀ S₁ S₂ L M : ℕ} (h0 : init W = S₀) (h1 : Runs W st S₀ S₁) (h2 : Swaps W sw S₁ S₂)
    (h3 : diff (valid n) (proj W n S₂) = L) (hs : Steps n L M) : Left C n M := by
  subst hpr
  refine ⟨hk, fun Λ hR hng => ?_⟩
  rw [hk] at hR
  have hΛ := hR.ringVec
  refine fun v hv => ⟨hΛ v hv, hs.sound hR (fun u hu => ?_) v hv⟩
  rw [← h3, testBit_diff, valid_word hn (hΛ u hu), Bool.true_and, Bool.not_eq_true']
  by_contra hc
  simp only [Bool.not_eq_false] at hc
  refine hng u hu (glue_good hplan hk hkF (by simpa using hΛ u hu) ?_)
  rw [good_eq h0 h1 h2]
  simpa using hc

/-- **D-reducible**: no word is left. -/
theorem reducible_plain {C : Conf} (hv : C.valid = true) (hi : C.hasInner = true) {n : ℕ} (h : Left C n 0) : Reducible C := by
  have hd : DRedX C := fun Λ hR hng v hv => by
    have := (h.keep Λ hR hng v hv).2
    simp at this
  exact reducible_of fun _ _ _ G hP hp hb hmin o => reduce G C hv hd hP hp hb hmin o hi

theorem cred_of {C : Conf} {n M : ℕ} (h : Left C n M) {R : List (ℕ × ℕ)} {mu : List ℕ} {W : ℕ} {st : List (ℕ × ℕ × ℕ)} {xs : List ℕ}
    {ph : List Phase} {sw : List (ℕ × ℕ)} (hplan : cplanOKQ (R ++ ringR mu (n + 1)) mu W (n + 1) st xs ph sw = true)
    {S₀ S₁ S₂ S₃ : ℕ} (h0 : init W = S₀) (h1 : Runs W st S₀ S₁) (h2 : Phases W ph S₁ S₂) (h3 : Swaps W sw S₂ S₃)
    (hM : M &&& proj W n S₃ = 0) : CRedF C mu R := by
  intro Λ hR hng v hv ⟨col, c4, cR, hring⟩
  obtain ⟨hvR, hL⟩ := h.keep Λ hR hng v hv
  have cR' : ∀ e ∈ R ++ ringR mu (n + 1), col e.1 ≠ col e.2 := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact cR e he
    · simp only [ringR, List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      have hmod : (i + 1) % (n + 1) < n + 1 := Nat.mod_lt _ (by omega)
      rw [← hring i (by rw [h.hk]; exact hi), ← hring _ (by rw [h.hk]; exact hmod)]
      exact ringVec_ne hvR (by omega)
  have hg := cglue_completeQ hplan c4 cR' (get_lt4 hvR.2.1) (fun i hi => hring i (by rw [h.hk]; exact hi))
  rw [goodQ_eq h0 h1 h2 h3] at hg
  simp only [Nat.add_sub_cancel] at hg
  have := congrArg (fun x => x.testBit (dI v n)) hM
  simp [hL, hg] at this

/-- The side conditions of a contraction -/
structure CCert where
  xs : List ℕ
  rp : List ℕ
  al : List ℕ
  be : List ℕ
  facts : List (ℕ × ℕ × List ℕ)
  naL : List (ℕ × ℕ × ℕ × ℕ)
  naL4 : List (ℕ × ℕ × ℕ × ℕ × ℕ)
  mu : List ℕ
  fd : List ℕ

/-- All side conditions but the last two -/
def CCert.ok (c : CCert) (C : Conf) : Bool :=
  C.mc1 c.xs c.rp c.al c.be && C.mc2 c.xs c.rp c.al c.be && C.factsOK [] c.facts && C.mc4 c.rp (Conf.priorOf c.facts) && C.mc5 c.xs &&
  forestOK c.xs c.al c.be && C.mc7Q c.xs c.rp c.al c.be (Conf.priorOf c.facts) c.naL c.naL4 && C.mc8 c.xs c.rp && C.fdOK c.xs c.fd

/-- Every ring country lies in its merged country. -/
def CCert.ringOK (c : CCert) (C : Conf) : Bool := C.mc9F c.xs c.rp c.al c.be c.mu c.fd

/-- The pairs that must differ do differ, each by an edge that is kept. -/
def CCert.sep (c : CCert) (C : Conf) (R : List (ℕ × ℕ × ℕ)) : Bool := C.mcW c.xs c.rp c.al c.be c.fd R

theorem CCert.ringOK_of {C : Conf} (hv : Near.validP C = true) (c : CCert) {L : List (ℕ × ℕ)}
    (hL : Near.labels c.al c.be c.rp c.xs.length = L) (h : Near.mc9P C L c.mu c.fd = true) : c.ringOK C = true := Near.mc9F_of hv hL h
theorem CCert.sep_of {C : Conf} (hv : Near.validP C = true) (c : CCert) {xs' : List ℕ} {L : List (ℕ × ℕ)} {R : List (ℕ × ℕ × ℕ)}
    (hx : c.xs.map C.eC = xs') (hL : Near.labels c.al c.be c.rp c.xs.length = L) (h : Near.mcWP C c.xs xs' L c.fd R = true) :
    c.sep C R = true := Near.mcW_of hv hx hL h

/-- **C-reducible**: no word is left that the contraction can color. -/
theorem reducible_contract {C : Conf} (hv : C.valid = true) (c : CCert) (h : c.ok C = true) (h9 : c.ringOK C = true) {R : List (ℕ × ℕ × ℕ)}
    (hR : c.sep C R = true) (hd : CRedF C c.mu (pairsOf R)) : Reducible C := by
  simp only [CCert.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h11⟩ := h
  exact multi_reducibleFQ hv h1 h2 h3 h4 h5 h6 h7 h8 h9 hR h11 hd

/-- Every configuration of a list is well formed and reducible. -/
def AllUsable (l : List Conf) : Prop := ∀ C ∈ l, Near.Usable C

theorem usable_nil : AllUsable [] := fun _ h => absurd h List.not_mem_nil

theorem usable_cons {C : Conf} {l : List Conf} (h : Near.Usable C) (t : AllUsable l) : AllUsable (C :: l) := List.forall_mem_cons.2 ⟨h, t⟩

end FCT.Bulk
