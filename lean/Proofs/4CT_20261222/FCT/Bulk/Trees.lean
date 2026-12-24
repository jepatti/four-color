module

public import FCT.Chunks
public import FCT.Bulk.KitSound

@[expose] public section

/-!
# The trees of pairs, and the checks of a ring size

`pairTree m` holds all non-crossing pairings of the edges `1, …, 2 m`. `kit_checks` collects what the kernel has to check once for each
ring size.
-/

namespace FCT.Bulk

/-- Pairings of the open edges `st` and the `r` edges from `p` on: edge `p` closes the last open edge, or it is opened. -/
def mkPt : ℕ → ℕ → List ℕ → Pt
  | 0, _, [] => .leaf
  | 0, _, _ :: _ => .nil
  | r + 1, p, st =>
    let o : Pt := match Nat.ble (st.length + 1) r with
      | true => mkPt r (p + 1) (p :: st)
      | false => .nil
    match st with
    | [] => o
    | a :: st => .node a p (mkPt r (p + 1) st) o

def pairTree (m : ℕ) : Pt := mkPt (2 * m) 1 []

/-- The trees in use, for rings up to 15 -/
def pts (m : ℕ) : Pt := match Nat.ble m 7 with
  | true => pairTree m
  | false => .nil

theorem cov0 : covAll 0 (pts 0) = true := by decide +kernel
theorem cov1 : covAll 1 (pts 1) = true := by decide +kernel
theorem cov2 : covAll 2 (pts 2) = true := by decide +kernel
theorem cov3 : covAll 3 (pts 3) = true := by decide +kernel
theorem cov4 : covAll 4 (pts 4) = true := by decide +kernel
theorem cov5 : covAll 5 (pts 5) = true := by decide +kernel

/-- a part of `covAll (m + 1)`: the labelings that extend 11 of the shorter ones -/
def covPart (m i : ℕ) : Bool := (((ncAux m).drop (11 * i)).take 11).all fun l =>
  ((List.range (m + 1)).filterMap (fun x => if okExt l x then some (l ++ [x]) else none)).all fun l =>
    (pts (m + 1)).cov (bits (span (gensOf (m + 1) l)))

theorem cov_parts {m k : ℕ} (hk : (ncAux m).length ≤ 11 * k) (h : ∀ i < k, covPart m i = true) : covAll (m + 1) (pts (m + 1)) = true := by
  rw [covAll, ncAux, List.all_flatMap]
  exact all_chunks 11 k (by decide) hk h

set_option Elab.async false in
theorem cov6 : covAll 6 (pts 6) = true := cov_parts (k := 4) (by decide +kernel) fun i h => by
  interval_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option Elab.async false in
theorem cov7 : covAll 7 (pts 7) = true := cov_parts (k := 12) (by decide +kernel) fun i h => by
  interval_cases i <;> decide +kernel

theorem cov_pts {m : ℕ} (h : m ≤ 7) : covAll m (pts m) = true := by
  interval_cases m
  exacts [cov0, cov1, cov2, cov3, cov4, cov5, cov6, cov7]

theorem ok_pts (m : ℕ) : (pts m).ok (2 * m - 1) = true := by
  rcases Nat.lt_or_ge 7 m with h | h
  · have : Nat.ble m 7 = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
    simp only [pts, this, Pt.ok]
  · interval_cases m <;> decide +kernel

/-! ### Checks of a ring size -/

/-- The images of the planes, listed by digit and code -/
def planeQ (QL : List ℕ) (q c : ℕ) : ℕ := QL.getD (3 * q + c) 0

def planesOK (B : List (ℕ × ℕ)) (QL : List ℕ) (n q : ℕ) : Bool :=
  (List.range 3).all fun c => Nat.beq (net B (plane n q c)) (planeQ QL q c)

/-- `s = 0`: the place of block `j + 1`; else edge `s` in it -/
def edgeOK (QL : List ℕ) (Qall n j s : ℕ) : Bool := match s with
  | 0 => regOK (planeQ QL) Qall n (j + 1)
  | s + 1 => togOK (planeQ QL) Qall n (j + 1) (s + 1)

/-- `p` holds below `n`. -/
def Below (p : ℕ → Bool) (n : ℕ) : Prop := ∀ q < n, p q = true

theorem below_zero (p : ℕ → Bool) : Below p 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem below_succ {p : ℕ → Bool} {n : ℕ} (h : Below p n) (h' : p n = true) : Below p (n + 1) := fun q hq => by
  rcases Nat.lt_or_ge q n with h1 | h1
  · exact h q h1
  · rwa [show q = n by omega]

/-- Every edge of the blocks up to `J` -/
def BlocksOK (QL : List ℕ) (Qall n J : ℕ) : Prop := ∀ j < J, Below (edgeOK QL Qall n j) (j + 2)

theorem blocks_zero (QL : List ℕ) (Qall n : ℕ) : BlocksOK QL Qall n 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem blocks_succ {QL : List ℕ} {Qall n J : ℕ} (h : BlocksOK QL Qall n J) (h' : Below (edgeOK QL Qall n J) (J + 2)) :
    BlocksOK QL Qall n (J + 1) := fun j hj => by
  rcases Nat.lt_or_ge j J with h1 | h1
  · exact h j h1
  · rwa [show j = J by omega]

theorem kit_checks {n : ℕ} (hn : n ≤ 14) {K : Kit} {B : List (ℕ × ℕ)} {QL : List ℕ} {Qall : ℕ} (h1 : netWFb B = true)
    (h2 : Below (planesOK B QL n) n) (h3 : net B (ones (3 ^ n)) = Qall) (h4 : BlocksOK QL Qall n n) (h5 : closOK n = true)
    (h6 : K = mkKit n B pts) : KitOK n K B (planeQ QL) Qall pts := by
  refine ⟨by omega, h1, ?_, h3, fun j hj => cov_pts (by unfold mOf; omega), ok_pts, ?_, h5, h6⟩
  · intro q hq c hc
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 (h2 q hq) c (List.mem_range.2 hc))
  · intro j h1 h2
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine ⟨h4 j (by omega) 0 (by omega), fun s hs1 hs2 => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
    exact h4 j (by omega) (s + 1) (by omega)

end FCT.Bulk
