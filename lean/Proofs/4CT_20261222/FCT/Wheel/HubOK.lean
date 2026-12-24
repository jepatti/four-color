module

public import FCT.Wheel.Hub
public import FCT.Assembly

@[expose] public section

/-!
# From the checks of a hub to the statement about maps

`Checked` collects what the kernel computes for one hub degree. `hub_ok`: with a valid rule table and placements
that never fit, faces of that degree end with charge at most zero.
-/
namespace FCT.Wheel
open FCT.LD FCT.Cap FCT.Map Finset Function

/-- the data of one hub degree and their checks; `P`, `G`, `C` are the codes, `tP`, `tG`, `tC` the trees -/
structure Checked (n : ℕ) (tab : List (Option Cons × Option Cons)) (PL : List Pat) where
  K : Task
  P : List ℕ
  G : List ℕ
  C : List ℕ
  tP : Tr
  tG : Tr
  tC : Tr
  us' : List ℕ
  N : ℕ
  j : ℕ
  M : ℕ
  hn : 5 ≤ n
  hT : K.T + 60 = 10 * n + K.A
  codes : Codes n tab PL P G C = true
  eP : build (n - 1) (pad K.A (turns n n P)) = tP
  eG : build (n - 1) (turns n n G) = tG
  eC : buildC (n - 1) (turns n n C) = tC
  hN : N + j + 3 = 5 * n
  lay : K.uss.all (Layout (4 * n + 1)) = true
  lay' : Layout N us' = true
  caps : caps us' K.D K.Ft j P G (within M (turns n n C)) = true

variable {n : ℕ} {tab : List (Option Cons × Option Cons)} {PL : List Pat}

theorem Checked.low (H : Checked n tab PL) : Low n H.tP H.tG H.tC := by
  have hc := H.codes
  simp only [Codes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, gP⟩, gG⟩, gC⟩ := hc
  have := low_build (A := H.K.A) H.hn (P := H.P) (G := H.G) (C := H.C)
    (fun K h => by rw [← h1] at h; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h; exact code_lt (gP Q hQ))
    (fun K h => by rw [← h2] at h; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h; exact code_lt (gG Q hQ))
    (fun K h => by rw [← h3] at h; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h; exact code_lt (gC Q hQ))
  rwa [H.eP, H.eG, H.eC] at this

/-- the words read between `lo` and `hi` are bounded -/
def Checked.Range (H : Checked n tab PL) (lo hi : ℕ) : Prop := Part n H.K H.tP H.tG H.tC lo hi

/-- one kernel computation per range -/
theorem Checked.range (H : Checked n tab PL) {lo hi : ℕ}
    (h : walk { H.K with lo := lo, hi := hi } (n - 1) 0 0 H.K.A [H.tP] [H.tG] [H.tC] = true) : H.Range lo hi :=
  Part.of_walk H.lay H.hn H.low h

theorem hub_ok {rs : List Rule} (hv : ∀ (D : Type) [Finite D], AllValid D n rs tab) (hpos : posOK n tab = true) (h12 : n ≤ 12)
    (H : Checked n tab PL) (hw : H.Range 0 (5 ^ H.K.p)) (hPL : ∀ P ∈ PL, NoFitR n P) : (Scheme.ofRules rs).Bound (· = n) :=
  hubBound_of hv hpos (by have := H.hn; omega) h12 (fun D _ _ G hG z hz hL => by
    have hw' := hw
    unfold Checked.Range at hw'
    rw [← H.eP, ← H.eG, ← H.eC] at hw'
    exact hub_bound H.hn H.hT H.codes H.hN H.lay' H.caps hw' hL (fun P hP r hr => hPL P hP D G hG z hz r hr))
end FCT.Wheel

namespace FCT.Wheel
open FCT.LD FCT.Cap FCT.Map
variable {n : ℕ} {tab : List (Option Cons × Option Cons)} {PL : List Pat}

/-- consecutive ranges make one range -/
theorem Checked.join (H : Checked n tab PL) (c : ℕ → ℕ) (k : ℕ) (hk : 0 < k) (h : ∀ i < k, H.Range (c i) (c (i + 1))) :
    H.Range (c 0) (c k) := by
  induction k with
  | zero => cases hk
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · exact h 0 hk
    · exact Part.join (ih hk' fun i hi => h i (by omega)) (h k (by omega))
end FCT.Wheel
