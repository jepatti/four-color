import FourColorGeometry.Sym.JoinFast

/-! # `ckBwd2` split into key ranges of the target's states (separate kernel checks, bounded memory) -/

set_option linter.all false

namespace FourColor.Sym.Quot

open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse
open FourColor.Sym.Hint (ceq)

def rowOK {Bs : List VA} (O : Orc Bs) (N : Nxt Bs) (tab : ST) (Gf : ℕ) (e : Color) (a : ℕ × List ℕ) : Bool :=
  !(Nat.beq a.1 Gf) && a.2.all fun p' =>
    (tab.cols a.1).all fun x =>
      bif Nat.beq p' Gf then O.ao (ci x) (vi x) && ceq e (ofn x)
      else (N.nx (ci x) (vi x) (ofn x + e)).any fun v' =>
        (tab.cols p').any (Nat.beq (code v' (ci x) (ofn x + e)))

def ckRange {Bs : List VA} (O : Orc Bs) (N : Nxt Bs) (G : Color → ST) (Gf : ℕ) (tab : ST) (lo hi : ℕ) : Bool :=
  [c0, c1, c2, c3].all fun e => (G e).rows.all fun a => !(Nat.ble lo a.1 && Nat.blt a.1 hi) || rowOK O N tab Gf e a

def ckStart {Bs : List VA} (O : Orc Bs) (Gs : List ℕ) (tab : ST) : Bool :=
  Gs.all fun p => (tab.cols p).any fun x => ceq (ofn x) c0 && O.so (ci x) (vi x)

def ckCov (G : Color → ST) (rs : List (ℕ × ℕ)) : Bool :=
  [c0, c1, c2, c3].all fun e => (G e).rows.all fun a => rs.any fun r => Nat.ble r.1 a.1 && Nat.blt a.1 r.2

theorem ckBwd2_of_ranges {Bs : List VA} {O : Orc Bs} {N : Nxt Bs} {G : Color → ST} {Gs : List ℕ} {Gf : ℕ}
    {tab : ST} (rs : List (ℕ × ℕ)) (hs : ckStart O Gs tab = true) (hc : ckCov G rs = true)
    (hr : ∀ r ∈ rs, ckRange O N G Gf tab r.1 r.2 = true) : ckBwd2 O N G Gs Gf tab = true := by
  unfold ckBwd2
  simp only [Bool.and_eq_true]
  refine ⟨hs, ?_⟩
  apply List.all_eq_true.2
  intro e he
  apply List.all_eq_true.2
  intro a ha
  have k := List.all_eq_true.1 (List.all_eq_true.1 hc e he) a ha
  obtain ⟨r, hrm, hk⟩ := List.any_eq_true.1 k
  have k2 := List.all_eq_true.1 (List.all_eq_true.1 (hr r hrm) e he) a ha
  rw [hk] at k2
  simpa [rowOK] using k2


end FourColor.Sym.Quot
