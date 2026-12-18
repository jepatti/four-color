import FourColorGeometry.Sym.LevelsSum

/-!
# Hinted checker for `InclU` (inclusion of an automaton into a list of automata)

`inclChk A Bs T hs he = true → InclU A Bs T`. The hints name, for every start state of `A` the table entry to use,
and for every table entry and every edge of `A` out of it the target entry and, for each tracked pair there, its
predecessor's position in the current entry. Hints are untrusted. Used for the final cover: every C-compatible ring
word is accepted by the extension automaton or by a renamed class automaton.
-/

namespace FourColor.Sym

open FourColor Color

abbrev Tab := List (ℕ × List (ℕ × ℕ))

def tget (T : Tab) (j : ℕ) : ℕ × List (ℕ × ℕ) := T.getD j (0, [])

def memN (l : List ℕ) (x : ℕ) : Bool := l.any fun y => Nat.beq y x

theorem memN_iff {l : List ℕ} {x : ℕ} : memN l x = true ↔ x ∈ l := by
  unfold memN; rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, h⟩; rw [Nat.eq_of_beq_eq_true h] at hy; exact hy
  · intro h; exact ⟨x, h, Nat.beq_refl x⟩

def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => f a b && zipAll f as bs

theorem zipAll_sound {α β : Type} {f : α → β → Bool} : ∀ {as : List α} {bs : List β},
    zipAll f as bs = true → ∀ a ∈ as, ∃ b, f a b = true
  | [], _ => by simp
  | _ :: _, [] => by simp [zipAll]
  | a :: as, b :: bs => by
    simp only [zipAll, Bool.and_eq_true]
    rintro ⟨h1, h2⟩ a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨b, h1⟩
    · exact zipAll_sound h2 a' ha'

theorem zipAll_append_true {α β : Type} {f : α → β → Bool} : ∀ {a1 : List α} {b1 : List β} {a2 : List α}
    {b2 : List β}, a1.length = b1.length → zipAll f a1 b1 = true → zipAll f a2 b2 = true →
    zipAll f (a1 ++ a2) (b1 ++ b2) = true
  | [], [], _, _, _, _, h => h
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | a :: a1, b :: b1, a2, b2, hl, h1, h2 => by
    simp only [List.cons_append, zipAll, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, zipAll_append_true (by simpa using hl) h1.2 h2⟩

theorem getD_mem {α : Type} {l : List α} {k : ℕ} {d : α} (hk : k < l.length) : l.getD k d ∈ l := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact List.getElem_mem hk

def edgeOK (Bs : List VA) (S : List (ℕ × ℕ)) (c : Color) (q' : ℕ × ℕ) (k : ℕ) : Bool :=
  Nat.blt k S.length && (Nat.beq (S.getD k (0, 0)).1 q'.1 &&
    edgeB (Bs.getD (S.getD k (0, 0)).1 VA.empty).E (S.getD k (0, 0)).2 c q'.2)

def entryOK (A : VA) (Bs : List VA) (T : Tab) (t : ℕ × List (ℕ × ℕ)) (h : List (ℕ × List ℕ)) : Bool :=
  zipAll (fun (e : ℕ × Color × ℕ) (hk : ℕ × List ℕ) => Nat.blt hk.1 T.length && (Nat.beq (tget T hk.1).1 e.2.2 &&
      zipAll (fun q' k => edgeOK Bs t.2 e.2.1 q' k) (tget T hk.1).2 hk.2))
    (A.E.filter fun e => Nat.beq e.1 t.1) h

def inclChk (A : VA) (Bs : List VA) (T : Tab) (hs : List ℕ) (he : List (List (ℕ × List ℕ))) : Bool :=
  zipAll (fun a j => Nat.blt j T.length && (Nat.beq (tget T j).1 a &&
      (tget T j).2.all fun q => memN (Bs.getD q.1 VA.empty).st q.2)) A.st hs &&
    (zipAll (fun t h => entryOK A Bs T t h) T he &&
      T.all fun t => !memN A.acc t.1 || t.2.any fun q => memN (Bs.getD q.1 VA.empty).acc q.2)

theorem inclU_of_chk {A : VA} {Bs : List VA} {T : Tab} {hs : List ℕ} {he : List (List (ℕ × List ℕ))}
    (h : inclChk A Bs T hs he = true) : InclU A Bs T := by
  unfold inclChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj⟩ := zipAll_sound h1 a ha
    simp only [Bool.and_eq_true, List.all_eq_true] at hj
    obtain ⟨hj1, hj2, hj3⟩ := hj
    have hjl : j < T.length := by simpa [Nat.blt_eq] using hj1
    refine ⟨tget T j, getD_mem hjl, Nat.eq_of_beq_eq_true hj2, fun q hq => memN_iff.1 (hj3 q hq)⟩
  · intro t ht e he' het
    obtain ⟨hh, hh'⟩ := zipAll_sound h2 t ht
    have hef : e ∈ A.E.filter fun e => Nat.beq e.1 t.1 := List.mem_filter.2 ⟨he', by simp [het]⟩
    obtain ⟨hk, k⟩ := zipAll_sound hh' e hef
    simp only [Bool.and_eq_true] at k
    obtain ⟨k1, k2, k3⟩ := k
    have hkl : hk.1 < T.length := by simpa [Nat.blt_eq] using k1
    refine ⟨tget T hk.1, getD_mem hkl, Nat.eq_of_beq_eq_true k2, fun q' hq' => ?_⟩
    obtain ⟨kk, hkk⟩ := zipAll_sound k3 q' hq'
    unfold edgeOK at hkk
    simp only [Bool.and_eq_true] at hkk
    obtain ⟨e1, e2, e3⟩ := hkk
    have hkl' : kk < t.2.length := by simpa [Nat.blt_eq] using e1
    exact ⟨_, getD_mem hkl', Nat.eq_of_beq_eq_true e2, edgeB_iff.1 e3⟩
  · intro t ht hacc
    have k := List.all_eq_true.1 h3 t ht
    rw [memN_iff.2 hacc] at k
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at k
    obtain ⟨q, hq, hq'⟩ := k
    exact ⟨q, hq, memN_iff.1 hq'⟩

end FourColor.Sym
