module

public import FCT.Wheel.Bounds

@[expose] public section

/-!
# What surrounds a face of a minimal counterexample

`Good G`: the map `G` is a minimal counterexample to the four color theorem. The search of the four color proofs goes through all ways to
surround a face of size `n` by two layers of faces. Here it runs under extra conditions on the sizes of the faces, such as "no
face has more than 7 sides"; they enter as more patterns that do not occur.

* `word_le`: the charge of a face is at most zero, if every excess of charge runs into a reducible configuration or an extra pattern.
* `closed`: with the table `free`, which gives every face of size 5 or 6 a positive charge, no way at all is left.
-/

namespace Around

open FCT FCT.Map FCT.Cap FCT.LD FCT.Near FCT.Wheel Function

/-- a table that sends one unit in through every side, whatever is there; the second entry sends one unit in and out, so that the search looks at
the size of the neighbor -/
abbrev free : List (Option Cons × Option Cons) := [(some [], none), (some [(1, 5, 5)], some [(1, 5, 5)])]

variable {D : Type} {G : Map D} {n : ℕ} {z : D}

/-- the pattern `P` fits at none of the sides of the face of `z` -/
def Avoids [Finite D] (G : Map D) (n : ℕ) (z : D) (P : Pat) : Prop := ∀ r, P.fits (fun p => letter G ((G.f^[r]) z) (stdA n) p) = false

theorem word_le [DecidableEq D] [Fintype D] {tab : List (Option Cons × Option Cons)} {E : List (ℕ × List Ent)} {ext : List Pat}
    (H : Checked n tab (patsOf E ++ ext)) (hw : H.Range 0 (5 ^ H.K.p)) (h : ∀ P ∈ patsOf E, NoFitR n P) (hG : Good G)
    (hz : minimalPeriod G.f z = n) (h12 : n ≤ 12) (hpos : ext.all (fun P => P.2.all fun c => decide (c.1 < 1 + 5 * n)) = true)
    (hext : ∀ P ∈ ext, Avoids G n z P) : wordCharge n tab (fun p => letter G z (stdA n) p) ≤ 0 := by
  have hw' := hw
  unfold Checked.Range at hw'
  rw [← H.eP, ← H.eG, ← H.eC] at hw'
  refine hub_bound H.hn H.hT H.codes H.hN H.lay' H.caps hw' (letters_good hG hz h12) fun P hP r hr => ?_
  rcases List.mem_append.mp hP with hP | hP
  · exact h P hP D G hG z hz r hr
  · simp only [List.all_eq_true, decide_eq_true_eq] at hpos
    rw [fits_rot_letter (by have := H.hn; omega) (hpos P hP) hz r]
    exact hext P hP r

theorem closed [DecidableEq D] [Fintype D] {E : List (ℕ × List Ent)} {ext : List Pat} (H : Checked n free (patsOf E ++ ext))
    (hw : H.Range 0 (5 ^ H.K.p)) (h : ∀ P ∈ patsOf E, NoFitR n P) (hG : Good G) (hz : minimalPeriod G.f z = n) (h6 : n ≤ 6)
    (hpos : ext.all (fun P => P.2.all fun c => decide (c.1 < 1 + 5 * n)) = true) (hext : ∀ P ∈ ext, Avoids G n z P) : False := by
  have hc := word_le H hw h hG hz (by omega) hpos hext
  have := H.hn
  simp [wordCharge, free, optB, patB] at hc
  omega

/-! ### Extra patterns -/

/-- no face near the hub has more than `d` sides -/
def limit (n d : ℕ) : List Pat := [1, 1 + n, 1 + 2 * n, 2 + 2 * n, 3 + 2 * n].map fun p => (0, [(p, d + 1, 12)])

theorem limit_avoids [Finite D] {d : ℕ} (h : ∀ x, G.faceSize x ≤ d) : ∀ P ∈ limit n d, Avoids G n z P := by
  intro P hP r
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hP
  have := h (door G ((G.f^[r]) z) (stdA n) p)
  simp only [Pat.fits, List.all_cons, List.all_nil, Bool.and_true, cfits, Bool.and_eq_false_iff, decide_eq_false_iff_not, letter, FCT.Map.cap]
  unfold faceSize at this
  omega

/-- no neighbor of the hub has more than `d` sides -/
def limitNear (d : ℕ) : List Pat := [(0, [(1, d + 1, 12)])]

theorem door_one [Finite D] (hn : 0 < n) (x : D) : door G x (stdA n) 1 = G.e x := door_spoke (i := 0) x hn

theorem limitNear_avoids [Finite D] {d : ℕ} (hn : 0 < n) (h : ∀ r, G.faceSize (G.e ((G.f^[r]) z)) ≤ d) :
    ∀ P ∈ limitNear d, Avoids G n z P := by
  intro P hP r
  obtain rfl := List.mem_singleton.mp hP
  have := h r
  simp only [Pat.fits, List.all_cons, List.all_nil, Bool.and_true, cfits, Bool.and_eq_false_iff, decide_eq_false_iff_not, letter, FCT.Map.cap, door_one hn]
  unfold faceSize at this
  omega

/-- entries that send one unit in and out: they change nothing but make the search look at the sizes of these faces -/
def neutral (n : ℕ) : List (Option Cons × Option Cons) :=
  [1, 1 + n, 1 + 2 * n, 2 + 2 * n, 3 + 2 * n].map fun p => (some [(p, 5, 5)], some [(p, 5, 5)])

theorem lsum_append (w : ℕ → ℕ) (Q : List Pat) : ∀ P : List Pat, lsum w (P ++ Q) = lsum w P + lsum w Q
  | [] => by simp [lsum]
  | p :: P => by simp [lsum, lsum_append w Q P, add_assoc]

theorem tabPats_append (u : List (Option Cons × Option Cons)) : ∀ t, tabPats (t ++ u) = tabPats t ++ tabPats u
  | [] => rfl
  | a :: t => by simp [tabPats, tabPats_append u t, List.append_assoc]

theorem word_neutral (tab : List (Option Cons × Option Cons)) (w : ℕ → ℕ) : wordCharge n (tab ++ neutral n) w = wordCharge n tab w := by
  have h : ∀ v, lsum v (tabPats (neutral n)) = 0 := fun v => by
    simp only [neutral, List.map_cons, List.map_nil, tabPats, List.cons_append, List.nil_append, lsum]
    have key : ∀ (b : Bool) (x : ℤ), (if b = true then 1 else 0) + ((if b = true then -1 else 0) + x) = x := fun b x => by cases b <;> simp
    simp only [show ∀ c, Pat.fits (-1, c) v = Pat.fits (1, c) v from fun _ => rfl, key]
  simp only [word_eq, tabPats_append, lsum_append, h, add_zero]

/-- two faces with 7 sides that touch each other, and none of them the hub -/
def sevens (n : ℕ) : List Pat :=
  [(1, 2), (1, 1 + n), (2, 1 + n), (1, 1 + 2 * n), (1, 2 + 2 * n), (1, 3 + 2 * n), (2 * n, 1 + 2 * n), (1 + 2 * n, 2 + 2 * n), (2 + 2 * n, 3 + 2 * n)].map fun p => (0, [(p.1, 7, 7), (p.2, 7, 7)])

/-- the faces across two sides in a row touch each other -/
theorem touch (hp : G.Plain) (hc : G.Cubic) (y : D) : ∃ d, G.f d = G.e y ∧ G.f (G.e (G.f y)) = G.e d := by
  have h1 : G.n (G.f y) = G.e y := by simpa [(hp y).1] using G.nfe (G.e y)
  have h2 : G.n (G.n (G.e y)) = G.f y := by rw [← h1]; simpa [pow_succ] using hc (G.f y)
  refine ⟨G.e (G.n (G.e y)), ?_, ?_⟩
  · apply G.n.injective; rw [G.nfe]
  · rw [(hp _).1]; apply G.n.injective; rw [G.nfe, h2]

theorem size_iter [Finite D] (x : D) (r : ℕ) : G.faceSize ((G.f^[r]) x) = G.faceSize x := by
  classical
  have := Fintype.ofFinite D
  exact per_iter G.f x r

theorem size_f [Finite D] (x : D) : G.faceSize (G.f x) = G.faceSize x := size_iter x 1

theorem sevens_avoids [Finite D] (hp : G.Plain) (hc : G.Cubic) (hn : 5 ≤ n) (h : ∀ x, ¬ (G.faceSize x = 7 ∧ G.faceSize (G.e x) = 7)) :
    ∀ P ∈ sevens n, Avoids G n z P := by
  -- the faces across two sides in a row
  have h2 : ∀ x, G.faceSize (G.e x) = 7 → G.faceSize (G.e (G.f x)) = 7 → False := fun x a b => by
    obtain ⟨d, d1, d2⟩ := touch hp hc x
    exact h d ⟨by rw [← a, ← d1, size_f], by rw [← b, ← d2, size_f]⟩
  intro P hP r
  generalize (G.f^[r]) z = w
  have d1 : door G w (stdA n) 1 = G.e w := door_one (by omega) w
  have d2 : door G w (stdA n) 2 = G.e (G.f w) := door_spoke (i := 1) w (by omega)
  have off : ∀ (p q i : ℕ), p + 1 < 1 + 5 * n → stdPar n (p + 1) = q → stdOff n (p + 1) = (i : ℤ) → q < p + 1 →
      door G w (stdA n) (p + 1) = G.e ((G.f^[i]) (door G w (stdA n) q)) := by
    intro p q i hp hq hi h1
    rw [door_std w hp (by omega), hq, hi, zpow_natCast, Equiv.Perm.iterate_eq_pow]
  have hat1 := off n 2 2 (by omega) (by rw [stdPar, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)]) (by simp [stdOff]; omega) (by omega)
  have hat0 := off (2 * n - 1) 1 2 (by omega) (by
    rw [stdPar, ite_eq_right (by omega), ite_eq_left (by omega), show 2 * n - 1 + 1 - n = n by omega, Nat.mod_self]) (by simp [stdOff]; omega) (by omega)
  have fan1 := off (2 * n) 1 3 (by omega) (by simp [stdPar]; omega) (by simp [stdOff]; omega) (by omega)
  have fan2 := off (1 + 2 * n) 1 4 (by omega) (by simp [stdPar]; omega) (by simp [stdOff]; omega) (by omega)
  have fan3 := off (2 + 2 * n) 1 5 (by omega) (by simp [stdPar]; omega) (by simp [stdOff]; omega) (by omega)
  rw [show 2 * n - 1 + 1 = 2 * n by omega, d1] at hat0
  rw [d1] at fan1 fan2 fan3
  rw [d2] at hat1
  set u := G.e w with hu
  have hub : ∀ i, G.faceSize u = 7 → G.faceSize (G.e ((G.f^[i]) u)) = 7 → False := fun i a b => h _ ⟨by rw [size_iter, a], b⟩
  have two : ∀ i, G.faceSize (G.e ((G.f^[i]) u)) = 7 → G.faceSize (G.e ((G.f^[i + 1]) u)) = 7 → False := fun i a b => by
    rw [iterate_succ_apply'] at b; exact h2 _ a b
  have key : ∀ p q, (G.faceSize (door G w (stdA n) p) = 7 → G.faceSize (door G w (stdA n) q) = 7 → False) →
      Pat.fits (0, [(p, 7, 7), (q, 7, 7)]) (fun p => letter G w (stdA n) p) = false := by
    intro p q H
    simp only [Pat.fits, List.all_cons, List.all_nil, Bool.and_true, cfits, letter, FCT.Map.cap]
    unfold faceSize at H
    by_contra hh
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact H (by omega) (by omega)
  simp only [sevens, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply key
  · rw [d1, d2]; exact h2 w
  · rw [d1, add_comm 1 n, hat1]
    obtain ⟨d, e1, e2⟩ := touch hp hc w
    intro a b
    refine h2 (G.e d) (by rw [(hp d).1, ← a, hu, ← e1, size_f]) (by rw [← b]; simp only [iterate_succ_apply', iterate_zero, id, e2])
  · rw [d2, add_comm 1 n, hat1]
    intro a b; exact h _ ⟨by rw [size_iter, a], b⟩
  · rw [d1, add_comm 1 (2 * n), fan1]; exact hub 3
  · rw [d1, show 2 + 2 * n = 1 + 2 * n + 1 by omega, fan2]; exact hub 4
  · rw [d1, show 3 + 2 * n = 2 + 2 * n + 1 by omega, fan3]; exact hub 5
  · rw [hat0, add_comm 1 (2 * n), fan1]; exact two 2
  · rw [show 2 + 2 * n = 1 + 2 * n + 1 by omega, fan2, add_comm 1 (2 * n), fan1]; exact two 3
  · rw [show 3 + 2 * n = 2 + 2 * n + 1 by omega, fan3, show 2 + 2 * n = 1 + 2 * n + 1 by omega, fan2]; exact two 4

end Around
