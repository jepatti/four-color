import FourColorGeometry.Sym.JoinChunk

/-!
# Small per-class targets: forward simulation into the shared automaton

A class's landing automaton `Mk` (a `KA`, i.e. reverse edge tree) is small. `ckFsim` checks a table `Q` from its
states to states of the shared automaton `K` (forward tree `KF`, checked against `K.KR` by `ckKF`): every word `Mk`
accepts is accepted by `K` with accepting set `accOf accL`.
-/

set_option linter.all false

namespace FourColor.Sym.Quot

open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse

def ckFsim (Mk K : KA) (MaccT KF accL Q : ST) : Bool :=
  (Mk.st.all fun s => K.st.any fun k => (Q.cols s).any (Nat.beq k)) &&
  (Mk.KR.rows.all fun a => a.2.all fun v => (Q.cols v).all fun q =>
    (KF.cols (4 * q + a.1 % 4)).any fun q' => (Q.cols (a.1 / 4)).any (Nat.beq q')) &&
  (MaccT.rows.all fun a => (Q.cols a.1).all fun q => (accL.cols q).any fun _ => true)

theorem fsim_run {Mk K : KA} {MaccT KF accL Q : ST} (h : ckFsim Mk K MaccT KF accL Q = true)
    (hw : wf Mk.KR = true) (hKF : ckKF KF K.KR = true) :
    ∀ (u : List Color) (v f k q : ℕ), Run (redgesOf Mk.KR) v u f → q ∈ Q.cols v →
      Run (redgesOf K.KR) k [] q → ∃ q2 ∈ Q.cols f, Run (redgesOf K.KR) q u q2
  | [], v, f, k, q, hr, hq, _ => by
    have : v = f := hr
    subst this
    exact ⟨q, hq, rfl⟩
  | c :: u, v, f, k, q, hr, hq, hk => by
    obtain ⟨m, he, hr'⟩ := hr
    have hc := redges_cols hw he
    have h0 := h
    unfold ckFsim at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, h2⟩, -⟩ := h
    obtain ⟨cs, hrow, hvcs⟩ := ST.mem_rows_of_cols hc
    have k1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 _ hrow) v hvcs) q hq
    obtain ⟨q', hq', k2⟩ := List.any_eq_true.1 k1
    obtain ⟨y, hy, hyq⟩ := List.any_eq_true.1 k2
    have hy' : q' = y := nbeq_iff.1 hyq
    subst hy'
    have hmod : (4 * m + cn c) % 4 = cn c := by have := cn_lt c; omega
    have hdiv : (4 * m + cn c) / 4 = m := key_div m c
    rw [hmod] at hq'
    rw [hdiv] at hy
    have he2 := kf_sound hKF hq'
    obtain ⟨q2, hq2, hrun⟩ := fsim_run h0 hw hKF u m f q' q' hr' hy rfl
    exact ⟨q2, hq2, q', he2, hrun⟩

/-- **Small target into the shared automaton.** -/
theorem fsim {Mk K : KA} {MaccT KF accL Q : ST} (h : ckFsim Mk K MaccT KF accL Q = true)
    (hw : wf Mk.KR = true) (hKF : ckKF KF K.KR = true) {u : List Color}
    (hu : (Mk.va (accOf MaccT)).Acc u) : (K.va (accOf accL)).Acc u := by
  obtain ⟨s, hs, f, hf, hr⟩ := hu
  have h0 := h
  unfold ckFsim at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  obtain ⟨k, hk, k1⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 s hs)
  obtain ⟨q, hq, hqk⟩ := List.any_eq_true.1 k1
  have : k = q := nbeq_iff.1 hqk
  subst this
  obtain ⟨q2, hq2, hrun⟩ := fsim_run h0 hw hKF u s f k k hr hq rfl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
  have k3 := List.all_eq_true.1 (List.all_eq_true.1 h3 a ha) q2 hq2
  exact ⟨k, hk, q2, mem_accOf k3, hrun⟩


end FourColor.Sym.Quot
