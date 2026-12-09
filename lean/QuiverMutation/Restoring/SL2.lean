import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.LeastGreatest

/-!
# Integer sequences and `SL₂(ℤ)` trace identities (RESTO, input for the corank-two theorem)

* `seq_*`: positive integer sequences on `ℤ` with `s (p+1) ± s (p-1) = t s p`.
  - `seq_inv_nonpos`: the invariant `s₀² + s₁² − t s₀ s₁` is `≤ 0` (minimum argument).
  - `seq_not_bdd`: for `t ≥ 3` the sequence is unbounded above (maximum argument).
  - `seq_classify`: with `d = ±1`, either `d = 1 ∧ t ≥ 2` or `d = −1 ∧ t = 0`.
  - `seq_const`: for `d = 1`, `t = 2` the sequence is constant.
* `cayley_hamilton2`, `eq_adjugate_of_mul_eq_one`, `pow_mem_span`, `det_smul_add`, `fricke`, `key_identity`:
  `2 × 2` matrix identities (the last two with polynomial certificates computed in
  `docs/formalization-survey/resto/fricke2.py` and `fricke_identity.py`).
-/

namespace Restoring

open Matrix

/-! ### Integer sequences -/

lemma seq_exists_min (s : ℤ → ℤ) (hs : ∀ p, 0 < s p) : ∃ p₀, ∀ p, s p₀ ≤ s p := by
  obtain ⟨lb, ⟨p₀, hp₀⟩, hlb⟩ := Int.exists_least_of_bdd (P := fun z => ∃ p, s p = z)
    ⟨0, fun z ⟨p, hp⟩ => hp ▸ le_of_lt (hs p)⟩ ⟨s 0, 0, rfl⟩
  exact ⟨p₀, fun p => hp₀ ▸ hlb _ ⟨p, rfl⟩⟩

lemma seq_inv_const (s : ℤ → ℤ) (t : ℤ) (hrec : ∀ p, s (p + 1) + s (p - 1) = t * s p) (p : ℤ) :
    s p ^ 2 + s (p + 1) ^ 2 - t * s p * s (p + 1) = s 0 ^ 2 + s 1 ^ 2 - t * s 0 * s 1 := by
  have step : ∀ q, s (q + 1) ^ 2 + s (q + 1 + 1) ^ 2 - t * s (q + 1) * s (q + 1 + 1) =
      s q ^ 2 + s (q + 1) ^ 2 - t * s q * s (q + 1) := by
    intro q
    have h := hrec (q + 1)
    simp only [add_sub_cancel_right] at h
    have : s (q + 1 + 1) = t * s (q + 1) - s q := by linarith
    rw [this]; ring
  induction p using Int.induction_on with
  | zero => simp
  | succ q ih => rw [step q, ih]
  | pred q ih =>
    have := step (-(q : ℤ) - 1)
    simp only [sub_add_cancel] at this
    have e : -(q : ℤ) - 1 + 1 = -q := by ring
    rw [e]
    exact this.symm.trans ih

/-- **Minimum argument.** -/
theorem seq_inv_nonpos (s : ℤ → ℤ) (t : ℤ) (hs : ∀ p, 0 < s p)
    (hrec : ∀ p, s (p + 1) + s (p - 1) = t * s p) : s 0 ^ 2 + s 1 ^ 2 - t * s 0 * s 1 ≤ 0 := by
  obtain ⟨p₀, hp₀⟩ := seq_exists_min s hs
  rw [← seq_inv_const s t hrec p₀]
  have h := hrec p₀
  have ha := hp₀ (p₀ - 1)
  have hb := hp₀ (p₀ + 1)
  have hm := hs p₀
  have : t * s p₀ * s (p₀ + 1) = (s (p₀ + 1) + s (p₀ - 1)) * s (p₀ + 1) := by rw [h]
  rw [this]
  nlinarith

/-- **Maximum argument.** For `t ≥ 3`, a positive sequence is not bounded above. -/
theorem seq_not_bdd (s : ℤ → ℤ) (t : ℤ) (ht : 3 ≤ t) (hs : ∀ p, 0 < s p)
    (hrec : ∀ p, s (p + 1) + s (p - 1) = t * s p) (M : ℤ) (hM : ∀ p, s p ≤ M) : False := by
  obtain ⟨ub, ⟨p₀, hp₀⟩, hub⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ p, s p = z)
    ⟨M, fun z ⟨p, hp⟩ => hp ▸ hM p⟩ ⟨s 0, 0, rfl⟩
  have ha := hub _ ⟨p₀ - 1, rfl⟩
  have hb := hub _ ⟨p₀ + 1, rfl⟩
  have h := hrec p₀
  have hm := hs p₀
  subst hp₀
  nlinarith

/-- Classification of positive sequences with `s (p+1) + d s (p-1) = t s p`, `d = ±1`. -/
theorem seq_classify (s : ℤ → ℤ) (t d : ℤ) (hd : d = 1 ∨ d = -1) (hs : ∀ p, 0 < s p)
    (hrec : ∀ p, s (p + 1) + d * s (p - 1) = t * s p) : (d = 1 ∧ 2 ≤ t) ∨ (d = -1 ∧ t = 0) := by
  rcases hd with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    by_contra hlt
    push Not at hlt
    by_cases h1 : t = 1
    · subst h1
      have e1 := hrec 1; have e2 := hrec 2
      norm_num at e1 e2
      have := hs 3; have := hs 0; have := hs 1; have := hs 2
      linarith
    · have ht : t ≤ 0 := by omega
      have e := hrec 0
      norm_num at e
      have := hs 1; have := hs (-1); have h0 := hs 0
      have : t * s 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht (le_of_lt h0)
      linarith
  · right; refine ⟨rfl, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · -- forward: s (p+1) < s (p-1)
      have hdec : ∀ p, s (p + 1) < s (p - 1) := by
        intro p; have := hrec p; have := hs p; nlinarith
      have key : ∀ j : ℕ, s (1 + 2 * j) ≤ s 1 - j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have := hdec (1 + 2 * j + 1)
          simp only [add_sub_cancel_right] at this
          push_cast
          have e : (1 : ℤ) + 2 * (j + 1) = 1 + 2 * j + 1 + 1 := by ring
          rw [e]; omega
      have := key (s 1).toNat
      have := hs (1 + 2 * ((s 1).toNat : ℤ))
      have := hs 1
      omega
    · have hdec : ∀ p, s (p - 1) < s (p + 1) := by
        intro p; have := hrec p; have := hs p; nlinarith
      have key : ∀ j : ℕ, s (1 - 2 * j) ≤ s 1 - j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have := hdec (1 - 2 * j - 1)
          simp only [sub_add_cancel] at this
          push_cast
          have e : (1 : ℤ) - 2 * (j + 1) = 1 - 2 * j - 1 - 1 := by ring
          rw [e]; omega
      have := key (s 1).toNat
      have := hs (1 - 2 * ((s 1).toNat : ℤ))
      have := hs 1
      omega

/-- For `d = 1`, `t = 2` a positive sequence is constant. -/
theorem seq_const (s : ℤ → ℤ) (hs : ∀ p, 0 < s p) (hrec : ∀ p, s (p + 1) + s (p - 1) = 2 * s p) :
    s 1 = s 0 := by
  set δ := s 1 - s 0 with hδ
  have hlin : ∀ p : ℤ, s p = s 0 + p * δ ∧ s (p + 1) = s 0 + (p + 1) * δ := by
    intro p
    induction p using Int.induction_on with
    | zero => constructor <;> simp [hδ]
    | succ q ih =>
      refine ⟨ih.2, ?_⟩
      have h := hrec (q + 1)
      simp only [add_sub_cancel_right] at h
      have e : s ((q : ℤ) + 1 + 1) = 2 * s (q + 1) - s q := by linarith
      rw [e, ih.1, ih.2]; ring
    | pred q ih =>
      have h := hrec (-(q : ℤ))
      have e1 : -(q : ℤ) - 1 + 1 = -q := by ring
      rw [e1]
      refine ⟨?_, ih.1⟩
      have e : s (-(q : ℤ) - 1) = 2 * s (-q) - s (-q + 1) := by linarith
      rw [e, ih.1, ih.2]; ring
  by_contra hne
  have hδ0 : δ ≠ 0 := by intro h0; apply hne; omega
  have h0 := hs 0
  rcases lt_or_gt_of_ne hδ0 with hneg | hpos
  · have := (hlin (s 0)).1; have := hs (s 0); nlinarith
  · have := (hlin (-s 0)).1; have := hs (-s 0); nlinarith

/-! ### `2 × 2` integer matrices -/

/-- `2 × 2` integer matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

theorem cayley_hamilton2 (M : M2) : M * M = M.trace • M - M.det • (1 : M2) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    trace_fin_two, det_fin_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem eq_adjugate_of_mul_eq_one {M N : M2} (h : M * N = 1) (hd : M.det = 1) : N = M.adjugate := by
  calc N = (M.adjugate * M) * N := by rw [adjugate_mul, hd, one_smul, Matrix.one_mul]
    _ = M.adjugate * (M * N) := by rw [Matrix.mul_assoc]
    _ = M.adjugate := by rw [h, Matrix.mul_one]

theorem add_adjugate (M : M2) : M + M.adjugate = M.trace • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, trace_fin_two, -zsmul_eq_mul] <;> ring

theorem span_mul_self (M : M2) (hd : M.det = 1) (u w : ℤ) :
    (u • M + w • (1 : M2)) * M = (u * M.trace + w) • M + (-u) • (1 : M2) := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, cayley_hamilton2, hd]
  module

theorem span_mul_adj (M : M2) (hd : M.det = 1) (u w : ℤ) :
    (u • M + w • (1 : M2)) * M.adjugate = (-w) • M + (u + w * M.trace) • (1 : M2) := by
  have h1 : M * M.adjugate = 1 := by rw [mul_adjugate, hd, one_smul]
  have h2 : M.adjugate = M.trace • (1 : M2) - M := by rw [← add_adjugate M]; abel
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h1, Matrix.one_mul, h2]
  module

theorem det_smul_add (M : M2) (hd : M.det = 1) (u w : ℤ) :
    (u • M + w • (1 : M2)).det = u ^ 2 + M.trace * u * w + w ^ 2 := by
  rw [det_fin_two] at hd
  rw [det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two, adjugate_fin_two,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
      Fin.isValue]
  rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  linear_combination u ^ 2 * hd

/-- **Fricke's identity** `tr(XY) tr(XY⁻¹) = tr X² + tr Y² − 2 − tr[X,Y]` in `SL₂`. -/
theorem fricke (X Y : M2) (hX : X.det = 1) (hY : Y.det = 1) :
    (X * Y).trace * (X * Y.adjugate).trace =
      X.trace ^ 2 + Y.trace ^ 2 - 2 - (X * Y * X.adjugate * Y.adjugate).trace := by
  rw [det_fin_two] at hX hY
  simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, adjugate_fin_two, -zsmul_eq_mul]
  linear_combination (Y 0 0 ^ 2 + 2 * Y 0 1 * Y 1 0 + Y 1 1 ^ 2) * hX + ((X 0 0 + X 1 1) ^ 2 - 2) * hY

/-- **Key identity.** For `A, h ∈ SL₂` and `B = uA + w ∈ SL₂`, with `Y = hBh`:
`tr Y² + tr(AY)² − tr A · tr Y · tr(AY) = (tr[A,h] − 2) · tr(hB)² − (tr A² − 4)`.
(Polynomial certificate: `docs/formalization-survey/resto/fricke_identity.py`.) -/
theorem key_identity (A h : M2) (u w : ℤ) (hA : A.det = 1) (hh : h.det = 1)
    (huw : u ^ 2 + A.trace * u * w + w ^ 2 = 1) :
    (h * (u • A + w • (1 : M2)) * h).trace ^ 2 + (A * (h * (u • A + w • (1 : M2)) * h)).trace ^ 2 -
        A.trace * (h * (u • A + w • (1 : M2)) * h).trace * (A * (h * (u • A + w • (1 : M2)) * h)).trace =
      ((A * h * A.adjugate * h.adjugate).trace - 2) * (h * (u • A + w • (1 : M2))).trace ^ 2 -
        (A.trace ^ 2 - 4) := by
  rw [det_fin_two] at hA hh
  rw [trace_fin_two] at huw
  simp only [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, adjugate_fin_two, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
  rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  linear_combination (-(A 0 0)^2*(h 0 0)^4*u^2 - 2*(A 0 0)^2*(h 0 0)^3*(h 1 1)*u^2 - (A 0 0)^2*(h 0 0)^2*(h 1 1)^2*u^2 + 2*(A 0 0)^2*(h 0 0)*(h 0 1)*(h 1 0)*(h 1 1)*u^2 - 2*(A 0 0)^2*(h 0 1)^2*(h 1 0)^2*u^2 - 2*(A 0 0)*(A 0 1)*(h 0 0)^3*(h 1 0)*u^2 - 6*(A 0 0)*(A 0 1)*(h 0 0)^2*(h 1 0)*(h 1 1)*u^2 + 2*(A 0 0)*(A 0 1)*(h 0 0)*(h 0 1)*(h 1 0)^2*u^2 - 2*(A 0 0)*(A 0 1)*(h 0 1)*(h 1 0)^2*(h 1 1)*u^2 - 2*(A 0 0)*(A 1 0)*(h 0 0)^3*(h 0 1)*u^2 - 6*(A 0 0)*(A 1 0)*(h 0 0)^2*(h 0 1)*(h 1 1)*u^2 + 2*(A 0 0)*(A 1 0)*(h 0 0)*(h 0 1)^2*(h 1 0)*u^2 - 2*(A 0 0)*(A 1 0)*(h 0 1)^2*(h 1 0)*(h 1 1)*u^2 - 2*(A 0 0)*(A 1 1)*(h 0 0)^2*(h 0 1)*(h 1 0)*u^2 - 4*(A 0 0)*(A 1 1)*(h 0 0)^2*(h 1 1)^2*u^2 - 2*(A 0 0)*(A 1 1)*(h 0 1)*(h 1 0)*(h 1 1)^2*u^2 - 2*(A 0 0)*(h 0 0)^4*u*w - 4*(A 0 0)*(h 0 0)^3*(h 1 1)*u*w - 2*(A 0 0)*(h 0 0)^2*(h 0 1)*(h 1 0)*u*w - 2*(A 0 0)*(h 0 0)^2*(h 1 1)^2*u*w - 4*(A 0 0)*(h 0 0)*(h 0 1)*(h 1 0)*(h 1 1)*u*w - 2*(A 0 0)*(h 0 1)*(h 1 0)*(h 1 1)^2*u*w - (A 0 1)^2*(h 0 0)^2*(h 1 0)^2*u^2 - 4*(A 0 1)^2*(h 0 0)*(h 1 0)^2*(h 1 1)*u^2 + 2*(A 0 1)^2*(h 0 1)*(h 1 0)^3*u^2 - (A 0 1)^2*(h 1 0)^2*(h 1 1)^2*u^2 - 2*(A 0 1)*(A 1 0)*(h 0 0)^2*(h 0 1)*(h 1 0)*u^2 - 4*(A 0 1)*(A 1 0)*(h 0 0)^2*(h 1 1)^2*u^2 - 2*(A 0 1)*(A 1 0)*(h 0 1)*(h 1 0)*(h 1 1)^2*u^2 - 2*(A 0 1)*(A 1 1)*(h 0 0)*(h 0 1)*(h 1 0)^2*u^2 - 6*(A 0 1)*(A 1 1)*(h 0 0)*(h 1 0)*(h 1 1)^2*u^2 + 2*(A 0 1)*(A 1 1)*(h 0 1)*(h 1 0)^2*(h 1 1)*u^2 - 2*(A 0 1)*(A 1 1)*(h 1 0)*(h 1 1)^3*u^2 - 2*(A 0 1)*(h 0 0)^3*(h 1 0)*u*w - 6*(A 0 1)*(h 0 0)^2*(h 1 0)*(h 1 1)*u*w - 6*(A 0 1)*(h 0 0)*(h 1 0)*(h 1 1)^2*u*w - 2*(A 0 1)*(h 1 0)*(h 1 1)^3*u*w - (A 1 0)^2*(h 0 0)^2*(h 0 1)^2*u^2 - 4*(A 1 0)^2*(h 0 0)*(h 0 1)^2*(h 1 1)*u^2 + 2*(A 1 0)^2*(h 0 1)^3*(h 1 0)*u^2 - (A 1 0)^2*(h 0 1)^2*(h 1 1)^2*u^2 - 2*(A 1 0)*(A 1 1)*(h 0 0)*(h 0 1)^2*(h 1 0)*u^2 - 6*(A 1 0)*(A 1 1)*(h 0 0)*(h 0 1)*(h 1 1)^2*u^2 + 2*(A 1 0)*(A 1 1)*(h 0 1)^2*(h 1 0)*(h 1 1)*u^2 - 2*(A 1 0)*(A 1 1)*(h 0 1)*(h 1 1)^3*u^2 - 2*(A 1 0)*(h 0 0)^3*(h 0 1)*u*w - 6*(A 1 0)*(h 0 0)^2*(h 0 1)*(h 1 1)*u*w - 6*(A 1 0)*(h 0 0)*(h 0 1)*(h 1 1)^2*u*w - 2*(A 1 0)*(h 0 1)*(h 1 1)^3*u*w - (A 1 1)^2*(h 0 0)^2*(h 1 1)^2*u^2 + 2*(A 1 1)^2*(h 0 0)*(h 0 1)*(h 1 0)*(h 1 1)*u^2 - 2*(A 1 1)^2*(h 0 0)*(h 1 1)^3*u^2 - 2*(A 1 1)^2*(h 0 1)^2*(h 1 0)^2*u^2 - (A 1 1)^2*(h 1 1)^4*u^2 - 2*(A 1 1)*(h 0 0)^2*(h 0 1)*(h 1 0)*u*w - 2*(A 1 1)*(h 0 0)^2*(h 1 1)^2*u*w - 4*(A 1 1)*(h 0 0)*(h 0 1)*(h 1 0)*(h 1 1)*u*w - 4*(A 1 1)*(h 0 0)*(h 1 1)^3*u*w - 2*(A 1 1)*(h 0 1)*(h 1 0)*(h 1 1)^2*u*w - 2*(A 1 1)*(h 1 1)^4*u*w - (h 0 0)^4*w^2 - 2*(h 0 0)^3*(h 1 1)*w^2 - 2*(h 0 0)^2*(h 0 1)*(h 1 0)*w^2 + 4*(h 0 0)^2*(h 1 1)^2*u^2 - 2*(h 0 0)^2*(h 1 1)^2*w^2 - 4*(h 0 0)*(h 0 1)*(h 1 0)*(h 1 1)*u^2 - 4*(h 0 0)*(h 0 1)*(h 1 0)*(h 1 1)*w^2 - 2*(h 0 0)*(h 1 1)^3*w^2 - 2*(h 0 1)*(h 1 0)*(h 1 1)^2*w^2 - 4*(h 0 1)*(h 1 0)*u^2 - (h 1 1)^4*w^2) * hA + (-(A 0 0)^3*(h 0 0)*(h 1 1)*u*w + (A 0 0)^3*(h 0 1)*(h 1 0)*u*w - (A 0 0)^3*u*w - 3*(A 0 0)^2*(A 1 1)*(h 0 0)*(h 1 1)*u*w + 3*(A 0 0)^2*(A 1 1)*(h 0 1)*(h 1 0)*u*w - 3*(A 0 0)^2*(A 1 1)*u*w - 2*(A 0 0)^2*(h 0 0)^2*u^2 - (A 0 0)^2*(h 0 0)*(h 1 1)*u^2 - (A 0 0)^2*(h 0 0)*(h 1 1)*w^2 + (A 0 0)^2*(h 0 1)*(h 1 0)*u^2 + (A 0 0)^2*(h 0 1)*(h 1 0)*w^2 - (A 0 0)^2*u^2 - (A 0 0)^2*w^2 - 4*(A 0 0)*(A 0 1)*(h 0 0)*(h 1 0)*u^2 - 4*(A 0 0)*(A 1 0)*(h 0 0)*(h 0 1)*u^2 - 3*(A 0 0)*(A 1 1)^2*(h 0 0)*(h 1 1)*u*w + 3*(A 0 0)*(A 1 1)^2*(h 0 1)*(h 1 0)*u*w - 3*(A 0 0)*(A 1 1)^2*u*w - 6*(A 0 0)*(A 1 1)*(h 0 0)*(h 1 1)*u^2 - 2*(A 0 0)*(A 1 1)*(h 0 0)*(h 1 1)*w^2 - 2*(A 0 0)*(A 1 1)*(h 0 1)*(h 1 0)*u^2 + 2*(A 0 0)*(A 1 1)*(h 0 1)*(h 1 0)*w^2 - 2*(A 0 0)*(A 1 1)*u^2 - 2*(A 0 0)*(A 1 1)*w^2 - 4*(A 0 0)*(h 0 0)^2*u*w - 4*(A 0 0)*(h 0 1)*(h 1 0)*u*w + 4*(A 0 0)*u*w - 2*(A 0 1)^2*(h 1 0)^2*u^2 - 4*(A 0 1)*(A 1 1)*(h 1 0)*(h 1 1)*u^2 - 4*(A 0 1)*(h 0 0)*(h 1 0)*u*w - 4*(A 0 1)*(h 1 0)*(h 1 1)*u*w - 2*(A 1 0)^2*(h 0 1)^2*u^2 - 4*(A 1 0)*(A 1 1)*(h 0 1)*(h 1 1)*u^2 - 4*(A 1 0)*(h 0 0)*(h 0 1)*u*w - 4*(A 1 0)*(h 0 1)*(h 1 1)*u*w - (A 1 1)^3*(h 0 0)*(h 1 1)*u*w + (A 1 1)^3*(h 0 1)*(h 1 0)*u*w - (A 1 1)^3*u*w - (A 1 1)^2*(h 0 0)*(h 1 1)*u^2 - (A 1 1)^2*(h 0 0)*(h 1 1)*w^2 + (A 1 1)^2*(h 0 1)*(h 1 0)*u^2 + (A 1 1)^2*(h 0 1)*(h 1 0)*w^2 - 2*(A 1 1)^2*(h 1 1)^2*u^2 - (A 1 1)^2*u^2 - (A 1 1)^2*w^2 - 4*(A 1 1)*(h 0 1)*(h 1 0)*u*w - 4*(A 1 1)*(h 1 1)^2*u*w + 4*(A 1 1)*u*w - 2*(h 0 0)^2*w^2 + 4*(h 0 0)*(h 1 1)*u^2 - 4*(h 0 1)*(h 1 0)*w^2 - 2*(h 1 1)^2*w^2 + 4*u^2 + 4*w^2) * hh + (-(A 0 0)^2 - 2*(A 0 0)*(A 1 1) - (A 1 1)^2 + 4) * huw

end Restoring
