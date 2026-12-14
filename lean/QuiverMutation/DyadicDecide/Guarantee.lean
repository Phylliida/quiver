import QuiverMutation.DyadicDecide.Chamber
import QuiverMutation.UserImpl.Cap.CapClosed

/-!
# The rounding guarantee at the scale `2^limit` (writeup page 4; DYAD2)

If `x = κ ψ` (`ψ` the cap setup's beacon, `κ ≠ 0`), `w` is within `3/4` of `2^bits x / size` with
`size ≤ |x_j| + size/(4·2^bits)`, and `2^bits > 2n·capE`, then `w` itself is positive on the sign-adjusted frame
vectors: `w·(s g_v) ≥ (2^bits − 1/4)/capRbar − (3/4) n capG > 0` (`ratio_le`, `gvec_le`, `capEL_le`).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

theorem guarantee {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : UserImpl.CapSetup B σ ψ)
    (hin : UserImpl.InScope (maxAbs B) B σ) {k : Fin n → ℤ} {w : Mat n} (hk : IsSection S.B0 k)
    (hcut : ∀ x : ℤ × Fin n, tu S.sd x < S.u ↔ x.1 ≤ k x.2) (hw : SecFrame S.B0 k w)
    (hwpos : ∀ a, 0 < ev (QuiverMutation.phiU S.sd S.u) (w *ᵥ simple a))
    {x : Fin n → ℝ} {κ : ℝ} (hκ : κ ≠ 0) (hx : x = κ • ψ) {wv : Fin n → ℤ} {size : ℝ} {bits : ℕ}
    (hbits : 2 * n * (capE n (maxAbs B) : ℝ) < 2 ^ bits) (hsize : 0 < size)
    (hj : ∃ j, size ≤ |x j| + size / (4 * 2 ^ bits))
    (hround : ∀ i, |(wv i : ℝ) - 2 ^ bits * x i / size| ≤ 3 / 4) (v : Fin n) :
    0 < ev (fun i => (wv i : ℝ)) ((if 0 < κ then (1 : ℤ) else -1) • S.gvec w v) := by
  obtain ⟨hn2, hβ1⟩ := UserImpl.inScope_bounds hin
  have hβ : maxAbs B ≤ maxAbs B := le_rfl
  have hgle := S.gvec_le hβ hk hcut hw
  have hgpos := S.gvec_pos hwpos
  have hG1 : 1 ≤ capG n (maxAbs B) := by
    obtain ⟨i0, hi0⟩ : ∃ i0, S.gvec w ⟨0, S.npos⟩ i0 ≠ 0 := by
      by_contra h; push_neg at h
      exact S.gvec_ne_zero hw.1 ⟨0, S.npos⟩ (funext h)
    have h1 : (1 : ℝ) ≤ |(S.gvec w ⟨0, S.npos⟩ i0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi0
    exact h1.trans (hgle _ i0)
  set R := capRbar n (maxAbs B) with hRdef
  set M := capG n (maxAbs B) with hMdef
  have hR : ∀ j, |ψ j| ≤ R * ev ψ (S.gvec w v) := fun j => S.ratio_le hβ hG1 (hgle v) (hgpos v) j
  have hX1 := one_le_capX1 n (maxAbs B)
  have hRpos : 0 < R := by
    rw [hRdef, capRbar]
    have : (0 : ℝ) < 3 * n * M * capX1 n (maxAbs B) ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast S.npos
      positivity
    positivity
  set g := S.gvec w v with hgdef
  set sg : ℤ := if 0 < κ then 1 else -1 with hsg
  have hS : (0 : ℝ) < 2 ^ bits := by positivity
  -- `ev φ' (s g)` with `φ' = 2^bits x / size`
  have hκs : (sg : ℝ) * κ = |κ| := by
    rw [hsg]; split_ifs with h
    · simp [abs_of_pos h]
    · push_cast; rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hκ)]; ring
  have hevx : ev x (sg • g) = |κ| * ev ψ g := by
    rw [hx, ev_smul]
    simp only [ev, Pi.smul_apply, smul_eq_mul]
    rw [← hκs]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  obtain ⟨j, hjle⟩ := hj
  have hxj : |x j| ≤ |κ| * (R * ev ψ g) := by
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hR j) (abs_nonneg _)
  have hgp : 0 < ev ψ g := hgpos v
  -- `size (1 − 1/(4S)) ≤ |κ| R ψ(g)`
  have hsz : size * (1 - 1 / (4 * 2 ^ bits)) ≤ |κ| * (R * ev ψ g) := by
    have : size / (4 * 2 ^ bits) = size * (1 / (4 * 2 ^ bits)) := by ring
    nlinarith
  -- the sum `Σ |g_i| ≤ n M`
  have hgsum : (∑ i, |((sg • g) i : ℝ)|) ≤ n * M := by
    calc (∑ i, |((sg • g) i : ℝ)|) = ∑ i, |(g i : ℝ)| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]; push_cast
          rw [abs_mul]; rw [hsg]; split_ifs <;> simp
      _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum fun i _ => hgle v i
      _ = n * M := by simp
  -- `ev w (s g) ≥ ev φ' (s g) − (3/4) Σ |g_i|`
  have hdiff : ev (fun i => (wv i : ℝ)) (sg • g) ≥
      2 ^ bits / size * ev x (sg • g) - 3 / 4 * ∑ i, |((sg • g) i : ℝ)| := by
    have e1 : ev (fun i => (wv i : ℝ)) (sg • g) - 2 ^ bits / size * ev x (sg • g) =
        ∑ i, ((wv i : ℝ) - 2 ^ bits * x i / size) * ((sg • g) i : ℝ) := by
      simp only [ev, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    have e2 : ∑ i, ((wv i : ℝ) - 2 ^ bits * x i / size) * ((sg • g) i : ℝ) ≥
        -(∑ i, 3 / 4 * |((sg • g) i : ℝ)|) := by
      rw [ge_iff_le, neg_le, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hround i
      have h2 := neg_abs_le (((wv i : ℝ) - 2 ^ bits * x i / size) * ((sg • g) i : ℝ))
      rw [abs_mul] at h2
      nlinarith [abs_nonneg (((sg • g) i : ℝ))]
    rw [← Finset.mul_sum] at e2
    linarith
  -- the bound
  have hcapEL : R * M ≤ (capE n (maxAbs B) : ℝ) := by
    have := UserImpl.capEL_le hn2 hβ1; rwa [capEL] at this
  have hE1 : (1 : ℝ) ≤ capE n (maxAbs B) := by
    have : 1 ≤ capE n (maxAbs B) := Nat.one_le_pow _ _ (by
      have : 0 < n * (1 + maxAbs B) := Nat.mul_pos S.npos (by omega)
      exact this)
    exact_mod_cast this
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hφ' : (2 ^ bits - 1 / 4) / R ≤ 2 ^ bits / size * ev x (sg • g) := by
    rw [hevx, div_le_iff₀ hRpos]
    have h4 : (2 : ℝ) ^ bits - 1 / 4 = 2 ^ bits * (1 - 1 / (4 * 2 ^ bits)) := by field_simp
    rw [h4]
    have key : 2 ^ bits * (1 - 1 / (4 * 2 ^ bits)) * size ≤ 2 ^ bits * (|κ| * (R * ev ψ g)) := by
      have := mul_le_mul_of_nonneg_left hsz hS.le
      linarith
    calc 2 ^ bits * (1 - 1 / (4 * 2 ^ bits)) = (2 ^ bits * (1 - 1 / (4 * 2 ^ bits)) * size) / size := by
          field_simp
      _ ≤ (2 ^ bits * (|κ| * (R * ev ψ g))) / size := by gcongr
      _ = 2 ^ bits / size * (|κ| * ev ψ g) * R := by ring
  have hfinal : (2 ^ bits - 1 / 4) / R - 3 / 4 * (n * M) > 0 := by
    rw [gt_iff_lt, sub_pos, lt_div_iff₀ hRpos]
    nlinarith
  linarith

end QuiverMutation.Dyadic
