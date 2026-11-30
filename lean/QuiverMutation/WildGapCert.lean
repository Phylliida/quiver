import QuiverMutation.WildGap
import QuiverMutation.CertStage

/-!
# The spectral gap caps the certificate exponent

The certificate stage needs an exponent `m` with `cCⁿ ρ² < ρ^{2m}` (`CertStage.cert_stage`,
`cert_stage_alg`), where `cC = n!(Λ + (1+β)ⁿ + 1)ⁿ`. Without a lower bound on `ρ - 1` beyond
`ρ - 1 ≥ (Λ+1)^{1-n}`, the explicit exponent is `mStar n β = cCⁿ (Λ+1)^{n-1} + 1`, whose value is exponential
(its bit size is `≤ 11 (n+1)³ (size β + 1)`). With the gap `ρ ≥ 1 + 1/231` (`SpectralData.rho_ge_gap`) and
`(1 + 1/231)^{231} ≥ 2`, the exponent `mGap n β = 116 · n · size(cCN n β) + 2` already passes:

* `thr_of_gap`: `ρ ≥ 1 + 1/231`, `0 ≤ C ≤ 2^b` ⇒ `Cⁿ ρ² < ρ^{2(116 n b + 2)}`;
* `least_thr_le_mGap`: the least threshold exponent is `≤ mGap n β` for every `SpectralData`;
* `cert_thr_gap`: the form of `cert_stage_alg`'s first conclusion with `mGap` in place of `mStar`;
* `mGap_le`: `mGap n β ≤ 820 (n+1)³ (size β + 1)`, a polynomial value, so the doubling search
  `m = 1, 2, 4, …` needs only `size (mGap n β) = O(log (n + size β))` rounds instead of
  `size (mStar n β) = O(n³ size β)`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace WildGap

/-- The gap exponent `116 · n · size(cC) + 2`. -/
def mGap (n β : ℕ) : ℕ := 116 * n * Nat.size (cCN n β) + 2

/-- `2^k ≤ (1 + 1/231)^{231 k}` (Bernoulli). -/
lemma two_pow_le_gap (k : ℕ) : (2 : ℝ) ^ k ≤ (1 + 1 / 231) ^ (231 * k) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (by norm_num)
  have := one_add_mul_le_pow (a := (1 / 231 : ℝ)) (by norm_num) 231
  norm_num at this ⊢

/-- **The threshold from the gap.** -/
lemma thr_of_gap {ρ C : ℝ} {b : ℕ} (hρ : 1 + 1 / 231 ≤ ρ) (hC0 : 0 ≤ C) (hCb : C ≤ 2 ^ b) :
    C ^ n * ρ ^ 2 < ρ ^ (2 * (116 * n * b + 2)) := by
  have hρ1 : 1 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have h1 : C ^ n ≤ ρ ^ (232 * (n * b)) := by
    calc C ^ n ≤ ((2 : ℝ) ^ b) ^ n := pow_le_pow_left₀ hC0 hCb n
      _ = (2 : ℝ) ^ (n * b) := by rw [← pow_mul, mul_comm]
      _ ≤ (1 + 1 / 231) ^ (231 * (n * b)) := two_pow_le_gap _
      _ ≤ ρ ^ (231 * (n * b)) := pow_le_pow_left₀ (by norm_num) hρ _
      _ ≤ ρ ^ (232 * (n * b)) := pow_le_pow_right₀ hρ1.le (by omega)
  have h2 : ρ ^ 2 < ρ ^ 4 := pow_lt_pow_right₀ hρ1 (by norm_num)
  have e : ρ ^ (2 * (116 * n * b + 2)) = ρ ^ (232 * (n * b)) * ρ ^ 4 := by
    rw [← pow_add]; congr 1; ring
  rw [e]
  have h3 : 0 < ρ ^ (232 * (n * b)) := by positivity
  calc C ^ n * ρ ^ 2 ≤ ρ ^ (232 * (n * b)) * ρ ^ 2 := by gcongr
    _ < ρ ^ (232 * (n * b)) * ρ ^ 4 := by gcongr

lemma cC_le_two_pow (n β : ℕ) : cC n β ≤ 2 ^ Nat.size (cCN n β) := by
  rw [cC_eq]
  exact_mod_cast (Nat.lt_size_self (cCN n β)).le

lemma cC_nonneg (n β : ℕ) : 0 ≤ cC n β := by rw [cC_eq]; exact Nat.cast_nonneg _

/-- `mGap` passes the threshold of the certificate stage. -/
lemma thr_mGap {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (β : ℕ) :
    cC n β ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * mGap n β) :=
  thr_of_gap (SpectralData.rho_ge_gap hskew hup sd) (cC_nonneg n β) (cC_le_two_pow n β)

/-- **The least threshold exponent is at most `mGap`.** -/
theorem least_thr_le_mGap {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) (β : ℕ) :
    ∃ hex : ∃ m, cC n β ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m), Nat.find hex ≤ mGap n β := by
  classical
  have h := thr_mGap hskew hup sd β
  exact ⟨⟨_, h⟩, Nat.find_min' _ h⟩

/-- **`cert_stage_alg`'s exponent with the gap**: some `m₀ ≤ mGap n βin` passes the threshold with
`ρ^{m₀} ≤ Λ² cCⁿ` (given `ρ ≤ Λ`, which `CertStage.rows_facts` provides in that setting). -/
theorem cert_thr_gap {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) {βin : ℕ}
    (hΛ : sd.ρ ≤ Caps.LamN n βin) :
    ∃ m0 ≤ mGap n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 ≤ (Caps.LamN n βin : ℝ) ^ 2 * (cCN n βin : ℝ) ^ n := by
  have hC1 : 1 ≤ cC n βin := by
    rw [cC_eq]
    have : 1 ≤ cCN n βin := by
      unfold cCN
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero n)
        (pow_ne_zero _ (by unfold cBN; positivity)))
    exact_mod_cast this
  obtain ⟨m0, hle, hthr, hbd⟩ :=
    CertStage.exists_small_thr sd.one_lt hΛ hC1 (thr_mGap hskew hup sd βin)
  exact ⟨m0, hle, hthr, by rw [← cC_eq]; exact hbd⟩

/-- **`mGap` is a polynomial value**: `mGap n β ≤ 820 (n+1)³ (size β + 1)`. -/
theorem mGap_le (n β : ℕ) : mGap n β ≤ 820 * (n + 1) ^ 3 * (Nat.size β + 1) := by
  have hb := Caps.Bd.cCN' (Caps.Bd.size n β)
  unfold Caps.Bd at hb
  have hs : Nat.size (cCN n β) ≤ 6 * ((n + 1) ^ 2 * (Nat.size β + 1)) + 1 := by
    rw [Nat.size_le]
    calc cCN n β ≤ 2 ^ ((2 * 1 + 4) * ((n + 1) ^ (0 + 2) * (Nat.size β + 1))) := hb
      _ < 2 ^ (6 * ((n + 1) ^ 2 * (Nat.size β + 1)) + 1) := Nat.pow_lt_pow_right (by norm_num) (by simp)
  unfold mGap
  have hM : 1 ≤ (n + 1) ^ 2 * (Nat.size β + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e1 : n ≤ n + 1 := by omega
  calc 116 * n * Nat.size (cCN n β) + 2 ≤ 116 * (n + 1) * (6 * ((n + 1) ^ 2 * (Nat.size β + 1)) + 1) + 2 := by
        gcongr
    _ ≤ 820 * (n + 1) ^ 3 * (Nat.size β + 1) := by
        have h1 : (n + 1) ≤ (n + 1) ^ 3 * (Nat.size β + 1) := by
          calc n + 1 = (n + 1) * 1 := by ring
            _ ≤ (n + 1) * ((n + 1) ^ 2 * (Nat.size β + 1)) := Nat.mul_le_mul_left _ hM
            _ = (n + 1) ^ 3 * (Nat.size β + 1) := by ring
        have h2 : 1 ≤ (n + 1) ^ 3 * (Nat.size β + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith

end WildGap

end QuiverMutation
