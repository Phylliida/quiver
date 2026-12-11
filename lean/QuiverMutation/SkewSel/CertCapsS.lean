import QuiverMutation.SkewSel.AccelInputS
import QuiverMutation.SkewSel.PsiLinkS
import QuiverMutation.CapsClosed
import QuiverMutation.Grid

/-!
# The closed-form caps at a species seed order

Setting of `select_stageS`: `IsSymz d0 B0` acyclic seed (spectral data `sd`), input `IsSymz d B'` with entries `≤ β`,
`0 < d_i, d0_i ≤ D`, `SeedHypsS d0 d B0 B' σ L`, `Φ_in = coxeterAtS B' σ`, adjugate rows `λ₊ = adj(ρI − Φ_in)_{r₊ ·}`,
`λ₋ = adj(ρ⁻¹I − Φ_in)_{r₋ ·}`, and the functional `ψ_j = σ(t^j λ₊ + ε t^{−j} λ₋)` with `t^{2n+1} = ρ`.

* `exists_good_gridS`: some `j ≤ 2n` makes `u = A/t^{2j}` `δ`-good, `δ = log ρ / (2(2n+1))`.
* `seed_weightsS`: the seed weights are `≤ wT n β` (trace bound, `tr Φ₀ = tr Φ_in`).
* `BnCS n β D` (closed-form natural cap) and `hBn_closedS`.
* `caps_closedS`: the separation `σλ₊ = κ ℓ⁺ ∘ L`, `σελ₋ = −κA ℓ⁻ ∘ L`, and the per-vector cap
  `|ℓ⁺(Le_k)| + u|ℓ⁻(Le_k)| ≤ √u √|ℓ⁺y⁺| · min(δ,2) √(KgS n (wT n β) D) · BnCS n β D`.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ}

open Classical in
/-- **A good grid value** (species). -/
theorem exists_good_gridS {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B) (hup : UpperLabelled B)
    (sd : SpectralData B) {A t : ℝ} (hA : 0 < A) (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) :
    ∃ j ≤ 2 * n, ∀ x, Real.log sd.ρ / (2 * (2 * n + 1)) ≤
      |Real.log (A / (t ^ j) ^ 2) - Real.log (tuS d sd x)| := by
  have hρ1 := sd.one_lt
  have hlogρ : 0 < Real.log sd.ρ := Real.log_pos hρ1
  set ℓ := 2 * Real.log sd.ρ with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have hg := goods hℓ (fun i => Real.log (tuS d sd (0, i))) (Real.log A)
  obtain ⟨j, hj⟩ : ((Finset.range (2 * n + 1)).filter fun j : ℕ => ∀ (m : ℤ) (i : Fin n),
      ℓ / (4 * (2 * n + 1)) ≤ |Real.log A - j * ℓ / (2 * n + 1) - (m * ℓ + Real.log (tuS d sd (0, i)))|).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_filter, Finset.mem_range] at hj
  refine ⟨j, by omega, fun x => ?_⟩
  have hlogt : Real.log t * (2 * n + 1) = Real.log sd.ρ := by
    rw [← htq, Real.log_pow]; push_cast; ring
  have htu0 : 0 < tuS d sd (0, x.2) := tuS_pos h hup sd _
  have hρ0 : 0 < sd.ρ := by linarith
  have h1 : Real.log (A / (t ^ j) ^ 2) = Real.log A - j * ℓ / (2 * n + 1) := by
    rw [Real.log_div hA.ne' (by positivity), ← pow_mul, Real.log_pow, hℓdef, ← hlogt]
    push_cast; field_simp
  have h2 : Real.log (tuS d sd x) = x.1 * ℓ + Real.log (tuS d sd (0, x.2)) := by
    rw [tuS_eq h hup sd x, Real.log_mul (by positivity) htu0.ne', Real.log_zpow, hℓdef]
    push_cast; ring
  rw [h1, h2]
  have := hj.2 x.1 x.2
  calc Real.log sd.ρ / (2 * (2 * n + 1)) = ℓ / (4 * (2 * n + 1)) := by rw [hℓdef]; field_simp; ring
    _ ≤ _ := this

/-- The functional splits as `ψ_j = t^j λ₊ + ε t^{−j} λ₋` (any integer matrix `A`). -/
lemma psiF_splitS {A : Mat n} {Bs : List (Matrix (Fin n) (Fin n) ℤ)}
    (hBs : ∀ (μ : ℝ) (i k : Fin n), adjugate (scalar (Fin n) μ - toReal A) i k =
      ∑ m ∈ Finset.range Bs.length, ((Bs.getD m 0) i k : ℝ) * μ ^ m)
    {q : ℕ} {t ρ : ℝ} (htq : t ^ q = ρ) (rp rm : Fin n) (ε : ℤ) (j : ℕ) (a : Fin n) :
    Exact.psiF Bs rp rm ε q j t a =
      t ^ j * adjugate (scalar (Fin n) ρ - toReal A) rp a +
        ε * (t ^ j)⁻¹ * adjugate (scalar (Fin n) ρ⁻¹ - toReal A) rm a := by
  rw [hBs, hBs]
  unfold Exact.psiF
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : t ^ (q * m + j) = t ^ j * ρ ^ m := by rw [pow_add, pow_mul, htq, mul_comm]
  rw [h1, mul_inv, inv_pow]
  ring

/-! ### Closed-form constants -/

/-- Upper bound for `1/KgS`. -/
def KgSInvN (n β D : ℕ) : ℕ := (1 + n * (D * (1 + β)) * cCN n β) ^ (n - 1) * (n * cCN n β)

lemma inv_KgS_le (n β D : ℕ) : 1 / KgS n β D ≤ KgSInvN n β D := by
  unfold KgS KgSInvN
  rw [one_div_one_div, show (n.factorial * cBound n β ^ n : ℝ) = cC n β from rfl, cC_eq]
  push_cast
  have h0 : (0 : ℝ) ≤ n * (D * (1 + β)) * cCN n β := by positivity
  gcongr
  exact max_one_le_one_add h0

lemma KcS_le (n β D : ℕ) : KcS n β D ≤ (D * KcN n β : ℕ) := by
  unfold KcS; push_cast
  exact mul_le_mul_of_nonneg_left (Kc_le n β) (Nat.cast_nonneg D)

/-- **The closed-form species cap.** -/
def BnCS (n β D : ℕ) : ℕ :=
  (D * KcN n β + 1) * (Caps.LamN n β * Caps.LamN n β * cCN n β ^ n + cCN n β ^ n + 2) *
    (2 * (2 * n + 1) * Caps.LamN n β * (Caps.LamN n β + 1) ^ (n - 1)) * (KgSInvN n (wT n β) D + 1)

/-- **The cap inequality in closed form** (species `Caps.hBn_closed`). -/
lemma hBn_closedS (β D : ℕ) (hn : 0 < n) {δ : ℝ}
    (hδ : 1 / (2 * (2 * n + 1) * (Caps.LamN n β : ℝ) * ((Caps.LamN n β : ℝ) + 1) ^ (n - 1)) ≤ δ) :
    Real.sqrt (KcS n β D) * (1 / Real.sqrt (1 / ((Caps.LamN n β : ℝ) ^ 2 * cC n β ^ n)) +
      Real.sqrt (cC n β ^ n)) ≤ min δ 2 * Real.sqrt (KgS n (wT n β) D) * (BnCS n β D : ℝ) := by
  set Λ : ℝ := (Caps.LamN n β : ℝ) with hΛdef
  set C : ℝ := cC n β with hCdef
  set ν := KgS n (wT n β) D with hνdef
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛdef]; unfold Caps.LamN; push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ (1 + β) ^ n := one_le_pow₀ (by linarith [(Nat.cast_nonneg β : (0 : ℝ) ≤ β)])
    nlinarith
  have hC0 : 0 < C := cC_pos n β
  have hCn : 0 < C ^ n := pow_pos hC0 n
  have hν : 0 < ν := KgS_pos n _ D hn
  have hKc : 0 ≤ KcS n β D := by unfold KcS; exact mul_nonneg (Nat.cast_nonneg D) (Kc_nonneg n β)
  have hL : Real.sqrt (KcS n β D) * (1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n)) ≤
      ((D * KcN n β : ℕ) + 1 : ℝ) * (Λ * Λ * C ^ n + C ^ n + 2) := by
    have h1 : Real.sqrt (KcS n β D) ≤ ((D * KcN n β : ℕ) : ℝ) + 1 :=
      (sqrt_le_add_one hKc).trans (by linarith [KcS_le n β D])
    have h2 : 1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) ≤ Λ * Λ * C ^ n + 1 := by
      have := Caps.inv_sqrt_le' (1 / (Λ ^ 2 * C ^ n)) (by positivity)
      rw [one_div_one_div] at this; nlinarith
    have h3 : Real.sqrt (C ^ n) ≤ C ^ n + 1 := sqrt_le_add_one hCn.le
    have h4 : 0 ≤ 1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n) := by positivity
    calc Real.sqrt (KcS n β D) * (1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n))
        ≤ (((D * KcN n β : ℕ) : ℝ) + 1) * (1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n)) :=
          mul_le_mul_of_nonneg_right h1 h4
      _ ≤ (((D * KcN n β : ℕ) : ℝ) + 1) * (Λ * Λ * C ^ n + C ^ n + 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  set X2 : ℝ := 2 * (2 * n + 1) * Λ * (Λ + 1) ^ (n - 1) with hX2
  have hX2pos : 0 < X2 := by positivity
  have hδl : 1 / X2 ≤ min δ 2 := by
    refine le_min hδ ?_
    have : 1 ≤ X2 := by
      rw [hX2]
      have h1 : (1 : ℝ) ≤ (Λ + 1) ^ (n - 1) := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ 2 * (2 * n + 1) := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 2 * (2 * n + 1) * Λ * (Λ + 1) ^ (n - 1) := by gcongr
    rw [div_le_iff₀ hX2pos]; linarith
  set X3 : ℝ := (KgSInvN n (wT n β) D : ℝ) + 1 with hX3
  have hνX3 : 1 ≤ Real.sqrt ν * X3 := by
    have h1 := Caps.inv_sqrt_le' ν hν
    have h2 := inv_KgS_le n (wT n β) D
    have hs := Real.sqrt_pos.2 hν
    have : 1 / Real.sqrt ν ≤ X3 := by rw [hX3]; rw [← hνdef] at h2; linarith
    rw [div_le_iff₀ hs] at this; linarith
  have hBn : (BnCS n β D : ℝ) = (((D * KcN n β : ℕ) : ℝ) + 1) * (Λ * Λ * C ^ n + C ^ n + 2) * X2 * X3 := by
    rw [hΛdef, hCdef, hX2, hX3, cC_eq]; unfold BnCS; push_cast; ring
  rw [hBn]
  set X1 : ℝ := (((D * KcN n β : ℕ) : ℝ) + 1) * (Λ * Λ * C ^ n + C ^ n + 2)
  have hX1 : 0 ≤ X1 := by positivity
  calc Real.sqrt (KcS n β D) * (1 / Real.sqrt (1 / (Λ ^ 2 * C ^ n)) + Real.sqrt (C ^ n)) ≤ X1 := hL
    _ = X1 * (1 / X2 * X2) * 1 := by field_simp
    _ ≤ X1 * (1 / X2 * X2) * (Real.sqrt ν * X3) := by
        apply mul_le_mul_of_nonneg_left hνX3; field_simp; exact hX1
    _ ≤ X1 * (min δ 2 * X2) * (Real.sqrt ν * X3) := by gcongr
    _ = min δ 2 * Real.sqrt ν * (X1 * X2 * X3) := by ring

/-! ### The seed weights -/

/-- **The seed weights are bounded by the input**: `|b⁰_ij| ≤ wT n β`. -/
theorem seed_weightsS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hS : SeedHypsS d0 d B0 B' σ L) {β : ℕ}
    (hβ : ∀ i j, |B' i j| ≤ β) (i j : Fin n) : |B0 i j| ≤ (wT n β : ℤ) := by
  have hβ' : ∀ i j, |relabel σ B' i j| ≤ β := fun i j => by simpa [relabel_apply] using hβ (σ i) (σ j)
  have hcharp : (coxeter B0).charpoly = (coxeterAtS B' σ).charpoly := charpoly_eq_of_conj hS.det hS.coxeter
  have htr : trace (coxUnitS B0).val ≤ n * (1 + β) ^ n := by
    rw [coxUnitS_val_eq h0 hup, trace_eq_of_charpoly_eq hcharp]
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ i, coxeterAtS B' σ i i ≤ ∑ i, |coxeterAtS B' σ i i| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ _i : Fin n, ((1 + β) ^ n : ℤ) := Finset.sum_le_sum fun i _ => coxUnitS_abs_le hβ' i i
      _ = n * (1 + β) ^ n := by simp
  have hsum := sum_abs_mul_le_traceS h0 hup
  exact weights_leS h0 (by unfold wT; push_cast; linarith) i j

end QuiverMutation.SkewSel
