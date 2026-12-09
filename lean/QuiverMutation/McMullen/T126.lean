import QuiverMutation.McMullen.LPattern

/-!
# The exact witness on `E₁₀ = T(1,2,6)`

The Perron vector of the adjacency matrix of `T(1,2,6)` at its Perron root `α_L` has entries that are products of
Chebyshev values `U_k(α_L)` (`U_0 = 1`, `U_1 = a`, `U_{k+1} = a U_k - U_{k-1}`) along the three arms. The
eigen-equation holds identically at every vertex except the centre, where the defect is `-R(a² - 2)`
(`R` the trace form of Lehmer's polynomial), which vanishes at `a = α_L` (`lehmerR_alpha`). The entries are
positive for `a ≥ 2`. So `T(1,2,6)` carries a witness with constant `α_L - 2` (`ok_T126_exact`), and every
non-PSD set carries a Lehmer witness (`pattern_lemma_lehmer`).
-/

namespace QuiverMutation

namespace LPattern

open McMullen UGFinite UGStrategy

/-- Chebyshev values `U_0, …, U_6` at `a`. -/
def cU (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | 2 => a ^ 2 - 1
  | 3 => a ^ 3 - 2 * a
  | 4 => a ^ 4 - 3 * a ^ 2 + 1
  | 5 => a ^ 5 - 4 * a ^ 3 + 3 * a
  | _ => a ^ 6 - 5 * a ^ 4 + 6 * a ^ 2 - 1

lemma cU_pos {a : ℝ} (ha : 2 ≤ a) (k : ℕ) : 0 < cU a k := by
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 ≤ e ∧ a = 2 + e := ⟨a - 2, by linarith, by ring⟩
  match k with
  | 0 => simp [cU]
  | 1 => simp only [cU]; linarith
  | 2 => simp only [cU]; nlinarith
  | 3 => simp only [cU]
         have : (2 + e) ^ 3 - 2 * (2 + e) = e ^ 3 + 6 * e ^ 2 + 10 * e + 4 := by ring
         rw [this]; positivity
  | 4 => simp only [cU]
         have : (2 + e) ^ 4 - 3 * (2 + e) ^ 2 + 1 = e ^ 4 + 8 * e ^ 3 + 21 * e ^ 2 + 20 * e + 5 := by ring
         rw [this]; positivity
  | 5 => simp only [cU]
         have : (2 + e) ^ 5 - 4 * (2 + e) ^ 3 + 3 * (2 + e) =
             e ^ 5 + 10 * e ^ 4 + 36 * e ^ 3 + 56 * e ^ 2 + 35 * e + 6 := by ring
         rw [this]; positivity
  | k + 6 => simp only [cU]
             have : (2 + e) ^ 6 - 5 * (2 + e) ^ 4 + 6 * (2 + e) ^ 2 - 1 =
                 e ^ 6 + 12 * e ^ 5 + 55 * e ^ 4 + 120 * e ^ 3 + 126 * e ^ 2 + 56 * e + 7 := by ring
             rw [this]; positivity

/-- The Perron vector of `T(1,2,6)` (vertex order of `B_T126`: centre `0`; arms `1`; `2,3`; `4,…,9`). -/
noncomputable def yT (a : ℝ) : Fin 10 → ℝ :=
  ![cU a 1 * cU a 2 * cU a 6, cU a 2 * cU a 6, cU a 1 ^ 2 * cU a 6, cU a 1 * cU a 6,
    cU a 1 * cU a 2 * cU a 5, cU a 1 * cU a 2 * cU a 4, cU a 1 * cU a 2 * cU a 3,
    cU a 1 * cU a 2 * cU a 2, cU a 1 * cU a 2 * cU a 1, cU a 1 * cU a 2]

/-- **The exact `E₁₀` witness**: `T(1,2,6)` carries a witness with constant `α_L - 2`. -/
theorem ok_T126_exact : PatOKR B_T126 (yT lehmerAlpha) E_T126 (lehmerAlpha - 2) := by
  have ha : 2 ≤ lehmerAlpha := two_lt_lehmerAlpha.le
  have hR := lehmerR_alpha
  set a := lehmerAlpha
  have hp := cU_pos ha
  refine ⟨by decide, fun b => ?_, ⟨0, ?_⟩, fun b => ?_, by decide⟩
  · have := hp 1; have := hp 2; have := hp 3; have := hp 4; have := hp 5; have := hp 6
    fin_cases b <;> simp only [yT] <;> simp <;> positivity
  · have := hp 1; have := hp 2; have := hp 6
    simp only [yT]; simp; positivity
  · unfold lehmerR at hR
    fin_cases b <;>
      simp [Fin.sum_univ_succ, yT, B_T126, cU] <;>
      first
        | (apply le_of_eq; ring1)
        | (apply le_of_eq; linear_combination (-1 : ℝ) * hR)
        | (apply le_of_eq; linear_combination hR)

/-- Every embedded `T(1,2,6)` carries a Lehmer witness. -/
theorem t126_wit {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : GCM A) (K : Finset ι)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup)
    (h0 : v0 ∈ K) (e0_1 : v1 ∈ N A K v0) (e0_2 : v2 ∈ N A K v0) (e0_4 : v4 ∈ N A K v0) (e2_3 : v3 ∈ N A K v2)
    (e4_5 : v5 ∈ N A K v4) (e5_6 : v6 ∈ N A K v5) (e6_7 : v7 ∈ N A K v6) (e7_8 : v8 ∈ N A K v7)
    (e8_9 : v9 ∈ N A K v8) : ∃ S ⊆ K, ∃ y, LWit A S y (lehmerAlpha - 2) :=
  wit_of_pat hA ok_T126_exact ![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e0_2, N_K e2_3, N_K e0_4, N_K e4_5, N_K e5_6, N_K e6_7,
      N_K e7_8, N_K e8_9])
    (by simp only [E_T126, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨N_le hA e0_1, N_le hA e0_2, N_le hA e0_4, N_le hA e2_3, N_le hA e4_5, N_le hA e5_6, N_le hA e6_7,
          N_le hA e7_8, N_le hA e8_9⟩)

/-- **Pattern lemma with Lehmer witnesses.** Every set on which a symmetric GCM is not PSD contains a set `S`
carrying a real `y ≥ 0`, `y ≠ 0` with `Σ_{i∈S} y_i A_ij ≤ -(α_L - 2) y_j` on `S`. -/
theorem pattern_lemma_lehmer {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : GCM A)
    (P : Finset ι) (hP : ¬ PSDon A P) : ∃ S ⊆ P, ∃ y, LWit A S y (lehmerAlpha - 2) :=
  pattern_lemma_of hA (by linarith [lehmerAlpha_le]) (fun K _ _ _ _ _ _ _ _ _ _ hnd h0 e01 e02 e04 e23 e45 e56 e67
    e78 e89 => t126_wit hA K hnd h0 e01 e02 e04 e23 e45 e56 e67 e78 e89) P hP

end LPattern

end QuiverMutation
