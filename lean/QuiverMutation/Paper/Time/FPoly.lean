import QuiverMutation.Paper.Time.Bisect
import QuiverMutation.Paper.Time.PSD
import QuiverMutation.Paper.Main.Alg

/-!
# Step 1 of Algorithm 8.1: the polynomial `f = det M(t)` and the step-3 check that it is monic of degree `n`

With the exponents `k_ij` of Lemma 4.3, the rows of `M(t)` multiplied by `t^n` give an integer polynomial matrix
(`Plane.Laurent.cleared B`, `clear_eq'`), whose determinant `P` (`Plane.Laurent.detP`, a coefficient list)
satisfies `P(t) = t^{n²} f(t)`. The check of step 3 (`fCheck`) asks that the coefficients of `P` below `t^{n²}`
vanish and that the rest `fList B` is monic of degree `n`.

* `fCheck_iff`: `fCheck B = true ↔ ∃ F, FIsPoly B F`.
* `fIsPoly_fList`: if `fCheck B = true`, then `FIsPoly B (toPoly (fList B))`.
* `smatQ`, `psd_iff`: step 2's semidefiniteness test for `S = M(1)`.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial Plane.Laurent LPoly

variable {m : ℕ}

/-- The rows of `M(t)` multiplied by `t^n` (no compatibility assumption). -/
lemma clear_eq' {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) {t : ℝ} (ht : t ≠ 0) :
    atR (cleared B) t = t ^ (m + 1) • mat B t := by
  ext i j
  rw [atR, Matrix.map_apply, cleared, of_apply, Matrix.smul_apply, smul_eq_mul, mat]
  by_cases e : i = j
  · rw [if_pos e, if_pos e, Dyadic.lp_eval_add, Exact.eval_mono, Exact.eval_mono, pow_succ t (m + 1)]
    simp; ring
  rw [if_neg e, if_neg e, Exact.eval_mono]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_mul, Int.cast_neg, parity_cast]
  by_cases nz : B i j = 0
  · simp [nz]
  have lo : 0 ≤ (m : ℤ) + 1 + power B i j := by
    have h := abs_le.mp (coeff_bound hb co nz)
    unfold power; split <;> omega
  rw [← zpow_natCast t ((m : ℤ) + 1 + power B i j).toNat, Int.toNat_of_nonneg lo,
    zpow_add₀ ht _ (power B i j), show (m : ℤ) + 1 = ↑(m + 1 : ℕ) by simp, zpow_natCast]
  rw [show (-t) ^ power B i j = (-1 : ℝ) ^ power B i j * t ^ power B i j by rw [← mul_zpow, neg_one_mul]]
  ring

/-- The determinant of the cleared pencil, as a coefficient list. -/
def detCl (B : Mat (m + 1)) : List ℤ := detP (cleared B)

/-- `f` as a coefficient list (the coefficients of `P` from `t^{n²}` on, trimmed). -/
def fList (B : Mat (m + 1)) : List ℤ := trim ((detCl B).drop ((m + 1) * (m + 1)))

/-- Step 3's check: `f` is a monic polynomial of degree `n`. -/
def fCheck (B : Mat (m + 1)) : Bool :=
  ((detCl B).take ((m + 1) * (m + 1))).all (fun c => decide (c = 0)) &&
    decide (trim (fList B) = fList B) && decide (lcL (fList B) = 1) && decide ((fList B).length = m + 2)

lemma lpEval_eq (t : ℝ) (l : List ℤ) : LP.eval t l = (rP l).eval t := by
  rw [LP.eval_eq, rP_eq, eval_map, aeval_def, algebraMap_int_eq]

lemma eval_detCl {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) {t : ℝ} (ht : t ≠ 0) :
    (rP (detCl B)).eval t = t ^ ((m + 1) * (m + 1)) * fPen B t := by
  have h := detP_eval (cleared B) t
  rw [clear_eq' hb co ht, Matrix.det_smul, Fintype.card_fin, ← pencilM_coeff hb, ← fPen] at h
  rw [← lpEval_eq, detCl, h, pow_mul]

lemma toPoly_append : ∀ (l₁ l₂ : List ℤ), LP.toPoly (l₁ ++ l₂) = LP.toPoly l₁ + X ^ l₁.length * LP.toPoly l₂
  | [], l₂ => by simp
  | a :: l, l₂ => by
    simp only [List.cons_append, LP.toPoly_cons, toPoly_append l l₂, List.length_cons, pow_succ]; ring

lemma toPoly_take_drop (L : List ℤ) (N : ℕ) :
    LP.toPoly L = LP.toPoly (L.take N) + X ^ N * LP.toPoly (L.drop N) := by
  conv_lhs => rw [← List.take_append_drop N L]
  rw [toPoly_append, List.length_take]
  rcases le_total N L.length with h | h
  · rw [min_eq_left h]
  · rw [List.drop_eq_nil_of_le h]; simp

lemma toPoly_eq_zero_iff (l : List ℤ) : LP.toPoly l = 0 ↔ ∀ c ∈ l, c = 0 := by
  constructor
  · intro h c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have := congrArg (fun p => p.coeff k) h
    simp only [LP.coeff_toPoly, coeff_zero] at this
    rwa [List.getD_eq_getElem _ _ hk] at this
  · intro h; rw [← trim_eq_nil_iff]; exact trim_of_all_zero l h

lemma realP_toPoly (l : List ℤ) : realP (LP.toPoly l) = rP l := rfl

/-- **The check of step 3 succeeds exactly when `f` is a monic integer polynomial of degree `n`.** -/
theorem fCheck_spec {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) :
    (fCheck B = true → FIsPoly B (LP.toPoly (fList B))) ∧ ((∃ F, FIsPoly B F) → fCheck B = true) := by
  set N := (m + 1) * (m + 1)
  have hsplit := toPoly_take_drop (detCl B) N
  have hFl : LP.toPoly (fList B) = LP.toPoly ((detCl B).drop N) := toPoly_trim _
  constructor
  · intro h
    simp only [fCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have ht : LP.toPoly ((detCl B).take N) = 0 := (toPoly_eq_zero_iff _).2 h1
    have hne : LP.toPoly (fList B) ≠ 0 := MonicL.toPoly_ne ⟨h2, h3⟩
    refine ⟨?_, ?_, fun t ht0 => ?_⟩
    · rw [Monic, ← lcL_eq, h3]
    · have := natDegree_toPoly (fList B) hne; rw [h2] at this; omega
    · have e := eval_detCl hb co ht0
      rw [rP_eq, hsplit, ht, zero_add, ← hFl, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul,
        eval_pow, eval_X] at e
      have hpow : t ^ N ≠ 0 := pow_ne_zero _ ht0
      rw [realP_toPoly, rP_eq]
      exact (mul_left_cancel₀ hpow e).symm
  · rintro ⟨F, hF⟩
    obtain ⟨hmon, hdeg, hev⟩ := hF
    -- `P = X^N F`
    have hP : LP.toPoly (detCl B) = X ^ N * F := by
      apply Polynomial.map_injective (Int.castRingHom ℝ) (Int.castRingHom ℝ).injective_int
      apply Polynomial.eq_of_infinite_eval_eq
      refine (Set.Ioi_infinite (0 : ℝ)).mono fun t ht => ?_
      have ht0 : t ≠ 0 := ne_of_gt ht
      simp only [Set.mem_setOf_eq]
      rw [← rP_eq, eval_detCl hb co ht0, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul, eval_pow,
        eval_X, hev t ht0]
      rfl
    have htake : LP.toPoly ((detCl B).take N) = 0 := by
      ext k
      rw [coeff_zero, LP.coeff_toPoly]
      by_cases hk : k < N
      · have e := congrArg (fun p => p.coeff k) (hsplit.symm.trans hP)
        simp only [coeff_add, coeff_X_pow_mul', if_neg (not_le.2 hk), add_zero, LP.coeff_toPoly] at e
        exact e
      · rw [List.getD_eq_default]; simp; omega
    have hdrop : LP.toPoly ((detCl B).drop N) = F := by
      rw [hsplit, htake, zero_add] at hP
      exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hP
    have hFl' : LP.toPoly (fList B) = F := hFl.trans hdrop
    have hF0 : F ≠ 0 := hmon.ne_zero
    simp only [fCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨(toPoly_eq_zero_iff _).1 htake, trim_trim _⟩, ?_⟩, ?_⟩
    · rw [lcL_eq, hFl', hmon.leadingCoeff]
    · have := natDegree_toPoly (fList B) (by rw [hFl']; exact hF0)
      rw [fList, trim_trim, ← fList, hFl', hdeg] at this
      omega

/-! ### Step 2: the semidefiniteness test of `S` -/

/-- `S = M(1)` over `ℚ`. -/
def smatQ (B : Mat (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := (Smat B).map (↑)

/-- **Step 2's test**: `psdQ` on `S` decides whether `S` is positive semidefinite. -/
theorem psd_iff {B : Mat (m + 1)} (hb : IsSkew B) :
    PSD.psdQ (m + 1) (smatQ B) = true ↔ (toReal (Smat B)).PosSemidef := by
  obtain ⟨-, hsym, -, -⟩ := text_4_S hb
  have hQ : (smatQ B)ᵀ = smatQ B := by rw [smatQ, ← transpose_map, hsym]
  have hR : (toReal (Smat B))ᵀ = toReal (Smat B) := by rw [← toReal_transpose, hsym]
  rw [PSD.psdQ_iff _ _ hQ, ← PSD.qpsd_iff_posSemidef hR]
  have : PSD.qR (smatQ B) = toReal (Smat B) := by ext i j; simp [PSD.qR, smatQ, toReal]
  rw [this]

end QuiverMutation.Paper
