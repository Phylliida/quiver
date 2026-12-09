import QuiverMutation.Positivity.Monoid

/-!
# ψ-data under a change of monoid (`docs/formalization-survey/pos/CSDPOS.md` A9)

* `logS_pushPS`: `log` commutes with the substitution `pushPS`.
* `zfun_pullB`: `ω''(·, x) = ω(π ·, π x)` as functionals.
* **`ThetaD_pushU`**: the diagonal ψ-data of `π_* g` is the push-forward of the ψ-data of `g`:
  `ThetaD_B(π_* g) = π_*(ThetaD_{B''}(g))`. (No hypothesis on the image lattice: the zero set of
  `ω(·, πx)` pulls back to the zero set of `ω''(·, x)` exactly.)
* `liH v`: the dilogarithm Hamiltonian `Σ_{t≥1} (-1)^{t+1} y^{tv}/t²`; `pushPS (liH x) = liH (π x)`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {j k : ℕ} {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0)

lemma pushPS_sub_one_degGe {U : PS j} (hU : DegGe tdeg 1 (U - 1)) : DegGe tdeg 1 (pushPS hv U - 1) := by
  have := DegGe.pushPS hv hU
  rwa [map_sub, map_one] at this

/-- `log` commutes with `pushPS`. -/
lemma logS_pushPS {U : PS j} (hU : DegGe tdeg 1 (U - 1)) : pushPS hv (logS U) = logS (pushPS hv U) := by
  rw [logS, pushPS_dsum hv, logS]
  · congr 1; funext i
    split_ifs
    · simp
    · rw [map_smul, map_pow, map_sub, map_one]
  · intro i
    split_ifs with hi
    · exact DegGe.zero
    · exact ((hU.pow i).smul _).mono (by simp)

lemma zfun_pullB (B : Mat k) (x : Fin j →₀ ℕ) : zfun (pullB B v) x = pullZ v (zfun B (pushE v x)) := by
  funext a
  rw [pullZ, zval_zfun, om_pushE_right]
  simp only [zfun, Matrix.mulVec, dotProduct, pullB, toL_apply]
  exact Finset.sum_congr rfl fun b _ => by ring

variable {B : Mat k} (hB : IsSkew B) {T : Set (Fin j →₀ ℕ)} (hT : AddClosed T)

lemma pair_single_ne {c : Fin k →₀ ℕ} (hc : c ≠ 0) : ∃ m : Wt k, pair m c ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h; push_neg at h; exact hc (Finsupp.ext h)
  refine ⟨Pi.single i 1, ?_⟩
  simp only [pair, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact_mod_cast hi

/-- **ψ-data are pushed forward**: `ThetaD_B(π_* g) = π_*(ThetaD_{B''}(g))`. -/
theorem ThetaD_pushU (hT0 : (0 : Fin j →₀ ℕ) ∉ T) (g : G (pullB B v) T hT) :
    ThetaD B (pushE v '' T) (addClosed_image hT) (pushU hv hB hT g) = pushPS hv (ThetaD (pullB B v) T hT g) := by
  have hB'' := isSkew_pullB (v := v) hB
  have hT0' := zero_not_mem_image hv hT0
  ext c
  by_cases hc : c = 0
  · subst hc
    rw [coeff_ThetaD, if_pos rfl, coeff_zero_pushPS, coeff_ThetaD, if_pos rfl]
  obtain ⟨m, hm⟩ := pair_single_ne hc
  have hmq : (pair m c : ℚ) ≠ 0 := by exact_mod_cast hm
  refine mul_left_cancel₀ hmq ?_
  -- left side through `euler_thetaR`
  have hg' := pushU_mem hv hB hT g
  have hL := congrArg (coeff c) (euler_thetaR (addClosed_image hT) hT0' hB hc hg' m)
  rw [coeff_euler] at hL
  rw [coeff_ThetaD, if_neg hc, hL, parT, coeff_projR, if_pos ⟨hc, fun i j => mul_comm _ _⟩,
    zeroPart_pushU hv hB hT hT0, pushU_one_apply, ← logS_pushPS hv, coeff_pushPS hv, coeff_pushPS hv,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hxc := (mem_fib hv).1 hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hc (by rw [← hxc, map_zero])
    have hR := congrArg (coeff x) (euler_thetaR hT hT0 hB'' hx0 g.2 (pullW v m))
    rw [coeff_euler, parT, coeff_projR, if_pos ⟨hx0, fun i j => mul_comm _ _⟩] at hR
    rw [zfun_pullB, hxc, ← pair_pushE, hxc] at hR
    rw [coeff_ThetaD, if_neg hx0]
    exact hR.symm
  · have hu := (zeroPart_mem hT hT0 hB'' (pullZ v (zfun B c)) g.2).unip (pullW v m) 0 1 (DegGe.of_zero 1)
    have := hu.neg
    simpa [LinearMap.sub_apply, neg_sub] using this

end QuiverMutation.Positivity
