# Wild spectral gap (GAP) Lean notes (2026-11-29)

Phase A: `WildGap.lean`: Cartan form not PSD ⇒ Coxeter polynomial has a real root ≥ 1 + 1/231; corollary for the
dominant root (`SpectralData.r`). Phase B (if feasible): cap the certificate exponent m.

## Log
* Start: reading WildPSD.lean, SpectralExists.lean, UGPattern.lean.
* Phase A done (WildGap.lean, std axioms, builds in ~10 s):
  - `coxRoot_ge_of_not_psd`: skew, upper labelled, `∃ v, bil (cartan Q) v v < 0` ⇒ `∃ r : ℝ, 1 + 1/231 ≤ r ∧
    (coxPoly ℝ Q).IsRoot r`. Certificate `y = v·1_K` from `UGPattern.pattern_lemma` (GCM `cartan Q`, P = univ):
    `(A(t)ᵀ y)_j = (C y)_j + (t-1)(Uᵀ y)_j ≤ (C y)_j + (t-1) y_j` (diag U = 1, off-diag ≤ 0); simpler than the
    `D = N + Nᵀ` form. `not_pos_of_cert` applies at every `t ∈ [1, 1 + 1/231]`; only `t₀` is used.
  - `isWild_gap_of_not_psd` (complex root of modulus ≥ 1 + 1/231).
  - `not_psd_of_spectralData`: any `SpectralData B` (skew, upper labelled) forces an integer `v` with
    `bil (cartan B) v v < 0` (positive eigenvector would be isotropic ⇒ radical ⇒ 0), via `WildGap.psdR_of_psd`
    (integer PSD ⇒ real PSD by rounding `M x`).
  - `SpectralData.rho_ge_gap : 1 + 1/231 ≤ sd.ρ` (no connectivity/wildness hypotheses needed beyond `sd`),
    `spectral_exists_gap` (the `r` of `spectral_exists`), `wild_gap` (connected wild ⇒ root of modulus ≥ 1+1/231).
