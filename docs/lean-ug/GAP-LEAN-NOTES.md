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
* Phase A committed (2124349). Phase B: reading CertStage.lean, DecideWildPoly, DecideFinal.

## Phase B (feasible; done in WildGapCert.lean, std axioms)

* The pipeline's threshold is `cCⁿ ρ² < ρ^{2m}` (`cert_stage_alg`, explicit `C = cC n βin` from the existing
  Liouville bounds), so no new adjugate/Mahler argument is needed: with `ρ ≥ 1 + 1/231` and
  `(1+1/231)^{231} ≥ 2` (Bernoulli), `mGap n β = 116·n·size(cCN n β) + 2` passes.
  - `WildGap.thr_of_gap`: `1 + 1/231 ≤ ρ`, `0 ≤ C ≤ 2^b` ⇒ `Cⁿ ρ² < ρ^{2(116 n b + 2)}`.
  - `WildGap.least_thr_le_mGap`: `∃ hex, Nat.find hex ≤ mGap n β` (least threshold exponent) for any `SpectralData`.
  - `WildGap.cert_thr_gap`: `cert_stage_alg`'s first conclusion with `mGap` for `mStar` (given `ρ ≤ Λ`, from
    `rows_facts`).
  - `WildGap.mGap_le`: `mGap n β ≤ 820 (n+1)³ (size β + 1)` (polynomial value; `mStar` is exponential).
  Same shape as the suggested `m_max = 1 + 241 n ⌈log₂ H⌉`.
* Cost estimate if the doubling search used `fuelW := size (mGap n β)` (≤ `Z` instead of the bookkept
  `fuelW ≤ Z^8`, actual `size mStar ≤ 11(n+1)³(s+1)`), `Z = n + size β + 2`:
  - certificate search `cSearch`/`cCert`: `Z^24`/`Z^25` → about `Z^17`/`Z^18`;
  - root-test part `rootW' ≤ Z^17` → `Z^10`, so the `Z^122` term of `PolW'` → about `Z^115`;
  - `costP ≤ Z^269` is **unchanged**: it is the ACCEL-R run (`cIter ≤ Z^201` × budget `Z^59` × `|choices| ≤ Z^6`,
    with `CoW ≤ Z^121`, `budW ≤ Z^56`), independent of the m-search. Hence `PolW'` stays `Z^269 + …` and the
    headline exponent 272 of `cost_decidePoly_le` does not move.
  - The gap also bounds `1/log ρ ≤ 232`, which would replace the factor `2(2n+1)Λ(Λ+1)^{n-1}` in `BnC`
    (grid spacing); that lowers `size BnC` only by an additive `O(n² s)` (the `103 (n+1)⁵` bound comes from other
    factors), so the ACCEL-R parameters' exponents do not change either.
* Plan (not done): in `DecideWild` set `fuelW := Nat.size (mGap n β)`; in `decidePW_complete` use `cert_thr_gap`
  (via `SpectralData.rho_ge_gap`) instead of the `mStar` threshold, so the doubling search reaches `m = 2^i ≤ 2m₀`
  with `i ≤ size (mGap)`; update `param_bounds` (`fuelW ≤ Z`) and the `cSearch`/`rootW'` exponents. To lower 272 one
  would have to attack the ACCEL-R run (oracle cost `CoW`, iteration cost `cIter`, budget), not the m-search.
