# CERT-LEAN-NOTES — cert_stage formalization

## 2026-11-29 start
Goal: lean/QuiverMutation/CertStage.lean, theorem `cert_stage` (see task).
Plan: read SeedRun, Gset, PsiLink, CapsClosed, Certificate/DecideCost/TheoremA, AdjDescent/AdjYes.

## Findings (reading)
- `seed_run`'s conclusion `∃ w0, L Γ'' i = w0 e_{π i}` puts NO constraint on `w0` (vacuous). Must re-derive
  from `accel_input_good` keeping gstar's `w` (IsW, PosSys = WPos, height lower bound h).
- `Reachable` (moves) is NOT provable for Γ'' in general (needs L e_a to be ± a W-translate of seed simples
  up to perm; false for exceptional sequences like A3 projectives). Bypass: gset/theoremA only need
  that the r_k are real roots of cartan B0. Prove that in the seed frame: B0 = relabel σs (secQ B k)
  (sliceChamber), cartan B0 = (cartan B).submatrix σs σs, isRealRoot_reindex + isRealRoot_transport.
  theoremA_core takes hroots directly (no Reachable).
- Entry bound with UNIFORM mStar(n,βin) is false in general: entries ≥ ρ^m · (2^-poly), ρ up to ~β^2, and
  mStar ≥ (Λ+1)^(n-1) → doubly exponential. Provable: |r_{k,i}| ≤ ρ^|m| · BnC n βin for every certifying m;
  and the least m₀ with cC^n ρ² < ρ^(2m₀) satisfies m₀ ≤ mStar and ρ^m₀ ≤ Λ² cC^n → poly-size entries there.
- Threshold Thr(m): cC^n * ρ^2 < ρ^(2m). Works for both + (exponent m) and − (exponent −m).
  mStar := cCN^n * (LamN+1)^(n-1) + 1 (Bernoulli + ρ-1 ≥ (Λ+1)^(1-n)).

## Plan
A. helpers: adj_row_eig, gset_core (gset w/o Reachable, + entry bound), coord_le_of_signed.
B. accel_input_good_at (copy of accel_input_good taking gstar's w as input).
C. chamber data via axis_chamber + sliceChamber + simple_system_unique.
D. cert_stage + cert_stage_minus assembly; mStar, Rc, size bounds.

## Progress
- Stage A (adj_row_eig, det_eq_zero_of_eig, coord_le_of_signed, gset_core) compiles.
- Stage B (Accel.accel_input_good_at, Accel.accel_input_affineF_at: copies taking gstar's w as input) compiles.
- Next: Stage C chamber_order (axis_chamber + sliceChamber + simple_system_unique).
- Stage C (chamber_order: π' with triangular Gram + P⁻¹ maps real roots of U+Uᵀ to real roots of cartan B0) compiles.
- Next: D1 helpers (separate, sum_le_cap, sigma_sgn, rows_facts, thresholds, sizes), D2 main theorem.
  Entry bound route: |x_i|·hmin ≤ |ψ_g(c^m e_k)| ≤ ρ^|m|(s²|λ₊_k|+|λ₋_k|) = ρ^|m| s²κ(|ℓ⁺|+u|ℓ⁻|) ≤ ρ^|m| s²κ√u g BnC,
  hmin = s η √u g = s²κ√u g  ⇒ |x_i| ≤ ρ^|m| BnC. (σλ₊ = κℓ⁺∘L, σελ₋ = −κAℓ⁻∘L by separating j=0,1 in psiF_phiU.)
- D1 compiles: separate, sum_le_cap, sigma_sgn, ev_phiU_split, thr_of_ge, exists_small_thr, mStar, Rc,
  bd_mStar/size_mStar (≤ 11(n+1)^3(size β+1)), bd_Rc/size_Rc (≤ 113(n+1)^5(size β+1)).
- Next: rows_facts (dets = 0, ρ ≤ Λ, ρ-1 ≥ (Λ+1)^(1-n), cC two-sided row bounds), then main theorem.
- rows_facts compiles. Writing check_of_signs (theoremA_core + check_complete for B' = Uᵀ-U, σ = 1),
  CertFacts (def), cert (def), and cert_stage.
- cert, check_of_signs, CertFacts compile. Writing cert_stage (main).
- cert_stage compiles (full). Next: #print axioms, headline corollaries cert_stage_plus/minus (at mStar and
  at m₀ ≤ mStar with entries ≤ Rc), add import to QuiverMutation.lean.

## DONE (2026-11-29) — lean/QuiverMutation/CertStage.lean, builds; import added to QuiverMutation.lean
Headline theorems (namespace QuiverMutation.CertStage), axioms: [propext, Classical.choice, Quot.sound] only:
- `cert_stage`: setting of seed_run ⇒ (threshold at mStar) ∧ (∃ m₀ ≤ mStar, threshold ∧ ρ^m₀·BnC ≤ Rc) ∧
  ∃ rp rm σ ε j, … ∀ oracle/fuel/caps, ∃ w0 Γ'' c, [seed_run conclusion] ∧ CertFacts U hU ρ (cC n βin) (BnC n βin) λ₊ λ₋ Γ''.
  CertFacts: ∃ π', Pᵀ U P unitriangular + obtuse (P = colMat (Γ''∘π')); ∀ m:ℤ, |P⁻¹ c^m e_k| ≤ ρ^|m|·BnC;
  λ₊ test → ∀ m:ℕ, cC^n ρ² < ρ^(2m) → ∃ g' τ, (cert U P hU g' m τ).check (Uᵀ - U) = true;
  λ₋ test → same at exponent −m.
- `cert_stage_plus` / `cert_stage_minus`: at ±mStar the check passes; at ±m₀ (m₀ ≤ mStar) the check passes
  and cert.r ∈ matBox n (Rc n βin).
- mStar n β = cCN^n (LamN+1)^(n-1) + 1, size ≤ 11(n+1)^3(size β+1) (`size_mStar`).
- Rc n β = LamN^2 · cCN^n · BnC, size ≤ 113(n+1)^5(size β+1) (`size_Rc`).
- Checker matrix: Certificate.check against B' = Uᵀ − U (= quiverOfGram U; companion B' = U), cert labelling τ.
Deviations from the task as posed:
- No `Reachable` for Γ'' (not true in general); replaced by real-root transport through the slice chamber.
- Poly-size entry bound only at m₀ (data-dependent least threshold exponent, ≤ mStar), not at mStar itself
  (false there). At mStar entries are ≤ ρ^mStar·BnC (exponential size).
