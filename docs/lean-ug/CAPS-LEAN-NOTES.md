# CapsClosed.lean progress notes

Goal: closed-form cap `BnC n βin` with polynomial `Nat.size` bound, proving `hBn` of `Accel.caps_height`
at the psiF_phiU / exists_good_grid instance. File: lean/QuiverMutation/CapsClosed.lean.

## Log
- 2026-11-29: started. Read AccelCaps (caps_height, accel_input, K_transport, r_eq), PsiLink (psiF_phiU),
  Grid (exists_good_grid), AdjBounds (adjVal_lower), LiouvillePoly.
- Plan (2026-11-29):
  * βin := entry bound of the order frame U (`|U i j| ≤ βin`), hence of `Q' = quiverOfGram U` (companion Q' = U).
  * Φin = reflProd (U+Uᵀ) = c_{Q'}: Λ = n(1+βin)^n bounds all eigenvalues (cox_eigenvalue_le), entries ≤ (1+βin)^n.
  * adj entries at ρ, ρ⁻¹ (roots of charpoly Φin): `adjVal_lower` / `norm_adjVal_le` with W = single (r,a):
    1/cC^(n-1) ≤ |λ±(a)| ≤ cC,  cC = cC n βin = n! cBound^n.
  * hne from hroots via pq_ne_zero (extra hyp `hroots`, already a hyp of caps_height).
  * ρ - 1 ≥ (Λ+1)^(1-n) (`rho_sub_one_ge`), log ρ ≥ (ρ-1)/ρ (`log_one_add_ge`), ρ ≤ Λ.
  * seed weights ≤ wT n βin (sum_sq_le_trace + weights_le, as in WildSmall).
  * rlo = 1/(Λ² cC^n), rhi = cC^n, Kmax = Kc n βin.
  * BnC = (KcN+1)(Λ²cC^n + cC^n + 2)(2(2n+1)Λ(Λ+1)^(n-1))(KgInvN n (wT n (wT n βin)) + 1).
  * size: predicate Bd X c k := X ≤ 2^(c (n+1)^k (s+1)); expect Bd BnC 103 5.
- Done & compiling: inv_sqrt_le', quiverOfGram_abs_le, isRoot_of_eig, adj_entry_bounds, ev_mulVec_expand,
  psiF_split, adj_rows, ell_ne. NOTE: PsiLink.lean is being edited concurrently by someone else
  (adj_coxeter_inv now returns `c ≠ 0 ∧ ...`; new `exists_nonzero_rows`). Do not edit it.
- Next: ratio_bounds (real arith), log/δ bound, hBn_closed, main theorem caps_closed, Bd size algebra.
- Main theorem `Caps.caps_closed` compiles (universal over σ ε κ A satisfying psiF_phiU's conclusion, j ≤ 2n).
  Extra hyps: hroots (L e_a real roots; needed for hne / Liouville), hε (|ε| = 1), hβin.
- Next: corollary caps_closed_height (psiF_phiU + exists_good_grid + caps_height), Bd size algebra.
- caps_closed_height (corollary via psiF_phiU + exists_good_grid + caps_height) compiles.
- Bd algebra compiles: bd_BnC : Bd n (size β) (BnC n β) 102 5; size_BnC : size (BnC n β) ≤ 103 (n+1)^5 (size β + 1).
- Next: lake build, add import to QuiverMutation.lean, #print axioms.
- DONE (2026-11-29). `lake build QuiverMutation.CapsClosed` OK; import added to lean/QuiverMutation.lean.
  #print axioms caps_closed / caps_closed_height / size_BnC / bd_BnC: [propext, Classical.choice, Quot.sound].
  Final: Bn = BnC n βin, size_BnC : Nat.size (BnC n βin) ≤ 103 (n+1)^5 (Nat.size βin + 1).
  β (seed weight bound) = wT n βin; Kmax = Kc n βin; rlo = 1/(Λ² cC^n); rhi = cC^n; Λ = n(1+βin)^n.
