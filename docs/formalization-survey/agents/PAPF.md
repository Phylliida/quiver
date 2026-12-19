# PAPF journal: Theorem 8.3 (bit operations of Algorithm 8.1) and the bit bound of Theorem 1.1

## Goal
(From main, 2026-12-18.) In `lean/QuiverMutation/Paper/Time/`:
1. computable `Costed` implementation `algC` (connected) / `algMainC` (any input) of Algorithm 8.1 following §8.3
   (tree exponents; f by evaluation+interpolation with fraction-free elimination; PSD test; Sturm bisection
   to precision 2^-p, p = ⌈(4n+8)log₂𝓗⌉, simplicity via gcd(f,f'); exact signs via Lemma 6.2(b) margin;
   U_*, cycle test, linear extension; det(U+tUᵀ)=f check; K(U), sign test; trial rows by rounding; step 6 via
   PAPG's `descentC`/`checkC`; step 2 on `leaf B v`).
2. `algMainC_val : (algMainC B).val = true ↔ MutationAcyclic B` (skew B).
3. `thm_8_3` (≤ C n^27 λ^4; ≤ C n^26 λ^4 if S indefinite; non-descent ≤ C n^15 λ^3 per run), `thm_1_1_time`.
4. Update `Paper/Main/Index.lean`, `Paper/Main/CheckAxioms.lean` (PENDING entries); own Index/CheckAxioms.
PAPG does the descent (`Paper/TimeD/`); interface forwarded by main later. Do not depend on PAPG files yet.
5. (scope addition from main, 2026-12-18) Route every multiplication charge through ONE function
   `mulBill (a b : ℕ) : ℕ := a * b` (PAPG defines it in `Paper/TimeD/`; until then my own name, unify later).
   Do NOT prove the fast-multiplication bound. Add the capped variant of Remark 8.4: `algCapC` = Alg 8.1 with step 6
   via PAPG's `descentCapC U w_j K` (abandon when an entry/contact exceeds K of `Paper.rem_8_4`: entries
   ≤ 3𝓗^{4n+6}, contacts ≤ 18D𝓗^{4n+6}). Prove correctness (`rem_8_4_capped`) and cost O(n¹⁸λ³) (S indefinite),
   O(n¹⁹λ³) general (`rem_8_4_capped_time`), explicit constants. Uncapped Thm 8.3 remains the main target.

## Current state
- 2026-12-18: read COMMON, blueprint, algorithm.tex, heights.tex, order.tex, psd.tex, intro Thm 1.1,
  `Paper/Main/Alg.lean`, `Thm82.lean`. Exploring library pieces.

## PAPG interface (fixed 2026-12-18, see PAPG.md HANDOFF)
`mulBill a b := a*b` (TimeD/Defs.lean); `descentC`, `descentVC U w : Costed (Option (Mat n × Mat n))` (W, V=WᵀUW
read off contacts, same cost), `descentCapC U w K`, `checkC V`; `descentC_val hU hw`, `descentVC_val`,
`descentC_cost hU hw hUb : ≤ descentBound n (size (hbar w)) (size ub)`, `descentCapC_val/_sound/_cost`,
`checkC_val (hV : IsUnitri V) : … ↔ GoodV-like`, `checkC_cost V (hK : ∀ i j, size |V i j| ≤ K) : ≤ checkBound n K`,
`rem_8_4_cost`. Use descentVC + checkC V in step 6. Capped: K = 2^(2·Z63 n β).
OPEN: need a bound on |V i j| of the output (contacts, thm_5_8 contact bound) to apply checkC_cost: ask PAPG/main
for `descentVC` output bound, or derive from `thm_5_8` (final state contacts).

## Plan (2026-12-18)
Library pieces → steps:
- k_ij: `Plane.Laurent.coeff B` (computable); `pencilM_coeff : pencilM B (coeff B) t = Plane.Laurent.mat B t`;
  cost: `Plane.Bit.treeC B` (val = `power B`, `tree_cost ≤ treeBill n s`), Lemma 4.3 bound |k| ≤ n-2 (lemma_4_3).
- f: value via `Plane.Laurent.detP (cleared B)` (Berkowitz on list polys, `detP_eval`), `clear_eq`-like relation
  to `mat B t` (needs only the |k| bound); charged as the paper's method (2n² evaluations, fraction-free elimination,
  interpolation) by a tick formula in n, s.
- S = `Smat B` (= Plane.Laurent.sym B). PSD test: NEW (symmetric elimination over ℚ, Schur complement), tick-charged.
- Sturm: NEW. Primitive pseudo-remainder sequence (PPRS) over ℤ lists (ListPoly.lean `LP`), chain relations
  a_k s_{k-1} + b_k s_{k+1} = Q_k s_k (a_k,b_k>0); Sturm theorem for the quotient chain t_k = s_k/g at points with
  g ≠ 0; all evaluation points are odd dyadics 1+(2b+1)/2^P (never roots of g | F since rational roots of monic F are
  integers); bisection over b; ρ̂ = x(lo), ρ ∈ (ρ̂, ρ̂+2^{1-P}].
  "root > 1": count on (1+2^{-P}, x(bmax)] using the margin ρ'-1 ≥ 𝓗^{1-n} for real roots ρ'>1.
  Simplicity: Sturm count of g = gcd(f,f') (last PPRS elt) on (x(lo), x(hi)] = 0; correctness via isolation of a
  simple ρ at width 2^{1-P} (margin |f'(ρ)| ≥ 𝓗^{1-n} + MVT bound on f'').
  Cost: needs coefficient bounds of PPRS elements: NEW subresultant argument (uniqueness of EEA rows +
  Cramer + Gauss) ⇒ |coeff| ≤ N!·C^N, N ≤ 2·deg.
- Margins: generalized Lemma 6.2(b) for monic F (liouville_poly via `charpoly_leftMulMatrix` of
  `AdjoinRoot.powerBasis'`), F palindromic, Σ|coeff F| < D (roots ≤ D, ≥ 1/D); IsSmallExpr for adj M(ρ) entries
  w.r.t. F (adapt `isSmall_adjM`, SizesM.lean), for KU (`isSmall_KU`), ρ-1, f'(ρ). Lipschitz bounds on [1,D] for
  adj M(t), K(U)(t) (Leibniz telescoping). Exact sign: |a(ρ̂)| ≥ 𝓗^{1-n}/2 ⇒ sign else 0.
- Steps 4/5: Ustar/UstarRel computable from signs; cycle test + linear extension (Kahn: DyadicDecide/LinExt `kahnK`);
  U = companionAt B o; check det(U+tUᵀ)=F at t=0..n (`det_pen`, degree ≤ n); K(U)(ρ̂) signs; `Step5` decidable.
- Trial rows: q = 𝓜(x(ρ̂) − t_j·y(ρ̂)) ∈ ℚ, w = round q; |w − r| ≤ 1 (Lipschitz); t_j = tj n ρ̂ j.
- Step 6: PAPG descentVC + checkC.
- Correctness: direct (not via C_B; rounding collisions make C_B.rnd ill-defined): copy runCore_sound/complete
  arguments with arbitrary admissible data (thm_6_3 takes any w with the rounding bound). Corollary: equals alg81 C B.
- Components: own costed driver (Comp.closure/subM as in Plane/Bit/Driver), cost Σ over components.
- All charges parametrized by a multiplication bill `mb` (instantiate with PAPG's `mulBill`).
Files (Paper/Time/): Bill, LPoly (list poly ext), Sturm, Chain (PPRS), Subres, Margin, Lip, Bisect, FPoly, PSD,
Steps45, Rows, Run, Correct, Cost*, Thm83, Capped, Index, CheckAxioms.

## Log
- 2026-12-18 start.
- 2026-12-18: DONE (build clean): `Time/Sturm.lean` (svar/cnt, Compat, TailOK/FirstOK/IsChain, `local_eq`,
  `sturm_count`), `Time/Chain.lean` (RemSeq, IsSturmSeq, `IsSturmSeq.count` at points with g≠0,
  `last_eval_eq_zero_iff` g(x)=0 ↔ F(x)=0∧F'(x)=0, `last_dvd`), `Time/LPoly.lean` (trim, lcL/degL, elim, premF,
  cont/prim, sgnPow, nextRem, pprs, hval homogeneous Horner), `Time/PPRS.lean` (`pprs_rem`, `pprs_isSturmSeq`,
  `sign_hval`). Next: Bisect.lean (odd-dyadic grid x(b)=1+(2b+1)/2^P, counts, invariant ρ ∈ (x lo, x hi]).
- KEY SIMPLIFICATION (2026-12-18): correctness needs margins only (i) for K(U) signs on every input reaching
  step 5 (U unitri, fU U = F: existing lemma_6_2_b + isSmall_KU + roots_le_D) and (ii) on mutation-acyclic inputs
  with S indefinite (F = fU U₀, Setting6): ρ-1, F'(ρ) (separation for the g-test), adj M(ρ) (isSmall_adjM).
  Soundness never uses the adj M signs or the rounding bound. So NO generalized Lemma 6.2(b) for arbitrary
  monic F / no companion matrix / no palindromy needed. Costs still need size bounds on every input.
- Grid points x(b) = (2^P+2b+1)/2^P are never roots of F (monic ⇒ hval ≡ N^d mod 2 odd).
- Costed Horner `hvalC` charges each step by actual operand sizes (mb for N·h).
- DONE `Time/Bisect.lean`: gridN/gridX, `hval_odd`, MonicL, `sgnI`, `Vat` (computable), `Vat_count`, `bisect`,
  `bisect_inv`, `bisect_gap`, `root_lt_lnorm`, `bTop`, `sturmSeq`, `gcdL`, `isoPair`, `rootLo`,
  `rootLo_some` (soundness: largest root, simple, in (x lo, x lo+1]), `rootLo_isSome` (completeness given
  ρ > x(0) and separation: multiple roots ≤ ρ - 2/2^P).
- Step 1 plan: F list := trim (Plane.Laurent.char B) (= (detP (cleared B)).drop n²); need clear_eq without `ho`
  (bound from lemma_4_3); check `(P.take n²).all (·=0) ∧ MonicL F ∧ length = n+1` ⟺ ∃ F, FIsPoly B F.
- PSD plan: `psdQ` symmetric elimination over ℚ, quadratic-form proof (Schur complement).
- DONE `Time/PSD.lean` (`psdQ_iff`, `qpsd_iff_posSemidef`), `Time/FPoly.lean` (`clear_eq'`, `detCl`, `fList`,
  `fCheck`, `fCheck_spec`, `psd_iff`), `Time/Run.lean` (pure values: `DescOps` {row, row_val}, `precP`, `gridP`,
  `rhoHat`, `theta`, `sgnQ`, `pencilQ`, `adjMQ`, `colQ`, `sZ`, `ustarZ`, `relZ`, `topoOrd` (Kahn via
  Dyadic.kahnK + Sel.sortBy), `detCheck`, `toQ`, `KQ`, `step5Q`, `trialQ`, `step6V`, `runV`, `algV`).
- PAPG UPDATE (main, 2026-12-18): constants final: descentBound n Z s = 70000·n⁹Z⁴ + 1700·n⁵Z²(s+1);
  capBound = 700·n⁵(Z + size K₀ + size n + 3)³ + 6n²(s+1); checkC_val_output for V = WᵀUW; rem_8_4_cost good run
  ≤ 17000·n⁵·Z63³; capped K₀ = 2^(2·Z63). PAPG is adding `runCheckC U w` (descentVC then checkC) with one per-row
  value+cost lemma: WAIT for it; my DescOps.row is designed for it. May now import Paper/TimeD (Val, Bounds, Check,
  Rem84Cost).
- DONE `Time/Lip.lean`: abs_prod_sub_prod_le, abs_det_sub_le, abs_adj_sub_le, abs_adj_le, abs_sandwich_(sub_)le,
  `LK`, `KU_lip` (t,t' ∈ [0,T], |U| ≤ b), `KU_le`, pow_lip, zpow_lip, `EM`, `LM`, pencil_entry, `adjM_lip`
  (t,t' ∈ [1,T], n ≥ 2). NEXT: Num.lean (LK ≤ 𝓗³, LM ≤ 𝓗³, 2/2^P ≤ 𝓗^{-(4n+8)}, 4(1+D²) ≤ 𝓗), Sep.lean
  (F' margin + separation on good inputs via maj_det norm1 bound), Correct.lean (sound/complete of runV/algV).
- DONE `Time/Num.lean` (Dn_ge, Hn_real, LK_le, LM_le ≤ 𝓗³, delta_le, small_of_lip, margin_gap),
  `Time/Sep.lean` (maj_fU, norm1_fU_le ≤ n!(2β)^n, natDegree_fU_le, norm1_derivative_le, isSmall_deriv,
  deriv_lip, `sep_multiple`). NEXT: Correct0.lean helpers (casts KQ/adjMQ/rhoHat, sgnQ exactness, topoOrd spec,
  detCheck spec, step5 equivalence, rounding) then Correct.lean (runV_sound / runV_complete / algV).
- DONE `Time/Correct0.lean` (casts, theta_cast, `sgnQ_exact`, sZ_sign, `topoOrd_some/isSome/none`,
  `detCheck_iff`, `step5Q_iff`), `Time/Correct.lean` (PB/thB/tB/sB, `runV_eq_true`, `K_signs_exact`,
  `runV_sound` ✔). NEXT: Correct1.lean (adjM exact signs on good inputs, colQ spec, rounding lemma, eps lemma),
  then `runV_complete`, `algV_iff`.
- DONE (lake build OK) `Time/Correct1.lean` (sgnQ_ne_zero_iff, colQ_spec/isSome, eps_ok, D_sq_le_Hn,
  `trial_round`), `Time/Correct2.lean` (rho_le_Dn, `adjM_signs_exact`, goodV_of_frames, `runV_complete`,
  `algV_iff`, algConnV, `algMainV`, `algMainV_iff` ✔). VALUE-LEVEL CORRECTNESS COMPLETE (given DescOps).
  NEXT: Costed versions parametrized by mb (algMainCB mb), `.val` = algMainV, cost bounds; subresultant bounds.
- COSTED DESIGN (2026-12-18): Bill.lean = charging rules (same as PAPG: mult/div mb(bits+1)(bits+1), add/cmp
  bits+bits+1, moves free) + block bills (elimBill: Bareiss k×k b-bit = 8k³·opB(B,B), B = k(b+size k)+1;
  fBill; psdBill; nextRemBill (pseudo-div + content via Euclid (a+b+2)·mb + division); hornerStep by actual
  sizes; powBill). CostRun.lean: hvalC, VatC, bisectC, pprsC/sturmSeqC, rootLoC, runCB mb row, algCB,
  componentsCB, algMainCB mb := componentsCB with row := runCheckCB mb; val lemmas = runV/algV/algMainV via
  `descOpsB mb : DescOps` from runCheckCB_val. Thm 8.3 "non-descent ≤ C n^15 λ^3": runCB cost ≤
  nonDescentBound + (n+1)·R when each row costs ≤ R.
- DONE (lake build OK) `Time/Bill.lean` (opB, minorBits, elimBill, nPts, ptBits, interpBits, fBill, psdBill,
  precBill, maxBits, premBits, nextRemBill, derivBill, adjBill, orderBill, detCheckBill, kBits, step5Bill,
  trialBits, trialBill, splitBill), `Time/CostRun.lean` (mapCo/anyCo, hvalC, VatC, bisectC, pprsC, sturmSeqC,
  rootLoC, step6C, `runCB mb row`, runCB_eq_true, `runCB_val`, `algCB`, `algConnCB`, `componentsCB`,
  `descOpsB mb`, `algMainCB mb`, `algMainC`, `algC`, `algMainCB_val`, `algMainC_val` ✔, `algC_val`,
  `algC_eq_alg81`). GOAL 2 (correctness) DONE. NEXT: cost bounds (CostBound*.lean) + subresultant bounds.
- COST PLAN (2026-12-18): (i) F coefficient bound via LinAlg.maj_det on toPoly(detCl B) = det(cleared.map toPoly):
  |coeff| ≤ FB := n!((β+1)(2n+2))^n (bits O(nλ), paper's D-type bound). (ii) Subresultant bound (Subres.lean):
  uniqueness lemma (s = u₀F+v₀G, deg s = e, v₀≠0, coprime, deg u₀+e < d₁ ⇒ any (u,v) with deg u+e<d₁,
  deg(uF+vG) ≤ e is a constant multiple), Sylvester-type matrix M (rows coeff e+1..e+N-1, cols X^jF (j<p),
  X^{j-p}G), signed maximal minors c_j = (-1)^j det(M.submatrix id j.succAbove) ∈ ker (det_succ_row_zero on
  Fin.cons row), c_{j0}≠0 via injectivity (Fin.insertNth), |c_j| ≤ (N-1)!C^{N-1} (det_le) ⇒ R = φ(c) ∈ ℤ[X],
  R ∝ s, |coeff R| ≤ N!C^N; cofactor invariant along RemSeq (deg v_k = d₀-d_{k-1}, deg u_k = d₁-d_{k-1},
  det const ≠ 0); Gauss for primitive s. gcd charge: gcdBill mb B = 16(size B+1)·mb(2B+2,2B+2) (Euclid/half-gcd)
  — NOTE nextRemBill currently uses (2BP+2)·opB per gcd (cubic): switch to gcdBill before cost proofs.
  (iii) block cost lemmas explicit in mb; nonDescentBill mb n β; runCB cost ≤ nonDescentBill + Σ rows.
- DONE `Time/Subres.lean`: cofactor_unique, minors, minors_mem_ker, minor_ne_zero, abs_minors_le, col, sylM,
  phi, ker_iff, uPart/vPart/wvec + lemmas, `subres_bound` (∃ R ∈ ℤ[X], c ≠ 0, R = c·s, |coeff R| ≤
  (k+1)!·Cb^(k+1), k+1 = p+q = d₁+d₀-2e). NEXT `Time/SubresChain.lean`: cofactor invariant Inv along pprs
  (base (1,0,0,1); step un = (Q uc - a up)/b etc.), Gauss (cont = 1 ⇒ |s_i| ≤ |R_i|), prim content 1,
  `pprs_bound`: every element is F, G, or has |coeff| ≤ (d₀+d₁)!·Cb^(d₀+d₁).
- DONE (lake build OK) `Time/SubresChain.lean`: cont_prim, cont_trim, `cont_nextRem`, dvd_mul_cont,
  `gauss_bound`, `Inv` (+init, coprime, `step`), `elem_bound`, `pprs_chain_bound` (∀ s ∈ pprs f a b, s = a ∨
  s = b ∨ |coeff| ≤ (d₀+d₁)!·Cb^(d₀+d₁), started from Inv.init with a = F, b = G). SUBRESULTANT BOUND DONE.
  NEXT: F coefficient bound (maj_det on cleared det), then cost lemmas.
- DONE `Time/FBound.lean`: FB n β = n!((β+1)(2n+2))^n, qMaj, toPoly_mono, clearedP, toPoly_detCl,
  maj_cleared, `abs_coeff_detCl_le`, `abs_fList_le` (|coeff f| ≤ FB on every connected input).
- COST BOUND PLAN: CostBound.lean: maxBits lemmas; |hval N P l| ≤ (len l)2^S|N|^{len-1} ⇒ hvalC cost; VatC;
  bisectC; pprsC (elements: len ≤ max(len F, len G), maxBits ≤ size CF, CF := (2n)!·((n+1)FB)^{2n});
  g-chain Cg := (n+1)CF, CG := (2n)!Cg^{2n}; rootLoC; runCB ≤ ndBill mb n β + Σ rows; then mulBill arithmetic.
- DONE `Time/CostHorner.lean`: maxBits lemmas, hval_natAbs_le, size_hval_le, hvalStep/hvalBill, `hvalC_cost`,
  gridN_natAbs, size_gridN_le, vatBill, `VatC_cost`, `bisectC_cost` (all for MonoBill mb).
  NEXT CostRoot.lean: chain facts (len ≤ n+1, coeff ≤ CF / CG), nextRemBill_mono, pprsC cost, rootBill, rootLoC
  cost; then CostRun bound (runCB ≤ ndBill + Σ rows), row bound |w| ≤ 2𝓗^{4n+6}, final arithmetic.
  PAPG bounds: descentBound n Z s = 70000n⁹Z⁴+1700n⁵Z²(s+1); checkBound n K (TimeD/Check.lean:187, has
  pivotBill term); runCheckC_cost: ≤ descentBound n (size hbar w) (size ub) + checkBound n (size ub+1+40n⁴Z²).
- DONE `Time/CostRoot.lean`: chainB ℓ X = (2ℓ)!(ℓX)^{2ℓ}, length lemmas, `sturmSeq_facts`, opB/premBits/
  nextRemBill/derivBill/hvalBill/vatBill monotonicity, `pprsC_cost`, sturmBill, `sturmSeqC_cost`, bisect_bounds,
  lnorm_le, bTop_le, gcdL_mem, `rootBill mb ℓ X P`, `rootLoC_cost` (F MonicL, len ≤ ℓ, |coeff| ≤ X).
  NEXT CostRun2.lean: monotonicity of adj/step5/trial/detCheck bills, trial row bound |w| ≤ 2𝓗^{4n+6}
  (KUmax ≤ 𝓗, 1+D² ≤ 𝓗), ndBill, `runCB_cost` (≤ ndBill + (n+1)R given rows cost ≤ R on bounded inputs).
- DONE (lake build OK) `Time/CostRun2.lean`: bill monotonicity, KUmax_le, `trial_natAbs_le` (|w| ≤ 2𝓗^{4n+6}
  on every input reaching step 6), sNB, Zrow, `ndBill mb n β`, `runCB_cost` (cost ≤ ndBill + (n+1)R given rows
  ≤ R on unitri U, |U| ≤ β, w ≠ 0, |w| ≤ 2𝓗^{4n+6}).
- ARITHMETIC PLAN: λ := lam n β = Nat.size (n*(β+2)); MB x n L c a b := x ≤ c·n^a·L^b with add/mul/pow/mono
  lemmas; facts: size D ≤ nL+1, size(nD) ≤ (n+2)L, size H ≤ 4n³L, Zrow ≤ 29n⁴L (paper's 29!), s ≤ L,
  SPB ≤ (4n+8)4n³L+1, P ≤ SPB+1, FB bits ≤ ~5nL, chainB bits ~n²L, ~n³L, sNB ~n⁴L. Dominant: bisection
  ~n¹⁵L³, adjBill ~n¹⁵L². Then step 2 (|b| ≤ 2 when S PSD ⇒ leaf β ≤ 3, λ' ≤ λ+2), components (Σ k^27 ≤ n^27).
- DONE `Time/Arith.lean` (compiles): `lam n β := Nat.size (n*(β+2))`, MB framework (le, mono, add, mul, pow,
  const, nn, LL, one_le, add_const), size_beta_le_lam, size_n_le_lam, two_le_lam, size_pow_le' (k ≥ 1),
  size_mul_le2, size_two_mul_le, size_Dn_le (≤ nL+1), size_nDn_le, one_le_n4L, size_Hn_le (≤ 4n³L), SPB_le
  (≤ 32n⁴L), precP_le_SPB, gridP_le (≤ 33n⁴L), `Zrow_le` (≤ 29n⁴L ✔ PAPH), size_FB_le (≤ 4nL). NOTE: write
  bounds as `c * (n^k * lam n β)` (omega-friendly).
- REMAINING ARITH: size chainB (n+1) FB ≤ c n²L, of chainB of chainB ≤ c n³L, sbT ≤ c n⁴L, sNB ≤ c n⁴L; then
  each bill (mulBill) as MB: fBill n⁹L², precBill n⁹L², rootBill n¹⁵L³ (bisection sbT·vatBill), adjBill n¹⁵L²,
  orderBill n³L, detCheckBill n⁸L², step5Bill n¹³L², trialBill n¹²L², rows-check n⁶L ⇒ ndBill ≤ C n¹⁵L³.
  Row: runCheckC_cost ≤ descentBound n Z s + checkBound n (s+1+40n⁴Z²) ⇒ ≤ C n²⁵L⁴ (check pivotBill).
  Step 2: PSD ⇒ |b| ≤ 2 ⇒ betaB(leaf) ≤ 3, λ' ≤ L+3. Components: Σ k^27 ≤ n^27, split ≤ c n⁴L.
- DONE `Time/CostArith.lean` (compiles): MB helpers (opB_mul, up, add', cmul, npow, addk), MB params (s, sn, P,
  SP, sF0, Z, SF 32n²L, SG 144n³L, sbT 40n⁴L, sNB 75n⁴L), MB_minor, MB_elim, MB_ptBits, MB_interp, MB_fBill
  (n⁹L²), MB_precBill, MB_adjBill (n¹⁵L²), MB_orderBill, MB_detCheckBill, MB_b5, MB_kBits, MB_step5Bill,
  MB_trialBill, MB_rowsCheck, MB_hvalStep, MB_vatBill, MB_nextRem, MB_sturmBill, MB_rootBill (n¹⁵L³),
  **`ndBill_le : ndBill mulBill n β ≤ 2·10¹²·n¹⁵·λ³` (n ≥ 2)** ✔. Trick: finish with
  `MB.mono _ _ (MB.le (le_of_eq (by ring)) this) (by norm_num) …` to fix association.
  NEXT (CostMain.lean): rowBound n β := descentBound n (Zrow) (size β) + checkBound n (size β+1+40n⁴Zrow²) ≤
  C n²⁵λ⁴; runC cost ≤ ndBill + (n+1)rowBound; algCB cost (PSD ⇒ |b| ≤ 2 ⇒ betaB leaf ≤ 3, λ' ≤ λ+3);
  componentsCB cost (strong induction, Σ k²⁷ ≤ n²⁷); thm_8_3, thm_1_1_time; Index, CheckAxioms; capped variant.
- PAPH REQUIREMENTS (main, 2026-12-18): (1) step 6 via `runCheckCB mb` from `Paper/TimeFast/Step6.lean` (= PAPG's
  runCheckC at mulBill by rfl; runCheckCB_val for every bill); make `algMainCB (mb)` with `algMainC := algMainCB
  mulBill`. (2) cost lemmas for steps 1–5, component split, leaf driver for every `MonoBill mb`, as explicit
  expressions in mb at explicit bit sizes; derive schoolbook Thm 8.3 as the mulBill instance. (3) λ a named def;
  lemmas Z ≤ 29n⁴λ (row bits) and s ≤ λ (PAPH's step6Fast_lam takes them as hypotheses).
- Coefficient bounds: on every input use `Plane.Bit.det_list : Span (laurentW n s) (Laurent.char B)`; on good
  inputs F = fU U₀ with `LinAlg.maj_det` (|c_k| ≤ n!β'^n C(n,k)); Lipschitz of polys: `Exact.eval_sub_le`.

## PAPF2 (successor, 2026-12-18)
- Start: CostMain.lean: rowBound_le OK; runC_cost_le times out (line 118 `set`/omega); abs_B_le_two_of_psd broken.
  Plan: fix runC_cost_le (avoid `set`, use calc + Nat.mul_le_mul), rewrite PSD lemma, then algCB/componentsCB cost.
- PAPF2 FILE PLAN: `Time/CostGen.lean` (general mb, PAPH): abs_le_two_of_psdQ (x = e_i ± e_j in QPSD (qR (smatQ B))),
  betaB_leaf (|B| ≤ 2 ⇒ betaB (leaf B v) = 3), betaB_subM_le, algCB_cost (≤ psdBill + max(ndBill+(m+2)R,
  (m+1)(ndBill mb (m+2) 3 + (m+3)R'))), algCB_cost_indef, componentsCB_cost (g superadditive ⇒ ≤ g n +
  n·splitBill n (size β)). `Time/CostMain.lean` (mulBill: rowBound_le, runC_cost_le fixed via plain-ℕ arith lemma).
  `Time/Thm83.lean`: thm_8_3 (a) algMainC ≤ C n²⁷λ⁴, (b) algC on connected+Indefinite S ≤ C n²⁶λ⁴, (c) ndBill;
  thm_1_1_time. Then `Time/Capped.lean` (goal 4), Index, CheckAxioms.
- DONE (lake env OK) `Time/CostGen.lean`: quad_single_add, `abs_le_two_of_psd`, psdQ_false_of_indef, `betaB_leaf`,
  betaB_subM_le, `algCB_cost` (general mb, leaf driver), `algCB_cost_indef`. NEXT: algConnCB_cost, componentsCB_cost.
- DONE (compiles) CostGen: algConnCB_cost, splitBill_mono, `componentsCB_cost` (g superadditive ⇒ ≤ g n + n·split).
  CostMain rewritten: runCheckC_cost_le (any β ≥ 1), rowBound_le, arith_run/arith_leaf (plain ℕ; NOTE avoid
  `set` and `m+1+1` vs `m+2` mismatch: pass k' = k+1 as hypothesis), size_four_mul_le, `lam_leaf_le`, lam_mono,
  runC_cost(_le) 4e12 n²⁶λ⁴, psdBill_le 392n⁵λ², `algC_cost_indef` 5e12 n²⁶λ⁴, `algC_cost` 5e21 n²⁷λ⁴.
  NEXT: Time/Thm83.lean (thm_8_3, thm_1_1_time via componentsCB_cost with g k = 5e21 k²⁷ λ⁴).
- DONE (compiles) `Time/Thm83.lean`: betaB_le, superadd27, `algMainC_cost` (6e21 n²⁷λ⁴), inputBits, lam_le_two_inputBits,
  `algMainC_cost_N` (cost² ≤ (96e21)² N³⁵), `thm_8_3` (5 conjuncts), `thm_1_1_time`. NEXT: try ndBill_mono_bill
  (pointwise in bill, gcongr) for PAPH; then goal 4 (capped variant, Time/Capped.lean).
- DONE CostGen: ndBill_mono_bill, psdBill_mono_bill (pointwise in mb; `unfold …; gcongr <;> apply h`).
- CAPPED PLAN (goal 4), new files `Time/CapRow.lean`, `Time/CapCorrect.lean`, `Time/CapCost.lean`:
  rowCapC U w := tick(k²(size βU+1)+2Z63+1); descentCapVC U w (capK U) (= descentG mulBill (some K), V = vOfT);
  none ⇒ false | some p ⇒ checkC p.2; capK U = 2^(2·Z63 k (betaB U)); betaB_companionAt: betaB (companionAt B o)
  = betaB B (skew) so cap = rem_8_4_cost's cap. algCapC B := componentsCB mulBill rowCapC n B (reuses all cost lemmas).
  Correctness: step6R row (general-row step6V; step6V D = step6R D.row rfl), runCB_eq_true_row (copy), row
  monotonicity ⇒ capped yes ⇒ uncapped yes ⇒ MA (soundness); completeness: copy runV_complete (Correct2:87-209)
  ending with rem_8_4_cost's j + descentCapC_val + checkC_val_output + goodV_of_frames; componentsCB_val_row
  (copy of componentsCB_val) + Dyadic.decideCompD_iff; connected case like algV_iff.
  Cost: row ≤ capBound n Z (2Z63+1) s + checkBound… = O(n¹⁷λ³) (Z63 ≤ 90n⁴λ); then algCB_cost/componentsCB_cost.
- DONE (compiles) `Time/CapRow.lean`: betaB_relabel, betaB_companion, `betaB_companionAt`, capK, descentCapVC(_val),
  capSetupBill, `rowCapC`, rowCapC_val, `rowCapC_sound`, `rowCapC_of_cap`, capRowBound, capBound_mono, size_two_pow,
  `rowCapC_cost` (≤ capRowBound n (betaB U) when |w| ≤ 2𝓗^{4n+6}). NEXT: CapCorrect.lean (step6R, runCB_eq_true_row,
  mono, runCap_complete copy of runV_complete, componentsCB_val_row, rem_8_4_capped).
- DONE (compiles) `Time/CapCorrect.lean`: step6R, step6C_val_row, runCB_eq_true_row, `runCap_complete`, step6R/runCB/
  algCB/algConnCB/componentsCB_mono, componentsCB_val_row, rowCapC_le, algConnCap_iff, `algCapC`, `rem_8_4_capped` ✔.
  NEXT CapCost.lean: rowCapC_cost with β' ≥ betaB U (monotone Z63/capSetupBill/capBound), Z63 ≤ c n⁴λ, extract
  checkPart_le from rowBound_le (CostMain), capRowBound ≤ C n¹⁷λ³, runCap/algCap/components ⇒ rem_8_4_capped_time.
- DONE (compiles) CapRow: rowCapC_cost now for any β ≥ betaB U (capBound_mono 3-arg, Z63_mono, capSetupBill_mono).
  CostMain: checkPart_le extracted (check ≤ 1e11 n¹⁴λ²). Thm83: superadd_pow (general p), nsplit_le.
  `Time/CapCost.lean`: Z63_le (162n⁴λ), `capRowBound_le` (2e11 n¹⁷λ³), arith_runCap/arith_leafCap, rowCapC_cost_B,
  runCap_cost_le (3e12 n¹⁸λ³), `algCapConn_cost_indef` (4e12 n¹⁸λ³), `algCapConn_cost` (7e18 n¹⁹λ³),
  `algCapC_cost` (8e18 n¹⁹λ³), `rem_8_4_capped_time` (3 conjuncts). ALL GOALS 1–4 DONE.
  NEXT: Time/Index.lean, Time/CheckAxioms.lean, Main/Index + Main/CheckAxioms edits, full lake build, retire scratch.
- PAPF2 FINAL (2026-12-18): `Time/Index.lean`, `Time/CheckAxioms.lean` (all headlines: propext, Classical.choice,
  Quot.sound; ndBill_mono_bill only propext, Quot.sound). `Main/Index.lean` (imports Time.Index; PENDING for Thm 8.3,
  Thm 1.1 bit bound, Rem 8.4 capped replaced; fast-multiplication line stays PENDING for PAPH) and
  `Main/CheckAxioms.lean` updated. `lake build QuiverMutation.Paper.Main.CheckAxioms QuiverMutation.Paper.Time.CheckAxioms`
  OK; every Time module builds. Scratch retired to lean/old/PAPF2/ScratchPAPF2.lean. Nothing false found in the paper's
  §8.3 / Rem 8.4 claims (our component split is charged n³+2n²(s+1) per split, not the paper's O(n²) total — harmless).
