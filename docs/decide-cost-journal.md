# Journal: step count for the bounded decision procedure (Lean)

User request (2026-11-19): "can you formalize in lean that it will always give YES or NO in
finite time? (and how many steps)" — about `mutation_acyclic_bounded.py` = Lean `decideMA'`
(DecideExp.lean) with the closed-form box X = (n+β+2)^(5(n+3)^4).

## Current state
- Termination is automatic in Lean (decideMA' is a total computable function), correctness
  `decideMA'_iff` uses only `speyerThomas`. Pair count `decideMA'_search_le` (no axioms).
- Missing: a cost model and a step bound for the whole run (BFS + checks + root descents).

## Plan
New leaf file `lean/QuiverMutation/DecideCost.lean` (imports DecideExp; no upstream edits).
1. `Costed α` = value + step count (writer monad over ℕ). `bind` adds costs.
2. Cost model: unit-cost integer RAM. Basic linear-algebra ops charged by the naive
   operation count (dot 2n, mulVec 2n², matMul 2n³, mutate ≤ 10n², box test 2n², matrix
   equality n², list membership |S|·n²). Control flow (BFS rounds, loops over sets, the
   data-dependent root descent with fuel = height) goes through the monad, so the count
   follows the program.
3. `decideC B : Costed Bool` with X = (n+β+2)^(5(n+3)^4) (as in the Python), K = max(β,2).
   - BFS: (2K+1)^{n²}+1 rounds on Finsets (val = bfsStep), round cost charged per element.
   - search: anyF over reach, matBox X (B0), matBox X (r), univ perms; checkC.
4. Theorems: `decideC_correct : (decideC B).val = true ↔ MutationAcyclic B` (speyerThomas only),
   `decideC_cost : (decideC B).cost ≤ (n+β+2)^(C·(n+3)^6)` (no axioms), C ≈ 13–14.
5. Report; commit.

## Log
- 2026-11-19: journal started; reading DecideExp/Checker/Roots for reusable lemmas.
- Design fixed: `Costed` = writer monad; values by pure Lean functions, steps by `tick k` next to
  them (tick/time-credit method). Loops as monad loops: `allC` (list), `anyF` (Finset scan, cost
  Σ (w + cost)), `iterC` (rounds), `rootDescentC` (fuel recursion, mirrors `rootDescent`).
  Charges: mutate 12n², box 2n², BFS round |S|·n·(14n² + |S|(n+1)n² + 1), root round 3n²+n,
  reflection step 2n, isRealRoot 5n, checkBase = 8n²+18n³+8n⁴ (sum of named parts), box element
  n², perm n, initial 3n²+5(n+3)⁴+12. X = certBox n β = (n+β+2)^(5(n+3)^4) (closed form, like the
  Python), correctness via smallData_mono + certBound'_le. Target bound q^(13(n+3)^6).
  Exponent check: search ≤ L·b²·n!·(3n²+n+cc), cc ≤ 49 q⁴ X ⇒ ≤ q^(11(n+3)^6); BFS ≤ L³q⁸.
- sz* helper lemmas in DecideExp are private → copy into new file.
- DecideCost.lean part 1 compiles (`lake env lean`): Costed, allC/anyF/iterC, rootDescentC (val +
  cost ≤ fuel(3n²+3n)), isRealRootC (cost ≤ 5n + nX(3n²+3n)), checkC (val = check, cost bound),
  certSearchC (val), bfsStepC, decideC, val_decideC, decideC_correct. Lesson: omega treats
  products as atoms but normalizes `3*n*n` oddly; use calc + ring for the recursive step.
- Next: cost_bfs_le, cost bound for the search, final decideC_cost ≤ q^(13(n+3)^6).
- DecideCost.lean compiles fully with `lake env lean` (no warnings): decideC_correct,
  decideC_cost ≤ (n+β+2)^(13(n+3)^6). Helper lemmas: expo_facts/init/bfs/search, rounds_le,
  bfs_total, search_total, nest_le. Lessons: `set` caused isDefEq timeouts → use `generalize`;
  omega needs syntactically equal atoms (eta-reduced `certSearchC X` vs `fun M => ...`).
- Next: add to QuiverMutation.lean, `lake build`, #print axioms, commit, report.
- Audit of ticks: raised upper labelling to 2n², +1 index test per pair in obtuse/posFirst,
  identity matrix n² per reflection product, BFS per-pair 15n² (copy of S); cc bound now 64q⁴X.
  lake build OK, no warnings in DecideCost, no sorry. Axioms: decideC_correct = speyerThomas;
  decideC_cost, val_decideC = none (Lean's three only). README row added. Committing.
- 2026-11-19 (later): user asked for a Python file that acts identically to the Lean.
  Plan: `mutation_acyclic_bounded_lean.py` = literal transcription of DecideCost.lean returning
  (val, cost): same loops (all B0 ∈ matBox, all r ∈ matBox, all perms, full scans), same ticks.
  Exact shortcuts only: BFS stops at the fixed point and adds the remaining rounds' (identical)
  cost; optional small X. Cross-check: Lean #eval of the same components with small X on
  n = 1, 2 must give identical (val, cost).
- Python transcription written; matches Lean #eval of decideCX (decideC with box X) exactly on
  n = 0 (X = 0, 1) and n = 1 (X = 0, 1, 2). Full decideCX at n = 2 does not finish in Lean:
  Finset.union keeps the new (deeper) closure representatives, so after 626 BFS rounds matrix
  entries are 626-deep closures (exponential). Workaround: compare components at n = 2
  (certSearchC per quiver, iterC for a few rounds) instead.
- Rank-2 component check: certSearchC (X = 0, 1; five quivers) and iterC rounds 0–3 (three
  quivers) give identical (val, cost) in Lean #eval and Python. Composition check: Python total
  for b1, X = 1 is 3149 + (146 + 625·340) + 2·(4 + 4924476) = 10064755 = decide_c output.
  Harness files in docs/decide-cost-crosscheck/ (run leanfaith*.lean with `lake env lean` from
  lean/, pyfaith*.py with python3). Committed.
- 2026-11-19: user asked whether the completeness proof can be simplified. Declaration-level
  closure (meta script, scratchpad closure.lean): smallSeed' uses 1513 decls ≈ 11k lines in 66
  files (NOT 24k — file-level imports overcount); soundness (mutationAcyclic_of_certSearch) ≈ 950
  lines. Split of the 11k: spectral theory (Ringel/A'Campo/PF, wild⇔¬PSD) ≈ 4.5k; Kac + seed
  orders + Coxeter basics ≈ 2k; new core (ArrowIneq, StdChamber, SlopeRef, SmallWild, WildSmall)
  ≈ 2.1k; explicit constants (KBound, Sizes, PsiBound, NuBound, Liouville, AdjBounds) ≈ 1k;
  finite type, gluing, bookkeeping ≈ 1k.

# New task (2026-11-19): self-contained proof writeup
User: "let's try a self-contained proof writeup beyond the citations, I'm okay with the bound
being as large as it needs to be to make things simpler, it's fine to work on algebraic numbers".
Plan: LaTeX note writeup/simple-decidability.tex (project convention), proof of decidability with
computable bound, citing only ST, NZ (or derive), Kac, Ringel/PF; new core written out fully.
Step 1: re-read docs/combinatorial-M/PROOF.md, writeup §§5–6, Lean WildSmall/SmallWild/StdChamber/
SlopeRef statements to find the shortest route when explicit constants are not needed.

## Proof plan for the simple writeup (2026-11-19)
Citations: ST Thm 1.4 (char. of c-vectors); ST Thm 1.1/7.2 or Igusa–Schiffler (seed order:
c-vectors in an ST order have unitriangular Euler Gram U = U(B^t, order); gives NZ formula);
Kac (real roots ±nonneg; finite/affine ⇔ PSD); Ringel 94 (wild ⇒ ρ>1 simple, positive
eigenvectors y± of Φ^{±1}).
Algorithm: components; n≤2 YES; acyclic YES; β≤2 → BFS box 2; else certificate search with
X(B) := max over orders σ (U=U(B,σ), T=tr c_U + n) and connected wild acyclic Q with Σq²≤T and
S_Q={u: f_k(u)=u q(e_k)-p(e_k)>0 ∀k}≠∅ of X(Q,U)=2Gρ^D/h (algebraic, computable).
 p=-χ(y⁻,·), q=-χ(y⁺,·); h=min_k f_k(u); v± right eigvecs of c_U for ρ^{±1};
 G² = u |χ(y⁻,y⁺)| max_a|(Uᵀv⁻)_a| max_b|(Uᵀv⁺)_b| / |v⁻ᵀUv⁺|;
 ρ^D = ρ · max_a sqrt(max(Q0/|q_a|, P0/|p_a|)) with q_a ∝ (Uᵀv⁺)_a, p_a ∝ (Uᵀv⁻)_a.
Lemmas: L3 PSD ⇒ class in box 2 (seed order + (x±y,x±y)≥0); L4 trace Σq² ≤ trΦ+n;
L5 Perron functionals; L6 arrow ineq r_k<r_l<ρ²r_k (flows; equality ⇒ cycle ⇒ PSD);
L7 χ(y⁻,y⁺)≠0 (simple eigenvalue); L8 source reflection s=s_m is isometry χ_{Q'}→χ_Q, sends
p'_i→p_i (i≠m), p'_m→Φp_m, so r'∝(ρ² r_m, others); L9 slope ref in ≤ n(n−1) source steps
(min vertex is a source; max never increases; potential Σ log_{ρ²}(R0/r_i)); L10 at slope ref
f_k>0 on (u(p_k), ρ²u(p_k)) [identities e_k = p_k − Σ_{k→l} b p_l = −Φp_k + Σ_{i→k} b Φp_i];
L11 Kac ⇒ |v|₁ ≤ |φ_u(v)|/h, sign v = sign φ_u(v), p,q ≠ 0 on real roots; L12 shifted family
Φ^j x (j in the sign-constant interval I ∋ 0 nearest the balance point s*) is a certificate with
|·|₁ ≤ 2Gρ^{|j−s*|}/h, |j−s*| ≤ max_a D_a + 1.
Next: numeric checks of L6, L8, L10, seed-order unitriangularity, L12 pipeline (n=4).
- Numeric checks (docs/simple-proof/check_lemmas.py, numpy needs LD_LIBRARY_PATH with nix zlib +
  gcc-lib): ranks 3–5, 480 wild quivers, ~2800 seeds: arrow ineq, source-reflection rule
  (r'∝ρ²r_m), slope ref in ≤ 3 steps, chamber f_k>0, ST order exists & Gram unitriangular = U(B^t),
  shifted family valid certificate, bound X never exceeded (max l1/X = 0.24), |j−s*| ≤ D.
  Two test bugs fixed (Φ⁻¹ via lower-triangular inverse; float wildness test). Next: write the tex.
- Writing writeup/simple-decidability.tex. Decisions: cite ST 1.4, seed-order thm (ST 7.2 + IS 4.1;
  nondegenerate case proved inline), Kac (real roots ±), Ringel (spectral; positivity via Lean
  SpectralExists), Kac/Vinberg (finite/affine ⇔ PSD). Prove inline: Coxeter lemma (Φ=s1⋯sn,
  Φ~Φ⁻¹, PSD ⇒ |eig|=1), trace bound, PSD class ⊂ box 2, Perron functionals + identities,
  arrow inequality (flows), source reflection, existence of axis quiver, small certificates at an
  axis quiver with X(Q,U)=2GΛ/h, root test, soundness, halting.
- writeup/simple-decidability.tex + PDF (9 pp) compiled cleanly; proofread once (notation clashes
  q/Q, p_i/P_i, r/θ fixed; Lemma 5.1 conclusion; degenerate-case remark). Reviewer subagent
  launched (adversarial, no edits). Committing draft.
- Review results (subagent): Sections 5–6 correct; issues: (1) root test can loop on non-roots
  (fix: stop at a negative coordinate); (2) Thm 2.4/Cor 2.5 circular, citations need combining →
  plan: prove NZ (sign-coherence ⇒ μ_k(B)=FᵀBF, C'=CF) and seed orders via Q̂=[[Q,wI],[−wI,0]]
  (det A_Q̂ = 2^n det(A_Q − w²/2 I) ≠ 0) + Lemma 2.1(d) converse (nondegenerate) + induced order;
  so only ST+Kac+Ringel cited; (3) Ringel positivity in std basis not stated by Ringel → honest
  remark + Lean; (4) put ST convention check in note (c-vectors of μ_1 Q: s1e2..s1en,−e1);
  (5) fix u choice; (6) drop Lemma 2.1(d) old, A_{Q'}=A_Q; (7) notation: π→τ perm, flows F_kl,
  Z^in/out, H=ρN+Nᵀ, ν_i, ξ^±, arrows α; (8) small: trace lemma detail, mutation class up to
  relabelling, isolated-vertex sentence, 5^{n(n-1)/2}. Rewriting tex fully.
- Revised note (10 pp) after review: root test stops at negative coordinate; NZ lemma proved
  (C'=CF, μ_k(B)=FᵀBF); seed orders proved via Q̂ + Lemma 2.1(d) + induced order (IS citation
  dropped); conventions remark with μ_1 check; Ringel remark honest (positivity in std basis:
  [AC]+Lean); u_Q fixed rule; notation clashes fixed. docs/simple-proof/check_seedorder.py:
  150/150 for NZ induction and Q̂ seed orders. Compiles clean. Committed.
