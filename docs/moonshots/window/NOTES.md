# Moonshot "window": small windows / tau-distance, and provable caps on NO inputs
Started 2026-11-11 (late). Folder: docs/moonshots/window; code in code/.
Read: writeup SS2-7, descent/REPORT.md, classes/NOTES.md (do not duplicate class selection / one-descent work).

## Key observation (to be proved carefully + tested)  -- "Sign sweep" / good set G(sigma)
Let Gamma be an obtuse basis from Descent at phi_s (code: heights of s^2 lam_+ + lam_-), with triangular Gram.
Gamma is obtained by moves, so e_k is a real root of Q_Gamma in Gamma-coordinates (Thm A proof), hence
sign-coherent (Kac). phi_s > 0 on every gamma_i, so the sign of row k of C_m is sgn phi_s(c^m e_k)
= sgn( s^2 rho^{2m} lam_+(e_k) + lam_-(e_k) ).  So
   Certify(U, Gamma, m) succeeds  <=>  theta := s^2 rho^{2m} lies in
   G(sigma) := { theta > 0 : StOk(U, +-eps(theta)) },  eps(theta)_k = sgn(theta lam_+(e_k) + lam_-(e_k)).
G(sigma) depends only on U and lam_+-: a union of open intervals between the breakpoints
theta_k = -lam_-(e_k)/lam_+(e_k) (those > 0); tails (0,min) / (max,inf) <=> sign test with lam_- / lam_+.
=> the certificate window (Gelfand bound, spectral gap) is unnecessary: certifying m are computed exactly.
Completeness side (Thm B'/D proof): at the seed order sigma_t of a seed t of the pattern of Q_1 = Q_{Sigma_{u1}},
theta_1 = |kappa_-|/(|kappa_+| u1) lies in G(sigma_t) => G nonempty; and at ANY generic theta in G(sigma_t) the descent
ends at a slice chamber => certificate with m = 0.

## Plan
1. code/gset.py: exact + float G(sigma); check "Certify at (s,m) <=> s^2 rho^2m in G" against M.certify on YES inputs.
2. Experiments on YES inputs: G structure (interval lengths in units of log rho^2), min |m| per grid s, sibling example.
3. G-filter as a NO filter (G empty at all classes of Lambda(B)) + coverage of cheap filters (part c).
4. Part (b): candidate enumeration (exact trace identity a_1 = n - sum b_ij P_ij; Neville Markov invariants),
   input-specific caps from candidate Q's axis geometry; compare with observed descents.

## Log
- [COMPUTED] T1 (code/t1_check.py; out/t1_*.out): exact check of "Certify(U,Gamma,m) <=> s^2 rho^2m in G(sigma)" at all 24
  orders, all grid s, |m|<=6, on YES records of selftest/r4b2/r4b3: 23608 + 263497 + 55094 tests, 0 disagreements,
  0 non-sign-coherent rows (as the proof predicts). Sibling example (-1,0,0,-1,2,-1), sigma=(2,1,0,3): G = (-inf,-0.158)
  in units x = log(theta)/log(rho^2); s_8 has x = 0.890, so min |m| = 2 exactly as observed.
- [COMPUTED] candidates.py (B&B on Neville's exact Markov formula M = sum b_ij P_ij): c9: 20 candidates (2 reflection
  classes) in 0.30 s; c4: 0 candidates in 0.34 s (writeup: brute force ~60 s). TODO cross-check vs brute force.
- [COMPUTED] T2 (code/t2_gstats.py, an_t2.py; out/t2_*.jsonl): selftest 32, r4b3 30, r4b2 133 YES inputs, rand1 297 random
  seeds (n=3..6, L<=15). In EVERY input with a certifying class: some (certifying class, grid s) has m = 0, and some
  certifying class has |m| <= 1 at every grid point. All breakpoints of all 2245 wild classes lie in x in [-2,2]
  (x = log theta/log rho^2). Bounded good intervals: length 0.012 .. 2.0 periods. G nonempty => descent at a theta in G
  certifies at m=0 in all cases except 2, both caused by my target theta = 1 (non-generic in solver normalisation; fixed).
- [PROVED, elementary] solver normalisation (lam_+- = row 0 of adj(rho - c), rho^{n-1} adj(rho^-1 - c)): theta_0 = 1 exactly,
  and theta_k = |chi(r_-,e_0) chi(r_+,e_k) / (chi(r_+,e_0) chi(r_-,e_k))|; at a seed order x_k = (log u(w_0) - log u(w_k))/l,
  i.e. breakpoints = u-values of the transjective c-vectors relative to the first one, in periods.
  Uses f reciprocal => f'(rho) = -rho^{n-2} f'(1/rho), chi(r_+,r_-) = -rho chi(r_-,r_+), left eigvecs l_+- = chi(r_-+,.).
- NEXT: T4 = direct test (acyclic coordinates, floats) of the conjecture "transjective c-vectors of a seed have u-values
  within rho^{+-4} (2 periods)"; bigger/deeper T2 (n<=7, L<=25).
- [CODE] code/wdecide.py: filters(B) (lam, sub3, spec, markov M>=n-1, det<=(2M)^{n/2}, cox = no candidate, G = G empty at all
  classes) + decide_w (descents only at theta in G; YES at m=0; n+1 rule). c9: NO by rule (2.2 s) but several descents at
  theta in G hit the 5000-step cap -> part (b) caps needed. c4: sub3 (and cox). (2,0,0,1,1,-1,-2,-2,1,0): cox.
- NEXT: code/caps.py: g_delta(Q) from Q's own axis chambers (descent in Q coordinates at phi_u = uq - p, one period),
  kappa(Q,sigma), cap N(Q,sigma,theta) = sum_k |theta lam_+(e_k)+lam_-(e_k)| / (sqrt(theta) sqrt|kappa| g_delta) - n
  (sibling Thm H' + Lemma scale), valid at delta-good u(theta). Validate on YES (true seed order, Q0) then NO (c9).
- [CODE+COMPUTED] code/caps.py (QAxis: Q's own axis chambers over one period, g_delta; kappa; cap_for). Validation
  (scratch cap1.py, 9 random YES seeds, true seed order, all grid s): steps <= cap always; caps 10x-2e4x observed
  (e.g. 11 steps vs cap 18585..35283; 20 vs 391185).
- [COMPUTED] code/t5_nocaps.py on c9: 20 candidates / 2 reflection classes (0.5 s); per-class per-grid caps 68..997
  steps; all 5 classes rejected (each 11/11 grid values stuck/zero/exceeded); c9 = NO in 1.6 s total, fully
  provable (modulo Thm M + H5 as in Thm D) with NO reliance on the 5000-step heuristic cap.
- NEXT: t6_coverage.py (part c) on NO sets; T5 on all NO inputs reaching descents; YES-side validation of caps.
- [COMPUTED] T6 coverage (code/t6_coverage.py, an_t6.py; out/t6_*.jsonl). Decisions reproduce the writeup counts exactly:
  r4b3all 612 YES / 1399 NO; r5b1all 169 YES (126 cert + 43 finite) / 99 NO; r4b2 133 NO; selftest 16 NO; cases_r5 8 NO.
  No filter ever fires on a YES input (soundness sanity check). G-filter (G empty at all classes) fires on 0 NO inputs.
  NO inputs reaching descents (r4b3all 92, r4b3s 4, cases_r5 1): ALL rejected by the provable caps rule (t5), max per-input
  cap 45937 steps (median ~1600); outcomes almost always nontri/stuck/zero, 'exceeded' needed in only 2 inputs.
- [COMPUTED] T4 (n<=4, 4923 seeds): u-spread of transjective c-vectors <= 2 periods (n=3), <= 3 periods (n=4): the
  "<= 2 periods" guess is FALSE; observed max = diam(Q0) in both worst cases -> new conjecture spread <= diam(Q).
  T7 (code/t7_sincere.py): Hom(P_i, tau^-m P_j) != 0 for all m >= d(i,j)+3 in 733 wild quivers (n<=8), typical m >= d(i,j).
- [COMPUTED] T9 (code/t9_capcheck.py; out/t9_a.jsonl): 238 random seeds, true seed order, transport known: at all 1872
  delta-good grid points steps <= cap (0 violations); cap/steps min 12, median 152, but max 2.8e21: for deep seeds
  (L=10..12) the height bound dp <= ht <= phi/h_min loses an exponential (caps up to 3e22 vs 14..23 steps).
- [COMPUTED] T8 hard n=5,W=3 inputs passing all cheap filters (partial, 95): 61 YES, 26+ NO all rejected by the caps rule
  (max cap 9e4, <= 25 s). B&B candidates: n=5 M<=45: <=1.5 s; M=98: 14 s; M=198: 111 s (growth ~ #weight vectors).
- [COMPUTED] sqrt|kappa(Q,sigma)| g_delta(Q) identical across all members of a reflection class (c9), as predicted.
- IDEA (to prove/test): transjective depth lemma. At a seed order, chamber at theta = slice chamber Sigma_u; for w_k
  transjective (<=> breakpoint exists), w_k = +-[tau^{-m}P'_i] with |m| <= |x - x_k| + 1 relative to the slice, and
  Phi^{-1} = product of n simple reflections of the slice, dp([P'_i]) <= n  =>  dp(w_k) <= n(|x - x_k| + 1)  (x = log theta/l).
  Then cap'' = sum_{k transj.} (n(|x-x_k|+1) - 1) + sum_{k regular} (|phi(e_k)|/h_min - 1). Test in t10_depth.py.
- [COMPUTED] T8 n=5, W=3 (out/t8_n5W3.jsonl): 1500 sampled, 353 pass every cheap filter: 252 YES, 101 NO, all 101 rejected by
  the provable caps rule, 0 open. Outcomes over all (class, grid s): stuck 3841, nontri 3411, zero 646, exceeded 88.
  Per-input max cap median 5490, p90 30419, max 128240; time median 1.8 s, max 109 s (candidate B&B dominates).
- [PROVED, sketch in report] depth lemma: dp(w_k) <= n(|x-x_k|+1) for transjective c-vectors (slice levels; Phi^{+-1} has
  length <= n; dp[P'_i] <= n since Phi[P'_i] = -[I'_i]); and for all k, m: dp(w_k) <= n|m| + |phi(c^m e_k)|/h_min.
  T10 (code/t10_depth.py) running: tests the lemma and the improved cap.
- [COMPUTED] T10 (241 random seeds, out/t10_a.jsonl, an_t10.py): depth lemma 0 violations (max dp - n|x-x_k| = 1.7 <= n).
  Improved cap (shift lemma) gains only 2-5x: for deep seeds (L>=10, beta ~ 1e6) the REGULAR c-vectors have huge height at
  every tau-shift (tau-invariant q|p| large) while their depth is small; caps 1e9..1e43 vs <= 28 steps even with the TRUE
  h_min. So the residual looseness is depth vs height for regular c-vectors (= sibling's open problem "a priori D_0").
- [COMPUTED] m statistics over all T2 YES inputs (461 with a certifying class): for EVERY grid point, the best certifying
  class needs |m| <= 1 (m=0: 4390, |m|=1: 147). Over all (certifying class, grid point): |m|=0 7475, 1 2454, 2 233, 3 10,
  and 3201 pairs where x_s+Z misses a short good interval (walk needed, or choose theta in G).
- [COMPUTED, partial] T4 rerun with diam (out/t4_c.out, t4_d.out): spread - diam(Q0) <= 0 so far (n<=7, 1500+ seeds).
- [COMPUTED] T4 rerun (out/t4_c.out, 3721 seeds n=3..7, L<=30): spread <= diam(Q0) always (max 2.0 at n=3,4; deep seeds
  have spread ~0). Random dense quivers have diam 1-2, so started T4b with sparse quivers (code/t4b_sparse.py).
- n=6 hard run: first attempt (hard cap 1e6, exact descents) produced nothing in 30 min (exact Q(rho) steps ~ms; caps
  up to 1e5-1e6 steps -> minutes per descent; candidate B&B 20-50 s at n=6). Relaunched with hard cap 2e4.
- [COMPUTED] T4b sparse (out/t4b_sparse.out, 3000 seeds, n=3..7, edge prob 0.35): spread <= diam(Q0) in all; equality at
  diam 2,3,5 (n=7: spread 5.0 = diam). So the c-vector u-spread is NOT bounded independently of n; conjecture spread <= diam.
- running: t2 on sparse seeds (out/t2_rands.jsonl) to see whether "|m|<=1 at the best class" survives large diameter.
- [COMPUTED] t2 on sparse seeds (out/t2_rands.jsonl, 91 wild inputs n=5..7 so far): best class still gives m=0 at some grid
  point in every input; per grid point the best class needs |m|<=1 except one grid point (|m|=2); breakpoint spread <= 3.0.

## REPORT

### Question
(a) How far must the axis walk and the m-search go? Can the Gelfand window, and with it the spectral gap, be dropped?
What is always true on the solver's grid?
(b) Practical, provable descent caps on NO inputs, computed from the candidate acyclic quivers; faster candidate
enumeration.
(c) Which cheap rigorous NO filters settle which NO inputs?

### 1. Main result: the good set G(σ) (PROVED)
**Notation.**
- σ is a wild order, U = U(B,σ), c = c_U, and λ± are as in `Spectral` (any normalisation, relative sign fixed).
- Assume λ±(e_k) ≠ 0 for all k.
- φ_θ := θλ+ + λ−, with θ = s². This is s·(sλ+ + s⁻¹λ−). `M.descent` uses a²λ+ + b²λ− for s = a/b.
- ε_k(θ) := sgn(θλ+(e_k) + λ−(e_k)).
- G(σ) := {θ > 0 : ε(θ) ∈ {±1}ⁿ and StOk(U, ±ε(θ))}.
- Units: x := log θ / log ρ², so a shift by m is the translation x ↦ x + m.

**Theorem W.**
- **(a)** Let Γ be obtained from (e_a) by moves, obtuse, with Gram matrix unitriangular in some order, and with φ_θ(γ_i) > 0 for all i. Examples: an obtuse triangular `Descent` output at θ, or a walk chamber whose axis interval contains θ.
  - Then for every m ∈ ℤ, every row of C_m is strictly sign-coherent, with sign ε(θρ^{2m}).
  - Hence `Certify`(U,Γ,m) succeeds ⟺ θρ^{2m} ∈ G(σ).
- **(b)** G(σ) is a union of open intervals. Their endpoints lie in {0,∞} ∪ {θ_k := −λ−(e_k)/λ+(e_k) > 0}.
  - Computing G(σ) means sorting at most n elements of ℚ(ρ).
  - Exchanging adjacent unjoined vertices leaves G unchanged.
- **(c)** (Same hypotheses as Thm D: Theorem M and (H5).) Let B be connected and mutation-equivalent to a wild acyclic quiver.
  - Then some class of Λ(B) consists of seed orders σ whose G(σ) contains a nonempty open interval.
  - For every rational θ ∈ G(σ), except at most n values, `Descent` at θ ends obtuse with triangular Gram matrix, and `Certify` succeeds with **m = 0**.

*Proof (a).*
- As in the proof of Thm A, the coordinate map of Γ conjugates W_U onto W(Q_Γ). Also e_k ∈ W_U·{±γ_j} and c ∈ W_U.
- So the Γ-coordinates of c^m e_k form a real root of the acyclic quiver Q_Γ: either all ≥ 0 or all ≤ 0, and not zero.
- Since φ_θ > 0 on every γ_i, the sign of that root is sgn φ_θ(c^m e_k) = sgn(θρ^m λ+(e_k) + ρ^{−m} λ−(e_k)) = ε_k(θρ^{2m}).
- StOk depends only on the sign pattern, and `Certify` tries both global signs.

*Proof (b).*
- ε_k changes only at θ_k.
- A swap permutes U, λ± and ε. The swapped pair has U-entry 0, which StOk allows for all signs (Lemma swap).

*Proof (c).*
- Take the data of the proof of Thm D:
  - u₁ generic and Q₁ = Q_{Σ_{u₁}};
  - a seed t of the Q₁-pattern with B^t = B, its seed order σ_t, and transport L.
- The initial chamber of Q₁ is the axis chamber of some parameter u′ (proof of Thm B′). Define θ₁ by u(θ₁) = u′ (Lemma transport(b)).
- Then the chamber of φ_{θ₁} is Γ* = ±L⁻¹(simples of Q₁).
- ε(θ₁) is, up to sign, the sign vector of the c-vectors of t, so StOk holds by Prop seedorder(b). Hence θ₁ ∈ G(σ_t), and θ₁ is not a breakpoint.
- Theorem P, Cor 7.4 and Lemma swap carry this to the class representative.
- At a seed order every generic θ gives a slice chamber (Prop descent, Cor slicechamber). At most n rational θ are non-generic (Lemma transport(c)).
- Apply (a) with m = 0. ∎

**Consequences.**
- *Certificate fixed before descending.* The certificate (sign pattern and m) is determined by λ± alone. The descent only certifies that the chamber of φ_θ is a triangular chamber.
- *Characterisation of u₁.* At a seed order and generic θ: θ ∈ G(σ) ⟺ the chamber at θ is the Γ* of some seed t′ of the Q_{Σ_{u(θ)}}-pattern with B^{t′} = B and seed order σ (⇐ by Prop seedorder(b), ⇒ by Thm A). So u(G(σ)) is exactly the freedom in u₁ in Thms B′ and D, and it can be computed before any descent.
- *Window.* The certifying m of a chamber with axis parameter θ are exactly {m : θρ^{2m} ∈ G}. So none of the following are needed: Lemma window, m₀, m_*, the Gelfand-formula window of `mutation_acyclic.py`, and the gap `sep` of Lemma lower(b).
  - With adjugate normalisation, X₁^{1−n} ≤ |λ±(e_k)| ≤ X₁ by Liouville and Lemma sizes(b). So |log θ_k| ≤ n log X₁ ≤ 2n³L.
  - The m needed from a walk chamber therefore satisfies |m| ≤ n log X₁/(2 log ρ) + 3. With Lemma lower(a), log|m| ≤ (n²+n)L + O(log nL), versus log m_* ≤ 4n⁴L.
  - The sign test (`SignPatterns`) is the case "G contains a tail", and Lemma certexists is that case of (a).
- *Corollary (PROVED modulo Thm M).* Let B be connected, not acyclic, n ≥ 3. If every class of Λ(B) is non-wild, or has some λ±(e_k) = 0, or has G = ∅, and no class is unit, then B is not mutation-acyclic.
  - COMPUTED: this fires on only 2 of the 2532 test-set NO inputs, so it is useless as a filter.
  - What does matter: by (c), a descent at θ ∈ G that ends obtuse and triangular is a YES with m = 0.

### 2. The grid (COMPUTED unless marked)
- **t1** (342,199 exact comparisons): `Certify`(U,Γ,m) against θρ^{2m} ∈ G, at all 24 orders, all grid s and |m| ≤ 6, on the YES records of selftest/r4b2/r4b3. 0 disagreements and 0 rows that are not sign-coherent.
- **Sibling's example** (−1,0,0,−1,2,−1), σ = (2,1,0,3): G = {x < −0.158} and s₈ has x = 0.890, so the least |m| is 2, exactly as observed.
- **t2**, 614 YES inputs with a certifying class (test sets, 297 dense random seeds, 153 sparse seeds with n ≤ 7):
  - Some (certifying class, grid point) always has m = 0.
  - At every grid point, the best certifying class needs |m| ≤ 1, except at 1 grid point, which needs 2.
  - Over all (certifying class, grid point) pairs: |m| = 0 in 11078, 1 in 3877, 2 in 500, 3 in 10. In 5404 pairs a short good interval (0.009–2 periods long) is missed by x_s + ℤ; there the walk is needed, or one picks θ ∈ G.
  - So "|m| ≤ 2 at every class and every s" is FALSE. "m = 0 at some (class, s)" held in every input but is not proved.
- **Normalisation (PROVED, elementary).** With the solver's λ± (row 1 of adj(ρ−c) and of ρ^{n−1}adj(ρ⁻¹−c)):
  - θ_{σ₁} = 1 exactly;
  - θ_k = |χ_U(r−,e₁)χ_U(r+,e_k) / (χ_U(r+,e₁)χ_U(r−,e_k))|, where r± are right eigenvectors. This uses f reciprocal, which gives f′(ρ) = −ρ^{n−2}f′(1/ρ), and χ(r+,r−) = −ρχ(r−,r+).
  - At a seed order, x_k = (log u(w₁) − log u(w_k))/ℓ. So the breakpoints are the u-values of the transjective c-vectors, measured in periods. This is why s = 1 always gives a zero height.
- **u-spread of transjective c-vectors (t4, t4b; 11,644 seeds, n ≤ 7).**
  - "≤ 2 periods" is FALSE: 3.0 at n = 4, and 5.0 at n = 7.
  - CONJECTURED: spread ≤ diam(Q) periods. It held in every seed, with equality at diam 2, 3 and 5.
  - Sketch of why: noncrossing transjective pairs are Hom-orthogonal in T, up to one τ. Then a lemma "Hom(P_i, τ^{−m}P_j) ≠ 0 for m ≥ d(i,j) + 3" would give spread ≤ diam + O(1). t7 supports that lemma: no failure in 733 wild quivers with n ≤ 8.

### 3. (b) Candidates and caps
- **Candidates (PROVED correct).**
  - Neville [Ne, Prop 3.23; Def 3.21], with numbering computed from the arXiv source, gives M_Q = n − a₁ = Σ_{i<j} b_ij P_ij, with P = (I−N)⁻¹, for topologically labelled acyclic Q.
  - The formula is exact, each term is ≥ b_ij², it is monotone in the weights, and P_ij is final once column j is filled bottom-up. That makes branch-and-bound on M exact.
  - `candidates.py` results:
    - c9: 20 candidates in 2 reflection classes, 0.30 s. c4: no candidates, 0.34 s (brute force: about 60 s).
    - Agrees with brute force (Σb² ≤ M) on 36 random polynomials with n = 4, 5. At n = 5 the branch-and-bound takes 0.2–2.3 s where brute force takes 2–116 s.
    - n = 5: ≤ 1.5 s for M ≤ 45, 14 s at M = 98, 111 s at M = 198.
    - n = 6: 6–50 s at M ≈ 17–29. This is the bottleneck.
- **Caps (PROVED modulo Thm M + H5).**
  - For each candidate reflection class [Q], compute g_δ(Q) = inf over δ-good u of min_{π∈Π_{φ_u}} φ_u(π)/√u, with δ = ℓ/(4(2n+1)). It comes from Q's own axis chambers over one period: a descent in Q-coordinates, which is a seed order with transport id, then the exact minimum of explicit functions of u.
  - Then N(Q,σ,θ) = Σ_k |θλ+(e_k)+λ−(e_k)| / (√θ √|κ(Q,σ)| g_δ(Q)) − n bounds `Descent` at θ whenever σ is a seed order of [Q]'s pattern and u(θ) is δ-good.
  - Proof: Thm H′ (steps ≤ Σ(dp−1)), then dp ≤ ht ≤ φ/h_min, then Lemma scale.
  - √|κ| g_δ does not change within a reflection class (checked).
  - **Rejection rule:** if at least n+1 of the 2n+1 grid values give stuck, zero, obtuse non-triangular, or more than max_[Q] N steps, then σ is not a seed order of any candidate pattern. This uses Lemma goods and Lemma candidate.
- **Depth lemma (PROVED modulo Thm M).** At a seed order and generic θ:
  - If w_k is transjective (equivalently θ_k > 0), then dp(w_k) ≤ n(|x − x_k| + 1).
  - For all k and m: dp(w_k) ≤ n|m| + |φ(c^m e_k)|/h_min.
  - Proof: slice levels; Φ^{±1} is a product of the slice's n simple reflections (Lemma coxeter(b)); Φ[P′_i] = −[I′_i]; and dp(wβ) ≤ dp(β) + ℓ(w).
  - The transjective part needs no candidate.
- **YES side (t9, t10; 479 seeds with known transport).**
  - 0 violations of either the caps or the depth lemma; max over all checked (seed, grid s, transjective c-vector) of dp − n|x−x_k| is 1.7.
  - cap/steps: min 12, median 150–230.
  - For deep seeds (β ~ 10⁶) caps reach 10²¹–10⁴², against ≤ 28 actual steps. The cause: regular c-vectors are tall at every τ-shift but shallow. The depth lemma gains only 2–5×.
- **NO side.** Every NO input that reaches the descent stage is provably rejected, with 0 left open:
  - r4b3all: 92; r4b3s: 4; r5b2rand: 55; cases_r5: 1.
  - c9: all 5 classes rejected, caps 68–997, 1.6 s total.
  - Hard n = 5, W = 3 sample: 101 NO inputs, among the 353 that pass every cheap filter (the other 252 are YES).
  - Per-input max cap: median about 1.6·10³–5.5·10³, max 1.3·10⁵.
  - Outcome counts in the hard set: stuck 3841, nontri 3411, zero 646, exceeded 88.
  - n = 6, W = 2: only 2 inputs passing every cheap filter were finished in 40 min (1 YES; 1 NO rejected, caps ≤ 6.3·10³, 283 s). The bottlenecks are candidate branch-and-bound (6–50 s) and exact ℚ(ρ) descents (minutes when the cap exceeds 10⁴).

### 4. (c) Coverage on NO inputs (COMPUTED; `t6_coverage.py`, `an_t6.py`)
Decisions reproduce the writeup's ground-truth counts exactly: r4b3all 612 YES / 1399 NO, r5b1all 169 / 99, r4b2 133 NO.

**Filters.**
- `lam`: Λ(B) = ∅.
- `sub3`: a mutation-cyclic triangle by BBH.
- `markov`: M < n−1 [Ne, Cor 6.6].
- `det`: det B > (2M)^{n/2} [Ne, Cor 6.8].
- `spec`: no class has a simple dominant ρ > 1, and no class is unit.
- `cox`: no candidate [Lemma candidate; Ne, Cor 6.7].
- `G`: G = ∅ at every class.
- `subn1`: a NO full subquiver on n−1 vertices.
- `rule`: the n+1 rule with caps.

| set (NO count) | each filter alone | first to fire, in order lam, sub3, markov, det, spec, cox, (subn1), rule |
|---|---|---|
| r4b2 (133) | lam 48, sub3 42, markov 3, det 1, spec 6, cox 35, G 0 | lam 48, sub3 34, markov 3, spec 6, cox 29, finite 13 |
| r4b3all (1399) | lam 450, sub3 493, markov 224, det 228, spec 517, cox 230, G 0 | lam 450, sub3 403, markov 87, det 6, spec 167, cox 178, finite 16, rule 92 |
| r5b1all (99) | lam 80, cox 11, subn1 54, others 0 | lam 80, cox 11, finite 8 |
| r5b2rand (807) | lam 447, sub3 197, markov 45, det 28, spec 149, cox 123, G 2, subn1 745 | lam 447, sub3 122, markov 18, spec 68, cox 82, subn1 59, finite 6, rule 5 |
| cases_r5 (8) | lam 5, sub3 3, cox 2, subn1 8 | lam 5, sub3 1, cox 1, subn1 1 (c9) |

No filter ever fired on a YES input. "finite" means unit type, settled by FiniteSearch.

### 5. Scripts
All in `docs/moonshots/window/code`; outputs in `out/`.
- Core: `gset.py` (exact and float G), `candidates.py`, `caps.py`, `wdecide.py` (filters plus m = 0 pipeline).
- Experiments: `t1_check.py`, `t2_gstats.py`, `t3_cand_check.py`, `t4_uspread.py`, `t4b_sparse.py`, `t5_nocaps.py`, `t6_coverage.py`, `t7_sincere.py`, `t8_hard.py`, `t9_capcheck.py`, `t10_depth.py`.
- Analysis: `an_t2.py`, `an_t6.py`, `an_t8.py`, `an_t10.py`.

### 6. What is needed next
1. **Solver changes** (not made, per the rules):
   - replace the window by G;
   - descend only at θ ∈ G and certify at m = 0;
   - add the caps rule with candidates from branch-and-bound;
   - accept θ directly in `descent` (heights pλ+ + qλ− for θ = p/q).
2. **A depth bound for regular c-vectors.** This is the remaining gap in the caps and is the sibling's "a priori D₀". The transjective part is done by the depth lemma.
3. **Prove spread ≤ diam(Q).** This reduces to a Hom-nonvanishing lemma in the preprojective component.
4. **Faster candidates for n ≥ 6**: symmetry breaking over linear extensions, reflection normal forms, and incremental invariants beyond M. Also a float pre-run with exact replay for long capped descents.
5. Does every seed order (not only σ_t) have G ≠ ∅? The data are consistent with "G ≠ ∅ ⟺ certifying class".
