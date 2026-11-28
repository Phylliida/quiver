# Fable journal — adjacent-descent looping detector (2026-11-28)

## 0. Setup
- Read PROVER-PROMPT-LOOPING.md in full. Goal: structural sound stopping rules complete for every input.
- Plan: (1) read PROVER-INSIGHTS, MOONSHOT, V0-PROOF, COMPLETENESS for details of what is actually proved;
  (2) check the user implementation; (3) decide where the honest proof frontier is; (4) attack the V != 0
  blind-block case (structural detection of blindness) and the V = 0 n>=5 regimes; (5) numerics.

## 1. Orientation done (prompt + INSIGHTS + MOONSHOT + COMPLETENESS §1-3,14,22-24 + TP §6 + T Thm 5.1)
- Rule defs now exact: Pair, NullPair⊂ICC, TS (generalizes soundly to k>=3: Tits form 2I-N of acyclic quiver has >=2
  positive eigenvalues since N nonneg symmetric trace 0 => at least two eigenvalues of N are <= 0), R3 (psd S with
  (1-c_S)span S ⊂ V), TAN'.
- Observation: for a cyclic rank-3 quiver (a,b,c), det A = 2(4 - C(a,b,c)) with C the Markov constant, so TS on a
  cyclic triple == Beineke-Bruestle-Hille mutation-cyclicity criterion. Nice consistency check (to verify numerically).
- Vacuous-rule check: cone(state vectors) ∩ ker psi = 0 trivially (heights > 0), so "positive cone meets V" never fires.
- Candidate §5 rule (lambda+|_S ∥ lambda-|_S, dual-isotropic, span∩V≠0): I see no shadow-principle soundness proof;
  for infinite-area triangle groups the tangent point can sit in a gap of the limit set. Likely unprovable as stated.
- Next: check status of Z=∅ closure (is (R1) still assumed? what about V≠0?), read COMPLETENESS §18-20, V0-PROOF Thm C.

## 2. KEY FINDING (to verify numerically): Theorem C (bounded Gram => finite run) does NOT need V = 0 or Z = ∅.
Argument: same Gram at times t_k => C(t_k) = C* X_k, X_k in Aut(Z^n, chi). X_k^T commutes with c, so
lambda+ X_k^T = kappa_k lambda+, lambda- X_k^T = kappa'_k lambda-, and the preserved dual form A^{-1}(lambda+,lambda-) != 0
(A^{-1}(lambda±,lambda±) = 0 since x'_± are c-eigenvectors with eigenvalue != ±1) gives kappa kappa' = 1. Hence
psi_s o X_k = ±psi_{s kappa_k}: Aut(chi) maps the pencil to itself, for ANY V. sigma_k bounded away from 0,∞ (heights
bounded), subsequence sigma_k -> sigma∞ from one side; limit orbit (finitely many sign tests of psi_sigma at integer
vectors; each is identically 0 or has <= 1 zero); total height along limit orbit = L∞ constant => each particle's
height constant at sigma∞ (maybe 0: no Z = ∅ needed); pigeonhole => C^{(j')} = C^{(j)} Y, Y in Aut(chi) with
psi_{sigma∞} o Y = psi_{sigma∞} => kappa(Y) = 1 => psi_sigma o Y = psi_sigma for ALL sigma => actual states at t_k+j and
t_k+j' have identical heights => contradicts strict decrease. No use of V = 0 (the old step "X = q(c)" and
"derivative 2 lambda+(w) != 0" are unnecessary).
Consequence if Thm 20.1 steps 1-3 hold for any V: Z = ∅ is closed for Pair+ICC for every n and every V.
Sanity check needed: pair regime (counterexample A) must have UNBOUNDED full Gram (cross pairings). Check numerically.
- check1.py: D: TS@0, ICC@1, Pair@2, full Gram grows to 1e37 by step 400 (unbounded, as Thm C+ predicts). E: TS@0, ICC@2, Pair@4.
- Evader blocks: w=(1,1,-1) is in ker(c+1) for both; psi1 = -lambda+ exactly, psi2 ∝ lambda- exactly. So both
  evaders are EIGEN-COVECTORS of the block (projective endpoint of the pencil), not pencil members. Consistent
  with Thm C+ (which needs both pencil components nonzero). Good: Thm C+ not contradicted.

## 3. NEW RULES (sound by obtuse shadow + Serre duality on P_i, I_i)
- EIG: state subset S, nu > 0, nu != 1 real eigenvalue of c_S, psi|_S proportional to a left nu-eigencovector l of c_S => NO.
  Proof: YES-world: S complete exc. seq. in mod kQ_S, c_S = Phi_{Q_S}. l = A(y,.) with Phi y = nu^{-1} y. Serre duality
  chi(x,y) = -chi(y,Phi x) gives A(y,P_i) = y_i(1-nu), A(y,I_i) = y_i(1-nu^{-1}): opposite signs for nu>0, but
  P_i, I_i are positive roots with psi > 0. Contradiction (some y_i != 0).
- COX3: state triple S with A_S indefinite nondegenerate and t := tr(c_S)+1 <= -2 => NO (Ringel 1994: Coxeter spectral
  radius of a connected wild quiver is a simple POSITIVE eigenvalue; rank-3 Coxeter poly (x+1)(x^2-tx+1); t=-2 forces A_1^3).
- Lemma A steps 1-3 (COMPLETENESS 14.1 + V0-PROOF Lemma A) need no V=0: bounded Z-Gram, |Z|=3, A_M nondeg =>
  psi|_M ∝ l_mu or l_{1/mu}, |t|>2. Hence |Z|=3 bounded Z-Gram => R3/TS/COX3/EIG fires, ANY V, any s, any psi.
  This closes the §22/§24 evader mechanism. Both evaders have psi = eigen-covector of block => EIG fires at step 0.
- Z=∅: Thm 20.1 steps 1-3 (any V) + Thm C+ (any V) => Pair+ICC complete for Z=∅ for every n and V.
Now: implement EIG/COX3, test evaders (fire@0) and YES data (silent), U8.
- check4.py: 200 YES runs (data_200): all obtuse, EIG/COX3/TS silent (31 s). check3: EIG fires at step 0 on both evaders;
  U8: ICC@7, TS(k<=4)@9, Pair@10.
- COX3 self-contained: for acyclic rank-3 quiver with weights a,b,c in topological order, t = tr(Phi)+1 = a^2+b^2+c^2+abc-2 >= -2,
  equality iff A_1^3 (definite). So t<=-2 with A_S indefinite is a sound NO witness without Ringel.
- Writing REPORT.md now.
- REPORT.md written (sections 1-6). Final: proved Z=∅ (all V), |Z|=2 (all V), |Z|=3 bounded Z-Gram (all V, all psi) via
  new rules EIG, COX3 + Thm C+. Open: unbounded-Z-Gram indefinite p>=2 regimes (O1 V≠0 / tangent deg>=6, O2 n>=5), and
  bounded |Z|>=4 mixtures (O3).
