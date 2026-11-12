# Moonshot "select": polynomial-time selection of the certifying class
Started 2026-11-12. Folder docs/moonshots/select; code in code/, outputs in out/.

## Plan
1. Representation-theoretic meaning of classes: transported frames w^O = L_O e (real roots, exceptional
   sequence up to signs); sign vector of w^O in a slice basis Gamma_Sigma; seed classes O_{T,Sigma}.
2. Try to prove Conjecture U via: c-vectors of a seed T rel heart A_Sigma = +-(chi_0-dual basis of the classes of
   the lifts of T to the fundamental domain A_Sigma v Sigma[1]) [g-vector = index + NZ duality C = G^{-T}].
   Then class O_{T,Sigma} = orientation of the Euler matrix of End(lift) when lift is a module (tilted algebra).
   O^+(T) := O_{T,Sigma} for Sigma deep preprojective rel T (stable). Claim: lambda_+ passing classes =
   {O^+(T) : T seed with B^T = B}; constant over T by cluster automorphisms (Assem-Schiffler-Shramchenko) lifting
   to derived autoequivalences.
3. Then look for a polynomial construction of O^+ (iteration F bound, or direct construction).
4. Experiments: tails (1,2,2)+paths 7..12, random n=6..9, validate_auto_results.jsonl.

## Log
- 2026-11-12: read writeup §§5-7, classes/REPORT, AUDIT, window/REPORT. Derivation of step 2 in progress.
- KEY OBSERVATION (derivation): z^O := ker(X_O + rho X_O^T) = coordinates of y^- (preprojective Perron vector) in
  the frame w^O. At the lambda_+-passing class O^+ (T deep preinjective+regular tilting module, c-vectors = classes
  of simple End(T)-modules transported), y^- has coordinates -dim Ext^1(T, tau^{-k}P) (limit), so z^{O^+} is
  ONE-SIGNED. Since z^{O_k} = diag((-rho)^k) z^{O_0} and |k(x)-k(y)|<=1 on edges, the sign pattern of z^{O_0}
  determines the potential parity, hence the orientation: "Perron rule": O^+ = O_0 with every edge between
  opposite-sign vertices of z^{O_0} reversed. Same for O^- with ker(X + rho^{-1} X^T) (coordinates of y^+).
- code/perron_test.py (float, 60 digits): first 4 examples (tails 3,5; audit seed example; writeup example):
  passing class == unique one-signed class, rule lands in class and passes, for both + and -.
- Running full jobs_all (classes set: selftest/r4b2/r4b3/tails/rand5-7) -> out/perron_test.out
- out/perron_test.out (float): all 327 wild YES instances of the classes set: exactly one lambda_+ and one lambda_-
  passing class, each == the unique class with one-signed Perron vector, Perron rule lands on it. 57 wild NO
  instances: rule always lands in the flip class (one-signed class exists); passes in 31/57 (+), 31/57 (-).
  1 mpmath eig failure (r4b2 (-2,-1,1,1,-1,0)), not a counterexample.
- THEORY (to be written up): z^{O,+}_k ∝ p(l_k), z^{O,-}_k ∝ q(l_k), l_k = lifts of the cluster-tilting summands
  to the fundamental domain A_Sigma v Sigma[1] (c-vectors = chi_0-dual basis of [l_k], NZ duality + g = index).
  lambda_+ passing => lifts in R u T[1] => p<0 on all => one-signed. Uniqueness of a one-signed class is
  elementary (parity of flip potential). => Conjecture U PROVED (modulo the cited dual-basis formula).
- PREDICTION (certifying classes): V_tr = {z+_x z-_x < 0} (transjective summands), sorted by |z+/z-| at O^+
  (∝ u of the summand); G != empty classes = O^+ with cuts along initial segments of V_tr (chain, <= n+1 classes);
  O^- = O^+ (+) cut(V_tr). code/select_lib.py (exact), code/exact_check.py.
- First exact checks (tails 3,5; audit seed example; c4-like NO): all match, chain prediction exact.
- Fixed bug in chordless_cycle_basis (independence must be checked against the whole family).
- Running exact_check on the classes set -> out/exact_classes.out
- out/exact_classes.out (EXACT, classes set): all 328 wild YES instances: lambda_+ and lambda_- passing classes
  unique and == Perron rule output; {G != empty} == predicted chain EXACTLY; O^- == O^+ (+) cut(V_tr). 0 failures.
  NO instances (wild, 94): Perron rule fails (+ or -) in 76, both pass in 18.
- code/decide_select.py: decision with Perron selection (one class); c9 -> NO by "Perron rule +: fail" instantly.
- code/compare_auto.py: running tails7_12 (5 procs, 1200 s) and rand6_9 (3 procs, 600 s) -> out/cmp_*.out
- code/check_dual.py: (L1') check on seeds from mutation with principal coefficients (n=3..7, ~1330 seeds):
  x_k := U0^{-T} g_k with G = C^{-T}: ALWAYS -x_k in Delta^+ u {-[P_i]} (convention: c = right chi_0-dual of
  -[l_k], l_k in mod H v H[1]); z^{O_t,+-}_k / p(x_k), q(x_k) constant in k for all wild seeds (~2500 checks).
  -> out/check_dual.out
- out/cmp_rand6_9.out (96 random n=6..9: 48 YES by mutation + 48 random): decide_select agrees with auto on all.
- out/cmp_validate.out: 617 known instances of validate_auto_results.jsonl: 0 disagreements; the 2 reference
  timeouts decided (NO vortex; YES certificate). NO reasons: vortex 78, subquiver3 56, spectral none 34, unit 29,
  Perron+ fail 29, Perron- fail 12, R1' 18, R2 1, Lambda empty 1.
- Fu-Keller arXiv 0710.3152 checked (PDF text): Prop 4.3, Prop 6.2, Thm 6.3(b): g-vector of X'_M = X^T_{Sigma M}
  w.r.t. the initial cluster is ind_T(M) (index in K_0(add T)), for 2-CY realizations with coefficients (U/P).
- Running exact_check validate (3 procs) -> out/exact_validate.out
- out/cases_r5_select.out: 20 hard rank-5 cases: all agree with auto; the two former hard NO cases
  (2,0,0,1,1,-1,-2,-2,1,0) and (-2,1,0,-1,1,2,-1,2,1,1) are rejected by the Perron rule (- resp. +) in <0.01 s.
- validate cross-tab: of the 54 NO inputs that auto settles by exhausting all classes, select rejects 35 by the
  Perron rule, 18 by R1' and 1 by R2, all at the single class O^+ (total 0.13 s vs 1.45 s). All 268 wild YES:
  G-survivors <= n+1.
- PROOF OUTLINE (Theorem 1 = Conj U + Perron rule; Theorem 2 = chain):
  Lemma A flip rule z_x -> (-rho^{+-1})^{k(x)} z_x; Lemma B parity => <=1 one-signed class, = rule output;
  Lemma C z^{O,+-} = coordinates of kappa y^{-+} in the frame; Lemma D (FK Thm 6.3 + NZ): right chi_0-dual basis
  of c(t) = eps [lifts of CTO into A_Sigma v Sigma[1]] (eps=-1 numerically); Lemma E ST for slices;
  Lemma F sign in deep pp slice = sgn(-p).
  (=>) lambda_+ passes => frame is c-vector set rel Sigma_m=tau^{-m}Sigma_0 for all m => dual basis = eps[l^(m)],
  l^(m) not in T_{>=Sigma_m} for m large => eps p(d_k)<0 => z one-signed (z_k ∝ chi_0(d_k,y^-) = rho p(d_k)).
  Existence: any seed T, Sigma deep rel T: c(T rel Sigma) constant frame, deeper => lambda_+ pattern, StOk.
  Chain: z^+_x z^-_x ∝ kappa_+kappa_- p q(l_x) => V_tr; |z+/z-| ∝ u(T_x); class rel axis slice Sigma_u = O^+
  (+) cut{x: u(T_x)<u}. No Theorem M in Thm 1; Thm 2 uses Thm M (axis chambers = slice chambers). No ASS needed.
- out/check_dual_bfs.out: Lemma D consequence (-x_k in Delta^+ u {-[P_i]}) for ALL seeds within depth 7 (n=3,
  weights<=3, 54 acyclic quivers, 14370 seeds) and depth 6 (n=4, weights<=2, 624 quivers; 528338 seeds in total, cumulative counts): 0 failures.
- out/cmp_tails7_12.out (36 tails, triangles (1,2,2),(2,2,1), paths 7..12, 3 tail orientations): all YES, agree
  with auto; classes 384..12288; G-survivors 4..15 (<= n); O^+ always a survivor; G-pruning 1.7..177 s vs Perron
  selection 0.03..0.23 s warm (cold +8..12 s = the solver's one-time strict-dominance check in ExactOrder, which
  G-pruning also pays). auto answers these via combinatorial_yes in 0.002 s (no classes used).
- statistics (classes set, 328 YES): #G-survivors == #u-groups + 1 - [V_tr = V] in all 328; O^+ = O^- in 85
  (V_tr = V in 84, V_tr = empty in 1). NO with base in Lambda(B) (validate): Perron + 'notinclass' once -> a
  one-signed class need not exist for NO inputs.
- Running exact_check on tails n<=12 (chain check, up to 1536 classes) and rand6_9.
- exact checks complete: tails n<=12 (18, up to 1536 classes), rand6_9 (48 YES + 7 YES among random), validate
  (268 wild YES). Union: 485 distinct wild YES instances, n=3..12, all satisfy Theorem 1 and Theorem 2 exactly.
  Perron '+' orientation outside the flip class with O_0 in Lambda(B): 2 NO examples
  (1,-2,0,0,-1,0,1,-2,2,-1,0,-1,0,2,1) and (0,0,0,-2,-2,0,-1,0,1,-2,2,-1,0,0,1).
- Writing REPORT.

## REPORT

**Moonshot "select", 2026-11-12.** Code is in `select/code/` and outputs in `select/out/`. Labels: PROVED (complete
proof given here, from the cited results), COMPUTED (script and numbers), CONJECTURED, FALSE.

### Question
The solver tries every class of Λ(B) with G(σ) ≠ ∅. Can the certifying class be selected provably in polynomial
time? Targets: (a) Conjecture U, or a characterisation of the classes with G ≠ ∅; (b) a polynomial selection rule;
(c) an algorithm with proof and tests; (d) the missing lemma, if any.

### Findings
1. **PROVED (modulo Lemma D below): Conjecture U.** Let B be connected and mutation-acyclic of wild type. Then
   exactly one class O⁺ passes the λ₊ test and exactly one class O⁻ passes the λ₋ test. Theorem M is not used.
2. **PROVED (same hypotheses): the Perron rule.** Put z^{O,±} := ker(X_O + ρ^{±1}X_Oᵀ), so that λ_±^O = X_Oᵀ z^{O,±}.
   - The λ₊ test passes at O ⟺ z^{O,+} has no zero entry and all its entries have the same sign.
   - For ANY class O₀, O⁺ is O₀ with every edge joining vertices of opposite signs of z^{O₀,+} reversed.
   - The same holds for O⁻ with z^{O,−}.
   - Selection therefore needs one eigenvector at one class. No iteration and no enumeration of Λ(B) are needed.
3. **PROVED (modulo Lemma D and Theorem M): the classes with G ≠ ∅.** Use the solver's relative normalisation of
   λ±. Put V_tr = {x : z⁺_x z⁻_x < 0}, computed at any class, and order V_tr by r_x = |z^{O⁺,+}_x / z^{O⁺,−}_x|.
   - The classes with G(O) ≠ ∅, which are exactly the certifying classes at a YES input (audit addendum), are
     O⁺ ⊕ cut(J) for the initial segments J of (V_tr, r), with ties kept together. Here ⊕ cut(J) reverses the edges
     between J and its complement.
   - So they form a chain of nested cuts from O⁺ (J = ∅) to O⁻ = O⁺ ⊕ cut(V_tr).
   - There are #(distinct r-values) + 1 of them, minus 1 if V_tr = V. So at most n+1 classes survive G-pruning at a
     YES input.
   - This explains the audit's seed class with G = ∅: it is a seed class relative to a slice that the axis does not
     meet.
4. **PROVED: selection is polynomial (complexity bound below).** It also gives a new rigorous NO rule:
   - if z^{O₀,±} has a zero entry, or the Perron orientation is not in the flip class, or it fails its sign test,
     then B is not mutation-acyclic;
   - this rule does not use Theorem M.
5. **PROVED (modulo Lemma D): a sign-stable seed order exists** (writeup Prop signstable). The existence part of
   Theorem 1 proves it with Lemma D in place of the sketched Lemma tau-shift. So writeup Theorem B and classes
   Thm 5 (⇒) hold modulo Theorem M and Lemma D.
6. **COMPUTED: Theorems 1 and 2 hold exactly on 485 distinct wild YES inputs**, with n = 3..12 and up to 1536 classes
   (exact arithmetic in Q(ρ)).
   - The selection-based decider agrees with the reference on all 617 known inputs of `validate_auto_results.jsonl`,
     and decides both reference timeouts.
   - Details are under Experiments.
7. **COMPUTED: for NO inputs a one-signed class need not exist.** Two examples:
   (1,−2,0,0,−1,0,1,−2,2,−1,0,−1,0,2,1) and (0,0,0,−2,−2,0,−1,0,1,−2,2,−1,0,0,1).
8. Iteration F of the classes report was not analysed. The Perron rule makes it unnecessary, so no claim is made
   about it.

### Proofs
**Setting.** B is connected with n ≥ 3, and mutation equivalent to a connected wild acyclic Q. F = Λ(B)/~ is one
source/sink flip class (classes Thm 1, FN Thm 2.14). Classes O_k ∈ F are indexed by potentials k with
k(x) − k(y) ∈ {0,1} on edges x →_{O₀} y.

**Lemma A (classes Thm 2, audited).** z^{O_k,±}_x = (−ρ^{±1})^{k(x)} z^{O₀,±}_x, up to scalars.

**Lemma B (PROVED, elementary).** At most one O ∈ F has z^{O,+} strictly one-signed. If O_k is such a class, it is
O₀ with the edges between opposite signs of z^{O₀,+} reversed.

*Proof.* If O_k and O_{k′} are both one-signed, then by Lemma A (−1)^{k−k′} is constant. On every edge, k(x) − k(y)
and k′(x) − k′(y) lie in {0,1} and are congruent mod 2, so they are equal. Hence O_k = O_{k′}. The orientation of an
edge x →_{O₀} y in O_k is reversed iff k(x) − k(y) = 1, iff (by Lemma A) z^{O₀,+}_x and z^{O₀,+}_y have opposite
signs. Zeros of z^{O₀} persist in every class. ∎

**Lemma C (frames).** By classes Thm 3(i), each O ∈ F has an isometry L: (Zⁿ, χ_O) → (K₀, χ₀) with L c_O L⁻¹ = Φ
and w_x := L e_x ∈ Δ. Then λ_±^O = κ_± ℓ^± ∘ L. Since λ_±^O = χ_O(z^{O,±}, ·), we get L z^{O,±} = κ_± y^∓.

**Lemma D (PROVED modulo citations; the one input beyond the writeup).**
- *Statement.* Let Σ be a section of the transjective component T, and t a seed of the Q_Σ-pattern (initial seed:
  the simples of A_Σ). Let d be the right χ₀-dual basis of c(t), i.e. χ₀(d_k, c_j) = δ_kj. Then d_k = ε[ℓ_k], where
  ℓ_k are the lifts to A_Σ ∨ Σ[1] of the summands of the cluster-tilting object of t, and ε = ±1 depends only on
  conventions.
- *Proof.* Nakanishi–Zelevinsky give C = G^{−T} [NZ, Thm 1.2]. The g-vector is the index:
  g(X′_M)_i = [ind_T M : T_i] [Fu–Keller, arXiv:0710.3152, Prop 6.2 and Thm 6.3(b), checked in the source]. For
  M ∈ A_Σ ∨ Σ[1], ind = [M] in the basis {[P_i]}. Finally χ₀(P_i, x) = x_i.
- *Not checked against the sources:* the matching of FK's sign conventions with ST's.
- *Numerical checks* (`check_dual.py`, `check_dual_bfs.py`), with x_k = U₀^{−T}g_k:
  - −x_k ∈ Δ⁺ ∪ {−[P_i]} for every seed within depth 7 of all 54 acyclic quivers with n = 3 and weights ≤ 3, and
    within depth 6 of all 624 with n = 4 and weights ≤ 2: 14,370 + 513,968 = 528,338 seeds, 0 failures.
    So ε = −1.
  - It also held on 1,331 random seeds with n ≤ 7.
- The arguments below use only that ε is a global constant.

**Lemma E.** For any section Σ, a frame w of O is ±c(t) for a seed t of the Q_Σ-pattern with B^t = B iff
StOk(X_O, ±(sign vector of w in Γ_Σ)). This follows from ST Thm 1.4, Lemma coxeter(b) and Thm STrep(b), as in the
soundness proof.

**Lemma F.** Suppose T_{≥Σ} contains no E with [E] = ±w_x. Then the sign of w_x in Γ_Σ is sgn(−p(w_x)). This
follows from Prop slice and (H4). Hence sgn λ₊^O = sgn κ₊ · (sign vector of w in Γ_Σ).

**Theorem 1.** Its statement is Findings 1 and 2.

*(⇒) Passing implies one-signed.* Suppose λ₊ passes at O.
- Choose Σ₀ as in Lemma F and put Σ_m = τ^{−m}Σ₀. For every m ≥ 0, Lemmas E and F give gw = c(t_m), with one sign g
  for all m.
- The dual basis d of gw does not depend on m. By Lemma D, d_k = ε[ℓ^{(m)}_k] with ℓ^{(m)}_k ∈ A_{Σ_m} ∨ Σ_m[1].
- Distinct objects of T have distinct classes, and T_{≥Σ_m} decreases to ∅. So for m large no ℓ^{(m)}_k lies in
  T_{≥Σ_m}. They lie in R ∪ T[1], where p < 0 (Lemma perron (b), (e)). Hence εp(d_k) < 0 for all k.
- By Lemma C, z^{O,+}_k ∝ χ₀(d_k, y⁻) = −χ₀(y⁻, Φd_k) = ρ p(d_k). So z^{O,+} is strictly one-signed.

*Existence.* Take any seed with B^t = B, and let T be its cluster-tilting object.
- For m ≥ m₀, every transjective summand Y lies in T_{<Σ_m} and lifts to (τ^{−1}Y)[1], which does not depend on m.
  Regular summands lift to themselves.
- By Lemma D and [BMR], c(T rel Σ_m) is then a fixed frame w of a fixed seed class O ∈ F (Theorem P).
- For m ≥ m₁, Lemma F and Prop seedorder(b) give StOk(X_O, ±sgn λ₊^O). So O passes the λ₊ test.

*Conclusion.* Combine (⇒), existence and Lemma B. The λ₋ case is the same with q, y⁺ and Σ_m = τ^m Σ₀. ∎

**Theorem 2.**

*(a) The summand data are intrinsic.* Let T be the cluster-tilting object of any seed with B^T = B, and take a frame
c(T rel Σ) with Σ deep relative to T (so it belongs to O⁺).
- Lemmas C and D give z⁺_x = κ₊ρε p(ℓ_x) and z⁻_x = κ₋ρ^{−1}ε q(ℓ_x). Spectral makes κ₊κ₋ < 0 (Lemma transport).
- The lifts are ℓ_x = (τ^{−1}T_x)[1] when T_x is transjective (then p, q < 0), and ℓ_x = T_x when it is regular
  (then p < 0 < q).
- Hence V_tr is the set of transjective summands, and r_x = |κ₊/κ₋| u(T_x).
- Lemma A shows that the products z⁺_x z⁻_x are class-independent.

*(⊆) Every class with G ≠ ∅ is in the chain.*
- Take a generic θ ∈ G(O) and put u = u_w(θ). The axis chamber at u is Γ_{Σ_u} (Cor slicechamber, which uses
  Theorem M). So by Lemma E, gw = c(T rel Σ_u) for a seed T.
- By Lemmas C and D, z^{O,+} has the sign of p(ℓ_x), which is + exactly on J = {x : T_x ∈ T_{≥Σ_u}}.
- Lemma A then gives O = O⁺ ⊕ cut(J), as in Lemma B.
- J = {x ∈ V_tr : u(T_x) < u} = {x : r_x < C u}, an initial segment by (a).

*(⊇) Every initial segment occurs.* Given J, pick a generic u realising it. The seed of T relative to Σ_u has class
O⁺ ⊕ cut(J). Its frame satisfies StOk in Γ_{Σ_u} (Prop seedorder(b)), so θ with u_w(θ) = u lies in G. ∎

The cluster-automorphism theorem of Assem–Schiffler–Shramchenko is not needed. Uniqueness comes from Lemma B, and
the intrinsic order on V_tr comes from (a).

**Algorithm SELECT and its complexity.**
1. Compute a chordless cycle basis: BFS fundamental cycles, each replaced by a chordless half while keeping the
   family independent. This takes poly(n) time.
2. Construct O₀ with winding number 1 or 0 on each basis cycle, by the LP of FN Thm 2.16 (checked in the source).
   - If there is none, then Λ(B) = ∅, so the answer is NO.
   - If B is mutation-acyclic, then O₀ ∈ F. Winding numbers are additive on H₁ [FN Obs. 2.13], and the totally
     proper class has these values on every chordless cycle.
3. Spectral data at O₀ as in the solver: characteristic polynomial, ρ, an adjugate row λ± ∈ Z[ρ], and z = X^{−T}λ.
   Then the signs of n elements of Q(ρ).
4. Build O^± by the Perron rule, compute the potential by BFS in O(n²), and run the two sign tests.

Steps 3–4 are polynomially many operations on integers of bit-length poly(n, log β). Signs in Q(ρ) take polynomial
time with the separation bounds of writeup Lemmas liouville and lower. So SELECT is polynomial in the input size.

By contrast, G-pruning makes one spectral computation per class: |F| = 3·2^t for a triangle with a path of length t.

**Prototype `decide_select`.** It runs SELECT, then descents at O⁺ over the grid, and certifies at O⁺ with the
least m such that s²ρ^{2m} lies in the tail of G(O⁺) (Lemmas gset and certexists).
- YES answers are verified (Theorem A).
- NO answers come from Cor Lambda, Theorem 1, R2 (Cor R2), or R1′ (classes Thm 3(ii) with audit gap 1). Each is
  applied at the single class O⁺, which lies in F whenever B is mutation-acyclic.
- The descent is still not polynomial (Prop lowerbound holds at every class). Selection is no longer the
  bottleneck.

### Experiments (all exact unless stated)

**Characterisation tests (`exact_check.py`).** Outputs: `out/exact_{classes,validate,tails,rand6_9}.out`. The test
sets are the classes set (selftest, r4b2, r4b3, tails with t ≤ 6, rand5–7), the validation set, tails with n ≤ 12,
and random inputs with n = 6..9. On 485 distinct wild YES inputs:
- the λ± passing classes are unique and equal the Perron output;
- {G ≠ ∅} equals the predicted chain;
- O⁻ = O⁺ ⊕ cut(V_tr);
- 0 failures.

On the classes set the count #groups + 1 − [V_tr = V] was also checked directly (328 of 328).

On the classes set (328 YES):
- O⁺ = O⁻ in 85 inputs (V_tr = V in 84, V_tr = ∅ in 1);
- the number of regular summands is 0 / 1 / 2 / 3 / 4 / 5 in 84 / 172 / 36 / 23 / 11 / 2 inputs.

A float pre-run (`perron_test.py`) gave the same picture.

**Tails** (`compare_auto.py tails7_12`, `out/cmp_tails7_12.out`). Triangles (1,2,2) and (2,2,1) with pendant paths
of length 7–12, in 3 orientations each (36 inputs).

| path length t | n | classes | G-survivors | G-pruning time (s) | Perron selection, warm (s) |
|---|---|---|---|---|---|
| 7 | 10 | 384 | 4–10 | 1.7 | 0.03 |
| 9 | 12 | 1536 | 4–12 | 11 | 0.06 |
| 11 | 14 | 6144 | 4–14 | 71 | 0.12 |
| 12 | 15 | 12288 | 4–15 | 175 | 0.2 |

- "Warm" means after the one-time strict-dominance check in ExactOrder, which takes 8–12 s at n = 15 and which
  G-pruning also pays.
- O⁺ was always among the survivors, and all 36 decisions are YES.
- The solver's 'auto' mode answers these inputs through `combinatorial_yes` in 0.002 s, without using the classes.

**Random inputs** (`rand6_9`, 96 inputs: 48 YES built by mutation, 48 random). `decide_select` agreed with 'auto'
on all of them, including the NO answers from Perron failure and from R1′.

**Validation set** (`out/cmp_validate.out`).
- 617 of 617 inputs agree with the reference.
- NO reasons: vortex 78, subquiver 56, spectral 'none' 34, unit type 29, **Perron failure 41** (29 at +, 12 at −),
  R1′ 18, R2 1, Λ empty 1.
- 'auto' settles 54 NO inputs by exhausting every class. Selection settles 35 of them by the Perron rule and the
  other 19 by R1′/R2 at O⁺. Total time 0.13 s against 1.45 s.
- Every one of the 268 wild YES inputs has at most n+1 G-survivors.

**Hard rank-5 cases** (`out/cases_r5_select.out`, 20 inputs). All agree with 'auto'. The two formerly hard NO inputs,
(2,0,0,1,1,−1,−2,−2,1,0) and (−2,1,0,−1,1,2,−1,2,1,1), are rejected by the Perron rule (at − and at + respectively)
in under 0.01 s, with no descent.

**Lemma D:** `out/check_dual*.out` (numbers above).

### What is needed next
1. **A proof of Lemma D in the writeup's own conventions** (fixing ε = −1), for example from ST §9 or from c-vectors
   of support τ-tilting pairs. This is the only input that is not already in the writeup. It also replaces the
   sketched Lemma tau-shift.
2. **Implement the FN LP** for O₀. The prototype uses DFS insertion on the basis cycles, which is fast in practice
   but not polynomial in the worst case.
3. **Solver integration** (not done, per the rules): replace step (4) G-pruning by SELECT plus the Perron NO rule,
   and keep R1′/R2 at O⁺.
4. **The descent at O⁺ is the remaining non-polynomial step.** Accelerated descent (descent moonshot) is the natural
   next target.
5. **Open:** an elementary proof of "passing ⇒ one-signed" without cluster categories, and a description of when the
   Perron orientation leaves F for NO inputs.
