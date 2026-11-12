# audit2 NOTES (independent audit of select/REPORT.md)

## Journal
- 2026-11-12: created audit2/, reading REPORT.md, NOTES.md, writeup §§2,5,7.
- Read REPORT, select NOTES, writeup §2,§5,§7, audit/AUDIT.md, classes Thm 1-3. Initial analysis: (=>) of Thm 1 needs only
  WEAK Lemma D (eps*d_k is the class of SOME indecomposable of A_Sigma v Sigma[1]); existence needs STRONG form
  (lifts of the CTO of t, with a seed<->CTO bijection compatible with exchange matrices for all Sigma).
- Next: fetch FK 0710.3152, NZ 1101.3736, ST 1203.0277 into scratch dirs; check conventions.
- 2026-11-12 (resumed, agent 2): re-read REPORT, select NOTES, writeup §§2,4,5,7, classes REPORT, audit AUDIT.
  Plan: (1) read select code (select_lib, decide_select, check_dual*); (2) papers in tools/papers?; (3) analyse
  Lemma D conventions by direct derivation (Hubery-Krause/ST/IT c-vectors vs. g-vectors, ε); (4) independent scripts.
- Analysis so far (agent 2):
  * (=>) of Thm 1 needs only WEAK Lemma D with eps constant in k for ONE deep m (not even global in Sigma).
  * Lemma C, F, E, B, A re-derived: correct. T_x^{-1} z = D_x(-t) z exactly (row x of X+tX^T), so solver
    normalisation gives z'^{+-} = mu_{+-} D z with mu_+ mu_- > 0: products z+_x z-_x class-independent in sign.
  * Existence: Q_{Sigma_m}-pattern = Q_0-pattern re-rooted at r_m = (mu_1..mu_n)^m r_0 (sink sequence <-> APR
    tilts, root <-> Sigma_m[1]); B^t root-independent, so BMR not needed. Strong Lemma D needed; cross-root
    compatibility by uniqueness of mutation-compatible seed<->CTO bijections. Re-rooting automorphism turns the
    stabilisation Phi^{-m} C^{t;r_m} = const into Lemma tau-shift => Prop signstable follows verbatim.
  * Lemma D proof as written: "ind = [M] in basis [P_i]" literally gives eps=+1; numerics give eps=-1. A2 check
    (b12=1): mu_1 gives g_1=(-1,1), U0^{-T}g_1 = -[S_1], so eps=+1 impossible (S_1[1] not in domain). Convention
    gap, fixable: eps=-1 forced by mutation at a source (d'_1 = -[P_1]+[rad P_1] = -[S_1]).
  * GF(2) chordless basis -> rational basis of H_1 -> winding numbers determined (Z torsion-free). OK.
- Next: check M.finite_search cap, M.descent kinds; write independent scripts in code/.
- FK source fetched (scratch). Findings: FK §5 Thm: principal-coefficient algebras with acyclic B0 have NO Frobenius
  realization; the relevant results are §6 (triangulated, principal gluing): Prop 6.2 g_T(X'_M)=ind_T(M),
  Thm 6.3(a,b); C_{Q_B} admits a principal gluing (FK last subsection). FK: B(T) from quiver of add T, b_ij =
  #(i->j)-#(j->i), X'_{T_i}=x_i. For T=kQ in C_Q the quiver of add T is Q^op, so B(T)=B^0 needs T=kQ0^op in
  C_{Q0^op}. Then g = U0[M], d = U0^{-T} g = -Phi^{-1}[M] = -[tau^{-1} D M], Psi=tau^{-1}D maps
  mod kQ^op v kQ^op[1] onto mod kQ v kQ[1], T -> H[1]. So eps=-1 DERIVED; REPORT's literal "ind=[M] in basis
  [P_i]" (T=Sigma) is the op-convention and would give eps=+1 (refuted by A2). Strong form holds with CC bijection.
- FN Thm 2.16 hypothesis: cycles span H_1(G;Z). GF(2) chordless basis may have odd det != +-1. Fix: rational
  solve for targets on a fundamental (Z-)basis. To test: find such a basis.
- a1_lemmaD (exact): n=3..8, 150 seeds each x 13 roots: weak form 11700/11700 ok (eps=+1 fails on ~all);
  strong cross-root transitions 10800/10800 ok; stabilisation of Phi^{-m}C^{t;r_m} (both sides) in all wild cases
  (n=3 non-stabilised cases are exactly the non-wild B0: a1b).
- a2_thm12 running (n=3..5 done: all checks true on 83+92+107 wild YES instances).
- a3: chordless GF(2) basis unimodular on 400/400 random graphs so far (gap theoretical only).
- FK §6.6 (acyclic, principal coeffs): C_Q, T = kQ with RIGHT modules (P_i right projectives of kQ~). Right kQ-mod =
  rep(Q^op): confirms the op/duality step; Lemma D strong form holds with eps=-1 (derivation in AUDIT).
- a5: Finding 7 confirmed independently (both NO examples: Lambda(B)=F (8, 11 classes, brute force), no class
  with z+ one-signed, exactly one with z- one-signed). Schur-Cohn strict-dominance test in the solver: coefficient
  bits double per step (975 bits n=8, 110234 bits n=14): exponential; not needed by SELECT (fix).
- a4 decide_select YES stress: n=6,8,10: 133+93+59 YES, 0 NO; select's O+/O- = stable frames (exact) in all.
- a2 n=6,7: all checks true (109, 111 wild); a few numerical failures (60 digits) at huge entries -> rerun hi-prec.
- a2b: 4 numerical failures (60 digits, huge entries) rerun at 300 digits: all checks true. a2 total: 616 wild
  YES instances n=3..8, every check true (uniqueness, Perron rule from 2 classes, stable frames = O+/O-,
  V_tr via lifts, r ~ u, chain = {G != 0}, count, O- = O+ (+) cut(V_tr)).
- a4 NO-side: 200 random inputs (n=5: 120, n=6: 80): decide_select agrees with M.decide on all (154 NO, 46 YES);
  Perron-rule NOs: 49 (incl. 7 notinclass).
- Running: a2c (trees, ties), a4 yes n=12. Then write AUDIT.
- a2c trees: n=6 63 wild (41 with u-ties) + 2 qr failures rerun at 200 digits (pass); n=8 partial 17 wild (15 ties),
  stopped. a4 yes n=12: 40/40 YES, O+- match. Totals: 325 YES / 0 NO for decide_select; 616+80 wild for a2.
- Writing AUDIT (below).

## AUDIT

**Scope.** This audits `select/REPORT.md` against writeup §§2, 4, 5 and 7, `classes/REPORT.md` and `audit/AUDIT.md`.
- Taken as given: Theorem M, prop:anyclass, lem:gset, (H1)–(H5), and correctly cited literature.
- I read every PROVED step line by line.
- I fetched the Fu–Keller source (arXiv:0710.3152) to settle the conventions behind Lemma D.
- The independent scripts are in `audit2/code/` (`alib2.py` does not import the select code or the solver) and their outputs are in `audit2/out/`.

### Verdict table

| # | Claim | Verdict |
|---|---|---|
| 1 | Thm 1 (⇒): λ₊ passes ⇒ z^{O,+} strictly one-signed | **CORRECT** modulo Lemma D. Only the weak form is needed, with ε constant in k at one deep Σ. |
| 1 | Thm 1 existence (some class passes λ₊, and λ₋) | **CORRECT WITH MINOR GAPS.** The change of root between cluster patterns is not stated; [BMR] is not needed. |
| 1 | Uniqueness and Perron rule (Lemmas A, B) | **CORRECT** |
| 2 | Thm 2: {G ≠ ∅} = chain O⁺ ⊕ cut(J), with #groups + 1 − [V_tr = V] ≤ n+1 classes | **CORRECT WITH MINOR GAPS**, modulo Thm M and the strong form of Lemma D. In (⊆), part (a) must be applied to the seed's own cluster-tilting object. |
| 3 | Lemma D statement, with ε one global constant | **TRUE, ε = −1 for every Σ, t, k.** Proof below, from FK §6 and NZ. |
| 3 | Lemma D proof as written | **CORRECT WITH MINOR GAPS.** FK work with right modules (the Q^op convention). Read literally, the written step gives ε = +1, which the A₂ example refutes. |
| 4 | Lemmas C, E, F | **CORRECT** |
| 4 | "SELECT is polynomial" | **CORRECT WITH MINOR GAPS.** (a) FN Thm 2.16 needs cycles that span H₁(G;ℤ), but the chordless basis is only a GF(2)-basis. (b) Step 3 "as in the solver" includes a Schur–Cohn test whose bit-length grows exponentially; SELECT does not need it. |
| 4 | New NO rules (zero entry / Perron orientation not in F / sign test fails) | **CORRECT** modulo Lemma D. Theorem M is not used. |
| 4 | `decide_select` never answers NO on a YES input | **CORRECT** modulo Lemma D, Thm M (through R1′) and (H5). No wrong NO in 325 new YES inputs. |
| 5 | Prop signstable follows, hence Thm B modulo Thm M and Lemma D | **CORRECT WITH MINOR GAPS.** The transfer to the Q₀-pattern is missing. The argument actually proves Lemma tau-shift. |
| 6–7 | Computations; Finding 7 (NO inputs with no one-signed class) | **Reproduced independently** |

### Details

**Lemma D: conventions and a complete proof (ε = −1).**
- *FK's setting.* FK show that principal-coefficient algebras with acyclic B₀ have *no* Frobenius 2-CY realisation (their §5, final theorem). The relevant results are therefore those of §6, the triangulated realisations: Prop 6.2 gives g_T(X′_M) = ind_T(M), and Thm 6.3(a,b) gives the bijections onto cluster variables and onto g-vectors. FK §6.6 shows that this applies to acyclic B, using the quiver Q̃ with an extra arrow r+i → i at each vertex i.
- *FK's conventions.* FK put B(T) = (#arrows i→j − #arrows j→i) in the quiver of add T, with X′_{T_i} = x_i. In §6.6 they take T = kQ *as right modules*. Right kQ-modules are representations of Q^op.
- *Translation to ST's conventions.* With H′ = kQ^op, H = kQ and U the Euler matrix of Q (b_ij > 0 means i→j), FK give a mutation-compatible bijection t ↦ M_t between seeds and reachable cluster-tilting objects of C_{H′}, with M_{t₀} = H′. They also give g_k(t) = ind_{H′}(M_{t,k}).
  - Lift M_{t,k} to the fundamental domain mod H′ ∨ H′[1]. Then ind is the coordinate vector of the class in the basis [P′_i] = U⁻¹e_i, because the Euler matrix of Q^op is Uᵀ. So g_k = U[M_{t,k}].
  - NZ (C = G^{−T}) gives d_k = U^{−T}g_k = U^{−T}U[M_{t,k}] = −Φ⁻¹[M_{t,k}] = −[τ⁻¹DM_{t,k}]. Here D: mod H′ → mod H is k-duality, which preserves dimension vectors.
- *The bijection.* Ψ = τ⁻¹D is an anti-equivalence C_{H′} → C_H. It maps mod H′ ∨ H′[1] onto mod H ∨ H[1] and sends H′ to ⊕P_i[1]. Anti-equivalences preserve cluster-tilting objects and mutation. So T_t := Ψ(M_t) is the cluster-tilting object that the Caldero–Chapoton/BMRRT bijection, rooted at H[1], attaches to t.
- **Conclusion.** d_k = −[lift of T_{t,k} to mod H ∨ H[1]], with ε = −1 globally. Transport by Prop slice to A_Σ ∨ Σ[1], rooted at Σ[1].
- *Where the REPORT goes wrong.* It applies "ind = [M] in the basis {[P_i]}" directly to M ∈ A_Σ ∨ Σ[1]. That gives d = +[M], which is FK's statement for the pattern of −B.
- *A one-line check that fixes ε without conventions.* Mutate once at the source 1. The dual-basis rule (D_{t′} = D_t Eᵀ, from the c-vector rule) gives d′₁ = −[P₁] + [rad P₁] = −[S₁].
  - ε = +1 would need S₁[1] in the domain, which is impossible.
  - ε = −1 gives ℓ = S₁ = I₁.
  - Example, A₂ with b₁₂ = 1: g₁ = (−1, 1), U^{−T}g₁ = (−1, 0).
- *Exact tests* (`a1_lemmaD.py`, n = 3..8, 900 random seeds, each seen from 13 roots r_m; 11,700 pairs).
  - The weak form held in all 11,700 pairs. The ε = +1 version held in only 151.
  - The strong form was checked across roots: when Σ_m → Σ_{m+1}, either d_k is unchanged, or −d_k = [x] with x ∈ Σ_m and d_k ↦ −Φ⁻¹d_k. This held in all 10,800 transitions.

**Theorem 1.**
- *(⇒).* I re-derived Lemma C: (X + ρXᵀ)z = 0, Lz = κ₊y⁻, and z_k = gκ₊ρ·p(d_k). I checked Lemma F in all four cases and Lemma E exactly as in Thm A.
  - Simplification: the dual basis d depends only on w, so one m suffices, chosen after d is known.
  - Hence (⇒) needs only the weak Lemma D: d_k = ε[some indecomposable of A_Σ ∨ Σ[1]], with ε the same for all k.
- *Existence.* "c(T rel Σ_m)" silently uses three facts.
  - (i) The Q_{Σ_m}-pattern is the Q₀-pattern re-rooted at r_m := (μ₁⋯μ_n)^m r₀. Here μ_n is applied first: these are sink mutations, that is APR tilts P_j ↦ τ⁻¹P_j. They give B^{r_m} = B⁰ and r_m ↔ Σ_m[1].
  - (ii) B^t does not depend on the root, so B^t = B in every pattern and [BMR] is not needed.
  - (iii) The bijection rooted at r_m ↔ Σ_m[1] equals the one rooted at r₀, because two labelled, mutation-compatible bijections that agree at one seed agree everywhere.
  - With (i)–(iii), strong Lemma D gives the constant frame. Exact test: in all 616 wild instances, W_m := Φ^{−m}C^{t;r_m} stabilises and its seed class is the unique λ₊-passing class. The source-side frame Φ^m C^{t;r′_m} gives the unique λ₋-passing class.
- *Lemma B.* The parity argument is correct, and zeros of z persist between classes.
- *Minor.* "Theorem M is not used" is true, but prop:anyclass is stated with Q₁ = Q_{Σ_{u₁}}, which is defined through Cor slicechamber. Any acyclic quiver in the class can be used instead.

**Theorem 2.**
- *(a)* is correct. The signs of z⁺_x z⁻_x do not depend on the class:
  - row x of X + tXᵀ gives T_x⁻¹z = D_x(−t)z exactly;
  - so the solver-normalised vectors change by μ_±D with μ₊μ₋ > 0;
  - and r_x = |κ₊/κ₋|·u(T_x) is checked numerically (`r_prop_u`).
- *(⊆).* The seed found at u has its own cluster-tilting object T′, a different one for each class. Apply (a) to T′. Then J = {x ∈ V_tr : r_x < C_{T′}u}. The constant C_{T′} depends on T′, but J is still an initial segment of the intrinsic order r, with ties on the same side because u is generic.
- *(⊇)* needs strong Lemma D and (i)–(iii).
- *Count.* For connected B, cut(J) = cut(J′) iff J′ ∈ {J, V∖J}, which gives the stated formula.

**SELECT.**
- *(a) Choosing O₀.* GF(2)-independence of the chosen half does not control the ℤ-index, since det(family with h₁) + det(family with h₂) = det(old family). FN Thm 2.16 assumes the cycles span H₁(G;ℤ): its lemma that the LP respects all distances needs every cycle sum to lie in nℤ.
  - The prototype's exhaustive DFS insertion is still correct: inserting a vertex never reorders the vertices already placed. Its output lies in Λ(B) at YES inputs, because a homomorphism H₁ → ℤ that vanishes on a full-rank sublattice is zero.
  - All 1,900 random chordless bases I tested were unimodular (`a3`), so this gap only affects the proof.
- *(b) Schur–Cohn.* The solver's `strictly_dominant` computes a ← a_d·a_{i+1} − a₀·a_{d−1−i} in ℤ[ρ]/(h) with no division, so the bit-length doubles at each step. Measured on triangle-plus-tail quivers: 6 → 975 bits at n = 8, and 110,234 bits at n = 14 (`a5`). This matches the REPORT's "8–12 s at n = 15".
  - SELECT does not need this test. At YES inputs (H5) supplies strict dominance; NO answers rest only on Theorem 1; YES answers are certified.
  - Sturm isolation, the adjugate rows and signs in Q(ρ) are polynomial.

**`decide_select`.** I walked through every NO exit:
- the solver's filters, which are rigorous;
- Λ empty, found by the exhaustive DFS;
- type 'none': excluded at a YES input by (H5), since O₀ ∈ F;
- type 'unit': FST together with `finite_search`, which has no cap;
- Perron failure: Theorem 1;
- R2 at O⁺: Cor R2;
- R1′: classes Thm 3(ii) with audit gap 1, which uses Thm M.

A failure of `certify_tail` raises an exception and hitting a cap gives UNDECIDED; neither is a NO.

**Prop signstable.** The existence argument on the λ₋ side gives W′ = Φ^m C^{t;r′_m}, constant for m ≥ m₀.
- The label-preserving tree automorphism r₀ ↦ r′_m (B^{r′_m} = B⁰) gives seeds t*_m of the Q₀-pattern with B^{t*_m} = B and C_{t*_m} = Φ^{−m}W′.
- This is exactly Lemma tau-shift, with t′ = t*_{m₀}. The writeup's proof of Prop signstable then applies verbatim.
- Hence Theorem B, its corollary (NO answers), and classes Thm 5 (⇒) hold modulo Theorem M and Lemma D.

**Independent tests** (all passed):

| Script | What | Result |
|---|---|---|
| a1_lemmaD | Lemma D: weak form, strong form across roots, stabilisation (exact) | 11,700 + 10,800 checks, 0 failures; every wild instance stabilises |
| a2_thm12 (+a2b, a2c) | Thm 1 uniqueness, Perron rule from 2 classes, stable frames = O^±, V_tr via lifts, r ∝ u, chain = {G ≠ ∅}, count, O⁻ = O⁺ ⊕ cut(V_tr) | 616 random + 80 tree-shaped wild YES inputs (n = 3..8; 56 of the trees have tied u-values), 0 failures |
| a4 yes | `decide_select` on YES inputs, n = 6, 8, 10, 12; O^± compared exactly with stable frames | 325 YES, 0 NO, all match |
| a4 no | `decide_select` against `M.decide`, random n = 5, 6 | 200/200 agree (154 NO, 49 of them by the Perron rule) |
| a5 | Finding 7: both examples have Λ(B) = F (8 and 11 classes); no class has z⁺ one-signed | confirmed |

### Fixes
1. **Lemma D.**
   - Replace the proof by the derivation above: FK §6 Prop 6.2 and Thm 6.3(a,b), with §6.6 in right modules; Ψ = τ⁻¹D; NZ; ε = −1.
   - State that the bijection is rooted at Σ[1].
   - Cite §6, not the Frobenius §5, which excludes acyclic principal coefficients.
2. **Existence and Thm 2 (⊇).** Add (i)–(iii) and drop [BMR].
3. **(⇒).** Note that one deep m and the weak form of Lemma D suffice.
4. **Thm 2 (⊆).** Apply (a) to the cluster-tilting object T′ of the seed obtained at u.
5. **SELECT step 2.** Solve rationally for the winding targets on fundamental (ℤ-basis) cycles; if they are not integers, Λ(B) = ∅. Then run the FN LP on that basis.
6. **SELECT step 3.** Omit strict dominance, or use a fraction-free (Bareiss-normalised) Schur–Cohn test.
7. **Prop signstable.** Add the re-rooting paragraph above. This upgrades Lemma tau-shift to "proved modulo Lemma D".
8. **"Theorem M is not used".** Take Q₁ = Q₀ in prop:anyclass.
