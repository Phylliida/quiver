# BBH journal

## Goal
Formalize Beineke–Brüstle–Hille (math/0612213, Algebr. Represent. Theory 14 (2011)) for skew `B : Mat 3`:
1. Markov constant C = a²+b²+c²−abc invariant under cyclic-preserving mutation; weight-change rule (c ↦ ab − c).
2. Thm 1.2 (1)⇔(2): mutation-cyclic iff cyclic with all weights ≥ 2 and C ≤ 4 (both directions).
3. Other main results: Thm 1.1/1.2 list forms (C=0 orbit of (3,3,3), C=4 orbit of (2,x,x)), Lemma 2.1, Lemma 3.3,
   Lemma 5.2, Cor 1.3 (2) (only finite cyclic orbit is (2,2,2)), Thm 1.2(5) unique minimal representative.
Lean dir `lean/QuiverMutation/BBH/`. Standard axioms only.

## Current state
- 2026-12-07: DONE. 9 files in lean/QuiverMutation/BBH/ (2674 lines), `lake build QuiverMutation.BBH.CheckAxioms`
  succeeds (builds all), 35 headline theorems all [propext, Classical.choice, Quot.sound]. No sorry/axiom.
- Covered: Thm 1.1 (1)<->(2)<->(3)<->(4); Thm 1.2 (1)<->(2)<->(3)<->(4)<->(5) (+ any skew B : Mat 3);
  Cor 1.3 (1),(2); Lemma 2.1 a-f; Lemma 3.1 (triples + quiver mutation rule); Lemma 3.2 (Coxeter charpoly,
  eigenvalue dichotomy); Lemma 3.3 a,b; Lemma 5.2 a,b,c; Cor 5.3; C=4 has infinitely many orbits;
  §2 bridge (cluster-acyclic <-> orbit has nonpositive entry); Appendix computation C(t+rs,s,r)=r²+s²+t²+rst.
- NOT done: §4 (Lemma 4.1, Thm 4.2: real geometry of V(C), components, singularities); Thm 5.1 (real
  fundamental domain / orbit closures over ℝ; only its integral case = exists_inF_of_inST + inF_unique);
  Appendix Hochschild-cohomology theorem (only the Markov computation).
- Reading choices: Thm 1.2(5) uses F of §5 (z' >= 2). Literal reading without z'>=2 differs on
  cluster-acyclic triples: Γ̄(5,5,25) contains both (0,-5,-5) and (5,-5,-25), each sorted with y'z'-x'>=x'.
- Erratum: §1 identity m+(x, m-(x,y)) = y is false in general ((x,y)=(10,3): m+ ≈ 37.46, m- gives 3);
  holds iff 2y >= x·m-(x,y). Not used by any theorem.

## Plan
Math (all elementary, Vieta):
- `cycQ x y z := !![0,x,-z; -x,0,y; z,-y,0]` (x arrows 0->1, y arrows 1->2, z arrows 2->0; paper's 1->2->3->1).
  Every skew Mat 3 equals `cycQ (B 0 1) (B 1 2) (B 2 0)`. `SignedTri a b c B := B = cycQ a b c ∨ B = cycQ (-a)(-b)(-c)`.
- Mutation rule (no relabel needed): SignedTri a b c B, a,c>0 => SignedTri a (ac-b) c (mutate 0 B);
  vertex 1 changes c -> ab-c (needs a,b>0); vertex 2 changes a -> bc-a (needs b,c>0). Orientation flips.
- `isAcyclic_cycQ_iff`: IsAcyclic (cycQ a b c) <-> ¬(all >0 ∨ all <0)  (brute force over sign patterns / perms).
- Key identity: (z-2)(xy-z-2) = (x-y)^2 + 4 - C(x,y,z). Hence S := {x,y,z>=2, C<=4} closed under z->xy-z.
  => (<=) of Thm 1.2: S-triangle never acyclic.
- Identity (x-2)(yz-x-2) = (y-z)^2+4-C: if x = max, y,z>=2, yz>=2x then C<=4 (Lemma 3.3).
  => descent (=>): a = max weight; min<=1 => bc-a<=0 (acyclic); C>4 => 0<bc-a<a or <=0; induct on a+b+c.
  WLOG a max via rotation relabel (relabel rot (cycQ a b c) = cycQ b c a).
- Γ̄-orbit on ℤ³: ReflTransGen of generators mu1,mu2,mu3 (paper §2) + swaps (12),(23). Symmetric.
  Lemma 3.1 (C invariant), S invariant. F := x>=y>=z>=2 ∧ yz-x>=x (paper §5). F ⊆ S.
- Lemma 5.2: F_ℤ => C=4 (iff z=2, then x=y) or C=0 (iff (3,3,3)) or C<0. Proof: C <= y²(2-z)+z² <= z²(3-z).
- Uniqueness of F-rep (Thm 1.2(5)): in S at most one mu strictly decreases (no M3: two decreases => z²<4).
  Greedy descent relation is deterministic; terminal reached is invariant (up to perm) under generators.
- Thm 1.2(3): C<0 or (C=0 ∧ orbit(3,3,3)) or (C=4 ∧ orbit(2,u,u)).  Thm 1.1(3): list for min<2, C<=4.
- Lemma 2.1 (a,c,d,e,f); f via (5,4,3): along a reduced word sum strictly increases.
- Cor 1.3(2): only finite cyclic orbit is (2,2,2) (mutating min strictly increases max otherwise).
- (4): m± with Real.sqrt: C-4 = (z-m+)(z-m-).
- Optional: Cor 1.3(1), Cor 5.3 (finitely many orbits for C≠4), infinitely many orbits at C=4.
Files: BBH/Basic.lean (cycQ, mutation rules, acyclic iff), BBH/Classify.lean (Thm 1.1/1.2 (1)(2)(3), skew B),
  BBH/Orbit.lean (Γ̄, Lemmas 2.1/3.1/3.3/5.2, Thm 1.2(3)(5), Cor 1.3(2)), BBH/Roots.lean (m±), BBH/CheckAxioms.lean.

## Log
- 2026-12-07 start.
- Basic.lean built (fix: simp only [neg_neg] before pos rewrites; `first | (exfalso; apply h; omega)`).
- Classify.lean built (Thm 1.2/1.1 main equivalences).
- Orbit.lean built. Notes: omega fails on goals with Prod/True leftovers; use ext+linarith.
- Theorems.lean built.
- Roots.lean built; CheckAxioms OK.
- Extra.lean built (brute-force interval_cases on 3 vars timed out; replaced by entry_bound lemmas on 2 vars).
- Finite.lean built (needed (t := ...) explicit for lemmas stated with t.1*t.2.1*t.2.2: unifier whnf timeout).
- Coxeter.lean built (coxeterPhi noncomputable because of ⁻¹; C_sub named args a b).
- 2026-12-07 final: CheckAxioms (35 thms) OK; Classify +bbh_appendix_markov; report sent.

---------------------------------------------------------------------------------------------------------
# BBH2 (queue item, started 2026-12-07)

## Goal
§4 (Lemma 4.1, Thm 4.2: real geometry of V(C)), Thm 5.1 over ℝ, appendix main theorem (or its computable
part + precise statement of what Mathlib lacks), erratum m₊(10, m₋(10,3)) ≠ 3 as a Lean theorem.
New files only in lean/QuiverMutation/BBH/.

## Analysis (before coding)
- Thm 4.2 d) 3rd sentence ("all orbits in a non-compact component have a sequence → ∞") and e) ("all finite
  orbits lie in compact components or the singular part") are FALSE: p=(3,0,0) ∈ V(9): Γ̄-orbit = perms of
  (±3,0,0) (finite), ∇f(p) = (6,0,0) ≠ 0 (smooth), and the curve s ↦ (3, s, λs), λ=(3+√5)/2, s ≥ 0, lies in V(9)
  and is unbounded, so p's component is non-compact. (Paper's own Cor 1.3(1) lists (x,0,0) as finite orbits.)
  Same at C=4: (2,1,1), (2,0,0) are smooth points with finite orbits.
- Thm 5.1 a) uniqueness is FALSE for real C=4 triples with irrational log-ratio: on V(4)∩[2,∞)³,
  (2cosh a, 2cosh b, 2cosh(a+b)); μ acts by Euclid moves on the lattice ℤa+ℤb. Start a=1, b=√2−1:
  bases (r_n, r_{n+1}), r_n=(√2−1)^n, give orbit points → (2,2,2); triples (2cosh(r_n+k r_{n+1}),
  2cosh r_{n+1}, 2cosh(r_n+(k+1)r_{n+1})) with r_n + k r_{n+1} → 1 give → (2cosh1, 2, 2cosh1).
  So (2,2,2) and (2cosh1, 2cosh1, 2) are two F-points in the closure of one orbit.
- Lemma 4.1 c) "each orbit is unbounded" is meant for C < z² (true for every (x,y) ≠ 0); at C = z² the origin
  has orbit {0}.
- Lemma 4.1 b) fundamental domain {y ≤ 2x, y ≤ 0}∖0 for z = 2 on {x ≠ y}: true in the closed-domain sense
  (every orbit meets D; orbit ∩ interior(D) ≤ 1 point); orbit meets D in y ∈ [−2d,0] on line x−y=d>0.
- Real descent: termination needs quantitative bounds (C<4: non-terminal step at sorted (x,y,z) has
  z−2 ≤ δ/2 and (y²−4)(z²−4) = δ²+4(4−C); C>4: decrease ≥ (C−4)/(x−2)).
  Uniqueness over ℝ without termination: Γ-orbit of an (M1)-point t of S lies in {u | DStep* u t} (tree).
- Ellipse argument (entries in (0,2) ⇒ orbit hits a non-positive entry): R = μ₂μ₁ = [[−1,z],[−z,z²−1]],
  det(I−R) = 4−z² > 0, Σ_{k<n} R^k v bounded, but x_k+y_k ≥ √(C−z²) if all in the open quadrant.
- Appendix: Happel's formula dim HH¹(KQ) = d − n + Σ ν(α) needs Hochschild cohomology (absent in Mathlib);
  formalize the path-count computation Σ_α ν(α) = r²+s²+t²+rst.

## Current state (BBH2)
- 2026-12-07: DONE. 21 new files (5487 lines) in lean/QuiverMutation/BBH/; `lake build
  QuiverMutation.BBH.CheckAxioms2` OK; 35 headline thms -> [propext, Classical.choice, Quot.sound]; no sorry.
- Proved: Lemma 4.1 a (ellipse normal form, bounded, empty iff C<z², density for θ/π irrational, no open
  set meeting orbits ≤ once), b (lines, trivial action at C=4, swap, translation, fundamental domain z=2),
  c (hyperbola normal form, lines at C=z², two components in quadrants for z>2,C<z², unbounded orbits for
  p≠0, strict fundamental domain z>2,C<z²); Thm 4.2 a (critical points, implicit-function charts, isolated
  0∈V(0), cone points with det Hess = −32 indefinite), b, c (whole table), d(1,2); Thm 5.1 b; Thm 5.1 a in
  corrected form (existence in closure for all real cluster-cyclic; uniqueness + in orbit for C<4 or integral);
  real Thm 1.2 (real_clusterCyclic_iff); erratum; appendix computational side.
- Disproved: Thm 4.2 d(3), e ((3,0,0) ∈ V(9)); Thm 5.1 a uniqueness (C=4, t0=(2cosh1,2cosh(√2−1),2cosh√2)).
- Readings: "generic" = arccos(z/2)/π irrational; "fundamental domain" = every orbit meets D (closed) and
  interior at most once (4.1b) / exactly once (4.1c, 5.1b strict); 4.1c quadrant claim for z>2 (z<−2 is the
  mirror image); 4.1c f.d. for C<z² (the case of the sentence); "smooth manifold" = regular point + chart.
- Not formalizable: appendix identification with dim HH¹ (no Hochschild cohomology / Happel formula /
  cluster-tilted algebras in Mathlib).

## Plan (priority order)
1 Erratum. 2 Thm 4.2 a (critical points, isolated 0 ∈ V(0), Morse/cone data at the 4 points).
3 Disproof of Thm 4.2 d(3), e. 4 Thm 4.2 d(1,2): compact components ⊆ [−2,2]³ (unbounded slice paths), C=0.
5 Disproof of Thm 5.1 a (C=4). 6 Real Thm 5.1 positive parts (C<4 fundamental domain; integral case).
7 Lemma 4.1 b, c, a. 8 Thm 4.2 b. 9 Thm 4.2 c (component counts). 10 Appendix computation.

## Log (BBH2)
- Erratum.lean (bbh_erratum), RealBasic.lean (R3, fM, VC, rmu, RGen, ROrbit), Singular.lean (gradM_eq_zero_iff, origin_isolated_VC0, chart_of_regular via implicitToOpenPartialHomeomorph, bbh_thm_4_2a_smooth, bbh_thm_4_2a_cone) BUILD.
- Components.lean BUILDS: exists_unbounded_path, bbh_thm_4_2d_compact, bbh_thm_4_2d_zero, three_zero_zero, bbh_thm_4_2d_false, bbh_thm_4_2e_false (VCs C = VC C \ singSet).
- RealOrbit.lean BUILDS (InSR, InFR, RClusterCyclic, rup_of_down, RDStep, orbit_sub_descent = tree lemma). Thm51False.lean BUILDS: bbh_thm_5_1a_false, two_F_points_in_closure (t0C4 = PP 1 (√2−1)).
- RealCyclic.lean BUILDS: not_clusterCyclic_of_small (ellipse/telescoping), exists_small_of_gt_four, real_clusterCyclic_iff (real Thm 1.2).
- Thm51.lean BUILDS: inFR_unique, nonterm_bound (stepC = 8ε/(X²(X+2))), descent_counted (with word ractW), exists_rm1_of_lt_four, muOrbit_sub_descent, bbh_thm_5_1b (X51, Fo, S3Fo). Next: Thm51Closure (C<4 discreteness via counted descent; integral closure; C=4 existence via Bolzano-Weierstrass).
- Thm51Closure.lean BUILDS: exists_F_in_closure (Bolzano-Weierstrass, rdmin), orbit_inter_ball_finite (C<4), closure_eq_of_int, int_descent, bbh_thm_5_1a (corrected). Thm 5.1 DONE (a corrected + disproof, b). Next: Lemma 4.1 (b, c, a), Thm 4.2 b, Thm 4.2 c, appendix.
- Slices.lean BUILDS: Lemma 4.1 a (ellipse, bounded, empty iff), b (lines, trivial, swap, translate, bbh_lemma_4_1b_fd), c (hyperbola, lines C=z²). Missing in 4.1: a density/no-fd, c quadrant components, c unbounded orbits, c fundamental domain.
- SlicesC.lean BUILDS: slice_orbit_unbounded (|z|>2, p≠0), bbh_lemma_4_1c_components (z>2, C<z²). TODO: bbh_lemma_4_1c_fd (strict chamber), Lemma 4.1 a density, Thm 4.2 b, c, appendix.
- SlicesFD.lean BUILDS: bbh_lemma_4_1c_fd (strict chamber, z>2, C<z²; tree + termination with drop m(z²-4)/z). Next: SlicesDense (Φ(x,y)=(x−cy, sy), c=z/2, s=sin(arccos(z/2)); Φ∘R = rot(−2θ)∘Φ; density via dense_addSubgroupClosure_pair_iff {−2θ,2π}; no open set meets orbits ≤ once).
- SlicesDense.lean BUILDS: slice_orbit_dense, slice_no_fundamental_domain (generic = θ/π irrational). Lemma 4.1 COMPLETE. Next Thm 4.2 b (Thm42b.lean), then Thm 4.2 c (table) in CompBasic/CompLess4/CompGreater4/CompEq4/Thm42c.
- Thm42b.lean (bbh_thm_4_2b) and CompBasic.lean (dichotomies, card_components_of_label, ellipse/branch connectivity, symmetries) BUILD. Next CompLess4.lean.
- CompLess4.lean BUILDS: card_components_0_4 (=5), card_components_lt0 (=4), compact_components_lt4 (compact iff p ∈ Bpart; Bpart is a component; nonempty iff C ≥ 0). Next: CompGreater4 (C>4 connected), CompEq4 (V(4) connected; V(4)_smooth 5 comps; none compact), Thm42c assembly.
- CompGreater4.lean BUILDS: connect_small, inward_path (C≥4, |z|≥2), VC_preconnected_gt4. Next: CompEq4 (B4°, U+++° connected via Δ4(t)=(√(2+t),√(2+t),t); V(4) connected via closures; VCs 4 five comps).
- CompEq4.lean BUILDS: B4o_preconnected, U4pp_preconnected, VC4_preconnected, unbounded_cases. Next: Thm42c.lean (VCs 4 five comps via labels; no compact comps for C≥4; assemble table).
- CompEq4 + Thm42c.lean BUILD: card_components_VCs4 (=5), compactComps_VCs4 (=∅), bbh_thm_4_2c (full table). §4 COMPLETE (Lemma 4.1 a,b,c; Thm 4.2 a,b,c,d(1,2); d(3), e disproved). Next: Appendix.lean (path counts + orbit triple (r,s,-t)), CheckAxioms2, report.
- BBH2 final: CheckAxioms2 (35 thms) OK; report sent.
