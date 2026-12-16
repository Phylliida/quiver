# Formalizing the v6.1 solver
Goal: prove correctness and polynomial bit cost for the actual on-wall algorithm using the existing Lean library. No sorry or new axioms. Keep earlier results intact. First inspect current work and toolchain.
- HEAD DCOST2 paused, inspect cost handoffs/toolchain availability, cached modules.
- Lean toolchain found in workspace-local .toolchains; cached prior dyadic proofs. Earlier code forbids ties, zeros, and zero remainders so the reduction needs new proof steps. Inspect scope of cost and soundness.
- Plan: prove soundness and an all-input polynomial sweep budget for the new on-wall reduction first. Reuse signed-exchange invariant of DyadicDescent, distinct reflected state semantics. Validate pinned .olean imports.
- Explicitly pointed out v6.1/plane.py and its backend. New core plan: use structured trace without recomputing validity for arbitrary inputs; invariant = actual label columns with upper unitriangular Gram and frame, independent of positivity. Check existing lemmas.
- Adopt pure column-state Lean model with exact sign oracle on Vec; ghosts only for proof, signed pair lemma via crossCoeffs witness for division or ordinary ±. Sweep rank using restart heights relative to positive lower bound and count of unseen pairs.
- Implement unconditional geometric soundness via `slot_pair_step` without any assumption on oracle. Treat zero swap as c=0. Reserve separate proofs for schedule, arithmetic and completeness.
- Provided actual lazy_descent path in checkout and ZIP. Implement core using arbitrary sign oracle, recompute pairing by bilinear form. Prove all successful reductions sound regardless of oracle using coefficient encoding, then prove concrete guard bounds including division.
- Core compiled except Int division lemma name. Use Int.le_ediv_iff_mul_le and Int.ediv_lt_iff_lt_mul. Adapt earlier GhostStep proof to new algebraic invariant.
- Core builds. Specialize the old paired-slot proof to our new basis data, no height or error assumptions; use actual state updates.
- Correct swap direction for right-moving slot (permutation on labels, not positions). Add computable certificate verifier for unsigned/negated subtractions and jumps, fold proof and end-to-end YES kernel via existing exact row test.
- Exchange builds. Add a directly executable replay kernel and unconditional YES theorem using rootCert, lamTest and endpoint connectivity. This is distinct from the search algorithm and its polynomial bound.
- Replay imports and compiles. Verify the compressed m=5 log via actual evaluation and the #print axioms of the certificate theorem. Add exact Lean results on all-input restart count to separate from oracle cost.
- Milestone P1: `Plane.check_sound` and regressions verified with only standard axioms. Next: general height separation and all-input bound from height bounds; inspect Liouville and solve reset budget independently of YES assumptions.
- Lake built P1. Inspect polynomial signOracle metadata and algebraic norm tools; polynomial progress via halving with count function `level δ k h` normalized to positive floor δ; exact budget without log real library.
- P2 implementation: charge each restart to its epoch reference via the count of dyadic thresholds reached, zero contributes none; derive height interval from Liouville for polynomials evaluated at a Coxeter eigenvalue.
- Use Finset.range plus threshold count to avoid rounding/log issues. For any epoch charge when h’≤h/2 incl zero, store proxy budget 1+n*b bits per label. Prove count for Rel indexed by start/end reference lists plus exact t polynomial values.
- Budget compile: adjust filter-subset syntax, simplify proof of upper bound.
- Use direct Finset.mem_filter to prove monotonicity. Add real polynomial upper bound from |ρ|≤S by sum of coefficients; derive window using size only.
- Budget builds with norm bound (requires size and spectral radius bound, no frame). Next: actual scheduling/control including sign oracle, fixed reference, contact-two bounded quotient, orientation and fail checks. Keep log verifier available independently.
- P3: executable exact oracle based on signed adjugate K, raw sign `Vec n → SignType`, binary floorSearch. Analyze coefficient and search bounds later.
- K(t) is an integer coefficient list for each entry. Prove the sign query oracle exact at a transported order via Sel.sgnAt_spec, with precise evaluation formula.
- Resolve ambient phiU namespace conflict using Dyadic.phiU; inspect output of oracle building. Prepare search bound proof.
- P3 spectral height code and `oracle_spec` compile. P4: implement executable search with immutable reference basis for each epoch. Limit each epoch by n(n−1)/2+1 sweeps; query exact signs via polynomial row. Check floor by two inequalities. Use implicit proof via `step_inv` on each crossing.
- Search.lean compiled. Prove invariants through all actual loops, then YES yes-search theorem given any order; integrate numerical regressions.
- Search/ Sound compile; executable `trial` has a YES theorem, plus oracle correctness under transport. Test actual triangle run and bounds; next connect `run` to energy (including failures) and cap.
- Executing full algebraic search via Lean interpreter hit 120s: causes include function-backed columns and recomputing exact adjugate per query. Keep tests reproducible using the independent integer row for the Q₅ sweep; isolate expensive trial separately.
- Correct executable sign for integer tests via explicit comparison. Next prove floor exactness at contact two, then strengthen search budget with stop-refinement theorem.
- Q5 exact integral row tests true with box 64 and false with box 2. Link concrete epoch to energy, prove stability versus arbitrary additional epoch fuel. Avoid mistaking timeout for obstruction in actual proof.
- Fuel proof on actual epoch successful. Next derive an executable sufficient bound in terms of the actual coefficient-list lengths, bit sizes, coordinate cap and row sum. Use recorded sign theorem at transported orders only; unconditional soundness unaffected.
- Use polynomial based on computed list lengths, l1 bit sizes, and rowS rather than assuming paper constants; close imported hypotheses at the transported order.
- `seed_oracle_inputs` gives hS over rationals, cast to reals explicitly. Run check, derive initial state Safe with J>=1.
- Finish initial-state specialization and align absolute heights under `ev` in Width; formal floor inequalities for cap and exact-zero remainder in Divide.
- Include sd explicitly for initialized_fuel because result no longer mentions eigenvalue. Add Divide.lean with logarithmic search correctness and arbitrary zero remainder.
- Width now compiles. Fix last divide_complete Boolean condition after simplification; rerun. Measure compiled examples to ensure reproducibility.
- Divide builds. Assemble a staged driver with verified older selector and unit game for testing, explicitly separate from future Laurent driver. Show unconditional YES on full mutation-acyclicity. Inspect existing declarations.
- Driver: reuse component decomposition, dyadic selector and source game, but replace precision loop with the new Plane.reduce, height oracle and computed levels. No completeness claim. Prove unconditional soundness for arbitrary B.
- Staged soundness builds. For n,s-polynomial bound on number of iterations find max abs bounds for adjL coefficients and rowS for arbitrary U; not assuming PSD or transport.
- Use Sel.adjEntry_lnorm, DecideW.abs_adjC_le, rowS_Phi_le to derive explicit size bound for width and sweep budget.
- Plan Poly.lean: explicit box exponent, height totalNorm and length via LP envelope, width ≤ function of n and β.size. This bounds even NO-instance loop fuel without completeness.
- Poly first compile: target explicit pow_mul rewrites; preserve dependent indices on adjEntry_lnorm.
- `sweepLimit_poly` built: explicit polynomial in n and size β on all trial orders. Run full Lake build, check standard axioms and regression. Check feasibility of bounding individual sign query costs using existing `Exact.signCost`.
- Check build passes (all tests, 13 audit lines, no new warnings). Bound individual sign evaluations via existing cost model on arbitrary columns of given bitlength. Record scope honestly: does not yet close end-to-end bit cost.
- Add QueryCost.lean: costed sign value lemma + bounds for arbitrary probes, not just successful inputs. Keep use of actual `Exact.signCost` (not dummy constant ticks). Check one-step vector argument bounds later.
- QueryCost builds. Confirm ZIP location. Prepare final audit and status with precise remaining targets, enable kernel-checked regression failures rather than manually scanning #eval.
- Current state: `lake build QuiverMutation.Plane.Check` successful on pinned toolchain, 15 #print axioms audits standard only. Five #guard regressions. A first attempt at interpreting two fully spectral `trial` calls exceeded a 120s timeout (not a kernel failure). Kept the scheduler regression using Q₅'s exact small integer height and tested the spectral YES checker separately. Proofs do not depend on execution. No existing sources changed. See README for exact theorem list and next steps.

## Completeness
User requested staged completeness. Review old proofs and identify modular milestones; do not bypass search.
- Explore shortcut via exposing exact height in a wall section, majorants via area or algebraic entries. Need transport, nonnegative weak height and orthogonal wall support. Inspect old height machinery.
- Start scheduling proof independent of frame via precise local step and route properties. Reuse barrier invariant and position shift of DyadicDescent.
- Use rank (# predecessors under lex height,label). Extract Chosen incl lower-orthogonal condition, wall route hypothesis supplied separately. Probe List lemmas, timings.
- Implement Rank.lean: minimize exact reference order, show `none` iff obtuse enough; format result for barrier.
- Diagnose Rank priority simplifications; plan adapt TwoSweep via permanent rank.
- Check first compilation and begin generator for barrier.
- Run foreground Lean checks (shell background not retained).
- Use explicit select bind expression to expose local abbreviations.
- Port barrier using explicit rank f and structured finish-sweep effect.
- Rank builds; fix Barrier expansion at bil contact. Port walk position lemma over new Basis.
- Prove exact traveller effect with no height assumption other than rank order on completed ordinary moves; port slot lemmas.
- Travel and Barrier compile. Define intrinsic reachability of a valid positive basis by uncapped moves. Prove scheduler complete from local pair laws, route and box on unguarded reachable bases. Distinguish admissibility from guard success.
- Define Reach on *unguarded* actions by adjacent pair and height monotonicity, no order or success hypothesis. Derive quotient cap from two consecutive box bounds and nonzero displacement. Need forbid arbitrary .flip when negating larger? admissible heights + frozen imply geometric decrease for nonzero pair. Restrict to nonnegative contact.
- Handle arbitrary zero swaps even when traveller taller. Expose real heights before simp.
- Moves builds. Prove unguarded dynamics can always choose legal act; derive non-halving rank and exact quotient bound before division. Treat zero contact separately.
- Cross: prove discharge of choose branch for positive contact incl tie and uncompressed c=2 endpoint.
- Connect pointwise changes to actual choose/step on a neighbor. A completed move leaves traveller fixed if position is intermediate and earlier-priority contact zero, or goal taller. Handle case goal lower priority but smaller height because shorter signs crossed.
- Check Advance simplification of nested do and label swap.
- Use simp only to avoid conversion of smul, explicit ext1.
- Advance builds. Prove full walk by induction over remaining distance, maintaining unpassed columns and comparing endpoints at start. Barrier then counts completed sweeps.
- Walk compiled. Prove a completed walk implies Done, giving barrier and no excess.
- Debug oriented distance: cases on let-bound Bool may not rewrite hypotheses; split by explicit equality.
- Use hr equality to propagate right through len; complete run with explicit sufficient fuel via well-founded energy.
- All epoch control logic compiles. Seek endpoint connectivity directly via reverse frame and connectivity, or via simple root support under adjacent exchange.
- Prove endpoint connectivity directly using cuts and real roots of the reverse matrix. No chamber signs needed. Inspect root induction and diagonal inverse lemmas.
- Use indicator coloring proof: endpoint components constant on every reverse real root, hence color original labels. Then connectedness and unit determinant force one color.
- Use `Matrix.det_eq_zero_of_row_eq_zero`; integrate schedule into full wrapper with explicit interface.
- Complete all loops and component glue with one explicit open geometry interface (`BoundedFrame` to come). Do not assume proof.
- Replace pattern-match change by rewriting anchor equality in the original generated matcher. Study portable sufficient weak-wall hypotheses and existing root algebra.
- Scheduler and conditional component theorem compile. Next geometry: represent a wall row by family of weak charts giving nonnegative coordinates to any independent set of frozen columns. Bound mass in these charts via coordinate monotonicity. Check section capabilities.
- Geometry strategy: before choosing chart, show ascending gap from any weak chamber using strict_gap extension; tie/route via negative intermediate contradicting positive roots using route_lemma after reorient at wall sinks. Need sharp estimates; search existing bounds.
- Explore direct sufficient property: a bounded weak chamber with orthogonal zeros (not necessarily sinks for all charts); orientations completed by source/sink flips. For the box use homogeneous ray from extremal pair, mixed area estimates. Look at weak gap and monotonicity simplifications.
- New insight: gap with nonnegative weights and two positive heights via dihedral proof itself; tie at c≥2 is impossible even without zero analysis. For unit tie choose chart giving positive sign to virtual difference in addition to all frozen columns. Plan use original coordinates except chart algebra. Test availability.
- Define weak chart. Prove strict_gap under nonnegative row (the previous proof requires only evaluations positive). Deduce coordinate domination via positive weighted sum at a forced tie; route via positive perturbation. Reuse theorem by topological limit for weak inequality; strong version easier for tie.
- Implement weak gap and evaluation ordering, use mass in place of componentwise comparison: if w>u by actual height and pairing≥2, reversed mass order gives strictly positive tie by adding a positive multiple of height to mass. No limits needed.
- WallGap builds. Define weak chart with height law and signed initial real roots. Show all reachable vectors remain roots, independence via reverse frame. For flip: rule out equal height by wall_gap, dominate mass via mass_order.
- Qualify ST.colMat and unfold lambda. Then use mass decrease at flips via fixed chart dimensions and linear independence.
- use subst l rather than simp [hi] (dependent occurrence of l in hp). Test mass cancellation extension.
- Chart builds. For a flip use old gap and d.le to prove y strictly shorter after, independent old/new by pivot coefficient. Prove mass dominance back to initial in any endpoint-positive chart.
- Mass induction and flip compile; resolve timeout in boxed. Check transport law location.
- Finish boxed via explicit Finset.abs_sum_le_sum_abs argument. Use signs variable Z closed under no negation, so can demand any zero difference needed for a route.
- Prove scheduler completeness from static charts. Key: every possible set of signs for zero roots consistently oriented by a small chart. Add tie difference to zero set when needed. Two distinct zero columns with contact>0 impossible by reflecting to force inconsistent signs of third root (or deduce via independent signs on a finite set).
- Inspect remaining coordinate evaluation. Plan virtual tie difference root via stronger chart atlas.
- Finish Atlas -> Laws using virtual tie difference and route_lemma. New cond. top-level theorem depends solely on static charts.
- Atlas.laws builds (no assumptions about traces). Need construct small atlas from one acyclic simple system. Goal handle zeros by simultaneous sink transformation via diagonal plus offblock. Inspect existing movement matrices and lemmas.
- Plan atlas construction: take strict (<u) section from exists_section_of_u, roots of zero height are sources. Instead of simultaneous matrices, use SecFrame.move with shifts by 1 only at selected zeros. Control coefficient sums by sign choices on old L. Need spectral scaling lemma.
- Consider representing completion via sublevel cut {tu < u} ∪ selected wall points; exists by successor closure, positive root signs exactly known. Inspect tclass membership and coefficient formulas.
- Approach: arbitrary wall cuts by period, read chart L entries from Euler dual tclass. Base <u chart for mass estimate: mixed products K uniformly bounded via conjugacy. Successor at a wall given by IsMove.mesh. Inspect proof data.
- Compute K = -a p⊗q with a = χ′(ρ)/ellP.yp>0; use simple-real-root monotonicity or IVT. Inspect lemma names.
- Implementation Kernel: derive positivity via IVT on monic quotient, prove congruence by adjugate_conj. Need maximal real root condition.
- Prove derivative positive and adjugate covariance; then obtain exact height = c φ_u ∘ L with explicit nonzero scalar.
- Fix IVT beta reduction and matrix coefficient sum. Normalize signs by replacing L with ±L at outset.
- Kernel proof normalize RHS with negation on sum. Define axis model at arbitrary frame independent of selected edge.
- Resolve sign choice with four explicit branches; inspect expression mismatch.
- Sign normalization branches via nlinarith and explicit sign inequalities.
- Kernel builds incl axis_exists; next prove static wall cuts and chart construction. Use two Euler dual coordinates for size. Assess clean packaging for arithmetic.
- Implement wall sections with arbitrary selection function on exact wall, via successor closure and slice_pset; avoid a special enumeration of simultaneous reflections.
- tu_arrow parameters from section; need specify sd before connection.
- Prove neighboring chart coefficients grow by at most 1+nD via mesh and finite sums. Use direct comparison with base over separately toggled coordinate.
- Cuts builds, including simultaneous wall choice via clock successor cuts and mesh for size. Implement Slice using explicit dual rows and reordered basis. Need inverse bound on U and E norms.
- Chart matrices P, M; prove P M=L by direct row duality, define C explicitly. Read Sizes.
- Construct section chart explicitly with ordered permutation τ, forward/backward real-root transport and Euler-dual row formula.
- Slice matrix simplification: avoid rewriting wrong transpose and nested mulVec. Check exact names.
- Focus transpose_mul on P M, dsimp cancel outer map once. Confirm Slice.
- Slice compiles. Now reduce remaining goal to static strict-cut mass M₀ and max norm D; use previous row sum lemma. Explicit definitions abbreviating manuscript constants.
- Control L inverse entries from known row sums. Encode target strict cut bound in one theorem. Need 1≤D and |Q|≤D via trace.
- Fix inv_eq_left_inv. Check available trace/norm controls for actual kernel evaluation. Aim prove D≥1, |Q| and spectrum bounded via simple input power ePhi, and H via triangular Euler pencil.
- Static builds. Arithmetic target via d = skew(K(E))*(ei-ej) directly, not scaled by q. Need size H on K at conjugates and lower bound on d. Check existing trace bound, input-adj formula over ℂ.
- Choose unscaled skew K(E) for area. For estimating dL, use scaled X,Y with XᵀY=qK(E), q=|K_Uaa|≥H^(1−n); norm argument avoids products in polynomial. Prove K(E) size by pencil adjugate via Z polynomial evaluated at complex l. Trace bound inspect.
- New simplification: control every mixed product |c p_s q_input| by squaring, clearing denominators at anchor and low slope simple i: |c p_s q_l|² |K_aa| |K_ii| ≤ |K_si|² |K_al|². Bound skew(K(E))·L directly. No scaling of hidden axes. First D and H via pencil.
- base_bounds compiles with original D. Use generic RingHom evaluation of Euler pencil. Bound n! n² D² (D+D²)^n ≤D^(5n) since 2n≤D, (nD)^2 ≤ D^(2n) for n≥2 or n=1. Need H for any V.
- Pencil compile fix ST.det_of_isUnitri. Add lower bound for d via four-term polynomial linear combination.
- Pencil.lean builds, with lower and upper estimates for individual kernel entries and positive areas. Need record u anchor identity and prove extreme ray lemma for projected p,q, then mixed bound and mass.
- Strengthen axis_exists with the chosen anchor ratio. Reuse instantiated axis unaffected. Normalize h tilted orientation. Check chain.
- Extreme lemma: max p/q for q>0, min p/q for q<0. Show h positive on q>0 simple via tclass sign; existence by test tclasses on either side. Use Q signed chart projection without any eigenvector normalization.
- Fix explicit Q and positivity of p_i via div order. Then bound coefficient product with squared inequality over ℝ, no divisions.
- supporting ray lemma compiles. Implement mixed-product estimate without normalizing eigenlines. Scalar inequality applies symmetrically in either order. Combine with upper bound on area evaluated against one input column.
- Fix mixed bounds lexer and real casts; verify no unintended simplification.
- Mixed builds. Combine static envelope + supporting ray + control strict section. Instantiate TransportLaws at all inputs. Aim headline theorem without additional assumptions.
- Resolve ST vs parent colMat, x-right targeted rewrite, ST realRoot_nonneg_or_nonpos. Remove unused hβ.
- AreaBound builds. Discharge TransportLaws via anchored_atlas on every transported order, any descent anchor. Prove component and staged iff. Audit axioms, remove obsolete notes and remaining linter warnings.
- Complete.lean compiled individually! New theorem staged_iff with no geometry premises. Run lake build check; clean warnings, add regression tie and all new headline audits.
- Background jobs disabled; running lake build in foreground with timeout.
- Lake build caught stale local identifier after renaming unused flip premise. Fix by dropping redundant premise, rerun build.
- Foreground build successful 8834 jobs; 28 axiom checks all standard. User enabled background. Add two-coordinate tie regression and check transitive source scans. Update README.
- Add unit tie, forbidden contact-two tie, empty and disconnected smoke regressions to Check.lean; these use no oracle as an axiom.
- All 9 #guards and 28 axiom reports pass. Update README with headline iff, exact scope, simplifications and useful proof entry points. No edits to Python, previous algorithms or Lean harness.

## Milestone: exact sweep completeness (2026-12-15)

`Plane.staged_iff`, `Plane.staged_complete`, `Plane.staged_false_iff` and the
order-specific `Plane.reduce_complete` all proved. `lake build QuiverMutation.Plane.Check`
completed successfully (8834 jobs in the dependency graph, 28 audited theorems
with standard axioms, nine executable regressions). No sorry/new axioms. The
actual reducer/selector/box definitions were unchanged for this proof. The
new search uses the old selector, *not* old descent. Formalizing the direct
Laurent selector or aggregate bit complexity is still separate work.
See README for source map. Sources are in the working tree, not committed.

## Direct Laurent selection
User requested direct Laurent selector. Review §5, Python path and available proof interfaces; target executable selector, transport and full iff.
- Need direct polynomial matrix determinant/adjugate implementation with evaluation lemmas and exact sign oracle. Inspect tree-cochain certificate and previous order recovery.
- Need implement direct cochain by recursive chord cuts; assess existing period lemmas, arbitrary coefficient sign and algebra.
- Plan shifted Laurent data via polynomial-list Berkowitz or sampling. Check available generic polynomial det and sign oracle. Need cochain first.
- Plan polynomial det via LP implementation of Berkowitz (evaluate into ℝ, charpoly_coeff_succ), first adj via determinant replacement. Gauge gives identity for t>0; compare coefficient lists by polynomial equality. Need all-column support of adj at transported order or scan.
- Cochain via sorted fundamental cycle and signed csum. Both subcycles used; recursive bound by length minus two via arithmetic. Avoid computing any compatible order.
- L1 implement recursion with integral target and n−2 bound. Use lc via alias lq.
- Fix lc helper path for subdirectory, check integer cochain.
- Correct explicit order and normalize abs leaf constants.
- Cochain builds. Determine Kernel positivity and decomposition using Perron sign and dual roots.
- Aim prove all adj columns full support via identity -U^{-T} K U^{-1}; L U^{-1} e_j = −Φ L U^{-T}? c = -U^-1 Uᵀ. p and q nonzero on all dual roots. Check StOk solver.
- L2: executable coefficient-list Berkowitz, evaluate at real t, `adjugate_apply` via row replacement. Use List.ofFn to materialize each intermediate matrix-vector result.
- Correct polynomial constant coefficient at rank zero and simplify let reduction.
- Qualify LinAlg.charpoly_coeff_eq_zero. Plan gauge M real t and shift by t^n. Tests sign of gauge via scaling identity (-t)^d=(-1)^d*t^d.
- Det builds. Gauge implementation: M and t^n M match at all positive scalars, shift polynomial represented via Exact.mono. Need negative-base zpow.
- L3 polynomial shift via Exact.mono and zpow; implement real gauge equation. Pull determinant charpoly identity using shift, conjugate adjugate.
- fix determinant factor order. Inspect exact polynomial conversion.
- Gauge builds. L4 determinant drops n² low coefficients; first adjugate column sign at rho via positive shift and input uniform bound. Avoid multiplying by negative power where zero.
- Inspect switches materialization; target sign multiplication. Remove redundant rfl.
- Prove collectSigns equality at abstract arity before simp. Inspect candidate soundness via K signs.
- L5 prove dual real roots for arbitrary transported order, first column always good. Use bil_reflSeq on companion itself, transport using L, plus minus-c transpose transfer. Confirm names.
- Prove dual roots with bil_reflSeq keeping transport in original coordinates. Then show every pencil adj column scalar times U⁻ᵀ elliptic row and scalar nonzero by pq_ne_zero.
- Both factors of adj use L U⁻¹ (same transformed roots). Prove nonvanishing for all and positivity up to column scalar from λ; use select_pass_cls.
- Correct negated product bracket and namespace; add theorem all actual switches nonzero.
- Correct neg_mul then ←mul_neg. Prepare order formula via parity and signs.
- Dual builds. L6 derive S switches identity exactly using ±1 parity at gauge and common sign. Topological selection via support, any extending order valid.
- Add Base import, use Ne.symm after by_cases.
- Kahn extension proof. Characteristic equality gate after extension, rootCert and anchor signs. Evaluate whether existing PSD branch has equivalent one-pivot game.
- L7 orderP: select using first Laurent column plus Kahn, gate on char agreement and root cert. Prove resulting transport/sign by SameOr.
- Rename reserved mut. Derive anchor sign soundness via K column factor and endpoint frame. Need inspect two_test_mutationAcyclic statement, PSD RadAt requirements.
- order_complete compiled. L8 full indefinite procedure using K anchor both tests, independent root/simplicity and determinant checks, sign test soundness via endpoint frame plus two_test_mutationAcyclic. Inspect exactOrder and namespace.
- Use anchor column sign factor c = residue q(x_a) times ellP. SignTest condition via sgnZ and E2E.A.sgnOf_eq. Keep exact rootCert and list equality.
- Correct namespace; inspect PSD branch opportunity: use signed seed cGram at base via thmP and sym_gauge. Need choose v with invertible deleted block and determinant nonnegative, use PSD test.
- Indefinite proof compiles! Investigate PSD test via charpoly coeff test for -S or exact determinant principal minors. Need efficient one-game route matching v6.1.
- PSD approach: Schur complement over rationals with a list of remaining vertices. Want prove branch exactly as Python, returns one last vertex on PSD with RadAt, no need determinant. Need counterexample excludes indefinite branch in PSD affirmative. Inspect existing rational PSD lemmas.
- PSD design: Schur on ℚ n×n with processed rows zeros, support rem. prove equivalence by completing square. Track null cone witnesses lifting two coordinates to exclude excess corank, direct integer bridge. Look for common denominator lemma and seed cGram data.
- Prove branch with rational Schur update and support P. Invariant: PSD and positive definite / positive off reserved vertex / isotropic for every linear test, or indefinite. Include exact Python pivot choice. Look up denominator clearing.
- Choose thin as rank-one property on null cone: x_i y_j=x_j y_i. On elimination, lift any supported null vectors, unchanged on remaining indices. At terminal zero matrix use two unit vectors. Inspect Int-Q bridge.
- L9 implement supported rational forms, exact Schur pivot lift for signature, proportionality and radical test. Keep executable elimination matrix materialized.
- Fix rational Schur simplifications at unit vector and pivot entry.
- Implement Schur loop and prove classification by induction on actual n-step fuel. Terminal excess iff violates thin property.
- Correct dependent lambda in zero form, explicit predicate on find?_some.
- L10 classify input integer forms by classification of rationals. Clear vector denominators once; use RadAt.prop to get Thin and Detects to choose reserved vertex.
- Implement integer classification theorem via clearing denominators. Root endpoint RadAt.prop preservation, no eigenvalue tests.
- Inertia builds. L11 prove sym switched cGram via compatible seed order. Use seed transport to reflect PSD back to cartan Q. Identify matching CompSys using stronger constructor proof from UnitCompSys.
- L11 signed equivalence preserves PSD/RadAt. Use admissible_unique to avoid duplicating CompSys constructor. Match S to cGram for semidefinite, use transported frame to prove not PSD on indefinite.
- Repair indentation of rev, use congrArg for involution and explicit zero pointwise.
- Explicit calc for signed reversal, pointwise proof of changeV zero.
- L12 top-level driver: no winding selector, no unit search over vertices, only one Schur-selected game. Connect affirmative PSD and indefinite proofs.
- Rewrite Bool.and_eq_true as equality in Main. Prepare regression suite/axiom check.
- Main compiled locally; launch Lake build of direct proof.
- Add independent compile and value smoke tests on Laurent arithmetic before packaging Check. Test full order separately if uncached interpreter slow.
- Smoke attempted during rebuild, Gauge partially replaced. Retry only after Main finishes. Plan audit runtime call graph via Lean environment: no old selector, no fallback.
- Validate representative 1,1,1 positive finite, 2,1,1 affine and Markov 2,2,2 excess; test integer characteristic data on Q5. Record executable imports using Lean getUsedConstants.
- Separate time-limited direct Q5 interpretation trial including switches/order. Monitor without making proofs contingent on timing.
- Check completion, run small Q5 polynomial and PSD smoke suite.
- Fresh main build and symbolic Q₅ coefficients passed; strengthen split with uniform bound and exact number of recursive nodes ≤2l−5 including incompatible inputs. Prepare automated #guard check for no old selector in executable call graph.
- L13 split recursion proof independent of compatibility. Return computed value and exact node count, bound via length accounting.
- Fix base equality in counted_spec and inspect smoke status.
- Compile audit for determinant data, mode decisions and evaluation continuity. Use older context convenience path for job log.
- Test order/switches without full search (separate diagnostic for expensive oracle recomputation).
- Diagnostic needs explicit Perm map and rendering of SignType. Test value with timeout; generic correctness already builds.
- Selector interpreter gives [1,1,-1] and order [0,1,2]. Add as 2 guards, plus case with nonidentity order by permuting B. Audit compiled driver dependency names; no old selector.
- Verify new and previous Check targets together, test independent axiom report including direct_iff.
- Read audit log and branch trial, ensure no sorry or uncommitted changes to old proofs. Decide whether to package additional examples.
- Check audit and interpreter timeout. Inspect performance hotspot: LP list length/determinant extraction and sign evaluation closure.
- Verify jobs state before adding docs. Q5 full driver may exceed 180s in uncached interpreter.
- Inspect joint audit after compiled guard evaluation.
- Both targets pass (8849 jobs, all 47 axiom lists standard; 17 new #guards, 9 prior). Executable def graph passes direct-only sanity check; no Dyadic.selectD, windingOrder, decideUnitC, Plane.staged, reduceD.
- Write user documentation and proof map. Distinguish Lean correctness / Python / cost, and report interpreter behavior.
- Direct trial timed out after 180s (experimental file also had type errors rendering order and signs; corrected smaller selector-only #eval and guards succeeded). Verify interpolation wording and finish docs.
- Checked v4/laurent.py: uses single large-radix evaluation with balanced digits and Bareiss, not interpolation. Correct note. All changes scoped to Lean and its documentation.

## Milestone: direct Laurent correctness (2026-12-15)

`Plane.direct_iff`, `direct_false_iff`, `direct_eq_staged`, and
`Laurent.connected_iff` (any Laurent column and independently any descent
anchor). 15 modules / 1388 lines, including 17 executable checks in
`Plane/Laurent/Check.lean`. Both Lake targets built in one invocation;
47 axiom reports, all standard, no new warnings in Plane. See LAURENT.md
for the proof map, README.md for the build. Old proofs and Python left
unchanged. Uncommitted. No aggregate cost claim yet. The proof of column
support uses both Euler-dual lists; admissibility uniqueness lets the
singular PSD classifier use the existing `CompSys` abstractly. No stored
`CompSys` must be computed. Tests of the selector on Q₅ passed. Use Python
for practical computations; further work should benchmark cached Lean
queries separately from binary search in very large quotient intervals.
- User approved aggregate polynomial bit-cost. Assess scope and cost framework before choosing proof path. Separate side inquiry on uncapped growth in stop-free.
- Inspect primitive bit algebra, component traversal, exact oracle and scheduler structure. Goal costed materialized implementation vs cosmetic polynomial charge.
- Check cost model assumptions: upper-bound costed schedules, elementary control loops, how existing library accounts for arithmetic. Seek exact cap lemmas and algebraic expression for polynomial.
- Determine exact model gaps (bit vs arithmetic), certified upper schedule for f, rational Schur and sweep loops.
- Subgoal scheduler: implement costed search with materialized signed columns, bounded all operands including binary steps and guarded proposals, exact number of data-dependent sign queries; use existing cost model plus schoolbook padded block for sign arithmetic, old coarse subcosts where appropriate.
- Plan costed implementation under existing tick conventions, strengthen schoolbook charges for bit widths. Coarse polynomial calculus by common input upper limit z≥n,s, generalize proof to that limit. Analyze materialization concerns.
- First task formalize arbitrary-run transient bit widths. Cap all queries by 2^w using magnitude R=(n+3)^2 (β+2)(J+2)^2; bound proposed entries including invalid next basis by R² times constants. First module.
- B1: define polynomial in common upper scale z for uniform bounds. Use e ↦ 2^e width on signed arithmetic; rational elimination by bordered ratios. Check theorem scope and available APIs.
- B1: Algebraic envelope Terms J,n,s. Bound contact, linear probes, post-step including rejected columns with no assumptions on sg.
- Tidy `choose` bind simplification with cases on actual shorter and divide results, leave Act.Legal assumptions unused.
- Use structural if_neg split at top and explicit bind branches.
- Simplify `choose` via by_cases c<0 or c=0 before monadic match, not split_ifs on do notation.
- Option nested match case: expose only bind and pure, without rewriting integer smul.
- B2 implement block charges by actual sign oracle at probes: difference, b-c a, lost, qc. Binary probes and all current contacts. Use existing cost_floorSearchC_le and prove support of floor; materialize tables.
- B2: count true probes of divide by wrapping floorSearchC, plus both final comparisons. Express scheduler costs in generic maximum C, word charge A. Precompute comparison tables per batch, cache basis between crossings.
- Fix binary-search cost exponent; tackle explicit schedule blocks and cache argument.
- B3: build costed shorter -> chooseC actually using probe outputs. Cache state as explicit lists incl permutation, prove local costs.
- Inspect reducible projection on choose_val and pending split branches.
- Separate value reduction from Option.bind; use split before calculating costs. Fix `try` swallowing unresolved goals.
- Remove redundant final tactic. B4: costed table for eligibility priority signs and good/lost, scanning all candidates using stored table rather than dynamic calls.
- B4 actual costed cached lists of comparison signs. Reuse priority/guard checks by value in table form. Scanner covers all pairs, intentionally not early-exit.
- B5 walkC: recursion pays fixed-instruction materialized block and actual costed queries, retaining box proof across output; paired value and cost invariants.
- Inspect Lean goals where split matches on symbolic variables before rewritten branches; change tactic order.
- Reduce nested matches with dsimp only at each some branch; expose Option.bind match on right of Walk.
- `tests` map membership by direct Option cases.
- B6 assembly recursive loops: charge actual candidate search, selection, costed sweeps, final predicate; obtain explicit sign cost sum and repeated crossing charges. Ensure cost inequality is for all sign outcomes.
- Fix extra placeholder for k in walk_spec, recheck scheduler.
- B7 determinant coefficient envelope. Plan weighted total length and l1 norm preserving LP.mul via exponent addition. Use `bits e p := length≤e and lnorm≤2^e`, level m amplifies m polynomials, avoid doubling via repeated uniform fan-in rule. Inspect defs.
- B7 implement coefficient bit calculus: span = max(length, ceil log₂‖p‖₁). Uniform charge for all submatrices of Berkowitz incl moments, subtractions and partial sums. Work for arbitrary input rank n≤N.
- Fix Exact.lnorm_nonneg ambiguity and constructor, verify uniform coeff width lemma.
- B8 use split bound for connected skew (not YES) to prove cleared data and signs controlled. Build profile span for future sign costs. Focus on all skew incl NO.
- B8 Laurent exponents and coefficient width, switch charges. Add generic bounded oracle accounting with extra nonunit preparation following existing Exact.signCost.
- B9 rational Schur history. Define linear-system columns on original padded matrix with pivoted rows A, identity elsewhere, null uniqueness and arbitrary leading pivot update. Bound denominators by determinant via adjugate.
- B9 first half: certificate uniqueness and lifts including eliminated zero rows. Use rank n padded det.
- Elimination compiles. Need bound reduced numerators/den via det_le and Rat.num_dvd, charge actual local Schur steps via max span per state.
- B10 bound reduced numerator denominator by n·2^s n! 2^(ns), then actual pivot charges based on input width supremum. Schur product/division transient sizes ≤4× width.
- Explicit find? cases synchronize classify/classC branches.
- B11 char list and derivative width, new charge for bisection with actual k. Root certainty kRho uses integer identity ceil = 4*S*m*X*X^(n−1)+4*S*(2S²)^(n−1). Inspect degree bounds.
- B11 spectral data span and root precision. Also bound sign-query K via sigB and integer arithmetic equality exposing bisection count.
- Correct casts with exact_mod_cast and simplify kernel bound by power lemma. Review steps_eq.
- B12 design bisection charges covering dyadic Taylor shifts via rational common denominator invariant; strengthen old exact sign model to include lengths of characteristic list and construction. Read existing bit lemmas.
- B12 binary rational grid. Represent every rational probe as a/2^d with |a|≤2^w. LP.shift recurrence has exactly two products and two additions per coefficient; keep denominator synchronized rather than multiplying arbitrary denominators.
- B12 grid formalization. Bound all Taylor shifts and evaluations independent of whether root bracket is valid. Verify rsize.
- Fix rational midpoint reassociation and list max, avoid sum relation omega confusion.
- Commute product to match monotonicity witness.
- B13 charge actual steps for each bisected interval. Use uniform polynomial bill for schoolbook rational blocks calibrated by n, span s, bracket a and actual rounds. Bound rounds both sign query and root cert.
- Aggregate spectral prep materialization. Prior `adjC` and `berkC` support arbitrary matrices and charge counters. Need avoid closure recomputation; design costed crossing use prepared h and raw query. Inspect computational shape.
- B14 materialized Φ, adjugate polynomial list and prepared oracle: compute list using tab after each product; use existing Berkowitz bit tariffs. reuse cached `signOf` with f and row. Inspect usage of raw matrix.
- Design costed order trial: precompute Φ, evaluate `LinAlg.berkC` and `adjC` charges, consume precomputed scalar K columns and lists, exact row tests and height, use equality lemmas with per-state `C`. Need avoid making permission changes.
- B14 prepared spectra: fast Euler via materialized reflection product, compute char & adj once (LinAlg counters), cache K. Separate constant unit cost `block` polynomial n,s broad for O(n⁴) table work, elementary operands A. Use .val proofs by rewriting functional identities.
- Resolve let s≡(maxAbs B).size for envelope inequality.
- B15 prepared trial with costed root gate using cached char list. Prove exact value independent of spectral truth by algebraic evaluation. Handle rejected cases too.
- Correct trial guard comparison via same Boolean local g before splitting.
- Identical final match statements via case split on `reduce` output.
- Distinct match recursors despite identical pretty printing: split on actual option.
- B16 costed cochain computes both branches, cost by counted; memoize coefficients once and tables of directed integer exponents. Define cached symmetric and polynomial matrix construction. No assumptions on signs/winding.
- Join point in Lean costed branch: split after first bind. Remove redundant tactics.
- Fix cost of negation case in tree. Add B17 detailed polynomial Berkowitz cost per level, with n recursive levels and actual per-iteration loop charges for moments.
- B17 costed Laurent determinant and order. One tariff per actual Berkowitz level: per output list may recalculate O(m) moments each ≤m products; use m^5 * (span+4)^4 schoolbook, not a determinant oracle.
- Align signOf powers under simp, split Boolean and Option for Kahn match.
- Reduce let via simp only and unfold edges and precedes to align selectors.
- Split by explicit equality of DecidableRel and common Kahn expression with implicit coercions unfolded.
- B18 combine costed trial, selector, PSD/indefinite branch and source game. Inspect selected game cost and component splitting lemmas.
- B18 compose cached selector and order. Decision from residues and powered determinant; include cost of order gaugings and scans separately.
- Replace refold simplifier branch with explicit classify expression.
- B19 component recursion global degree via uniform polynomial expression and bounding function. Inspect Comp namespace.
- B19 all component recursion for bit-cost driver, functional equality unconditional, cost by uniform majorant F(z) from next module. Add input skew guard? theorem requires skew, can skip or use safe wrapper for total cost on nonskew as well.
- Fix branch nontermination simplicity: replace simp with explicit split and cost_pure.
- Driver compiles. B20 prove coefficient and degree by interpreting all billing expressions in graded naturals, `fn i j` definitional equality with cell i j. Inspect actual formulas.
- Use automatically generated (standalone) cost polynomial over graded functions with kernel `rfl` check; avoid hand-estimated exponents.
- Grade computation 66 before components and cell(1,1)=64288283798771947203774244989479498749501420496. Prove 2× constant and exponent 67 directC, absorb via Z^102.
- Fix final multiplication reassociation; verify headline theorem before audit.
- Degree compiled, launch Lake proof rebuild. Verify notices for all new modules.
- Audit assumptions and coverage. Inspect unit game intermediate guard, sortBy and padded characteristic list lengths. Need explicit link between block widths/probes and exact intermediates; propose build Supplement theorem.
- Audit guards sample accepted/rejected and max-width arithmetic. Check for compiler or local warnings and scope. Include wrap nonskew if useful.
- Plan end-to-end checks and supplementary node-specific bit lemmas: dense arity, lnorm terms, exact rational probes. Inspect status.
- Plan executable regression: test finite/affine/excess, disconnected and a no-division wild triangle with exact comparison overhead. Generate fixture via verified backend shape.
- Run directC on small indefinite (3,−3,1): nonidentity selection, frozen zeros, no long binary division. Try exact negative branch too. Use independent process after Lake.
- B21 check exact width of every Taylor test and endpoint at any prefix, including extrapolated endpoint `2lo−hi`. Provide link from size lemmas to actual billed words independent of assumptions.
- Explicit mul_le for d·l term. Check job logs.
- `field_safe` requires named s,a and k. inspect line numbers.
- Fix `gcongr` by specifying intended product factors.
- B22 executable checks for magnitude, sign at exact zero, compressed division, nontrivial `partC`, and guarded invalid final. Audit declarations.
- Axiom reports individual compilation clean. Test all three build targets together, audit logs.
- Audit numerical coefficient and tests, inspect trial results.
- Verify results from audit and timing trial; assess any need to retry actual signs standalone. Inspect documentation paths.
- All three build targets passed, 78 declarations standard only. Next: scope and cost contract documentation, ensure final guard counts and no interpreter timing claims.
- Write standalone cost contract in docs. Scope includes conservative support lemmas, no machine time claim; audit timing file and names.
- Check subprocess duration, decide whether to use fast negative fixture. Validate input and report no computed result if unavailable.
- Document certified cost and modeling boundary in COST.md. Include reproducible commands, caveats and technical proof map.
- Joint #eval of two indefinite directC runs timed out after 120s, no buffered result. Use --run with a progress log on one small indefinite example, independent of verification.
- Integrate COST status and link source map. Test doc snippets verbatim.
- Trace isolated bottleneck in Lean trial. Is data prep dominated by closure-backed LinAlg operations? Consider local proved compiler equations to materialize vectors/entries.
- Inspect trial. For side question derive fixed-rank bounds via projection past frozen labels, total positive height product, prefix recursion avoiding first-entry overshoot.
- Time a simple hardcoded order to separate cache overhead from sign test overhead.
- Need remove iterator overhead for real machines or scope. Probe shows `LinAlg.adjC` at bottleneck. Check existing arrMat/compiler routines.
- Plan verified evaluator refinement for costly dense closures via MatArr-style buffer. Check profiling markers.
- B23 improve runtime: local equalities realizing library matrix/tuple cost model with actual cached lists. No changes to old library. Probe CPU status.
- Verified buffer versions of matrix/tuple loops: explicit nonfunction storage to prevent eta-expansion on constant repeated calls. Reuse LinAlg definitions unchanged via value-and-cost equalities.
- Buffer identities: use monadic definitional equality in fastBerk and annotate array reader output rank.
- Use verified buffering for data, array-backed matrix and oracle rows. Compile with explicit equalities before recompiling callers.
- Test new buffer-backed spectral runtime on Q₁=(3,−3,1) without waiting for full rebuild. Need compare stage build time.
- Buffer costed walk states with explicit arrays. Buffer Schur matrices after each pivot, and Krylov step arrays for polynomial matrices; avoid changing reference algorithm.
- Add csimp import for store/pmoment; classC explicit matrix cache with value identity.
- Rerun full Lake audit and interpreter after buffering changes. Prior declaration charges unchanged.
- Array version of the full directC indefinite trial (3,−3,1) accepted. Test standalone positive and negative, record correct outcomes and elapsed time.
- Unbuffered pair trial had timed out; with certified array equations exact same #eval file now passed both in 6.48 s (incl. Lean startup). Add 2 indefinite guards and 4 buffer axiom checks.
- Update proof map and side argument following review; verify docs links and examples for deliverable.

## Milestone: aggregate bit ledger, 2026-12-15

Costed `Plane.directC`, `directC_val`, `directC_iff`, `directC_bit_bound`
(128576567597543894407548489978958997499002840992·Z^67), `direct_in_P`
(Z^169). See COST.md: proof is in explicit bit-weighted tick model with
local charges, not compiler, machine or Python runtime verification. All three
Lake targets succeeded together, 8874 jobs. 82 audited declarations (35 bit,
19 Laurent, 28 staged) with only standard axioms, 41 #guards (15 new), no
sorry/native_decide. Proved compiler rewrites to arrays. 2368 lines in Bit.
The projection and prefix-only variants are separate work; prefix-only fixed
rank working result at ../stop-free/PREFIX-GROWTH.md. Changes are in the
working tree only.
