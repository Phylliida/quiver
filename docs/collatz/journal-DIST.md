# journal-DIST: Collatz distance vs stopping time (Phase 0 blueprint)
(2026-11-30) Task received. Step 0: read prover log "collatz quiver.txt" 3042–3806, IDEAS.md batches 6–7,
Collatz/ Lean files, SC2 soundness chain (audit for length tracking).
- read IDEAS. Reading log 3042-3403
- read 3042-3403 (metric thm: d ≥ 4·ℓ_ref; lattice area). Reading 3404-3806
- read 3404-3806 (|b_n|_H = 2δ+1, affine isometric action, 2ℓ ≥ 4δ+2, d ≥ 4ℓ). Next: our Collatz Lean files
- audit: normalize length, reach_of_mutEquivFixG_MSC, frame_iffQ'
- audit result so far: normalize (shorter words only), pull_last (len exact), decompGen (2|site| ≤ n),
  frame_iffG refl word = (sylStack ks).reverse.map fst, all syllables full ⇒ 2|l| ≤ |ks| (weight lemma). So 4|l| ≤ d
  is achievable by length-tracking copies. Next: T1 layer (InstanceT: vTP, substLetterP, isTrivial_iff_reflP).
- group-level plan: ρ on F(Gen) affine on ℤ^K (no boundedness needed: coordinatewise bounds), ρ(t_i)=J_i (orbit
  reflection involution), ρ(s_i)=J_i·L_{a_i}, ρ(x)=−1, c ↦ +f; ρ∘θ=ρ ⇒ ρ(gθg)=ρ(g)² translation of |·|≤2 for all
  normals ⇒ 2ℓ ≥ |w(1)| = 2|f(1)−f(b_n⁻¹)|. Need 1-Lipschitz f on K (wrt t,s,b₁) with f(b_n⁻¹) ≥ δ-ish: Britton.
  Checking Group.lean proof structure for a quantitative version.
- design settled (see blueprint). Checking Map.lean names, refl/pair formula location, faithfulness lemmas
## Phase 0 DONE: docs/collatz/DISTANCE-BLUEPRINT.md written (metric audit: 4ℓ ≤ d, no step loses the word;
group bound via ℤ^K affine action with coset-reversing involutions, C = 2, ℓ ≥ |b_n|_H; quantitative Britton claim
for |b_n|_H ≥ 2δ+1; δ ≥ T−1 via functional graph; family (a) 388 recommended; headline 8T(n) ≤ d + 4;
milestones D1–D5 ≈ 1850–2550 lines, D3 highest risk). Waiting for coordinator go before Phase 1.
## Phase 1 (go received). D1: Tang/MetricSC2.lean (length-tracking copies). Reading decompGen fully.
- checking privates, full_of_symG statement, reach_of_shapeGen header, Q6Gen scale proof, reindex proof
- writing MetricSC2.lean via python extraction (decompGen, unfreeze_self, gMutEquiv_self_iff ⟹, frame_iffG ⟹)
- build D1 MetricSC2.lean (try 1)
- D1 BUILDS (Tang/MetricSC2.lean). axioms check scratch-DIST/AxiomsD1.lean
## D1 DONE: Tang/MetricSC2.lean (654 lines), refl_len_of_mutateSeq: 4ℓ ≤ d for every SC2 presentation instance.
Standard axioms (scratch-DIST/AxiomsD1.lean). No sorry. Next: D2 (Collatz/Distance.lean: δ, collatzStop, T−1 ≤ δ ≤ T).
Remaining scope after D5: upper bound (388), transfer to 196 family, stretch digit-weighted bound.
- (coordinator: carry on through milestones; message at D3 or if a statement changes.)
- D2: writing Collatz/Distance.lean (CAdj, Within ℓ n, cdist, collatzStop, cdist ≤ T, T ≤ cdist + 1 via invariant
  "∃ p, ∃ k ≤ ℓ+1, C^k p = 1" — simpler than the tree argument).
- build D2 Distance.lean
## D2 DONE: Collatz/Distance.lean (CAdj, Within, ball, cdist δ, collatzStop T, δ ≤ T, T ≤ δ+1). Builds.
- D3: studying WordProblem Tower API (tower, closure, goodness lemma) for the quantitative Britton claim.
- D3: checking Mathlib HNN Britton (ReducedWord.toList_eq_nil_of_mem_of_range) + of_mem_closure_iff_of_good
- D3 approach: graded copy of WordProblem/HNN.lean bprod/pinch argument; tower levels: outer=t, inner=s
- D3 plan refined: (1) Collatz/GradedHNN.lean: graded copy of HNNGood.mem_of_bprod_eq with cost predicate
  C x ρ m (mono, mul, pinch: C g ρ m → C (φ g) (ρ+m/2+1) 0); conclusion 2ρ'+m' ≤ 2ρ + cost. (2) BrittonCount.lean:
  levels C₀ = TS(S_ρ), C₁ = inner (s) normal forms, outer (t) graded lemma; H-words, hlen; #stable ≥ 2δ and
  #b₁ ≥ 1 via tower_good with A = ⊥ ⇒ hlen(b_n) ≥ 2δ+1 (full constant, headline +4 kept).
- build D3 part 1 GradedHNN.lean
- GradedHNN builds (axioms std). Next: BrittonCount.lean; reading Tower.ext/transport API
- BrittonCount design: generic TC cost on tower by induction on ds (like tower_good); datum_graded via θ_mem_TS_iff + adjacency
- build D3 BrittonCount.lean (try 1)
- BrittonCount fix round 1
- D3 BrittonCount BUILDS. axioms check
## D3 DONE (full constant, no fallback): Collatz/GradedHNN.lean (141 lines: graded Britton for one HNN letter),
Collatz/BrittonCount.lean (429 lines): TC tower cost, TC_claim (graded Britton over the tower by induction on data),
Aρ = T_{ball ρ}, datum_graded, heval/nStable/nB, two_mul_cdist_le_nStable, one_le_nB (tower_good with ⊥),
hlen, **hlen_bb_ge : 2 δ(n) + 1 ≤ |b_n|_H**, Lipschitz hlen_gen_mul_bound. Axioms standard (scratch-DIST/AxiomsD3.lean).
Headline constants unchanged (8T ≤ d + 4 still the target). Next: D4 (pairs + affine action ⇒ ℓ ≥ |b_n|_H).
- (coordinator: D2/D3 committed 703a671a; continue; message only at D5 or statement change.)
- D4: reading Membership.lean (refl_vec2, Lam_mul, faithful_A/B, mem_M_iff_refl) and LetterRep API.
- D4 design: abstract discrepancy lemma (pairs via prod_mem_OmegaL recursion m' = (g,g⁻¹)·m.swap; D(A,B)=ψA ψB⁻¹,
  D(m') = ψg D(m)⁻¹ ψg) in Perm (K → ℤ) with IsTr/IsAI predicates; J_g = orbit reflection via Quotient.out.
  Need generator images in K and relator checks: reading Presentation.lean (gensCG, evalW lemmas).
- D4 refined: D(A,B) := ψA·ψB⁻¹ recursion D' = (ψg D⁻¹ ψg⁻¹)(ψg)² — no θ needed explicitly; needs ψ(g)² small for
  normals and conj-invariance (letters = involutive affine isometries). Files: Tang/Discrepancy.lean (generic),
  Collatz/AffineAction.lean (instance). Checking Gen/allGens/invW/evalW/Binary API.
- build D4 generic Tang/Discrepancy.lean (try 1)
- D4 generic Discrepancy builds. Writing Collatz/AffineAction.lean (Lp, Jp orbit reflection, ψ on Gen 4, relators, normals, target)
- build D4 AffineAction.lean (try 1)
- D4 BUILDS (Tang/Discrepancy.lean + Collatz/AffineAction.lean). axioms
## D4 DONE: Tang/Discrepancy.lean (211 lines: IsTr/IsAI/CP, pairsOf, prod_refl_eq, pairsOf_eq_of_prod,
refl_len_discrepancy) + Collatz/AffineAction.lean (433 lines: Lp, Jp (orbit reflection orefl), gP/jP/letterP, ψA,
ψA_substWP, relator_isTr, normal_isTr (C = 2), ψA_target = trP(−2(f − L f)), **refl_len_ge_collatz : 2δ+1 ≤ ℓ**).
Axioms standard (scratch-DIST/AxiomsD4.lean). Next: D5 Collatz/DistanceMain.lean.
- build D5 DistanceMain.lean
## D5 DONE (headline as approved, constants c = 8, c′ = 4): Collatz/DistanceMain.lean
- src5, tgt5 n : Mat 388 (computable; casts along collatz5_size), collatz5_size : NSC2 collatzRels = 388,
  collatz5_iff : (∃ k, collatz^[k] n = 1) ↔ MutEquiv src5 (tgt5 n),
  collatz_distance_lower_cdist : 8 δ(n) + 4 ≤ ks.length, **collatz_distance_lower : 8 * collatzStop n ≤ ks.length + 4**.
- Axioms standard (scratch-DIST/AxiomsD5.lean). New files in Phase 1 so far: Tang/MetricSC2, Collatz/Distance,
  Collatz/GradedHNN, Collatz/BrittonCount, Tang/Discrepancy, Collatz/AffineAction, Collatz/DistanceMain.
- NEXT (upper bound on 388 family): blueprint section in DISTANCE-BLUEPRINT.md first (constructive identity for
  [c, b_n] from the trajectory + length-tracking forward compilation through Tang's membership and full moves).
- (coordinator: D5 committed 7e43f4e1; continue: upper-bound blueprint, then prove; message when upper bound done)
- blueprint §6 (upper bound) written. Starting U1 Tang/ForwardLen.lean
- build U1 ForwardLen.lean
- U1 DONE: Tang/ForwardLen.lean (mutate_len_of_refl: ≤ 4ℓ mutations). Next U2 Tang/MCost.lean (M-word cost → refl length; NC calculus)
- build U2 MCost.lean
- U2 DONE: Tang/MCost.lean (mval/MC/NC calculus, NC.conj, NC_gen, refl_len_of_NC: ≤ 2c reflections). Next U3 Tang/CompileN.lean (relator derivation in F_{k+1} ⇒ NC(commWP u) ≤ 108 S²)
- build U3 CompileN.lean (try 1)
- U3 DONE: Tang/CompileN.lean (dval/dsize, NC_comm_letter/word/conj/dval, NC_commWP_of_dval ≤ 52 S²,
  refl_len_of_dval ≤ 104 S²). Next U4 Collatz/Derivation.lean: RD x A S (terms A, size S) calculus with additive
  conj cost (S + |d|·A, avoids 2^T blowup); X_h (t a^h t⁻¹ ≡ a^{2h}), Y, Z_k, Q; even/odd steps; path; binary Δ;
  acceptance via relators 5–7.
- build U4 part 1 (RD calculus, X, Y, Z, Q)
- U4 part 1 builds (RD calculus, X, Y, Z, Q). Writing part 2 (steps, path, binary, acceptance, final)
- build U4 part 2
- U4 DONE: Collatz/Derivation.lean builds (RD calculus, X/Y/Z/Q, even/odd steps, path, binary, acceptance, RD_collatzWordBin). Next U5 Collatz/DistanceUpper.lean (assembly)
- build U5 DistanceUpper.lean
## UPPER BOUND DONE (388 family): Collatz/DistanceUpper.lean
- collatz_distance_upper : ∃ ks π, mutateSeq ks src5 = relabel π (tgt5 n) ∧ ks.length ≤ 416 · sizeBound n ²,
  sizeBound n = explicit polynomial in n, T = collatzStop n, M = trajMax n (largest trajectory value);
  sizeBound_le : sizeBound n ≤ 170 ((T+1)(M+1))²; collatz_distance_upper' : ≤ 12 022 400 ((T+1)(M+1))⁴.
- New files: Tang/ForwardLen (U1), Tang/MCost (U2), Tang/CompileN (U3), Collatz/Derivation (U4),
  Collatz/DistanceUpper (U5); 1079 lines. Axioms standard (scratch-DIST/AxiomsU.lean). No sorry.
- Remaining: 196-vertex transfer (both bounds), then the digit-weighted stretch (blueprint first).
- (coordinator: upper bound committed 7ee6cea9; next 196 transfer). Reading WordProblem/TwoGen.lean coding
- 196 lower bound: needs extending the affine action through the HNN overgroup + symmetric cocycle for the involution split of the stable letter — new construction (report). Doing 196 UPPER bound now (derivations map through twoGenWord, length ×30).
- build DistanceUpper196.lean
## 196 UPPER BOUND DONE: Collatz/DistanceUpper196.lean — collatz196_distance_upper (≤ 374 400 · S(n)²) and
collatz196_distance_upper' (≤ 10 820 160 000 ((T+1)(M+1))⁴) for collatzSourceSC2 / collatzTargetBinSC2 n.
Derivation mapped through twoGenWord (length ×30). Axioms standard (scratch-DIST/AxiomsU196.lean).
## 196 LOWER BOUND: statement change needed (see report). Obstacle: the discrepancy argument needs an affine
isometric action of Tang's free group on the 2-generator T1 letters with involutive letters. Through the HNN
coding a_j ↦ w_{j+1}(a, t): extend ρ_5 (an action of P₀ = K₀ * ⟨c⟩) to K = HNN(P₀ * F(a,b)) — possible
(permutation part by HNN intertwiner on cosets; cocycle τ(t) = θ solving (1 − L_{y_i})θ = τ(y_i) on free B-orbits),
but the T1 involution split of the stable letter needs θ ∘ φ_t = θ ∘ t (symmetry under t's coset reversal), which
the B-orbit construction does not give. Plan options listed in the report.
- blueprint §7 (196 transfer plan) written. Reporting to coordinator (upper done; lower needs decision).
- 196 lower bound: attempting after all (statement unchanged). Plan: Ω = K (TwoGen HNN group over KP), ψ(a)=L_a, ψ(t)=(L_t,θ), θ(x)=c(ζ_x)(x) (Shapiro coboundary on free Z-orbits). Reading TwoGen.lean structure + AffineAction.lean + Discrepancy.lean API.
- 196 lower design (refined): Ω = K2 = HNN(KP ∗ F(a,b); y_i=b^{-i}ab^i ↦ z_i=g_i a^{-i}ba^i, i ≤ 5), g = (1,a,b,t,s,1).
  ψ(a)=L_α, ψ(t)=gT=trP θ ∘ L_τ. θ(x) = Φ(ζ_x)(0)(x), Φ = lift(e_i ↦ L_{z_i}, e_5 ↦ trP F ∘ L_{z_5}) on F6, ζ_x from
  free Z-orbits (fB_inj + of_injective) ⇒ θ − L_{z_i}θ = δ_{i5}F. Generic lemma evalW_wW_of ⇒ ψ(w_{j+1}) = gP5 j.
  Letters: x↦−id, pad↦J_α, J_α L_α; t₀↦U = (z↦−z∘φ_τ + u), s₀↦U·gT; u(τ^n r) = Σ_{i<|n|}(θ(τ^{i+1}r) − θ(τ^{−i}r)).
  τ infinite order via HNN lift to ℤ. Writing Collatz/AffineTwoGen.lean.
- wrote Collatz/AffineTwoGen.lean (~560 lines); building
- AffineTwoGen builds (refl_len_ge_collatz2). Next: DistanceMain196.lean headline
- wrote Collatz/DistanceMain196.lean; building
## 196 TRANSFER DONE (2026-11-30): Collatz/AffineTwoGen.lean (711 lines, refl_len_ge_collatz2),
Collatz/DistanceMain196.lean (collatz196_distance_lower: 8T ≤ d + 4; collatz196_distance both bounds;
collatz196_distance_fin + collatz196_iff on Fin 196), Collatz/DistanceUpper196.lean (≤ 374400 S(n)²).
Axioms standard (scratch-DIST/Axioms196.lean, AxiomsU196.lean). Blueprint §7 updated. Next: digit-weighted stretch blueprint.
- (coordinator: 196 committed; write digit-weighted stretch blueprint + feasibility verdict, send before attempting). Locating prover log 'collatz quiver.txt'
- Stretch analysis (prover log 3807–4222 read): log's theorem is for the TERNARY 6-gen group (carry p a p⁻¹ = a³ free),
  A_joint(u_n) = 2Δ+2δ+1 via van Kampen band argument; transfer via bi-invariant metric ν (whose key inequality IS the
  band theorem) + a P,Q,R_i two-generator encoding. Our 388/196 presentation compresses with t itself: W_{2m} = t W_m t⁻¹,
  so halving costs 1 cell; u_{2^k} has an explicit proof with 3k+1 relator uses, S(2^k)=Θ(k²) ⇒ any area-type invariant
  (incl. affine discrepancy) caps at O(k): digit-weighted Ω(S) unattainable for committed families. Odd steps are unary
  (s-corridor carries (a²)^m) ⇒ natural statement for our families is value-weighted (research). Writing §8 verdict.
- §8 written (verdict: unattainable for committed families by area-type invariants; ternary route out of reach; options A–D). Reporting to coordinator; not attempting.
- (coordinator 2026-12-01: pursue ternary/band route. Me: G_tern, λ/Δ, SC2 family+iff, transfer d ⇒ area ≤ c·d, assembly. First BAND-BLUEPRINT.md w/ interface.) Studying how the repo proves MutEquiv ⇒ IsTrivial (non-quantitative converse) for the transfer.
## BAND ROUTE (2026-12-01). Key design findings:
- Transfer (reflection word → derivation): letters act on X = (Bool × P → F(k+1)) (P = a group where relators hold,
  generators of infinite order) by "wreath" maps z ↦ y(q)·z(σ q). A_j acts by (A z)(tt,ω) = a_j z(tt, ā_j⁻¹ω);
  J_j z (tt, ā^m r) = a_j^{2m} z(tt, ā^{−m} r) (solves J A J = A⁻¹ with J² = 1 — NO θ-twist, unlike swap tricks);
  x swaps sheets. Cheap β Φ := pointwise left mult by elements of area ≤ β(sheet). pairsOf ⇒ ψ(commWP u) cheap with
  β ff + β tt ≤ 2ℓ; sheet ff value = u, sheet tt = u⁻¹ ⇒ area(u) ≤ ℓ ≤ d/4. Generic in rels.
- G_tern model needs ℤ[1/3] (with ℚ the s-datum makes everything connected). Index set Γ = ℤ[1/3] ⋊ ℤ (levels);
  extended graph on ℤ[1/3] is functional (x ↦ x/2 or 3x+1 by numerator parity) ⇒ component of 1 ∩ ℤ = compOne.
  Base B3 = F(Γ) ⋊ Γ, θ M c, TS S over Γ; S = {(x,0) : x ∈ C₁}. Tower machinery generic.
- Writing docs/collatz/BAND-BLUEPRINT.md (interface first), then Collatz/Tern/Defs.lean.
- BAND-BLUEPRINT.md written (interface §1). Writing Collatz/Tern/Defs.lean (interface defs).
- Tern/Defs.lean builds (Z3, Γ, ternRels, ternWord, lam3, DeltaW). Other agent added BAND-BLUEPRINT §8 (plan 8-13k lines; needs Cext/ext_comp_iff + model). Next: Tern/Graph.lean.
- Tern/Graph.lean builds (ext_comp_iff). Wrote Tern/Base.lean; building.
- Tern/Base.lean builds. Wrote Tern/Group.lean (collatz3_ac); building.
- Tern/Group.lean builds (collatz3_ac). Wrote Tern/Presentation.lean; building.
- Tern/Presentation.lean builds: isTrivial_ternWord_iff, gens3_inf (standard axioms). Next: Tern/Quiver.lean (620-vertex family).
## MILESTONE B1+B3 (G_tern + 620 family) DONE: Tern/{Defs,Graph,Base,Group,Presentation,Quiver}.lean; tern_iff, isTrivial_ternWord_iff, collatz3_ac, gens3_inf standard axioms (scratch-DIST/AxiomsT1/T2). Next: B4 transfer Tang/AreaTransfer.lean.
- B4 design: file Collatz/AreaTransfer.lean (namespace Collatz; reuses generic orep2/oexp2/orefl2 from AffineTwoGen). wr y σ wreath perms, IsW, Cheap (AreaLE budgets per sheet), disc recursion, letters JJ/AA/X, read-off. Writing.
- wrote Collatz/AreaTransfer.lean (~560 lines); building
- AreaTransfer.lean builds: area_of_mutateSeq (577 lines, std axioms). Wrote Tern/Transfer.lean (tern_transfer).
## MILESTONE B4 (transfer) DONE: Collatz/AreaTransfer.lean area_of_mutateSeq (generic) + Tern/Transfer.lean tern_transfer (std axioms). Blueprint §5 file name: Collatz/AreaTransfer.lean (not Tang/).
- Next: Tern/Lambda.lean (Δ basics: wwithin_within, exists_wwithin_iff, cdist_le_deltaW; λ bounds via heights). Then ext-walk ≥ DeltaW lemma (projection π(x) = first integer on forward orbit) for the band agent.
- wrote Tern/Lambda.lean; building
- Tern/Lambda.lean builds (lam3_ge_log, lam3_le_log, cdist_le_deltaW, exists_wwithin_iff). Next: Tern/ExtWalk.lean (extended weighted walks ≥ DeltaW via first-integer projection) for band agent; then Tern/DistanceMain.lean (conditional on BandLower Prop).
- ExtWalk.lean (deltaW_le_ext) + Tern/DistanceMain.lean (conditional assembly) build. Blueprint §0 status added. Next: Tern/Digits.lean (Δ ≥ 𝒮 − 8 via separating-edge potential; d = Ω(𝒮) conditional).
## DIST SIDE COMPLETE except unconditional assembly (blocked on band_lower). Tern/Digits.lean: Phi potential
(hitting time of {1,2,4}) ≤ every weighted walk ⇒ Φ ≤ Δ; wtI m ≥ 1 + log₃ m (m ≥ 3) ⇒ 𝒮(n) ≤ Δ(n) + 6;
tern_distance_digits_of_band: 8𝒮 ≤ d + 44. All std axioms (scratch-DIST/AxiomsB5.lean). Total new: 2610 lines
(Tern/*.lean + AreaTransfer.lean). Exact λ formula not done (bounds λ = Θ(log) suffice); offered as optional.
- (coordinator 2026-12-01: take diagram-free half of band_lower: (1) c-uses ≥ 2δ+1 via affine action; (2) |b_n|_H ≥ 2δ+1 port of D3 to tern3Tower; (3) K-structure algebra (K free, index maps, reduced-letter descent, cost ≥ 2λ+1). First §8a interface.) Reading BrittonCount/GradedHNN.
- §8a interface written in BAND-BLUEPRINT.md (Britton.lean, CUses.lean, KStruct.lean statements).
- wrote Tern/Britton.lean (D3 port); building
- Tern/Britton.lean builds (hlen3_bx_ge, heval3_length_ge, hlen3_gen_mul_bound). Writing Tern/CUses.lean.
- Tern/CUses.lean builds (c_uses_ge). Writing Tern/KStruct.lean.
## §8a ITEMS DONE: Tern/Britton.lean (hlen3_bx_ge, heval3_length_ge, hlen3_gen_mul_bound, cdist_le_ext), Tern/CUses.lean (c_uses_ge), Tern/KStruct.lean (K3, reduced-letter lemmas, mem_toWord_θ3, side_cost_ge), Tern/BandSplit.lean (bandLower_of_ts). Std axioms (scratch-DIST/Axioms8a.lean).
## NORM ROUTE (2026-12-01): coordinator task — 56 (Collatz) / 64 (KLR) vertices. Reading docs/size-reduction/NORM-ROUTE-BRIEF.md.
