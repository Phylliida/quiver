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
