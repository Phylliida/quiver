# Journal: formalizing Tang, "Undecidability of Quiver Mutation Equivalence" (arXiv 2611.00158v2)

## Current state (2026-11-20)
- User question: "what would it take to formalize this in Lean? We already have some stuff in quiver-mutation."
- Source extracted to session scratchpad (hexsrc/Quiver_Mutation.tex, 1271 lines). Read in full.
- Paper: Thm 1.1 mutation equivalence (up to relabeling) is r.e.-complete, even with a fixed all-even source.
  Thm 1.2 strongly NP-hard (reduction from X3C).
- Structure: §2 group theory (halting set K -> H -> Higman embedding G -> involution-generated G0 ->
  E, fibre product M ⊂ F×F (Mikhailova-type) -> ping-pong embedding F ⊂ Γ(4) ⊂ SL2(Z) -> reflections r_g in O(J), eq (membership));
  §3 W = *_m (C2×C2) acting by reflections on Gram D; faithfulness; stabilizer of S; eq (frame);
  §4 kernel-vector transport, charge conservation, commuting, Lemma 4.1 normalization;
  §5 Prop 5.1 core (pair moves); §6 4-vertex gadget fixing frozen–frozen block; §7 unfreezing via triangles + row gcd + primes;
  §8 assembly; §9 X3C reduction (growth/fork argument after Warkentin, defect vectors ℓ_R).

## Plan
1. Inventory existing Lean (quiver-mutation/lean): mutation defs, relabel, glue/components, E_k formula.
2. Inventory Mathlib (local copy): ping-pong, CoprodI normal form, PushoutI, HNNExtension, computability (RePred, ManyOneReducible, halting).
3. Quick literature check: any Lean/Coq formalization of Novikov–Boone / Higman embedding.
4. Write assessment (ASSESSMENT.md here) + answer user.

## Log
- 2026-11-20: started; paper read.
- 2026-11-20: inventory done.
  * Ours: Basic.lean (Mat, mutate, mutateSeq, relabel, relabel_mutate), ReflClass.MutEquiv (∃ ks π), Glue.lean
    (block-diag glue, mutateSeq_glue, disconnected_split), ConnMut (connectivity invariant), NZ.lean
    (mutate_eq_transpose_mul_mul = the E_k identity of Tang §4). decideME_iff needs MutationAcyclic B1 -> no clash
    with Tang (his classes are not mutation-acyclic).
  * Mathlib (local copy): CoprodI + ping-pong (lift_injective_of_ping_pong, FreeGroup.injective_lift_of_ping_pong),
    PushoutI normal form (of_injective), HNNExtension (of_injective, Britton's lemma), PresentedGroup,
    Group.IsFinitelyPresented, Computability: halting_problem, REPred, ManyOneReducible/Equiv.
    MISSING: Higman embedding, Novikov–Boone, any word-problem undecidability, P/NP / poly-time reductions.
  * Next: web search for existing formalizations of Novikov–Boone / Higman embedding / Cook–Levin in Lean.
- 2026-11-20: web: lean-lang.org/eval lists Novikov unsolvability + Boone–Higman (easy dir) as OPEN formalization
  problems (Mathlib has HNN/Britton, PresentedGroup, IsFinitelyPresented, computability, but no TM->group simulation).
  Complexitylib (SamuelSchlesinger, reservoir) has SAT/3SAT NP-complete on multi-tape TMs; no X3C.
  Read-through found no errors; terse spots: Prop 5.1 reverse induction bookkeeping, §9 excursion/block argument.
  Next: quick numeric sanity check (scratchpad) of §6 gadget table and §9 YES word on a tiny X3C instance; then ASSESSMENT.md.
- 2026-11-20: sanity checks passed (gadget ±8; §9 YES word exact on N=61 instance). ASSESSMENT.md written. User offered their Britton's lemma formalization (Mathlib already has Britton; useful only for Phase 2 — asked what else it contains). STOP POINT: awaiting user decisions (axiom choice, scope, workflow).
- 2026-11-20: user chose HIGMAN as the Phase-1 axiom. Side question: "could this encode Conway's Game of Life into a quiver?"
  Ideas: (a) via r.e.-completeness: "Life pattern P dies / lights cell (0,0)" is r.e.-complete, so P ↦ X_P with
  P dies ⟺ X_P ~ B0 exists (computable both ways) but it goes through TM + Higman: no visible Life.
  (b) direct dynamics: frozen rows update by integer ReLU rule q_j += [q_k]+[b_kj]+ − [−q_k]+[−b_kj]+.
  Tang's pair move (mates s0,s1 with opposite columns) restores B up to swapping s0,s1. Row values (d0,d1) on the
  pair: neighbour t gets |e|([d0]+ − [−d1]+) or |e|([d1]+ − [−d0]+), with e = b_{s0 t}. Linear (|e|·d) iff d0 = d1 (Tang),
  ReLU-splitting if d1 = 0. ReLU circuits compute the Life rule exactly (1[s=3] = [s−2]+ − 2[s−3]+ + [s−4]+).
  Obstacle: mutation is an involution, so the dynamics is a bijection and Life isn't; needs a history/garbage register
  (Bennett/Toffoli) or a reversible universal CA (Critters / Margolus billiard-ball, a block CA = commuting pair moves!).
  Precedent: ultradiscretized discrete KdV/T-systems (cluster mutation dynamics) give the box–ball CA.
  Checking the pair-move ReLU formula numerically now.
- 2026-11-20: pair-move ReLU formula CONFIRMED numerically (3000 random quivers: B restored up to swap; mates -> (-d0,-d1);
  neighbour t gets |e|([d0]+ - [-d1]+) if e=b_{s0t}>0, |e|([d1]+ - [-d0]+) if e<0).
  User goal refined: quiver runs Life with NO SHORTCUTS (only way from gen 1 to gen 4 is via gens 2,3).
  Thoughts: registers necessary (mutation reversible) but not sufficient; need rigidity = move system deterministic
  both ways (one live forward + one live backward move; every other mutation starts a dead-end excursion).
  Tang tools: Lemma 4.1 potential + §9 growth/excursion erasure. Tang's W is free (all moves always legal; many words
  reach the target = word problem) -> opposite of what we want; need gating by control state like §9 cubes.
  Caveats: only modulo backtracking + commuting far-apart mutations (light cone) unless a global clock adjacent to all
  cells; relabelling + torus symmetry could give shortcuts -> make cells distinguishable (gcd/prime labels).
  History register idea: 3-vertex cyclic quiver, weights >= 2, non-mutation-acyclic (ABBS): mutation graph is a
  3-regular tree with unique descent edge = binary STACK (push 0/1 = mutate one of the 2 non-descent vertices, pop = descent).
  Reversible CA simulating Life: Toffoli 1977 ((d+1)-dim reversible CA simulates any d-dim CA); Morita 1995 (1D, finite
  configs); Critters/BBMCA (Margolus) reversible + universal. (Web search failed: session limit; citations from memory.)
- 2026-11-29: user re-asked "what would it take to Lean-formalize 2611.00158v2" (same v2, hexagonmath link). Re-checked:
  Basic.mutate/mutateSeq/relabel, ReflClass.MutEquiv, NZ.mutate_eq_transpose_mul_mul still present; local Mathlib still
  has no Novikov–Boone/Higman (has HNNExtension+Britton, Computability/TMToPartrec, Halting, Reduce, RE).
  Update vs ASSESSMENT.md: zero-axiom policy (set 11-20, after the Higman choice) means the Higman axiom can only be
  temporary. Recommended route to zero axioms: replace Tang's §2 front end (K -> H -> Higman -> G) by Novikov–Boone in
  m-complete form via Aanderaa–Cohen modular machines (Stillwell, Bull. AMS 6 (1982)) on top of Mathlib's Britton +
  TM2 compilation of Partrec; rough guess 7–12k lines vs 15–30k for Higman embedding (estimate, not checked in detail).
  Open decisions unchanged: scope (Thm 1.1 only vs + Thm 1.2 core), workflow (ST-style one agent per milestone).

## 2026-11-29 — GO: zero-axiom formalization of undecidability
User: "that plan sounds good, the goal is to have no axioms (besides standard lean axioms) and show that quiver
mutation equivalence is undecidable. And eventually, to use this to encode arbitrary programs into quiver mutation
equivalence problems (though that doesn't need to happen immediately)".
Decisions: scope = Thm 1.1 only (no X3C). No axioms at any stage: Tang §2 front end replaced by Novikov–Boone (m-complete
form) via Aanderaa–Cohen modular machines (Stillwell 1982). Design rule for the future "program -> quiver compiler":
every construction is a top-level computable `def` (no data hidden in ∃), ∃-theorems are corollaries.
Workflow (ST-style, cap 2 agents): two independent tracks in parallel —
  Track Q: Tang §§2(after G)–8 quiver/group reduction (T1–T7) in lean/QuiverMutation/Tang/
  Track N: Novikov–Boone (Mathlib TM chain -> modular machine -> f.p. group, Britton) in lean/QuiverMutation/WordProblem/
Interface (fixed by coordinator): finitely presented group on Fin k with a computable word map f, A n ↔ [f n] = 1
for every REPred A.
Plan: (1) fetch sources into docs/papers/{tang-2611.00158v2,stillwell-1982-word-problem}; (2) two blueprint agents
(BLUEPRINT-Q.md, BLUEPRINT-N.md); (3) review; (4) one agent per milestone per track; coordinator reviews + commits.
- 2026-11-29: sources fetched (docs/papers/tang-2611.00158v2, simpson-2005-slick-word-problem; Stillwell blocked by AMS bot check).
  Tang §2 read: after Higman only "G f.p. + computable n ↦ word, trivial ⟺ n ∈ K" is used -> interface confirmed.
  INTERFACE.md written (Track N exports nbGens/nbRels/nbWord/nbWord_spec/nbWord_computable/novikovBoone;
  Track Q exports tangN/tangB0/tangQuiver/... over Nat.Partrec.Code). Launching blueprint agents N and Q in parallel.
  Known Track N barriers: Simpson leaves TM -> modular machine "to the reader"; needs halting with EMPTY tape (unique
  final config); machine must act on Z² (T^{MN}_{ab} uses u,v ∈ ℤ); T free on t(α,β) needed for T_M good;
  Mathlib HNNExtension has one stable letter (iterate); exists_code is non-uniform (use one universal code via eval_part).
- 2026-11-29: blueprint agents launched (background, both general-purpose): N -> BLUEPRINT-N.md (journal-N-blueprint.md,
  probes lean/scratch-N/), Q -> BLUEPRINT-Q.md (journal-Q-blueprint.md, probes lean/scratch-Q/). Next: review both,
  reconcile with INTERFACE.md, then queue milestone agents (≤2 at once, one per track), coordinator reviews + commits.
- 2026-11-29: BLUEPRINT-N.md done (891 lines; N1–N8, ≈4.5–7k lines; critical path N5→N6→N7→N8). Coordinator review:
  checked by hand §2.3 simulation (move R/L in both forms, write via back state), §2.4 cleanup (virgin 0 / blank 1,
  gl+er phases, δ 0 0 = none), §2.7–2.9 (θ, retraction-based goodness of T_M, one-letter good-subgroup lemma via
  ReducedWord/Britton, towers, ac_main). No problems found. Probes in lean/scratch-N/ (Probe4–7 reusable).
- 2026-11-29: Q blueprint agent died of an API safeguard error (reasoning_extraction) just before writing; journal had
  all decisions -> resumed it via SendMessage. Launched N5 milestone agent (HNN.lean + Tower.lean) in the other slot.
  Serial order for Track N (one slot per track once Q milestones start): N5 → N2 → N4 → N6 → N7 → N1 → N3 → N8.
- 2026-11-29: user pointed to ~/math/priorgroupforms/ (their earlier Britton's lemma + related formalization). Inventorying for Track N reuse (N5 running).
- 2026-11-29: ~/math/priorgroupforms inventory: NOT Lean/Mathlib — Bend (Britton), Verus (Z3) and Tactus (Verus → Lean
  backend) group/computability crates. Tactus-group-theory AGENDA: Britton verified; Aanderaa–Cohen Theorem 1
  ([k,t(α,β)]=1 ⟺ (α,β)∈H₀(M)) machine-checked ("LAYER 1 COMPLETE"); Higman layer in progress (goal: explicit ZFC group).
  Code not importable (own word/group model, different toolchain; Mathlib already has Britton). Useful: A–C original
  paper (copied to docs/papers/aanderaa-cohen-1980-modular-machines), Miller CGT notes, Cohen's book (path in README);
  their docs = fallback design reference for N4/N6 (T-freeness + faithfulness were their expensive parts:
  docs/t-freeness-scope.md, e2c-property-ii-design.md, e2d-tower-peel-plan.md, aanderaa-cohen-construction.md).
  Our blueprint makes T-freeness free (semidirect model) and faithfulness = one-letter good lemma + retraction.
  A–C §1 cross-check: matches BLUEPRINT-N §2.3; A–C assume blank-tape halting via ref [18]; our virgin/blank digits
  replace that citation. Mention the A–C PDF in N3/N6 prompts.
- 2026-11-29: N5 reported done (HNN.lean 178, Tower.lean 225). Reviewing: grep sorry/axiom, rebuild, axioms, statements.
- 2026-11-29: N5 reviewed (no sorry, build clean, std axioms, statements = blueprint) and committed. Next: N2 via the same agent (SendMessage).
- 2026-11-29: BLUEPRINT-Q.md done (Q0–Q12, ≈13.6k lines, crit path Q0→Q2→Q4→Q6→Q11→Q12; intermediate rowOrbit_iff_mutEquiv in Q6). Reviewing deviations from paper (§2 perm reps, 5.1 invariant, §6 shift, §7 scales).
- 2026-11-29: BLUEPRINT-Q review: §0.3 deviations sensible; §2.8 checked by hand (coset-reversal T_a: a^jρ ↦ a^{-j}ρ,
  (T_a L_a)²=1, χ∘subst = left regular rep, N ≤ ker χ, isTrivial_iff_mem_N both ways; mem_N_iff_mem_M both ways incl.
  conjugation by Δ(θ g⁻¹); faithfulness both cases incl. C E01 = 0 ⇒ det C = 0); §2.5.4 gcds (≤K*, 4p_f, 4p_f²) + P1–P3 +
  p_f = Pb + idx ✓; row gcd invariance ✓. Prop 5.1 / Lemma 4.1 / §6 details to be checked at milestone review.
  Committed. Q0 -> continue the Q blueprint agent (user rule: reuse finished helpers). Q order: Q0..Q6, Q7..Q12.
- 2026-11-29: N2 reviewed (no sorry/noncomputable, IsTrivial verbatim, build clean, std axioms, #eval sanity) and committed. Next: N4 via the N agent.
- 2026-11-29: side idea (user: "consistency of zfc would be fun"): follow-ups after the main theorem —
  (a) Con quiver: X ~ tangB0 ⟺ ZFC ⊢ ⊥ (needs ZFC syntax + decidable proof checker as a Nat.Partrec.Code);
  (b) "unprovable inequivalence": via G2 would need ZFC to prove our whole reduction internally (impractical);
      Gödel-sentence variant instead: Kleene fixed point (Mathlib Nat.Partrec.Code.fixed_point) gives c with
      X_c ~ B0 ⟺ T ⊢ "X_c ≁ B0"; Σ₁-completeness of T + Con(T) ⇒ X_c ≁ B0 true but T-unprovable. Feasible for
      arithmetic T via Foundation (LO.*, Σ₁-completeness, G2 for Δ₁ theories ⊇ IΣ₁); ZFC needs arithmetic interpreted.
  Not started; user hasn't asked for it yet.
- 2026-11-29: N4 reviewed (BaseGroup.lean 351, no sorry, build clean, std axioms) and committed. Next: N6 via N agent.
- 2026-11-29: Q0 reviewed (RowOrbit 237 + GMat 542, no sorry/noncomputable, build clean, std axioms) and committed. Next: Q1 via Q agent. Plan: when Track N frees its agent, it takes Q7–Q10 (independent of Q1–Q6).
- 2026-11-29: N6 reviewed (AanderaaCohen.lean 192; ac_main = blueprint statement, std axioms) and committed. Next: N7 via N agent.
- 2026-11-29: Q1 reviewed (Normalize.lean 476; normalize/normalize_strict/pull_last statements = Lemma 4.1 as needed by 5.1/7.1; build clean) and committed. Next: Q2 via Q agent.
- 2026-11-29: N7 reviewed (Presentation.lean 415; isTrivial_commWord for every modular machine, presRels computable, std axioms) and committed. Next: N3 via N agent, then N1, N8.
- 2026-11-29: Q2 reviewed (MainComp 216 + PairMove 245; shape_pairMove, reach5_of_rowOrbit; build clean) and committed. Next: Q3 via Q agent (context ~540k; still reusing per user rule).
- 2026-11-29: N3 reviewed (Simulate.lean 460; sim_halts_iff vs UnivTable.Halts = TM0 eval Dom; std axioms; toy #eval trajectory ends at (0,0)) and committed. Next: N1 via N agent.
- 2026-11-29: Q3 reviewed (Core.lean 315; reach5_iff_rowOrbit = Prop 5.1; build clean) and committed. Next: Q4 via Q agent.
- 2026-11-29: N1 reviewed (Universal.lean 309; univTable_spec; noncomputable confined to univTable + list in header; AllN smoke test compiles) and committed. Next: N8 via N agent.
- 2026-11-29: Q4 reviewed (Gadget.lean 764; mutEquivFix_iff_reach5; decide only; build clean) and committed. Next: Q5 via Q agent (context ~630k).
- 2026-11-29: N8 done -> TRACK N COMPLETE. Coordinator check (lean/scratch-coord/CheckN.lean): INTERFACE statements restated
  verbatim typecheck against nbWord_spec / nbWord_computable / novikovBoone; IsTrivial = interface def by Iff.rfl; no sorry in
  WordProblem/; all three: [propext, Classical.choice, Quot.sound]. Track N = 11 files, 2713 lines (est. 4.5–7k).
  Only noncomputable data: univTable (list in Universal.lean header). Next: N agent -> Q7 (Frame.lean, §3).
- 2026-11-29: Q5 reviewed (Unfreeze.lean 658; unfreeze_forward/backward = Prop 7.1, hyps hold/hfr to come from gcds in Q6; build clean) and committed. Next: Q6 via Q agent.
- 2026-11-29: Q6 reviewed (QuiverReduction.lean 386) and committed: INTERMEDIATE THEOREM Tang.rowOrbit_iff_mutEquiv
  (EHyp E, PHyp E p, e : I7 ≃ Fin N): RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7 E p X)) (reindex e e (M7 E p Y));
  std axioms (scratch-coord/CheckQ6.lean). Blueprint error fixed by agent: mutEquivFix_scale_iff needs PHyp (p_f = 0 kills
  row f). Plan: Q agent Q8 → Q9; other agent Q7 → Q10; then Q11, Q12.
- 2026-11-29: Q7 reviewed (Frame.lean 827; frame_iff = eq. (frame); build clean, std axioms) and committed. Next: Q10 via the former-N agent.
- 2026-11-29: user asked about an NP-complete quiver problem. Answer: Tang Thm 1.2 = strong NP-hardness (X3C, §9), not
  NP-membership (unbounded problem is r.e.-complete). Natural NP-complete variant: BOUNDED mutation equivalence
  (Q, Q', L unary, entry bound B): ∃ word of length ≤ L, all intermediate entries ≤ B, + permutation. In NP trivially;
  NP-hard via §9 IF an a-priori polynomial bound on intermediate entries along Tang's YES word (controls of S, 4 copies,
  q, controls reversed; length 2K+5, l.1160) holds for every subset S — not yet checked. Lean: §9 core ≈5–9k lines reusing
  Q0/Q1; P/NP framework not in Mathlib.
- 2026-11-29: Q10 reviewed (IntPrimrec 179 + REMutEquiv 151; instPrimcodableMat, rePred_mutEquiv; build clean) and committed.
- 2026-11-29: plan: former-N agent idles until Q8 lands; then Q agent -> Q9, former-N agent -> Q11 data defs (KT..quiverOf, phyp_pT, quiverOf_skew; need only Q6,Q7,Q8) + Q12 Computability.lean; then Q11 isTrivial_iff_mutEquiv (needs Q9) + Q12 Main.lean.
- 2026-11-29: Q8 reviewed (PingPong 250 + Words 193; phi_injective, phi_mem_gamma4, wmat_eq_phi, frameHyp_vT; build clean) and committed. Dispatch: Q agent -> Q9 (incl. wmat_invW); former-N agent -> Instance.lean data part + Computability.lean.
- 2026-11-29: coordinator wrote+committed Tang/Lam.lean (Lam, LT rels u) to avoid duplicate defs between Q9 and Q11 agents.
- 2026-11-29: user asked for algorithmic insights. Found: kernel-vector descent (Tang Lemma 4.1 + crit_pair + commutation) gives unique strict source + decidability for even quivers with positive 1-dim kernel and strict budgets; numerics 1500/1500 (docs/kernel-descent/NOTE.md, kdesc.py). Not started in Lean.
- 2026-11-29: Q11 data (Instance.lean 149) + Q12 Computability.lean 222 reviewed (quiverOf computable, size 1160 for k=1 rels=[]; quiverOf_affine; primrec_quiverOf_YT; build clean) and committed. Waiting for Q9; then former-N agent finishes isTrivial_iff_mutEquiv + Main.lean.
- 2026-11-29: Q9 reviewed (Membership.lean 685; isTrivial_iff_refl; only private proof-only noncomputable defs; build clean) and committed. Final: former-N agent -> isTrivial_iff_mutEquiv + Tang/Main.lean. Q agent retired (context ~840k).
- 2026-11-29: Q11 iff + Q12 Main done -> PROJECT COMPLETE. Coordinator final check (scratch-coord/CheckFinal.lean): six INTERFACE statements verbatim, definitions printed (mutate/mutateSeq/relabel/MutEquiv/IsSkew), all six theorems [propext, Classical.choice, Quot.sound]; no sorry/axiom/admit/native_decide/implemented_by/extern in Tang/ or WordProblem/. Total 9343 lines. README.md written.
