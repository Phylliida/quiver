# NPH — strong NP-hardness of mutation equivalence (Tang §sec:strong-np)

## Goal
Formalize Tang (hexagon:2611.00163 / arXiv-style id 2611.00158v2, Thm `thm:strong-np`, §"Exact cover and
strong NP-hardness", tex lines 800-1163): X3C instances, computable reduction to (source, target) skew
matrices with polynomial order/entry bounds, correctness (exact cover ⇔ MutEquiv), poly-time reduction
statement (Costed monad of `DecideCost.lean`). Lean dir `lean/QuiverMutation/TangNP/`. Standard axioms
only, unconditional.

## Current state (2026-12-07, COMPLETE)
All goals done; 17 files, 4284 lines in `lean/QuiverMutation/TangNP/`; no sorry/axiom/native_decide.
Build: `lake build QuiverMutation.TangNP.CheckAxioms` (succeeds; every headline theorem depends only on
propext, Classical.choice, Quot.sound). Scratch file retired to `lean/old/TangNP/scratch/T1.lean`.

Headline: `TangNP.tang_strong_np` (Main.lean) bundles
1. `tangReduce_correct`: ∀ I : X3C, I.HasExactCover ↔ MutEquiv (tangReduce I).2.1 (tangReduce I).2.2;
2. `tangReduce_skew`, `tangReduce_even` (even skew-symmetric outputs);
3. `tangReduce_order` (N ≤ m₀+23K+20), `tangReduce_order_main` (N = m+21K+12, Tang's order);
4. `tangReduce_entry_le_N` (|entry| ≤ 400 N³), `X3C.X_entry_le/Y_entry_le` (Tang's max{a²K/2,2aKM,G}),
   `tangReduce_entry_le` (≤ 400(K+1)³);
5. `tangReduceC_val`, `tangReduceC_cost` (Costed program of DecideCost.lean, ≤ 10⁵(m₀+K+1)³ steps);
6. `unarySize_le` (unary output size ≤ 10⁶(m₀+K+1)⁵).
Also `X3C.isExactCover_iff` (definition = "K members partition E"), `X3C.coverWord_length` (2K+5).

File map: Basic (corr signs, Indep/gmutateSeq_perm, RowDvd/RowGcd invariance) · Cube (PA, PAout) · Rows
(RD, MA, MAO, OS1-OS4, Psi, ell_Psi) · Growth (GF, G-U/G-O/G-I) · Excursion (block_lemma, excursion) ·
Forms (4 growth forms, Big) · Tracked (Reach, Tr, tr_step, tracked_closed) · PingPong · Endpoint
(reach_defect, endpoint_shape, ClassPres, no_direction) · Freeze (unfreeze_forward_perm) · Defs (X3C,
Tang's B/clone/X0/Y0/X/Y, X0_eq, Y0_eq) · Gcd (rowGcd_attach) · Instance (main_no, main_yes) ·
Reduction (Fin N, tangReduce, bounds) · Cost · Main · CheckAxioms.

Gaps in Tang found: none affecting the theorem. Notes: (i) Tang applies Prop 7.1 with permuted frozen
indices; Track Q's `unfreeze_forward` requires fixed frozen indices → generalized as
`unfreeze_forward_perm` (same proof, endpoint step adapted). (ii) The "every element covered" edge case
is not needed by the main-case proof (row gcd of r_e is 2M regardless: gcd(2aM, 2M²) = 2M as
gcd(a, a+1) = 1); kept because it is Tang's reduction. (iii) Tang's "excursion cannot reach a control
cube" (independence / weight arguments) replaced by one monotone invariant `Big` (a nonzero
control-control entry or a control-output entry > a), which the endpoint lacks.

## Proof design (my route; faithful theorem, Tang's construction verbatim)
Notation: h = a/2 = 2(K+3), a = 2h, M = 2h+1, G = 2M². Types: Ctrl = Fin m, Out = Option (Fin 4)
(none = q, some j = clone p_j), V = Ctrl ⊕ Out (principal), Data = Option (Fin (3K)) (none = r₀),
Old = V ⊕ Data, Full = Old ⊕ Tri Data (Tang.attach with G).
Row data ρ r = (U : Ctrl → ℤ, c, d): base_A(ρ,δ) has principal X0-principal (u→p_j: -h, u→q: 2h,
p_j→q: -2h²K), data row r: u_i ↦ -U_i, p_j ↦ c, q ↦ d, data-data δ.
* MA S ρ δ = state after mutating control set S (explicit); MAO S T ρ δ (|S|=K) after outputs T.
  One-step lemmas OS1 (control), OS2 (output), OS3 (MAO S ∅ = MA S), OS4 (MAO S univ = -MA S (Ψ_S ρ) (-δ)).
* Ψ_S explicit; defect ℓ_R(U,c,d) = 2c + d - 2hΣ_{i∈R}U_i; ℓ(Ψ_S ρ) = -L_S(ℓ ρ),
  L_S(x)_R = x_R + (4h²(K-|R∩S|) - 2) x_S  (Tang's formula, re-derived).
* Reach ε ρ: (1, ρ_B) and (ε,ρ) → |S|=K → (-ε, Ψ_S ρ). Tracked set Tr(M): ∃ ε ρ δ S T, Reach ε ρ ∧
  (M = ε•MA S ρ δ ∨ (|S|=K ∧ M = ε•MAO S T ρ δ)).
* Growth form GF(P, ℓ, μ, υ, τ) on principal matrix: D = ℓ⁻¹μ (μ = min level), U = ℓ⁻¹υ, O = (μ,υ),
  I = (υ,∞). Moves: U-move (ℓ k ↦ μ), O-move (ℓ k ↦ μ-1, μ-1, υ := ℓ k), I-move (k ↦ μ, D ↦ τ+1,
  υ := ℓ k, τ+1). Each preserves GF and |entries| weakly increase.
* Excursion lemma (block representation): from s with GF(εP s), first letter in O∪I, Big hypothesis,
  any word ending at a ¬Big state returns to s (full matrix) at some prefix of length ≥ 1.
  Big(P) := (∃ ctrl pair nonzero) ∨ (∃ ctrl-out entry with |·| > 2h). Endpoint (perm of Y0) is ¬Big.
* Main induction: Tr(t), t·w = E, ¬Big(E) ⇒ Tr(E) (strong induction on |w|; erase excursions).
* Endpoint: Tr(E), E = grelabel τ Y0full ⇒ E = -MA ∅ ρ δ with Reach (-1) ρ, rows = permuted rows of
  ρ_Y ⇒ defects in box; ping-pong on reduced odd word ⇒ exact cover.
* Freeze: generalize Tang.unfreeze_forward to permutations of frozen indices (copy proof).
  Classes preserved by row gcd: ctrl 2, clone h, q 2h, data 2M, triangle G.
* YES: X0full·S·outs·S = Y0full exactly (track δ: sign-uniform columns ⇒ δ unchanged).

## Plan (files in lean/QuiverMutation/TangNP/) — all done
1. Defs.lean — X3C, HasExactCover, params, Tang B, clone, X0,Y0,X,Y, reduction to Fin N.
2. Basic.lean — generic: indep commute, rowGcd invariance, neg commute, corr sign lemmas.
3. Cube.lean — PA, PAout, MA, MAO, OS1-OS4, Ψ, defect law.
4. Growth.lean — GF, growth lemmas, block lemma, excursion theorem.
5. Tracked.lean — Tr, closure / ExcHyp, main induction.
6. PingPong.lean — L_S, reduction, ping-pong.
7. Gcd.lean, Freeze.lean, Main.lean (YES/NO, bounds, cost).

## Log
- 2026-12-07: journal created; Tang §9 + §7 read; Tang/ infra surveyed (GMat, Normalize, Unfreeze).
- 2026-12-07: all files compile; CheckAxioms clean; #eval (tangReduce exYes).1 = 40 (K=1, m=7).
