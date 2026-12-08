# FNP — Fomin–Neville congruent-but-inequivalent pair

## Goal
Lean (dir `lean/QuiverMutation/FNPair/`): congruent unipotent companions, not mutation equivalent;
acyclicity status of the pair; relation to `CK.braidOrbit_iff_mutEquiv`.

## Current state
- 2026-12-07: read COMMON.md, certificate, FN source (`COQ-9.tex` l.6946-7010, Remark
  rem:conjugacy-vs-mut-equiv), writeup `acyclicity.tex` l.467.
- **Task conflates two different FN pairs.**
  * BIG pair (FN Remark rem:conjugacy-vs-mut-equiv): B_{Q1} = (b12..b34) = (-2,-18,21,-13,-9,-6),
    B_{Q2} = (-2,-9,23,-15,-10,-6). `out_e13_FN_certificate.txt` has g (440-digit entries) with
    gᵀU1g = U2, U = I + strict upper(B_FN). Library `companion B = I - strictupper(B)`, so
    U1 = companion(-B_{Q1}).
    `src/e13_forkless.py`: each forkless part has 4 labelled quivers, all abundant, none acyclic
    (checked /tmp/fnp_chk.py). With Warkentin's fork lemma => NEITHER Q1 nor Q2 is mutation-acyclic.
    So "MutationAcyclic Q'" is FALSE for the big pair.
  * SMALL pair (writeup l.467, FN "Example on proper COQs"): Q=(1,2,-2,0,-2,2) (NO),
    Q'=(-1,2,0,0,-2,-2) (acyclic). BFS (/tmp/fnp/braid.py): U(Q', (3,1,0,2)) --σ₁⁻¹ + signs-->
    U(Q,(2,1,0,3)) up to signs. Q ⊇ Markov triangle on {0,2,3} => not MA (BMR + BBH).

## Plan
1. Big pair: congruence by `decide` (own computable 4x4 matrix product to avoid Finset.sum
   reduction issues, then bridge to Mathlib `*`), ¬MutEquiv via Warkentin fork lemma (general n),
   finite forkless part closure (decide), invariant sum|b_ij| to separate Q1 from S(Q2);
   ¬MutationAcyclic Q1, Q2 (forks and S-elements contain oriented 3-cycles).
2. Small pair: congruence g from braid move; Q' acyclic; Q not MA (BMR+BBH) => ¬MutEquiv.
3. Headline: ∃ skew Q Q', congruent companions ∧ ¬MutEquiv.
4. CK relation: small pair shows the MA hypothesis on both sides of cor1 can't be dropped
   (if InLambda decidable cheaply); big pair: neither MA, so CK does not apply.

## Coordinator decisions
- Plan approved. Add-on: forks mutation-infinite; forkless-closure theorem; Lean counterexample to
  "fork => not MA" (A = 0→1,1→2,0→2 weight 2; μ₁A fork at 1, MA).
- Warkentin thesis downloaded: docs/papers/warkentin-thesis/thesis.pdf (text via /tmp/fnp/pdftxt.py):
  Def 2.1 (abundant, not acyclic, F1: q_ji > q_ir, q_rj; F2: Q^-(r), Q^+(r) acyclic), Lemma 2.5
  (fork, k ≠ r => μ_k fork with return k and |Q̃₁| > |Q₁|).
- decide on m4(m4 gᵀ U1) g = U2 with 440-digit g: 5 s. OK.

## Files (planned)
Fork.lean (general n), Big.lean, Small.lean, Main.lean, CheckAxioms.lean.

## Log
- DONE (builds, std axioms): Fork.lean (Def 2.1 `IsForkAt`, `warkentin_lemma_2_5`),
  Forkless.lean (closure `mutateSeq_mem_or_fork`, `not_mutationAcyclic_of_forkless`,
  `relabel_mem_of_mutEquiv_forkless`, `IsForkAt.mutClass_infinite`, decidable `ForkCheck`,
  `ForklessClosed`), Big.lean (`fn_congruent`, `fn_congruent_opp`, `fn_not_mutEquiv`,
  `fn_not_mutationAcyclic_1/2`). All `decide`s fast (<10 s per file).
- DONE: Small.lean (`small_congruent`, `small_inBraidOrbit` (σ₁⁻¹ + ρ₁ρ₂), `smallQ'_isAcyclic`,
  `smallQ_not_mutationAcyclic` (BMR + BBH Markov on {0,2,3}), `small_not_mutEquiv`,
  `smallQ'_inLambda`, `smallQ_not_inLambda`, `inLambda_of_four` (decide over 3-/4-tuples)).
- DONE: Main.lean (`congruence_not_complete` headline, `fn_pair` (Λ for both at rev order,
  congruent, both ¬MA, ¬MutEquiv), `congruent_of_inBraidOrbit`, `fn_small_pair`,
  `fork_mutationAcyclic_example`), CheckAxioms.lean: all std axioms.
- FINDING: small pair: σ=(2,1,0,3) ∉ Λ(Q). Λ(Q) = 8 orders, all with cosquare charpoly
  x⁴+9x³+16x²+9x+1 ≠ Q′'s x⁴+17x³+17x+1, so no Λ-companion of Q is congruent to U(Q′,τ). The
  writeup's "proper cyclic order" for Q is not a Λ (totally proper) order.
- FINDING: big pair: Λ(fnB1) = Λ(fnB2) = rotations of (0,3,2,1) incl. rev = (3,2,1,0).
- Bonus search (inconclusive, stopped): is U(fnB1,rev) in the signed braid orbit of U(fnB2,rev)?
  Bounded meet-in-the-middle BFS on sign-normalised Gram matrices (/tmp/fnp/bigbraid.py): bound
  1e5 gives bounded components of 84085 and 89444 matrices, no meet. Not formalized, no claim.
- docs/papers/warkentin-thesis/ (README, fetch.sh, thesis.pdf) added.
- Final build: `lake build QuiverMutation.FNPair.CheckAxioms` OK, 0 warnings in FNPair files.

## Current state (final)
All goals done except: "congruence strictly coarser than braid orbit on MA quivers" is NOT shown
(neither pair has both quivers MA); MutationAcyclic Q′ for the big pair is FALSE (both ¬MA, proved).
- Warkentin lemma proof sketch (k ∈ F⁻(r) case; other case by opposite quiver):
  F' = μ_k F, I' = F⁺(k) = {r} ∪ (F⁻(r)∩F⁺(k)), J' = F⁻(k) = F⁺(r) ∪ (F⁻(r)∩F⁻(k)).
  for x∈I', y∈J': y→k→x so b'_{yx} = b_{yx} + b_{yk}b_{kx}; b_{yx}>0 except x=r,y∈F⁺(r) where
  b'_{yr} = b_{yk}b_{kr} - b_{ry} with b_{yk} > b_{kr}, b_{ry}. Acyclicity of I', J' (unchanged
  entries): r is sink on F⁻(r); all arrows F⁺(r) -> F⁻(r).
