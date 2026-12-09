# SKEWUG journal (milestone M4 of the skew-symmetrizable decider)

## Goal
Pure GCM combinatorics for symmetrizable GCMs (BLUEPRINT §8.4): `pattern_lemmaS`, PD play bounds,
norm-2/pairing args of UGFinitePlay/Affine in symmetrizable form, affine root-string periods m∈{1,2,3} + shears,
corrected real-root test, `ug_relS`. Lean: `lean/QuiverMutation/SkewUG/`. Docs: `docs/formalization-survey/skew-ug/`.
Message coordinator after pattern lemma and after root test.

## HANDOFF / Current state
- 2026-12-08: started. Read COMMON.md, BLUEPRINT.md.
- DONE (standard axioms, built): `SkewUG/Unfold.lean` (SGCM, DA, unfolding Atil, rowSum_Atil, Q_lift,
  not_psd_lift), `SkewUG/Pattern.lean` (**pattern_lemmaS**: ¬PSDon (DA A d) P → ∃ K ⊆ P, nonempty, |K| ≤ 10,
  Witness A K v 2310), `SkewUG/UGRelS.lean` (RelS.Step A S with fire A / PSD test S; ug_rel_gen; **ug_relS**).
  CheckAxioms.lean has both.
- NEXT: message coordinator about pattern lemma; then PD play bounds (UGFinitePlay S-version).

## Plan
1. Read templates selectively (UGPattern, UGFinitePlay, UGRel, UGStrategy, RootTest, Affine/Classes, Skew/RootsS).
2. pattern_lemmaS.

## Log
- 2026-12-08: KEY IDEA for pattern_lemmaS: unfold the symmetrizable GCM `A` (symmetrizer d) to the symmetric GCM
  `Atil` on `Σ i, Fin d_i` (gcd-matching, as in Skew/UnfoldS but for a general GCM over ι). Row sums over orbits =
  A entries. (i) ¬PSD(DA) on P ⇒ ¬PSD(Atil) on π⁻¹P via x̃ = x∘π (Q Atil x̃ x̃ = Q (DA) x x). (ii) symmetric
  `UGPattern.pattern_lemma` gives K̃, w ≤ 231, |K̃| ≤ 10. (iii) fold: v_i = Σ_{a∈K̃∩O_i} w_a; column sums
  Σ_i v_i A_ij = Σ_{b∈O_j} (col sum of w at b) ≤ -1. So Witness A K v 2310 with |K| ≤ 10. No case analysis.
  Witness form = column sums (that is what UG charging uses; firing matrix A_{τσ} = ⟨τ^∨,σ⟩).
- UG firing matrix in symmetrizable decider: positions p_σ = ⟨σ^∨,y⟩ = (σ,y)/d(σ); A_{τσ} = (τ,σ)/d(τ);
  PSD test on D·A = Gram. `ug_strategy` (UGStrategy) is already generic (OffNonpos, diag 2) but uses PSDon A;
  need StepS with PSDon (D·A).
