# Agent BMR journal

## Goal
REPORT.md §3.2: Buan–Marsh–Reiten theorem in Lean, standard axioms, unconditional:
for `B : Mat n`, `IsSkew B`, `MutationAcyclic B`, every `e : Fin m ↪ Fin n`:
`MutationAcyclic (B.submatrix e e)`.
Source: BMR, Cluster mutation via quiver representations, CMH 83 (2008), arXiv math/0412077
(papers in `docs/papers/bmr-math0412077/`).
Phase 1: `docs/formalization-survey/bmr/BLUEPRINT.md` (referee-level, library-adapted). Message `main` when done.
Phase 2: formalize in `lean/QuiverMutation/BMR/`.

## Current state
- 2026-12-07: paper downloaded (arXiv src main.tex + paper.pdf + published cmh-published.pdf).
  Published CMH: **Corollary 5.3** ("Let Q be a quiver which can be obtained by repeated mutation from an
  acyclic quiver. Then all full subquivers of Q have the same property."), a consequence of Thm 2.13
  (Γ/ΓeΓ cluster-tilted) and Cor 5.2. arXiv v2 does not state it separately (Thm 2.13 + Thm 5.1).
- ROUTE CHOSEN (not the wide-subcategory route): **relative descent** on ST noncrossing families.
  * seed t of upper-labelled B0 is realized by noncrossing V (`exists_noncrossing_of_seed`), mutation =
    `ncMut` (`IsNoncrossing.seed_mutate`).
  * H_I := terms of I in a Hom-pair with another term of I. Descent index = element of H_I of min totDim.
    Lemma 2 (relative) holds for all j; Lemma 5 (relative) for j ∈ I. So size_I := Σ_{a∈I} ‖c_a‖ drops.
  * End state H_I = ∅: all Hom between distinct I-terms vanish; with `bil_skew_cls`,
    b_ab = ε_aε_b(ext(X_a,X_b) − ext(X_b,X_a)) [hom terms 0]; order "negatives (by τ-position) then positives
    (by τ-position)" makes t.B|_I upper labelled. Hence restriction acyclic.
  * Restriction commutes with mutation at vertices of I. Done.
  * Why not wide-subcats: transported c-vectors would need to be real roots of Q' (needs Dyer for
    reflection subgroups or Z^⊥ ≅ rep Q'), not in library.
- Numerical sanity check (evidence only): scripts in docs/formalization-survey/bmr/scripts/reldescent_check.py,
  2630 cases, 0 failures.

- **DONE 2026-12-07.** `buanMarshReiten` proved, standard axioms only
  (`lake build QuiverMutation.BMR.CheckAxioms`, no warnings in BMR files). Files: Restrict (67),
  RelDescent (375), EndState (92), Main (~95), CheckAxioms (13).

## Plan
1. BLUEPRINT.md — done, coordinator messaged.
2. Lean — done. Final report to coordinator.

## Log
- 2026-12-07: journal created. Paper fetched, Cor 5.3 located. Route found + sanity-checked.
- 2026-12-07: BLUEPRINT.md written; coordinator messaged. Phase 2 started (Restrict.lean first).
- BMR/Restrict.lean builds (Lemmas 1.1–1.3). BMR/RelDescent.lean builds (R2, R5, R1, sizeIn_ncMut_lt).
  Next: EndState.lean (Prop A), Main.lean (R6 induction + assembly).
- EndState.lean (Prop A) and Main.lean (R6, bmr_seed, buanMarshReiten, not_mutationAcyclic_of_submatrix)
  build first try; CheckAxioms: all [propext, Classical.choice, Quot.sound]. Blueprint §9 status added.
