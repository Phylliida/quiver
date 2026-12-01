# Importing Ren's three-relator universal group (plan, 2026-11-30)

## Source
- **Paper:** Q. Ren, hexagon **2611.00112v1** (5 Nov 2026), CC BY 4.0. The provenance statement says the main algebraic
  statements were produced by OpenAI's "dot" agent and that the human understanding covers "some parts".
- **Lean repo:** `32805433/Small-Groups` @4a302a9 (MIT). It is pinned to **Lean 4.35.0 / Mathlib 4.35.0**; ours is
  4.30.0-rc2.
  - The README reports a clean build and a 277-checkpoint axiom audit (propext, Classical.choice and Quot.sound only).
  - No `native_decide` appears.
- **Local copy:** `docs/papers/ren-3rel/` (gitignored; re-fetch with `docs/papers/fetch.sh`).

## What the repo proves (namespace `SmallPresentationStatements`, file `SmallPresentation.lean`)
- `exists_two_three_universal_with_abelianization_Z : ∃ P : FP 2 3, IsUniversal P.Group ∧ …`, witnessed by
  `threePresentation Q 101`, where `three_source : ∃ Q : FP 2 84, Normalized Q ∧ IsUniversal (threePresentation Q 101).Group`.
- `exists_torsion_free_two_four_with_abelianization : ∃ P : FP 2 4, IsMulTorsionFree … ∧ ¬ ComputablePred P.wordProblem ∧ …`.
- Two Adian–Rabin families (2/4 and 2/5).
- `IsUniversal.wordProblem_undecidable` combined with `exists_undecidable_word_problem` turns universality into
  `¬ ComputablePred (threePresentation Q 101).wordProblem`.
- The presentation is **existential**: Q comes from Higman's embedding (`Seed`), followed by `universal_conversion`
  (84 rows) and `three_packing` (modulus 101). The outer three relators are explicit words around Q
  (`actionRow`, `commutationRow`, `p²`-power ⋅ `dyadicWord`).

## Payoff
`NSC2_twoGen : NSC2 (twoGenRels rels) = 24 * rels.length + 28` (`Exec/PerProgramSC2.lean`):

| group | relators | SC2 vertices | with small cancellation (3(r+1) normals) |
|---|---|---|---|
| KLR (current) | 9 | 244 | 124 |
| Ren torsion-free | 4 | 124 | 64 |
| **Ren universal** | **3** | **100** | **52** |

The bridge is ~15 lines, mirroring `KLR/Bridge.lean`:
1. `obtain ⟨Q, hQ, hU⟩ := three_source`;
2. undecidability of `threePresentation Q 101` via `hU.wordProblem_undecidable exists_undecidable_word_problem`;
3. `relsOfFP`;
4. `undecidable_quiver_of_rels`;
5. `NSC2_twoGen`, giving **`∃ B₀ : Mat 100, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·)`**.

## Cost
The cone of `SmallPresentation.Assembly` is **577 modules, 89.4k lines** (Mathlib only):

| part | modules | lines |
|---|---|---|
| Higman seed (`Seed` cone only) | 114 | 19.8k |
| conversion and packing (`StructuralObligations` cone only) | 387 | 52.4k |
| shared | 75 | 17.2k |
| of which Adian–Rabin-derived (overlaps our KLR backport, but in a different namespace) | 31 | 7.6k |

This is about 3× the KLR backport (30k lines incl. bridge and explicit seed), and it spans 5 Mathlib versions instead
of 3. The approach is the same as KLR: a downward backport into `lean/QuiverMutation/Ren/`, then the bridge.

## Status
- The user approved the full port, including the Higman embedding (wanted in its own right).
- The repo states it standalone as `UniversalGroup.higman_embedding (R : RecursivePresentation (Fin n)) : ∃ a b,
  ∃ P : FP a b, Nonempty (GroupEmbedding R.Group P.Group)`. Here `RecursivePresentation` has an `REPred` relator set.
- **Agent brief ready:** `docs/size-reduction/REN-PORT-BRIEF.md`. It is queued at the front of the queue and starts
  when an agent slot frees.
