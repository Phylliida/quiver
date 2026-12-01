# Agent brief: backport Ren's Small-Groups library (incl. Higman embedding) and bridge to a 100-vertex undecidable quiver

## Goal
Backport the Lean development `32805433/Small-Groups` @4a302a9 to this repository's toolchain. Then prove, with
standard axioms only:

```lean
theorem ren_undecidable_quiver :
    ∃ B₀ : Mat 100, IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat 100 => MutEquiv B₀ B)
```

The port must also deliver Higman's embedding theorem as a first-class result
(`UniversalGroup.higman_embedding` and `UniversalGroup.effective_two_generator_embedding`).

## Inputs
- **Source:** `docs/papers/ren-3rel/Small-Groups/` (Lean/Mathlib 4.35.0, MIT). The needed cone is
  `SmallPresentation.Assembly` plus `SmallPresentation.lean`: 577 modules, 89.4k lines, depending only on Mathlib.
  `SmallPresentation.UniversalGroup.Higman.Theorem` is inside this cone.
- **Target toolchain:** `lean/lean-toolchain` (v4.30.0-rc2) and the Mathlib pinned in `lean/lake-manifest.json`.
- **Precedent:** the KLR backport in `lean/QuiverMutation/KLR/` (from 4.33.0; 89 files). Its plan and the API drift
  it hit are in `docs/size-reduction/KLR.md` §(a2). Follow its conventions:
  - the per-file header (origin URL, commit, original path, MIT notice, "Adapted to Lean v4.30.0-rc2 … with minimal
    edits");
  - `set_option autoImplicit true` where needed (our lakefile sets it false);
  - a LICENSE copy in the target directory.
- **Plan and payoff table:** `docs/size-reduction/REN.md`.

## Target layout
- Port into `lean/QuiverMutation/Ren/`, mirroring their paths: `SmallPresentation/X/Y.lean` becomes
  `QuiverMutation/Ren/X/Y.lean`, and `SmallPresentation.lean` becomes `QuiverMutation/Ren/Main.lean`.
- Copy `LICENSE` and `LICENSES/*` into `lean/QuiverMutation/Ren/`.
- Their files use the newer module syntax: `module`, `public import`, `meta import`, `@[expose] public section`,
  `public section`. If our toolchain rejects it:
  - drop `module`;
  - change `public import` / `meta import` to `import`;
  - delete the `public section` / `@[expose] public section` lines;
  - leave everything else as is.
- **Namespaces.** Keep their namespaces (`SmallPresentationStatements`, `UniversalGroup`, …) unless they collide
  with our KLR backport or Mathlib when both are imported together. If they collide, wrap the ported files in an
  outer `namespace Ren` and record it in the journal.

## The bridge (new file `lean/QuiverMutation/Ren/Bridge.lean`), modelled on `lean/QuiverMutation/KLR/Bridge.lean`
1. `obtain ⟨Q, hQ, hU⟩ := three_source`, and let `P := threePresentation Q 101`.
2. `¬ ComputablePred P.wordProblem` from `hU.wordProblem_undecidable exists_undecidable_word_problem`. This is the
   same call they make in `exists_two_four_universal_adian_rabin_family`.
3. Convert `FP 2 3` to `List (Word 2)` with length 3 and `IsTrivial`, as `relsOfFP` / `relsOfFP_length` /
   `wordProblem_iff_isTrivial` do for KLR. Write a Ren-local version if the types differ.
4. Apply `Tang.undecidable_quiver_of_rels`, then `NSC2_twoGen : NSC2 (twoGenRels rels) = 24 * rels.length + 28`
   (`Exec/PerProgramSC2.lean`), giving 100.
5. Also state `ren_torsionfree_undecidable_quiver : ∃ B₀ : Mat 124, …` from
   `exists_torsion_free_two_four_with_abelianization` (4 relators). This is one extra line through the same bridge.

## Update (2026-12-01): the 40-vertex target
The norm route now exists in Lean (`lean/QuiverMutation/NormRoute/`, committed). `NormRoute.normThm` reduces the word
problem of **any** finite presentation (with window-certified words ξ; the committed `ξCol` family has 6 words, and
any prefix works as `ξKLR` does with 4) to membership in a norm subgroup with r + 6 normals. `Tang/InstanceSC2E.lean`
turns that into mutation equivalence on 4(r + 6) + 4 vertices for any parity.
- The norm agent is currently building the N3 layer (Collatz Mat 56, KLR Mat 64). Once its generic quiver theorem is
  committed, Ren's 3-relator group gives **Mat 40**. This adds a milestone **R5**: `ren_undecidable_quiver40 :
  ∃ B₀ : Mat 40, IsSkew B₀ ∧ ¬ ComputablePred (MutEquiv B₀ ·)`, built in the style of `NormRoute`'s KLR instance
  using 3 of the `ξCol` words (k + 1 = 3).
- R5 needs only the bridge plus the generic N3 theorem. Don't start it before the port (R1–R2) builds; check
  `lean/QuiverMutation/NormRoute/` for the generic theorem when you get there.

## Milestones
Report each one in the journal when it builds.
- **R1:** the Higman cone builds, i.e. `QuiverMutation/Ren/UniversalGroup/Higman/Theorem.lean` and everything it
  imports. Deliver `#print axioms` for `UniversalGroup.higman_embedding`,
  `UniversalGroup.effective_two_generator_embedding` and `UniversalGroup.exists_finitely_presented_universal_group`.
- **R2:** the full cone builds, and the four public theorems in `Ren/Main.lean` are proved.
- **R3:** `Ren/Bridge.lean` proves `ren_undecidable_quiver` (100) and `ren_torsionfree_undecidable_quiver` (124).
- **R4:** an axiom audit file `lean/scratch-REN/Axioms.lean` covering all of the above. Every result must depend only
  on `[propext, Classical.choice, Quot.sound]`.

## Rules
- No `sorry`, `admit`, new `axiom`, or `native_decide`.
- Don't weaken or change any statement. If a proof is too hard to port as is, re-prove it locally with the same
  statement.
- **New files only.** Don't edit any existing file outside `lean/QuiverMutation/Ren/` and `lean/scratch-REN/`. If an
  existing file must change (e.g. an import aggregator), describe the change in the journal instead.
- Build with targeted `lake build QuiverMutation.Ren.<Module>` from `lean/`, not a full-project build.
  - Run long builds in the background and poll the log.
  - Expect the full cone to take a long time to compile.
- Don't commit; the coordinator commits after verifying.
- Journal in `docs/size-reduction/journal-REN.md`: before each batch of tool calls, write one line saying what you're
  doing.
- Don't read any conversation logs or transcripts (`.jsonl` files under `~/.claude`); work only from the repo.
- Use `command ls`, `command grep` and `command find` in Bash (shell wrappers are broken here).
- If a single response gets long, think in steps and write intermediate results to the journal rather than holding
  them in one reply.

## Known barriers
- **Five Mathlib versions of API drift** (4.35 → 4.30), versus three for KLR. Expect renames, changed `simp` sets,
  `omega`/`decide` differences, and possibly missing lemmas that must be copied locally from newer Mathlib, with a
  provenance comment.
- `IsMulTorsionFree` is the 4.35 name used in their statements. If it doesn't exist in our Mathlib, add a local
  definition equivalent to "no nontrivial torsion" and note it.
- Their `FP` / `Word` types are separate from ours (`WordProblem.Word`, `IsTrivial`). The bridge must convert
  between them, as the KLR bridge does.
- Their statement file `SmallPresentationStatements.lean` contains `sorry` placeholders (the comparator challenge).
  **Don't port it**; port only `SmallPresentation.lean` and its cone.
