# Agent brief: formalize the sign-coherence counterexample in Lean

## Goal
Prove in Lean (standard axioms only) that the 16 + 2 vertex quiver in
`docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md`, with the mutation sequence (1, 2, …, 16)^∞, is a counterexample to
eventual sign coherence along mutable-part-monotone sequences. The mathematics is fully written out in that file, and
`esc_counterexample_check.py` checks the concrete claims numerically.

## Statements (new files under `lean/QuiverMutation/SignCoherence/`)
- **Data.**
  - `escB : Mat 18`: the full skew matrix. Indices 0–15 are mutable, 16–17 frozen (rows as in the note, columns their
    negatives, frozen–frozen block 0).
  - `escSeq : ℕ → Fin 16`, with `escSeq t = t % 16`.
  - `escB_t t : Mat 18`: the result of mutating escB at the first t letters, using our `mutate` at mutable indices.
    Mutating the full skew matrix agrees with extended-matrix mutation on every entry that matters.
  - `mutPart : Mat 18 → Mat 16`.
- **Theorem 1 (monotone on the mutable part, labelled graph):**
  `∀ t (w : List (Fin 16)), mutateSeq w (mutPart escB) = mutPart (escB_t t) → t ≤ w.length`.
  The walk itself has length t, so d(B₀, B^(t)) = t.
- **Theorem 2 (never sign-coherent at block endpoints):** for every N and every r < 4, at t = 16N + 4r some mutable
  vertex i has `0 < escB_t t 16 i` and `escB_t t 17 i < 0`. In fact the two frozen rows are exact nonzero negatives.
- Reduced and balanced hold by construction; state them as one-line lemmas.
- **Headline:** `esc_counterexample`, the conjunction of the above.

## Proof plan (follow the note's Steps 1–3)
1. **Checkpoints.**
   - Define the checkpoint matrix for X : Matrix (Fin 2) (Fin 2) ℤ and sign vectors D_L, D_R.
   - Prove that a block letter maps checkpoints to checkpoints, with X ↦ R_i X or X R_iᵀ.
   - Prove it symbolically: the four vertices of a block are pairwise non-adjacent, so the four mutations add up; then
     use the three h-identities. Do not `decide` over 18 × 18.
2. **Frozen rows:** y ↦ R_i y on left letters, unchanged on right letters.
3. **Monotonicity:**
   - (a) The kernel at a checkpoint is the block-constant vectors.
   - (b) Entries are ≡ 0 mod 4, so steps are never neutral.
   - (c) Positivity is `KDesc.run_ge`, already in Lean.
   - (d) Distinct descents are non-adjacent.
   - (e) A shortest word consists of ascents only.
   - (f) Regroup a shortest word into block letters.
   - (g) G ∩ Gᵀ = {I}, using F = [[2,4],[4,2]] and F + adj F = 4I. Then use the free-product length of (R₂R₁)ᴺ.
   - Look for reusable pieces in `lean/QuiverMutation/KDesc/` (descent machinery) and in the pair-extraction
     development.

## Milestones (message the coordinator at each)
- **S1:** Steps 1–2 and Theorem 2.
- **S2:** Step 3 (a)–(e).
- **S3:** Steps (f)–(g), Theorem 1 and the headline, plus an axiom audit in `lean/scratch-ESC/`.

## Rules
- No sorry, admit, axiom or native_decide (`decide +kernel` is fine for small finite facts).
- New files only. Don't change committed statements. Don't commit; the coordinator commits after verifying.
- Journal in `docs/sign-coherence/journal-ESC.md`, one line before each batch of tool calls.
- Don't read conversation logs or transcripts (`.jsonl` under `~/.claude`).
- Use `command ls/grep/find`. `lake` is at `~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin`. Use targeted
  `lake build`.
- Never run `pkill -f` with a pattern that could match your own shell.
- If a single reply would get long, think in steps and write intermediate results to the journal.
