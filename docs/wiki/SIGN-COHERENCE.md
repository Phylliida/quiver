# Sign coherence

Status tags as in [INVARIANTS.md](INVARIANTS.md). The full note is `docs/sign-coherence/NOTE.md`.

## Counterexample to Gekhtman–Nakanishi's asymptotic sign coherence conjecture (2026-11-30)

| item | statement | status |
|---|---|---|
| example | B = directed 4-cycle with all weights 4; μ = (1,3,2,4)^∞; frozen rows a = (1,2,1,2) and −a | |
| rows stay negatives | opposite-column pairs make pair-constant frozen rows evolve linearly, so a⁽ⁿ⁾ = −(−a)⁽ⁿ⁾ ≠ 0 at every even n; no common sign vector exists | [num] + pair formula |
| μ is monotone | uses the grading v = 𝟏 (a strict source), KDesc Theorem A (heights are well defined), mod-4 parity (no flat steps, so every step changes h by ±1), h(W_k) = k along μ, and charge conservation with invertible C at the walk's seeds (lift to the exchange graph) | Theorem A **[Lean]** (`KDesc.descent_theorem`); rest [paper] + [num] (`gn_counterexample_check.py`) |
| eventual version | Burcroff–Neville Conj. 7.2 fails too, for Q′ = principal framing + rows a, −a; the "eventual ⇒ asymptotic" direction of their equivalence needs care | [paper] |
| scope | the example is NOT monotone on the mutable part (B → −B → B every 4 steps). So it refutes the conjectures only as literally written (monotone in the framed/principal exchange graph). The mutable-part version is untouched | |
| **mutable-part version: FALSE** | external prover's 16-vertex two-panel example, verified (`esc_counterexample_check.py`, proof checked). The coupling X ↦ R_iX / XR_iᵀ makes the mutable part a geodesic ray (strict source, block gathering, G ∩ Gᵀ = {I}); frozen rows a, −a stay opposite. Principal C-entries all grow (numerically), so GN Remark 2.4(3) seems to fail too | [num] + [paper] |
| mutable-part version, earlier evidence | evidence on certified mutable-monotone rays (5-tournament strict source): balanced rays give 360/360 coherent pairs; unbalanced rays can stay incoherent. Prover prompt `docs/sign-coherence/PROVER-PROMPT-ESC.md` | [num] |
| what survives | GN Remark 2.4(3) variant ("all C-entries → ∞"): here C stays block-diagonal with zero entries; the 8-vertex dense test also keeps zeros | open |

## Related notions in our work
- **Frozen rows are c-vectors.** Every frozen-row computation in the Tang, Collatz and selector work is tropical
  c-vector dynamics.
- **Escape states.** The escape-state lemma for covectors is a linear analogue of Warkentin's fork tree lemma: once in
  an escape state, the sign pattern is "−ε at the last mutated vertex, ε elsewhere", with orientation ε invariant.
- **Gradings and monotone sequences.** In a strict-source class, strictly ascending sequences are exchange-graph
  geodesics whenever no step is flat (Theorem A plus parity). This is a general way to certify monotone sequences.

## Formalized (Lean, 2026-12-01)
**`SignCoherence.esc_counterexample`** (`lean/QuiverMutation/SignCoherence/Main.lean`), standard axioms only. It is
about the explicit 18 × 18 matrix `escB` (16 mutable vertices, 2 frozen) and the sequence (1..16)^∞:
- **monotone on the mutable part:** every word reaching the labelled B^(t) has at least t letters, and the walk itself
  has exactly t (so d(B₀, B^(t)) = t);
- **never sign-coherent at block endpoints:** the two frozen rows are exact nonzero negatives;
- reduced and balanced.

**Proof route.**
- Symbolic checkpoint dynamics (`letter_step`).
- KDesc Theorem A in place of the commutation/regrouping steps: a shortest word regroups into block letters
  (`shortest_block`).
- G ∩ Gᵀ = {I} (`GGt`, with −I ∉ G via G mod 8), and a free-reduction length bound.

So the mutable-part version of eventual sign coherence (Gekhtman–Nakanishi Conj. 2.3 / Burcroff–Neville Conj. 7.2,
monotonicity read on the mutable part) is **refuted in Lean**.

