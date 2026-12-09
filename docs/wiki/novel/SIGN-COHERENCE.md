# Novel results: sign coherence (earlier project, 2026-11-30 … 12-01)

Sources: `docs/sign-coherence/{NOTE,ESC-COUNTEREXAMPLE-PROOF}.md`, `writeup/CounterexampleToSignCoherence.md`,
`docs/wiki/SIGN-COHERENCE.md`. Tags as in [README.md](README.md). The survey-era sign-coherence results (cone lemma,
c-vector sign coherence for all skew B) are on [SURVEY-2026-12.md](SURVEY-2026-12.md).

| result | tags | Lean / source | evidence for novelty |
|---|---|---|---|
| **Counterexample to asymptotic / eventual sign coherence** (Gekhtman–Nakanishi Conj. 2.3; Burcroff–Neville Conj. 7.2), with monotonicity read on the mutable part: an explicit 18 × 18 matrix `escB` (16 mutable, 2 frozen vertices) and the sequence (1, …, 16)^∞, which is reduced and balanced (each vertex once per 16 steps); the mutable part is a geodesic ray (every word reaching the labelled B^(t) has ≥ t letters, the walk has exactly t), and the two frozen rows stay exact nonzero negatives, so no block endpoint is sign-coherent | [new: checked] [Lean] | `SignCoherence.esc_counterexample` (`SignCoherence/Main.lean`); proof `docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md` (checked by hand and in exact arithmetic, `esc_counterexample_check.py`); key steps `letter_step`, `shortest_block`, `GGt` | both conjectures are stated as open by their authors (GN, Exp. Math. 31 (2022), arXiv 1904.00971; BN, arXiv 2605.12865, which proves them almost surely and for mutation-abundant rank 3). Web search 2026-12-08: no counterexample in the literature. Example found by an external prover (Astra) from our prompt `PROVER-PROMPT-ESC.md`; formalized here |
| **Monotone sequences from gradings**: in a strict-source class, a strictly ascending mutation sequence with no flat step is an exchange-graph geodesic (KDesc descent theorem + parity); used to certify monotonicity above | [new: likely] [Lean] (descent theorem) + [paper] (parity step) | `KDesc.descent_theorem` (`KDesc/Descent.lean`); `docs/wiki/SIGN-COHERENCE.md` | a general tool; no counterpart found |

**Remarks (not separate entries).**
- The first counterexample (directed 4-cycle with weights 4, μ = (1,3,2,4)^∞, frozen rows a = (1,2,1,2) and −a) refutes
  the conjectures only with monotonicity read in the framed exchange graph: its mutable part returns to B every 4
  steps. Status [paper] + [num] (`gn_counterexample_check.py`); the Lean example above refutes both readings, since a
  geodesic mutable part makes the framed walk geodesic too.
- Open: the smallest rank of a counterexample; GN Remark 2.4(3) (hypothesis "all C-entries → ∞") is untouched by the
  4-cycle (C stays block-diagonal) and only numerically satisfied by the 16-vertex example.
