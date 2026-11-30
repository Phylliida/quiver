# Journal N8 (Computability.lean, Main.lean)

- 2026-11-29: start (after all other N milestones). §2.11 + INTERFACE already read. Smoke test of nbWord_spec
  chain already compiled (scratch-N5/AllN.lean). Next: check Primrec API names/signatures.
- API checked. Writing Computability.lean (bits via nat_strong_rec with cond(beq) step; replicate via range.map) and Main.lean.
- Wrote Computability.lean draft; compiling.
- Fix: beta-reduce (simp only) before rw [bitsStep_spec].
- Computability compiles. Wrote Main.lean; running targeted lake build of both.
- Build clean. Running axioms + INTERFACE-verbatim restatement check (scratch-N5/AxiomsN8.lean).
- DONE (2026-11-29). `lake build QuiverMutation.WordProblem.Computability QuiverMutation.WordProblem.Main` clean.
  Axioms of nbWord_spec, nbWord_computable, novikovBoone: [propext, Classical.choice, Quot.sound].
  INTERFACE statements restated verbatim in scratch-N5/AxiomsN8.lean and accepted. No Primcodable (Mat N).
  Track N total: 11 files, 2713 lines, no sorry.
