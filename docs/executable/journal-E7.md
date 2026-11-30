# E7 journal (ZF machine part)

- 2026-11-29: start. Reading Exec/PerProgram.lean (E0 API).
- Read PerProgram API (mkTable, stdToTM0 (3Q states), parseStd (bbchallenge format), halts_iff_mutEquiv', sizesOf/sizes_spec, NT_eq/mT_eq/presRels_length/quads_length). Next: web research on ZF machines (load WebFetch/WebSearch).
- Loaded WebFetch/WebSearch. Searching for Glazer K215 table and candidates.
- Search: bbchallenge wiki 'Logical independence' lists ZF machines (215 Reshetnikov, 230 Glazer, Rocq files). Fetching wiki.
- Wiki: smallest ZF/ZFC/NBG machine = 192 states (James Chang, jamesyc/BusyBeaver ZF192, 'Lean proof and replay'); also 207/209 (Lean), 211 (Patel, Lean), 215/230/254 (Rocq). Fetching ZF192 README.
- ZF192 README (summary): claims Con(ZF) -> runs forever + independence; not stated as iff. Fetching raw README for exact statements.
- Cloning jamesyc/BusyBeaver (depth 1) into docs/papers/jamesyc-BusyBeaver (untrusted data, not executed).
- Cloned at 88c1fdbb (2026-11-23). Inspecting ZF192 data and Solution.lean.
- ZF192 (Lean): proves Con(ZF) -> nonhalting (so halts -> ZF inconsistent) + conditional independence; NO converse. Checking ZF207/ZF209 statements.
- ZF207/ZF209 (Lean, jamesyc): same conditional-independence claim form, no iff. Checking Rocq candidates: elliotglazer/k230-rocq.
- K230 (Glazer, Rocq 9.1, axiom-free): halts tm c0 <-> StandardZFC ⊢ ⊥ (both directions). Candidate! Now checking Reshetnikov k215 (ProveIt) and Glazer X post.
- K215 (Reshetnikov ProveIt @c9dc7932): Lean 4.32 KEndpoint215.blank_halts_iff_zfc_refutation (std axioms) + Rocq tm215_halts_iff_ZFC_inconsistent: Halt(K215,blank) <-> ZFC ⊢ ⊥. Strong candidate. Checking K211 (Patel).
- K211 paper PDF saved by WebFetch; reading pages with Read tool.
- Downloading K211 review zip + paper into docs/papers/k211-patel/ (data only).
- K211 zip contains K211.tm, Lean (K211.lean + review zip) and Metamath Zero PA files (k211_halts_iff_zfc.mm0). Extracting as data and reading statements.
- K211 (Shivam Patel, 2026-11-12): Lean 4.32.1 theorem k211_blank_halts_iff_zfc_refutation (std axioms) + MM0 PA theorem k211Literal_halts_iff_ZFC. Smallest iff found. Reading PROOF-GUIDE, table format, PA README.
- K211 table format: '#! start 0' then 'q r w D q2' lines, halt label 211. K215 = Reshetnikov construction (ProveIt c9dc7932, Lean+Rocq) with Glazer's PA/MM0 theorem (elliotglazer/k215-pa @47c4e7ff). Fetching K215 table from upstream raw URLs into docs/papers/k215/.
- Verifying SHA-256 of downloaded tables against published values.
- Hashes match published (K211 110b226c..., K215 dense fdbcef08...). Fetching Glazer k215-pa README for provenance.
- Decision: primary K211 (Patel; Lean 4.32.1 + MM0 PA iff), second K215 (Reshetnikov Lean+Rocq; Glazer MM0 PA). Transcribe with Q = halt+1 states (halt state with no rows). Writing python generator in lean/scratch-Z/gen.py (reads .tm as data).
- Tables end with newline; ASCII only. Next: write Lean parser + file via assembler script.
- Assembled scratch-Z/T1.lean (K211 parse test). Compiling.
- Coordinator: stop after ZF instance (zf_halts_iff + exact size + ZF-MACHINES.md); skip rest of E7. decide +kernel on parse failed after 6 min (maxRecDepth while printing error). Testing parser by #eval (maybe mismatch).
- Parser correct by #eval (true, 424 entries). Testing decide/decide +kernel on small inputs to locate the blocker.
- decide +kernel cost superlinear on one long string (40 rows 22 s, 120 rows 230 s; 422 rows est. ~45 min). Trying per-line representation (List String of verbatim lines) to avoid long lazy pipelines.
- Per-line parsing: 120 rows in ~4 s (linear). Writing final template (K211 primary as zfTable, K215 second) and assembling lean/QuiverMutation/Exec/ZFMachine.lean.
- Template written; assembling ZFMachine.lean and building.
- ZFMachine builds (52 s). Checking warnings + axioms (scratch-Z/Axioms.lean).
- Axioms standard for zf_halts_iff, zfTable_N, parse theorems (K211 + K215). Writing docs/executable/ZF-MACHINES.md.
- Counting halting transitions for the doc.
- Each table has exactly one transition into the halt label; doc corrected.

## Result (2026-11-29)
- ZFMachine.lean (1459 lines; ~1290 are the two verbatim tables + transcriptions) builds in ~52 s with
  `lake build QuiverMutation.Exec.ZFMachine`; axioms of zf_halts_iff, zfTable_N, k211Std_parse, zf215_halts_iff,
  zfTable215_N, k215Std_parse: [propext, Classical.choice, Quot.sound].
- K211: N = 1106473906422867260; K215: N = 1192230258481367372.
- Per coordinator: stopping here (universal size table skipped).
