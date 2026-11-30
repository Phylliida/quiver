# Journal N1 (Universal.lean)

- 2026-11-29: start (after N5, N2, N4, N6, N7, N3). §2.1 already read. Next: read Probe4.lean, Probe5.lean.
- Read Probe4/5 and TM0.Machine.map/map_respects/map_init API. Writing Universal.lean (internals in WordProblem.Universal namespace).
- Wrote Universal.lean draft; compiling.
- Fixing encS_default (Finset.mem_coe), input_eq (cons_eq_cons + map_congr_left); bisecting max-recursion in map_dom.
- max recursion: unifier unfolds encΓ/decΓ (Fintype.card Γ₁ huge). Fix: mark encΓ decΓ encS decS @[irreducible]; input_eq via explicit rw.
- irreducible broke simp in decΓ_encΓ; instead add attribute [irreducible] after basic lemmas. input_eq: element-type mismatch (Γ₁ vs Bool×…) blocks rw; restate trInit_eq with inSym : Γ' → Γ₁.
- Universal.lean compiles clean. Fixed comment on M₁/M₀. Running targeted lake build + axioms (scratch-N5/AxiomsN1.lean).
- DONE (2026-11-29). `lake build QuiverMutation.WordProblem.Universal` clean, no warnings.
  univTable_spec axioms: [propext, Classical.choice, Quot.sound]. Statement exactly as §3.
  Smoke test scratch-N5/AllN.lean: the whole N8 chain (univTable_spec, sim_halts_iff+input_lt,
  isTrivial_commWord) closes by a single `rw` for univMM := simMachine univTable.
  Notes: internals in namespace WordProblem.Universal; `attribute [irreducible] encΓ decΓ encS decS` needed
  (else unifier evaluates Fintype.card Γ₁ → max recursion); trInit_eq stated with inSym : Bool → Γ' → Γ₁
  (consistent element types, else rw/simp fail).
