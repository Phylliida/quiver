# Journal E-blueprint (executable pipeline design)

- 2026-11-29: start. Surveying Mathlib TuringMachine files (ToPartrec, Config, PartrecToTM2, TM2to1, TM1to0) for
  decidability / computability of univCode, supports, numberings.
- Findings: Λ' (PartrecToTM2) has computable DecidableEq, codeSupp computable; TM2to1.trSupp/trStmts₁, TM1.stmts, TM1to0.trStmts are noncomputable (open Classical). Reading their defs.
- Design leaning: route (iii) = ToPartrec self-interpreter for Nat.Partrec.Code (keeps univCode interface, univTable_spec, nbWord unchanged). Probing sizes: codeSupp (computable) and TM1/TM0 statement counts (own list-based copies).
- Probe results: codeSupp ≈ 4 labels/node; TM1 labels ≈ 15/node; TM1 stmts ≈ 77/node (no dedup) → nQ ≈ 5·77·size ≈ 385·size; nS = 1250. Next: validate size formulas on a toy UnivTable with actual defs.
- Formulas validated against actual defs on toyT (nQ=3,nS=2): M=11,n=33,R=134,mT=10530,NT=1774957952. Computing scenario numbers.
- Scenario numbers computed (toy/Collatz-TM0/ZF-748/Collatz-ToPartrec/universal ranges). Computing Antihydra & Collatz(600,6) too.
- Timing probe: support counting on a ~2000-node ToPartrec code.
- Timing: s=1017 → 79611 stmts; s=2037 → 159603 (linear, ~78/node); total 7m51s interpreted (Finset dedup in codeSupp dominates). Writing BLUEPRINT-E.md.
- DONE (2026-11-29). BLUEPRINT-E.md written. Chosen route (d): self-interpreter for Nat.Partrec.Code in ToPartrec
  via verified expression compiler + Config.lean-style continuation machine; keeps univCode_eval/univTable_spec/
  nbWord unchanged. Sizes: formulas validated on toy; universal tangN ≈ 7e40–6e42 (central 6.7e41); Antihydra
  8.8e11; Collatz TM0 ~2.6e19; ZF-748 ~1.7e20. Milestones E0–E7, ~4.2–6.2k lines.
