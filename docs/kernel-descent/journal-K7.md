# Journal: milestone K7 (KDesc/Frozen.lean, frozen rows)

- 2026-11-30: start K7. First: read Tang's MutEquivFix and related defs (grep Tang/*.lean), then design section in BLUEPRINT-K.md.
- read Tang MutEquivFix (Gadget.lean:97): active words (ks.map Sum.inl), relabelling π.sumCongr 1 (frozen fixed), full matrix compared. Design: XMat n m on Fin n ⊕ Fin m; main notion MutEquivFr = Tang's; variant MutEquivFrS with π.sumCongr σ. Appending design section K7 to BLUEPRINT-K.md
- design section appended; now implementing Frozen.lean
- writing Frozen.lean part A+B (setting, bridges, MutEquivFr symm/trans, uniqueness, computable layer, main thms)
- Frozen.lean draft (~470 lines) written; targeted build
- fixes: key proof via simp only, ∃ ks : List (Fin n), explicit GIsSkew lemma calls, KDesc.frz inside .frz lemmas, unused simp args
- Frozen.lean builds; check warnings
- remove unused simp args; write FrozenTests.lean
- Frozen + FrozenTests build; tests pass (3+2: 10ms; 7+2: 6.4s kdSourceFr, 8.4s kdDecideFr). Axioms check
- DONE K7: Frozen.lean 550 lines, FrozenTests.lean 69 lines, targeted builds OK, no warnings in new files, standard axioms. Blueprint K7 section + implementation notes appended.
