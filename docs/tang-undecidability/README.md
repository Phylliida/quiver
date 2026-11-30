# Undecidability of quiver mutation equivalence — Lean formalization (done 2026-11-29)

Formalizes Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), Theorem 1.1, with
the Higman-embedding step replaced by a proof of Novikov–Boone (Aanderaa–Cohen modular machines).
**No axioms beyond `propext`, `Classical.choice`, `Quot.sound`.** Check: `lean/scratch-coord/CheckFinal.lean`.

## Main theorems (`lean/QuiverMutation/Tang/Main.lean`, namespace `Tang`)

```lean
theorem tangQuiver_spec (c : Nat.Partrec.Code) (n : ℕ) : (c.eval n).Dom ↔ MutEquiv tangB0 (tangQuiver c n)
theorem tangQuiver_computable : Computable₂ tangQuiver
theorem mutEquiv_undecidable : ¬ ComputablePred (fun B : Mat tangN => MutEquiv tangB0 B)
theorem mutEquiv_reComplete :
    REPred (fun B : Mat tangN => MutEquiv tangB0 B) ∧
    ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (fun B : Mat tangN => MutEquiv tangB0 B)
theorem exists_undecidable_source :
    ∃ (N : ℕ) (B₀ : Mat N), IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)
```
`MutEquiv B B' := ∃ ks π, mutateSeq ks B = relabel π B'` (Fomin–Zelevinsky matrix mutation, `Basic.lean`).

Novikov–Boone (`lean/QuiverMutation/WordProblem/Main.lean`, namespace `WordProblem`): `nbWord_spec`,
`nbWord_computable`, `novikovBoone` (word problem of one explicit finite presentation is many-one complete).

## Structure
- `INTERFACE.md` — the contract between the tracks; `BLUEPRINT-N.md`, `BLUEPRINT-Q.md` — milestone plans with
  every gap of the sources filled; `journal*.md` — per-milestone journals; `ASSESSMENT.md` — the 11-20 estimate.
- Track N (`WordProblem/`, 11 files, 2713 lines): Mathlib Partrec → TM2 → TM1 → TM0 → modular machine (with tape
  cleanup) → HNN tower over FreeGroup(ℤ²) ⋊ ℤ² → explicit finite presentation.
- Track Q (`Tang/`, 20 files, 6630 lines): Tang §§2–8; intermediate theorem `rowOrbit_iff_mutEquiv` (Q6).
- Total ≈ 9.3k lines (estimate on 11-20: 14–23k + 15–30k for the axiom).

## Gaps/errors found in the sources (all filled; none affects the theorem)
- Tang Prop 7.1 uses charge conservation (4.2) at a non-frozen index → restricted charge lemma (T11).
- Tang Prop 5.1: equal mate coordinates are needed at every stage, not only at the endpoint (charge conservation).
- Blueprint: `mutEquivFix_scale_iff` needs `PHyp` (a zero scale kills a row).
- Simpson/Aanderaa–Cohen assume the TM halts on a blank tape → virgin/blank digit split + cleanup phase (N3).
- Unnecessary in Tang: primality in §7, relators q², θ-invariance, extra C₂ factors, amalgamated products.

## Computability (updated 2026-11-29, milestone E6)
Everything is computable: `univTable := Exec.univTableE` (explicit universal ToPartrec program `univCodeE`,
1199 nodes, compiled to 416,006 TM0 states × 1250 symbols; `docs/executable/BLUEPRINT-E.md`, files
`lean/QuiverMutation/Exec/`), so `nbGens/nbRels/nbWord` and `tangN/tangB0/tangQuiver` are plain `def`s
(check: `lean/scratch-coord/CheckComputable.lean`). The universal instance is astronomically large
(tangN ≈ 10⁴⁰), so only closed-form sizes are evaluable; per-program instances: `Exec/PerProgram.lean`
(e.g. `antihydra_halts_iff`, 882,867,421,892 vertices). The old classical version of `Universal.lean` is kept in
`lean/old/WordProblem/Universal.classical.lean`.

## Follow-up ideas (not started)
Con(ZFC)/Gödel quiver; NP-complete bounded variant via Tang §9; kernel-vector descent algorithm
(`docs/kernel-descent/NOTE.md`).
