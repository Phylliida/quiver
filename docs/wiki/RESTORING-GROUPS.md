# Restoring groups and the resources of computation

A **restoring word** returns the labelled principal matrix to itself; it acts on frozen extensions. This page
records what kinds of groups these words can form, under the **strict positive-kernel hypotheses**: all-even P,
v > 0, Pv = 0, S_i(P,v) > 2v_i. Almost everything here is [paper] (external prover, unrefereed). The explicit
examples are [num] checked; scripts are in `docs/kernel-descent/`.

## Structure theorems ([paper] unless marked)

| theorem | statement |
|---|---|
| kernel determination | two restoring words that transport v to the same vector act identically on every frozen extension, so the group embeds in GL_r(ℤ), r = corank. **[Lean]** `Restoring.kernel_determination`, `orbit_injective`, `restoringGroup_embeds_GL` |
| cube complex | it acts freely on a CAT(0) cube complex, with lifted states (B, u) and commuting mutations as cubes, so it's **torsion-free**. Torsion-freeness: **[Lean]** `Restoring.restoringGroup_eq_one_of_pow_eq_one` (any corank), by a combinatorial proof without CAT(0) (astraprover P5: refined labels + oriented strict normalization + lexicographic minimality; `docs/prover-prompts-2026-12-08/P5-RESPONSE.md`) |
| Coxeter embedding | recording (index, row mod sign) embeds it in a right-angled Coxeter group |
| abelian coupling | **as stated, ill-posed** (RESTO 2026-12-08): the prover's theorem is for *finitely generated* G only, with Δ_j defined there (projections to irreducible factors of the parabolic closure in the refined-label RACG); see `docs/formalization-survey/agents/RESTO.md` |
| corank 2 | trivial or ℤ. **[Lean] partial:** `Restoring.corank_two_structure` (cyclic subgroup of index ≤ 2, every element outside it an involution); full statement when also rank 2 (`restoringGroup_cyclic_of_rank_two_corank_two`, all 4×4 cases). **Full statement [Lean]:** `Restoring.restoringGroup_trivial_or_infinite_cyclic_of_corank_two` (trivial or ≅ ℤ), `restoringGroup_cyclic_of_corank_two` |
| rank 2 | free (the fundamental group of the graph of states and commuting panels). **[Lean]** `Restoring.restoringGroup_isFree` |
| **corank law** | F₂^t inside ⇒ corank ≥ 3t (integral representations preserving a proper cone) |
| **rank law** | ℤ^t inside ⇒ rank ≥ 2t (Woodhouse axis theorem ⇒ an induced matching of size t) |
| vertex law | F₂^t needs exactly 5t vertices, or 5t + 1 if connected (t ≥ 2) |
| rank 4 | hyperplane stabilizers and centralizers of non-virtually-abelian subgroups are free; commuting F₂'s separate onto orthogonal supports |
| fiber-product obstruction | an undecidable fiber product can't be the *entire* restoring group, so undecidability needs an **invisible kernel** |

## Examples [num]

| quiver | vertices | restoring group | check |
|---|---|---|---|
| weight-4 directed 4-cycle | 4 | ℤ (eigenvalues 7 ± 4√3) | `corank_checks.py` |
| P₅ = [[0,0,6,6,−6],…] | 5 | F₂, exactly; Lorentzian invariant form | `register5_check.py` |
| two copies of P₅ | 10 | F₂ × F₂ (optimal) | follows |
| P₅ ∪ P₅ joined by one vertex | 11 | F₂ × F₂, connected (optimal) | `register11_check.py` |
| P₃ = [[0, A⊗D], [−Aᵀ⊗D, 0]], A_ij = 4(i−j) | 12 | one word with 3 expanding eigenvalues; another with negative expanding ones | `rank4_spectral_check.py` |
| amplified register | 14 | repeated visible eigenvalue 49 + 20√6 | `register14_check.py` |
| four-batch register | 16 | an **invisible relation** (𝒜ℬ)² = 1 visibly but not on the hidden space; visible image F₃ ×_ℤ F₃ | `register16_check.py` |
| with data and marker rows | 24 | as above, as an ordinary quiver | `register16_check.py` |
| invertible E, two data rows | 18 | the same register with no markers (two-row rigidity by the flag argument [paper]) | `register18_check.py` |
| **five-batch selector quiver** | 23 | visible group is a fiber product over the nonabelian ℤ * C₂ = ⟨T, G \| G²⟩; selector stabilizer F₇; invisible history counters | `register23_check.py` |

The open step toward small undecidable quivers is replacing ℤ in F₃ ×_ℤ F₃ by a group with undecidable word problem
(OPEN-PROBLEMS.md).

**Update (2026-11-30).** At 23 vertices the common quotient is already **nonabelian** (ℤ * C₂). The open step is
now to make one selector's finite-state stabilizer graph encode *several independent* relators, ideally an
undecidable presentation, without adding a batch per relator. Selector theorems [paper]:
- a single hidden direction: all nonzero hidden selector restrictions are proportional to one spacelike covector;
- saturated subgroup selection is impossible;
- zero-mean markers can't record history;
- the stabilizer of any rational hidden covector is computable (a Morse-lemma argument; also a complete finite
  search).
