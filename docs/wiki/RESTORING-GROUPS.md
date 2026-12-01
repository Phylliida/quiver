# Restoring groups and the resources of computation

A **restoring word** returns the labelled principal matrix to itself; it acts on frozen extensions. This page
records what kinds of groups these words can form, under the **strict positive-kernel hypotheses**: all-even P,
v > 0, Pv = 0, S_i(P,v) > 2v_i. Almost everything here is [paper] (external prover, unrefereed). The explicit
examples are [num] checked; scripts are in `docs/kernel-descent/`.

## Structure theorems [paper]

| theorem | statement |
|---|---|
| kernel determination | two restoring words that transport v to the same vector act identically on every frozen extension, so the group embeds in GL_r(ℤ), r = corank |
| cube complex | it acts freely on a CAT(0) cube complex, with lifted states (B, u) and commuting mutations as cubes, so it's **torsion-free** |
| Coxeter embedding | recording (index, row mod sign) embeds it in a right-angled Coxeter group |
| abelian coupling | after a basepoint change, G = {(g_j) ∈ ∏ G_j : Σ Δ_j(g_j) = 0}, with the G_j on disjoint supports |
| corank 2 | trivial or ℤ |
| rank 2 | free (the fundamental group of the graph of states and commuting panels) |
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

The open step toward small undecidable quivers is replacing ℤ in F₃ ×_ℤ F₃ by a group with undecidable word problem
(OPEN-PROBLEMS.md).
