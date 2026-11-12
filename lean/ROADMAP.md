# Roadmap

What is proved, what is an axiom, and what to formalize next. Writeup items are named by their
LaTeX labels in `../writeup/acyclicity.tex`.

## Done
* Mutation is an involution and commutes with relabelling; mutation-acyclicity is invariant.
* `B^t = C_tᵀ B⁰ C_t` and sign-coherence, from `speyerThomas` + Kac positivity (no longer an axiom).
* Theorem A in direct form (certificate ⇒ mutation-acyclic).
* A Boolean checker, proved sound (no extra axioms) and complete (Kac positivity).
* The §3.3 example, kernel-checked.
* Theorem D in the form "bounded certificate search decides mutation-acyclicity", modulo `smallSeed`.

## Next (elementary, axiom-free)
1. Lemma 2.1 (Coxeter matrix): `c_U = -U⁻¹Uᵀ` is the unique map with `χ_U(x,y) = -χ_U(y, c_U x)`;
   `s_{w_1} ⋯ s_{w_n} = c_U` for a basis with unitriangular Gram matrix.
2. Theorem A in algorithmic form: descent moves + triangular Gram matrix + `Certify` output ⇒ a
   valid certificate (uses 1).
3. The trace bound (Lemma `trace`), Lemma `sizes`, Lemma `liouville` of §6.
4. Kac positivity (`realRoot_nonneg_or_nonpos`) via Humphreys §5.4 (dihedral subgroups).

## Replacing `smallSeed` by finer axioms
Plan: state, as concrete axioms about root systems and real eigenvectors,
* Proposition `seedorder` (seed orders) — from [ST, Thm 1.1] and braid-group transitivity [CB93, Ri94b];
* the spectral facts (H5) and Lemma `perron` (Perron functionals) — [dlPT90, Ri94, AC76]; strict
  dominance for quivers with cycles has no reference yet;
* Corollaries `slicechamber` and `intermediate` (axis chambers are slice chambers) — consequence of **Theorem M**;
* Theorem `dyer` (Deodhar–Dyer canonical simple systems);

and then prove Lemma `transport`, Lemma `nostuck`, Proposition `descent`, the axis walk
(Theorem B′), the lemmas of §6 and Theorem `explicit`, and derive `smallSeed`.

## Long term
Theorem M itself needs derived categories of quiver representations (AR theory, the transjective
component, Serre duality, the Kronecker subcategory). Mathlib has triangulated categories but no
representation theory of quivers.
