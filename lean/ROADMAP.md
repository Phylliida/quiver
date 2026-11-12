# Roadmap

What is proved, what is an axiom, and what to formalize next. Writeup numbering refers to
`../writeup/acyclicity.tex`.

## Done
* Mutation is an involution and commutes with relabelling; mutation-acyclicity is invariant.
* Theorem A in direct form (certificate ⇒ mutation-acyclic), from `speyerThomas` + NZ.
* A Boolean checker, proved sound (no extra axioms) and complete (Kac positivity).
* The §3.3 example, kernel-checked.
* Theorem D in the form "bounded certificate search decides mutation-acyclicity", modulo `smallSeed`.

## Next (elementary, axiom-free)
1. Derive `exchange_eq_cT_mul_mul_c` from `speyerThomas` + `realRoot_nonneg_or_nonpos`.
   Sign-coherence of `c`-vectors follows from ST (1) and Kac. Then induct on the mutation sequence:
   if column `k` of `C_t` has sign `ε`, then `C' = C F_ε` with `F_ε = J_k + [εB]₊^{k·}`, and
   `μ_k(B) = F_εᵀ B F_ε` for skew `B`.
2. Lemma 2.1 (Coxeter matrix): `c_U = -U⁻¹Uᵀ` is the unique map with `χ_U(x,y) = -χ_U(y, c_U x)`;
   `s_{w_1} ⋯ s_{w_n} = c_U` for a basis with unitriangular Gram matrix.
3. Theorem A in algorithmic form: descent moves + triangular Gram matrix + `Certify` output ⇒ a
   valid certificate (uses 2).
4. Lemma 6.1 (trace bound) and Lemma 6.9 (sizes), Lemma 6.10 (Liouville).
5. Kac positivity (`realRoot_nonneg_or_nonpos`) via Humphreys §5.4 (dihedral subgroups).

## Replacing `smallSeed` by finer axioms
Plan: state, as concrete axioms about root systems and real eigenvectors,
* Proposition 5.1 (seed orders) — from [ST, Thm 1.1] and braid-group transitivity [CB93, Ri94b];
* the spectral facts (H5) and Lemma 2.3 (Perron functionals) — [dlPT90, Ri94, AC76]; strict
  dominance for quivers with cycles has no reference yet;
* Corollaries 5.9–5.10 (axis chambers are slice chambers) — consequence of **Theorem M**;
* Theorem 2.5 (Deodhar–Dyer canonical simple systems);

and then prove Lemma 5.3 (transport), Lemma 5.11 (no stuck pairs), Proposition 5.12 (descent),
the axis walk (Theorem B′), Lemmas 6.4–6.14 and Theorem 6.15, and derive `smallSeed`.

## Long term
Theorem M itself needs derived categories of quiver representations (AR theory, the transjective
component, Serre duality, the Kronecker subcategory). Mathlib has triangulated categories but no
representation theory of quivers.
