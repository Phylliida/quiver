# An accessible proof that mutation-acyclicity is decidable: dependency analysis (2026-11-29)

**Goal (user):** an explanation of why mutation-acyclicity is computable that a human can read. YES is
semi-decidable by breadth-first search, so the whole content is a NO procedure.

**Prior work:**
* **Tang** proved decidability first, for all skew-symmetrizable matrices, using tilted and quasitilted algebras
  (cited in `writeup/simple-decidability.tex`).
* **Ours:**
  * `writeup/acyclicity.tex`, Theorem D (axis walk with explicit bounds);
  * `writeup/simple-decidability.tex` (breadth-first search in a box, plus a bounded Speyer–Thomas certificate
    search, Lean-checked, with heavy separation estimates);
  * `decidePoly` (polynomial time).
* So the target is a new, short, readable proof, not a first proof.

## 1. The irreducible structural input

Every route based on the beacon needs this:

> **(SC) Slice chamber.** At a seed order, the beacon is positive on exactly the positive roots of *some* acyclic
> seed: the slice at the beacon's chamber.

**Why it can't be dropped.** It is what makes the search rule sound: the surviving candidate is that slice's
simple basis. It is also what lets ψ-normalization agree with root signs. Without ψ-normalization the candidate
set is infinite, because the Coxeter powers act on it. Explicit size bounds can replace normalization (the CAP
bound, the XN bound), but they are just as deep.

**(SC) is short.**
* It is Theorem M plus the standard description of slices: sections, APR tilts, Happel and Ringel
  (`acyclicity.tex` Cor. `slicechamber`).
* Theorem M has a half-page elementary form, the **arrow inequality**: `θ_k < θ_l < ρ²θ_k` for every arrow `k → l`,
  where `θ = y⁻/y⁺`.
  * It is proved by a flow argument on the eigen-equations of Ringel's positive eigenvectors
    (`simple-decidability.tex` Thm `arrow`; Lean `arrow_ineq`).
  * Together with directedness it gives Theorem M.
* **Neville–Thomas does not replace (SC).** It gives the c-vector and companion transport cleanly (a reproof of
  Speyer–Thomas: c-vectors are noncrossing exceptional sequences, and `U_t = C_tᵀU₀C_t` at linear proper orders,
  of which there are finitely many up to wiggles). So it can replace our seed-order and Theorem P bookkeeping.

## 2. The second input: certificate completeness

A run that ends obtuse gives an acyclic `Q_Γ` with an Euler congruence. That alone does **not** prove `B ~ Q_Γ`:
braid orbits contain the companions of all complete exceptional sequences, not only of seeds (the Neville–Thomas
caveat). So the NO side has to reject such an order with a finite test that passes at some seed order on every YES
input:
* **Theorem A.** A Speyer–Thomas certificate (`StOk` for `c^m e_k` in Γ-coordinates) proves `B ~ Q_Γ`. This is half
  a page.
* **Completeness at some order.** Either:
  * the axis walk (Theorem B′: it uses (SC) only, and walks chamber to chamber until the sign patterns stabilize);
    or
  * sign-stable orders (the τ-shift lemma, through the cluster category).
* **Remaining technical point.** A computable stopping test for the walk, i.e. knowing when the sign patterns have
  stabilized. Theorem D used explicit bounds; a structural criterion would be nicer.

## 3. What the search rule contributes

It makes the descent at every order halt with no explicit bounds:
* **Finiteness of candidates:** trace bound, `J`, and recovery of `d` from one row (Ringel's positive
  eigenvectors).
* **Halting:** no candidate survives an infinite run.
* **Soundness:** directly from (SC), since every ψ-positive root is a positive root of the slice. This needs neither
  Route A nor the run ending obtuse.

It replaces Theorem D's runtime bounds.

## 4. Proposed accessible proof (about 5–6 pages)

1. **Setup.** Companions, Coxeter matrix and beacon; Speyer–Thomas or Neville–Thomas transport at seed orders.
   Citations only.
2. **Certificates (Theorem A).** A certificate proves mutation equivalence. Half a page.
3. **Arrow inequality ⇒ Theorem M ⇒ (SC).** About 1.5 pages, citing slices and APR tilts.
4. **Descent at a seed order ends at the slice simples.** The no-stuck lemma (Deodhar–Dyer) plus finiteness. About
   0.75 pages.
5. **Search rule.** Finiteness, halting and soundness via (SC). About 1.25 pages.
6. **Certificate completeness at some order** (axis walk). About 0.75 pages, plus the stopping test.
7. **Assembly.** YES by breadth-first search or a certificate. NO when every order is rejected: the search fires,
   the run gets stuck, the ending is not Euler-triangular, or the walk finds no certificate.

Prover question (`PROVER-PROMPT-NO.md`): is there a route that avoids (SC) and certificate completeness, using
only standard citations?
