# astraprover: positive strand reduction for every transposed torus scan (partial progress on P2), 2026-12-08

**Statement.** For a ≥ b ≥ 2, the braid (σ₁⋯σ_{a−1})^b on a strands is positive-isotopic (Artin relations, cyclic
shifts, positive Markov moves) to (σ₁⋯σ_{b−1})^a on b strands. A fixed positive prefix on the bottom b strands may be
carried along (descending Coxeter word form).

**Proof (verbatim summary of the posted argument).** A(s,t) = σ_s⋯σ_t, D_p = A(1,p−1), F_p = σ_{p−1}⋯σ₁.
* σ_j A(s,t) ≡ A(s,t) σ_{j−1} for s < j ≤ t (commute, one braid relation, commute); reversing (s,t) = (1,p−1):
  F_p σ_j ≡ σ_{j−1} F_p for 2 ≤ j ≤ p−1.
* (1) F_p^m ≡ A(p−m,p−1) F_{p−1}^m for 1 ≤ m < p (F_p^m = F_p^{m−1}σ_{p−1}F_{p−1} ≡ σ_{p−m}F_p^{m−1}F_{p−1}, induction).
* Fix b; C_p := A(p−b+1,p−1) (p ≥ b). For p > b, t ≥ 0: C_p^t F_p^b ≡ C_p^t A(p−b,p−1) F_{p−1}^b ≡
  A(p−b,p−1) C_{p−1}^t F_{p−1}^b (shift identity). σ_{p−1} occurs exactly once; positive Markov deletion gives
  C_{p−1}^{t+1} F_{p−1}^b. From p = a, t = 0 iterate to C_b^{a−b} F_b^b = D_b^{a−b} F_b^b.
* F_p^p ≡ D_p^p (induction via (1) at m = p−1 and its reversal D_p^{p−1} ≡ D_{p−1}^{p−1}F_p). Output D_b^a.
* Coxeter words on a path are related by commutations + cyclic shifts (source/sink flips); on powers, xy ↦ yx by moving
  the initial x of (xy)^b to the end. Covers (P₀P₁)^b, D_a^b, F_a^b inputs and both output forms. No coprimality needed.

## Coordinator review: correct
All identities checked (index ranges j ∈ [2,p−1] in (1) since m < p; σ_{p−1} occurs once in A(p−b,p−1)C_{p−1}^tF_{p−1}^b,
so the inverse positive Markov move applies; A(p−b,p−2) = C_{p−1}; the F^p ≡ D^p induction). Consequence: the transposed
Lissajous scan of x^a + y^b ((P₀P₁)^b on a strands) is positive-isotopic to the Lissajous scan ((P₀P₁)^a on b strands),
so by FPST Cor 13.12 (`FPSTConj.scannable_posIso`, Lean) their divide quivers are mutation equivalent. General P2 open.
