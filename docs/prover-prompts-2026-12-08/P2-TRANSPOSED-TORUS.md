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

---
# Follow-up (astraprover, 2026-12-08): the monotone reduction fails; D_{2r+3} detour; Ito correction

* **Counterexample to monotone top-strand reduction.** The standard D_{2r+3} divide (explicit real morsification
  f_t = (x+t/2)(y² − P_t(x)²(x+t)), P_t = ∏_{j<r}(x − jt)) has a 4-strand scan with cyclic word w = 1·2²·3^{2r}·2²·3,
  minimal index 3. Up to rotation only one commutation is available and no braid triple occurs, so σ₃ occurs 2r+1
  times in every positively equivalent rank-4 word: no top-only Markov deletion can start.
* **Uniform positive detour with one temporary strand** (h = 2r−1): insert 4 (rank 5), reach 1·2·3·2·3·2·3^h·4·3, delete
  the unique 4; at rank 4 reach 1·2^{h+2}·1·2·3·2, delete the unique 3; at rank 3 reach (12)³·2^h, which is the rank-3
  scan word 1²·2·1²·2^{2r} up to positive moves.
* **Coordinator check** (`checks/p2_d2r3_check.py`, BFS over positive words at fixed rank): r = 1, 2, 3 — the rank-4
  class of w has 16/20/24 words, all with #σ₃ = 2r+1; every detour step is a positive equivalence at its rank.
* FPST's (6,4) and (8,4) figure scans are minimal index with braids Δ₄³, Δ₄⁴, matching the Lissajous braids by the
  alternating half-twist identity (the non-scannable (6,4) divide is linked by triangle moves to a scan with the same
  braid).
* **Correction (Ito, arXiv:0805.1447):** uniqueness of minimal-index closed braids needs a strand-dependent FDTC threshold
  r(n), not FDTC > 1; the coordinator's suggested shortcut does not apply.
* Suggested next lemma (astraprover): simulate a bottom endpoint fold (insert a sole σ₁ at an end cap, shift labels up)
  by top-only positive moves for two presentations of a connected scan.

---
# Follow-up 2 (astraprover): the bottom-fold lemma fails for connected (non-algebraic) divides

Three-strand scan L = R = ∅, W = 21 (braid 2112, connected divide, linking numbers (1,1,0) — not algebraic); its
bottom-fold gives L = 1, W = 32 (braid 13223 ~ 12233 on four strands). Invariant argument: in the circular projection
deleting letters > 3 there is a single block 22 and a gap containing the lone 1 and ≥ 1 three; no Artin relation
involving 1 or 2 can apply, 343 → 434 keeps a 3, Markov moves at rank ≥ 4 only touch letters > 3, and
length − strands = 1 is invariant, so at rank 4 there are always two 3's and the step to rank 3 is impossible.
**Coordinator check** (`checks/p2_fold_check.py`): BFS from 12233 with positive moves and positive Markov moves up to
rank 5 (225 states) and rank 6 (2535 states) never reaches rank 3. Open: the algebraic (or prime-link) version.

---
# Follow-up 3 (astraprover): Coxeter-prefix fold lemma; full-twist insertion; rank-3 written full-twist theorem

* **Coxeter-prefix lemma.** If the n-strand word U is positively equivalent to D_n·V at the cut (D_n = σ₁⋯σ_{n−1}),
  the bottom-folded word σ₁·T(U) ≡ D_{n+1}·T(V) ~ T(V)·D_{n+1} ≡ D_{n+1}·V (σ_{i+1}D_{n+1} ≡ D_{n+1}σ_i); delete the unique
  σ_n to get D_n·V. Franks–Williams: a full twist on all strands forces minimal index, so strand reduction must precede
  any full-twist argument.
* **Full-twist insertion.** For a literal word U·D_n^n·V, any bottom insertion inside D_n^n can be slid to a block start
  (or, in the last block, to just after its σ₁, using the descending Coxeter suffix of D_n^{n−1}σ₁), reducing to the
  Coxeter-prefix lemma; the remaining case is an arbitrary marked factorization of Δ_n².
* **Rank-3 theorem.** Every bottom fold through a written contiguous positive block representing Δ₃² (arbitrary positive
  context) is undone positively with at most one temporary strand: the 8 words for Δ₃², all 7 cuts each; all but 4 cuts
  expose a prefix 12 in Y or suffix 21 in X; the exceptions (11|2112), (112|112), (211|211), (2112|11) pair under reversal;
  explicit chains for (11,2112) and (211,211).
* **Coordinator check** (`checks/p2_fulltwist3_check.py`, output `.out`): (a) the Artin class of 121212 is exactly the 8
  listed words; (b) the exceptional cuts are exactly the 4 stated; (c) all four explicit digit segments are Artin
  equivalences; (d) theorem instances for V ∈ {∅, 1, 2, 12, 21, 22} × 8 words × 7 cuts: from V₁X₁1Y₁ (rank 4), positive
  moves + positive top Markov moves with rank ≤ 5 reach rank 3, always inside the class of V·X·Y (≤ 58,670 states).
* Open: general rank, and blocks only exposed by Artin sequences crossing the insertion.
