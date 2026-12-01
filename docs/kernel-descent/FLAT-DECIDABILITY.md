# Flat mutations and weak-source decidability (prover log `improved-gadget-3.txt` lines 2192–3147)

Coordinator review, 2026-11-30. These results extend our formal kernel-descent theorem (`KDesc.kdDecide_iff`), which
decides mutation equivalence on the class of quivers equivalent to a **strict** source with one-dimensional kernel.
Our `Tang/Normalize.lean` already proves the **non-strict** Lemma 4.1 (`normalize`, weak budgets `Inc`), which is
the key input below.

**Setting.** All-even skew-symmetric P with a positive kernel vector v. A mutation at k is **flat** if
`S_k(P,v) = Σ_j [P_kj]₊ v_j = 2v_k`; the transported vector is then unchanged.

## Claims (paper-level: plausible)
1. **Invariant parity graph Γ.** Edges are the entries ≡ 2 (mod 4). Γ is mutation invariant: corrections are ≡ 0
   (mod 4), and negation preserves residues mod 4 of even numbers.
2. **Flat vertices cannot point up.** If `P_kj ≠ 0` then `v_j ≤ v_k`, with `|P_kj| = 2` when `v_j = v_k`.
   Consequences:
   - flat mutations at different weights commute (Theorem 1: block decomposition by weight);
   - within a weight level, the flat-eligible vertices form paths and cycles.
3. **Finite flat orbits (Theorem 2).** `|P′_ij| ≤ max(|P_ij|, C) + nC²` with `C = ⌈2v_max / v_min⌉`.
   For v = 𝟏 this is the sharper `max(|P⁰_ij|, 2) + 4c_ij`.
4. **Decidability for weak sources, corank one (Theorem 3).** Take P of corank 1 with primitive positive kernel
   generator v and `S_k(P,v) ≥ 2v_k` for all k. Then `P ~ P*` is decidable for an arbitrary P*:
   - normalize (non-strict Lemma 4.1);
   - the target's primitive positive kernel generator u bounds the number of strict steps by `Σu − Σv`;
   - between strict steps, the flat orbits are finite.

   This generalizes `KDesc` from strict to weak sources, and allows the source and target to have different kernel
   vectors.
5. **Higher corank (Theorem 4).** Suppose the source has a positive kernel vector with weak budgets, and the target is
   "universally nondecreasing on its nonnegative kernel" (an LP-checkable condition). Then a shortest connecting word is
   nondecreasing both forwards and backwards, so it is flat, and a finite search decides equivalence.
6. **Generalized Schur invariant.** If `Q = XP`, then `F − XPXᵀ` is invariant under active mutation. This is the same
   invariant as GadgetMin's `F + QP⁻¹Qᵀ`. Consequence: the frozen–frozen block cannot synchronize zero-charge Markov
   registers.

## Verified numerically (`docs/size-reduction/numerics/ig3_check3.py`)
- **Nonuniform register.** The 5-vertex P with `v = (2,2,1,1,1)` has budgets (4,4,6,6,2), so vertices 1, 2 and 5 are
  flat. Repeating the word `12` restores P and sends `q₀ = (2,0,−2,−2,0)` to `q_t = (2+4t, −4t, −2, −2, 0)`.
- Its labelled flat principal orbit has exactly 4 matrices.

## Formalization target (not scheduled)
Theorem 3, and then Theorem 4, on top of `Tang/Normalize.lean` (`normalize`) and `KDesc/`. The new ingredients are the
mod-4 invariance and the flat-orbit bound, then a bounded search with a soundness/completeness proof, in the style of
`kdDecide_iff`. Rough size: 1.5–3k lines.

## Coverage (coordinator, 2026-11-30; `flat_coverage.py`)
**Never mutation-acyclic.** A positive kernel vector with weak budgets survives every mutation: normalization gives
a nondecreasing representative with the same endpoint column. An acyclic quiver with at least one arrow has a source
vertex, whose row is ≥ 0 and nonzero, so it has no positive kernel vector. Hence Theorem 3/4 classes are never
mutation-acyclic, and the hypothesis is a **certificate of non-mutation-acyclicity**.

**Membership test.**
- Necessary condition: in a covered corank-1 class, every member's primitive kernel generator is positive.
- Descent: mutate at any k with `S_k < 2v_k` and transport v. The class is covered iff no coordinate ever drops to
  ≤ 0; descent then ends at a weak source.

**Measured coverage** (all-even entries):

| n | entries | covered |
|---|---|---|
| 3 | exhaustive, \|b\| ≤ 12 | 282/2196 = 12.8% |
| 5 | {0,±2,±4} | 1.4% |
| 5 | {±2,…,±8} | 5.1% |
| 7 | {0,±2,±4} | 0.7% |
| 7 | {±2,…,±8} | 1.7% |
| 9 | {±2,…,±8} | 0.4% |

- **n = 3:** covered ⇔ mutation-cyclic (BBH: weights ≥ 2 and C ≤ 4), which agrees on all 2196 quivers. So for even
  3-vertex quivers there is a complete dichotomy: mutation-acyclic, or covered by Theorem 3.
- **Even n:** corank 1 is impossible, so Theorem 3 covers nothing. Theorem 4 needs a singular matrix, which is rare.
- **Odd n:** coverage decays roughly like the chance that the kernel generator has constant sign.

## Corank and restoring groups (`improved-gadget-3.txt` lines 3148–4300), coordinator review 2026-11-30
Numerics: `corank_checks.py`, all pass.
- **Flat directed cycles.** For n = 5–9 the flat orbit sizes are 11, 18, 29, 47, 76, the Lucas numbers, as claimed.
  The 4-cycle has 6 states, restoring flat words are powers of Tang's word T = 1324, and the pair-sum matrix
  `[[3,2],[−2,−1]]` is right.
  - The zero-charge invariant `H_M` checks out (3000 random rows).
  - The drift is right too: Tang's rows give F_fg = 8n (40 after T⁵).
- **Markov register.** Anchor-row decidability, with the stabilizer of a nonzero row trivial or cyclic (uses the
  GadgetMin plateau classification). Plausible.
- **Initially flat systems.** The components are weight-2 directed cycles; flat-only reachability is decidable via
  integer lattice membership. Plausible.
- **Kernel determination (strict).** Restoring words that agree on v agree on every frozen extension, by strict
  normalization. Plausible; it's the same mechanism as KDesc. Hence the restoring group embeds in GL_r(ℤ), r = corank.
- **Corank 2: virtually cyclic restoring groups**, via the pointed orbit cone with two boundary rays. Plausible. The
  weight-4 4-cycle example is checked: `R_T = [[−1,4],[−4,15]]`, (1,1) → (3,11) → (41,153) → (571,2131) → (7953,29681).
- **Corank 3.** The Sym² representation of ⟨[[1,4],[0,1]], [[1,0],[4,1]]⟩ keeps `R_g v ≥ (1,1,2)` on 3000 random
  words. Context (coordinator): F₂ × F₂ needs GL₄. Subgroup membership is undecidable in SL(4,ℤ) (Mikhailova) and a
  long-standing open problem in SL(3,ℤ). So corank 3 sits exactly at a famous open problem.
- **Caveat.** These are statements about restoring words for a *fixed* principal matrix under strict or flat
  hypotheses, not about unrestricted mutation equivalence. The new facts are now in `PROVER-PROMPT-DECIDE.md`
  (F9–F11, D6).

## Corank-3 free-group register (`improved-gadget-3.txt` lines 4301–4797), coordinator review 2026-11-30
Numerics: `register5_check.py`, all pass.
- **The quiver.** `P = [[0,0,6,6,−6],[0,0,−6,−6,6],[−6,6,0,0,0],[−6,6,0,0,0],[6,−6,0,0,0]]`: corank 3, kernel
  `(x,x,y,z,y+z)`, `v₀ = (1,1,1,1,2)`, strict budgets.
- **The moves.** The pair moves A = 12, B = 35, C = 45, each followed by its swap, restore P. The labelled words
  `w_U = 12351235` and `w_V = 12451245` restore P and give exactly the `R_U`, `R_V` claimed, both of determinant 1.
  - Transported v₀: (379,379,2209,1,2210) and (379,379,1,2209,2210).
  - The Gram matrix of A, BAB, CAC is 2 on the diagonal and −34 off it.
  - The invariant form takes the value −16 at (1,1,1).
  - No identity among 3000 random reduced words.
- **Paper-level, plausible:**
  - freeness, by ping-pong on `p_i = α_iᵀDt`;
  - the full classification `𝒢(P) ≅ F₂` (labelled), with `(C₂*C₂*C₂) ⋊ S₃` when relabelling is allowed;
  - the family with k + 3 vertices, corank k + 1, realizing F_k.
- **Threshold.** Nonabelian strict restoring dynamics needs corank ≥ 3 (by the corank-2 theorem), and corank 3 is
  achieved with 5 vertices. Two disjoint copies give F₂ × F₂ at 10 vertices, corank 6.
- **Relevance.** This makes the undecidable direction of Target A in `PROVER-PROMPT-DECIDE.md` look more plausible.
  The prompt's D6 is updated.
