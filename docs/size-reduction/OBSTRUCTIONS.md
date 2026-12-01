# Local-gadget obstructions and constructions (prover log `improved-gadget-3.txt`, lines 885–1773)

Coordinator review, 2026-11-30. Numerics: `numerics/ig3_check.py` (exact integer mutation).

## Verified constructions (numerically exact)
- **3-vertex non-radical gadget.** Principal block `P0` on (a,b,c,j) = `[[0,4,−2,2],[−4,0,2,−2],[2,−2,0,0],[−2,2,0,0]]`,
  frozen row `q = (−x,−x,2x,y)`. The word `c a b c` followed by the swap (a b) restores `P0` and maps `(x,y) ↦ (−x, y+4x)`.
  Checked for even x, y ∈ [−6,6]. Not radical: `qP0 ≠ 0`.
- **Connected 4-vertex radical reflection.** Eight vertices with `P_ij = 2 det(Z_i, Z_j)` for
  `Z = (−1,0),(1,2),(0,−1),(0,1),(1,3),(2,1),(−3,1),(0,−7)`; operation `c a b d` followed by `(a b)(c d)`.
  - Radical rows: `p = (2,2,−1,−5,−1,2,1,0)` and `r = (0,0,0,0,20,−19,−6,5)`, with `pP = rP = 0` and zero charge.
  - Action: `2(xp + yr) ↦ 2(−xp + yr)`. Checked for x, y ∈ [−5,5].
  - Novel point: the outside coordinates get corrections of both signs.
- **Shared 49-vertex principal architecture.** Columns `Z_c = −V`, `Z_{a_i} = −U_i`, `Z_{b_i} = U_i + t_i V`, `Z_{d_i} = V`,
  `Z_z = −(m − 1 + Σt_i)V`. For every i, the word `c a_i b_i d_i` followed by `(a_i b_i)(c d_i)` restores P. Checked on
  40 random 2-D instances.
  - The prover's own obstruction: kernel transport splits into a nonpositive-Gram reflection representation and a
    finite symmetric-group representation, so neither can carry Tang's irreducible 4-dimensional representation.

## Obstructions (paper-level review: plausible; not formalized)
1. **≥ 4 vertices for radical reflections.** Assume `P𝟏 = 0`, all budgets > 2, `qP = 0`, `q𝟏 = 0`, a word on T with
   |T| ≤ 3, and restoration up to a permutation inside T. Then outside coordinates are unchanged. The argument:
   - kernel transport conserves charge;
   - normalization (`Tang/Normalize.lean`) gives `d = R𝟏 − 𝟏 ≥ 0`, nonzero, in `K_T`;
   - hence nontrivial computation needs `dim K_T ≥ 2`;
   - for |T| ≤ 3 this forces rank `P_{:,T}` ≤ 1, so `P_{T,T} = 0`, which leaves only an opposite-column pair, whose
     corrections cancel.

   This is a natural companion to `GadgetMin.min_gadget_size` and is probably formalizable with
   `Tang/Normalize.lean` plus `KDesc`.
2. **Locked pairs.** Two vertices joined by an even nonzero edge, with equal positive transported coordinates, cannot
   start a strictly decreasing reverse word. This kills the proposed 48-vertex `ZᵀEZ` family for all words.
3. **No nonlinear re-encoding of pair moves.** The pair averages evolve linearly, so the invariant span contains
   rowspan(D), on which the moves act faithfully as `C₂ * ⋯ * C₂`. But Tang's group contains ℤ², so it is not such a
   free product (Kurosh). Hence exact generator-by-generator equivariance is impossible for any encoding Φ.
4. **`R|_{K_T} = −I`.** Any radical reflection negating q must negate both local kernel directions. This gives a
   cheap LP test: a nonzero `v ≥ 0` in `K_T` with `S_k(v) ≥ 2v_k` on T rules the candidate out.

Net effect on our plan: none. The best proposed bound is still the prover's 62, which depends on Ol'shanskii's
theorem and is unverified. Our verified line is SC2 = 4m + 4, with stage 3 = 4m + 2 in progress.
