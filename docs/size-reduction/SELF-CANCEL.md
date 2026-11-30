# Self-cancelling architecture: no gadgets, no mirror (design note, 2026-11-30)

Source: external prover log `prover-logs/improved-gadget.txt`, parts after the mirror section (lines ~323–2037).
Coordinator review below. User decision: implement in stages, each a separate verified variant, and in parallel
investigate Kegel–Li–Ren's small undecidable group.

## Setting (Tang's main component)
- Reflection blocks `i = 1..m`; `K = Fin m × Bool` holds the pairs `(i,+)`, `(i,−)`.
- Main vertices `Kp = K × Bool`: mates `(s,0)`, `(s,1)` with opposite columns, `P_{(s,ε),(t,η)} = (−1)^{ε+η} E_st`.
- `|E_st| = −D_st` for `s ≠ t` in different blocks and `E = 0` inside a block. The ±A/2 structure is
  `|D_{iσ,jτ}| = L_ij − στ·A_ij/2`, with `L_ij` constant (Tang), per pair `|A_ij|/2 + 4` (our `FrameP`, R1), or
  distinct per pair (stage 2).
- Data rows are constant on mates and antisymmetric between `(i,+)` and `(i,−)`: entries `(d,d,−d,−d)` on block `i`.

## Claims and status
1. **Full four-vertex moves cancel all frozen–frozen corrections.**
   - A full move mutates `(i,+,0),(i,+,1),(i,−,0),(i,−,1)`, which are mutually nonadjacent.
   - Data–data: `2corr(d,−e) + 2corr(−d,e) = 0`.
   - Data rows stay in the pattern along full moves, because `|E_{i+,j−}| − |E_{i−,j−}| + |E_{i+,j+}| − |E_{i−,j+}| = 0`
     for the ±A/2 structure.
   - Numerics: `docs/size-reduction/numerics/selfcancel_check.py` gave 320/320 with Tang-structured E. Random E
     breaks it. The forward direction already uses full syllables (`frame_iff` gives words of `pairOf i`).
2. **Two global markers.** On block `i`, `M₁ = (c,−c,c,−c)` and `M₂ = (c,−c,−c,c)` with `c = c_i = 4i`.
   - Their corrections cancel too (numerics as above).
   - They are invariant under pair moves up to the mate swap: mate-antisymmetric rows are invisible to pair moves.
   - The signatures `(±c_i, ±c_i)` distinguish all `4m` main vertices, so they pin σ = 1 at the source
     (Prop 5.1's base case) and identify the vertices at the endpoint.
3. **Equal mates from an invertible E.** This replaces Tang's per-pair markers.
   - `(Pv)_{s,ε} = (−1)^ε (E z)_s` with `z_s = v_{s0} − v_{s1}`. So if `E` is invertible over ℚ, then `z = 0`.
   - This applies at every backward-extraction stage, because the current principal block is `B0∘σ` (Shape).
   - The signs of `E` are free: Tang only fixes `|E|`, and the budgets `Σ_t |E_st|` are sign-independent.
   - Existence: the Pfaffian has a nonzero monomial per perfect matching.
   - **Lean needs a constructive choice.** Proposal: make the offsets of a block matching (blocks `2j−1 ↔ 2j`, plus a
     triangle if `m` is odd) dominant. The 4×4 Pfaffian of a dominant block pair is
     `s₁s₂(L−A/2)² − s₃s₄(L+A/2)²`; with `s₁s₂ = 1, s₃s₄ = −1` this is `> 0`. Then a dominance/perturbation argument
     (or an explicit determinant bound) gives invertibility. This must stay compatible with `DHyp` (`Tang/FrameG.lean`).
4. **Single guard (stage 1).** A vertex `h` with weight `λ_f > 0` (even) to every frozen `f`, and no other edges.
   - Kernel vector: `𝟏` on main, 0 elsewhere. Frozen rows sum to 0 on main, so `Bv = 0`.
   - Use the non-strict Lemma 4.1 (as in Prop 7.1). At the endpoint the guard's kernel equation `Σ λ_f v_f = 0` forces
     `v_f = 0`, and monotonicity keeps it 0 throughout.
   - A first frozen letter would make `v_f = S_f > 0`. Here `S_f > 0` because `f`'s row on main stays nonzero and sums
     to 0 against positive coordinates.
   - Guard mutations never change `F`: `corr(−λ_f, λ_g) = 0`, since `h` is a source to all frozen vertices.
   - Vertex identification by row gcds.
5. **No guard (stage 2): self-freezing.** If the frozen rows `Q` on main satisfy `QP = 0` (constant on mates) and
   `rank Q =` number of frozen rows, then at the endpoint `Pv_A − Qᵀv_F = 0` gives `QQᵀv_F = 0`, so `v_F = 0`.
   This works for the data rows. The markers are mate-antisymmetric (`MP ≠ 0`), so stage 2 also drops the markers.
6. **No markers (stage 2).**
   - Distinct per-pair offsets `L_ij` make the edge-weight ranges identify block pairs. For `m ≥ 3` this fixes every
     block.
   - Within blocks, only a global ± exchange survives. It negates the data rows, and the target `−L_w` is excluded
     mod 4, since everything in the reflection group is `≡ I` mod 4 and `−L_w ≡ −I`.
   - Base case of Prop 5.1 without markers: σ must be an automorphism of `B0`, so it is the identity or the global
     exchange.
   - Requires re-checking `DHyp` for the new `D`, and `H` invertible: `det H(L)` has leading coefficient
     `2^m(1−m) ≠ 0`.
7. **Two data rows (stage 3).** Encode the maximal isotropic plane `L = {[[a,0],[b,0]]}`, i.e. the rows `f(X₁), f(X₂)`.
   - *Rigidity:* if `hL ⊆ S` then `h ∈ C`. Proof: no nontrivial unipotent elements (exponential growth of reduced words
     on `−𝟏ᵀD` for off-block magnitudes ≥ 4), and the flag `0 ⊂ L ⊂ L^⊥ ⊂ V` makes `h⁻¹τhτ` unipotent; hence `h`
     commutes with the swap, hence `h ∈ C`. Checked by the coordinator at the level of the argument.
   - *Membership:* `aX_ib⁻¹ = wX_i` forces `a = w`, and `b` in the parabolic stabilizer of `e₁ᵀ`. Then the abelianization
     of `E` (relators `θ(g)g` have exponent sum 0) forces `b = 1`.
     Adapting this to our letter representation (`repNP`/`gmatH`) requires that the parabolic stabilizer in `φ(F)` is
     generated by an element of nonzero abelianization. Check this.
   - Adjugate-type elements are excluded, because the adjugate swaps the two families of isotropic planes.
   - Self-freezing with 2 rows; gcd identification by two primes not dividing a spanning minor.
   - **N = 4m + 2.**
8. Not pursued:
   - Ol'shanskii's congruence-extension theorem (m ≤ 3r+3): a deep theorem.
   - A single data row: open.
   - Dropping the q² relators: already done in BLUEPRINT-Q.

## Stages (each a separate verified variant; new files only)
- **Stage 1 (N = 4m + 7):** global markers + constructive invertible E + guard + four-row frame. Proof pieces:
  - cancellation under full moves;
  - marker invisibility;
  - Prop 5.1 with equal mates from `E` invertible (generalize `Tang/Core.lean`'s `decomp`/`mates_v_eq`);
  - guard unfreezing;
  - gcd identification;
  - instance and sizes.
- **Stage 2 (N = 4m + 4):** no markers (distinct `L_ij`, global-exchange exclusion) and self-freezing.
- **Stage 3 (N = 4m + 2):** two-row rigidity and the two-row membership.
- **KLR:** check Kegel–Li–Ren (arXiv 2609.10461): 3 generators, 9 relators, undecidable word problem, Lean
  formalization reported. With our pipeline (two generators + T1) this gives `mT ≈ 6·10 = 60`, so an explicit
  undecidable quiver of `N ≈ 4·60 + 2 = 242` vertices (stage 3), if their undecidability is formalized in an importable
  form.
