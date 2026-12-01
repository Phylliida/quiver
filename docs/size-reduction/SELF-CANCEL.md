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

## Lean plan, stage 1 (implementing agent, 2026-11-30)
Setting: `K = Fin m × Bool`, main `Kp K` (4m), frozen `Fin 2 ⊕ V4` (two global markers, four data rows), one guard.
**N = 4m + 7.** With T1 (`mTP = (2K+2)(r+1)`): ⟨a⟩ 23, ℤ² 55, S₃ 103; per program (B+C, `m = 24q + 18`):
`N = 96q + 79 = 192(Q+1)(nS+1) + 79`, i.e. Antihydra 4,111, K211 122,767, K215 125,071.

Design decisions:
- **E needs no new construction.** For *even* `m`, every `E` with `Dof E = D`, `DHyp v D`, `E` even satisfies
  `det(E/2) ≡ 1 (mod 2)`: each off-diagonal 2×2 block of `E/2` is a permutation matrix mod 2 (the two magnitudes
  `L ∓ A/2` differ by `A ≡ 2 mod 4`, so exactly one half is odd in every row/column of a block), and over `F₂` the
  kernel argument (sum the two rows of a block, then use `m − 1` odd) shows injectivity. `mTP` is always even. So the
  existing `EmatP` (per-pair offsets, `FrameP.lean`, `K* = 4` via `EmatP_four`) is used unchanged. Numerics: 123/123
  even-`m` random structured `E` have odd `det(E/2)`; 77/77 odd-`m` have even `det(E/2)`.
- Markers `M_j((i,b),e) = c_i·sgn e·(j=0 ? 1 : sgn b)`, `c_i = 2(i+1)`; data entries `2·d` (not `4·d`).
- Frozen–frozen block `F`: `±2` among the data rows only (gcd pinning as in the mirror variant, `RowHypM`);
  markers are pinned by their own `±2` entries. Guard weights `λ_f = 4 p_f Q`, `Q` odd, scales as `lamG`.

Milestones / files (estimates):
- SC1 `Tang/SCInv.lean` (~150): mod-2 injectivity, `E *ᵥ z = 0 → z = 0` from `DHyp`, evenness, `Even m`.
- SC2 `Tang/SCMat.lean` (~300): `MSC E M d F`, `ShapeSC`, SC pair move (markers invisible, data reflected), full
  four-vertex move preserves the frozen–frozen block exactly.
- SC3 `Tang/SCCore.lean` (~350): Prop 5.1 with equal mates from `E` injective (`decompSC`), base case from the
  global markers; (⟸) by full moves; `MutEquivFixG (MSC X) (MSC Y)` ↔ frame membership (with `frame_iffP'` and
  `rowAct_flatMap_pairOf_fRowG`).
- SC4 `Tang/SCGuard.lean` (~350): guard attachment, guard unfreezing (non-strict Lemma 4.1, kernel `𝟏_main`, guard
  kernel equation, first-frozen-letter contradiction), gcd identification (`main ≤ K*`, frozen `4p_f`, guard `≥ 4Q`).
- SC5 `Tang/InstanceSC1.lean` (~250): `quiverOfSC1` (computable), skewness, `isTrivial_iff_mutEquivSC1`,
  `NSC1 = 4·mTP + 7`, `#eval` sizes.
- SC6 `Exec/PerProgramSC.lean` (~120): `std_halts_iff_mutEquivSC1`, Antihydra/K211/K215 sizes as theorems.

## Further idea: shared centralization (prover log `improved-gadget-3.txt`, 2026-11-30) — recorded, not scheduled
Claim: m ≤ r + 10 normals instead of ≈ 3r (or our ≈ 6(r+1)). Each relator gets one normal, plus 7 shared ones.
- Construction:
  - Explicit C'(1/12) free subgroups `H = ⟨p,q⟩` and `H' = θ(H)` of `F = ⟨a,b⟩`, with `K = H*H'` having the congruence
    extension property (CEP). Here `p = ∏_{k=101}^{200} a^k b`, so `|p| = 15150`.
  - The relators sit inside `L ≤ [H,H]`, generated by long products of commutators of powers, so the words have
    millions of letters.
  - Seven normals `aC₁₁, bC₁₁, aC₂₂, bC₂₂, C₁₂, aC₁₂, bC₁₂` make the cross-commutators `[p,p'], [q,q'], [p,q'], [q,p']`
    central. This gives `[H, [H',H']] = 1`, so `θ(R̃)R̃ = 1` already makes `R̃` central in the image of `H`.
  - Reverse direction: CEP gives `G*⟨x⟩ ↪ E'`.
- Coordinator check: the centralization lemma and the forward/reverse logic are right, given CEP.
- Blockers:
  1. **CEP for C'(1/12) subgroups is small-cancellation theory** (Greendlinger/van Kampen). It is not in Mathlib and
     would be a multi-thousand-line formalization.
  2. Entries become astronomically large (relator normals over words of millions of letters).
  3. The claimed bound of 78 vertices also relies on stage 3 (two rows) and on KLR being formalized.
- Possible later direction: an elementary (Britton/HNN- or retraction-based) proof of the needed CEP/freeness facts for
  a θ-compatible pair `H, H'`.

**Status (2026-11-30): stage 1 implemented and verified** (targeted `lake build`, no sorry/axiom/native_decide,
axioms propext/Classical.choice/Quot.sound): `Tang/SCInv.lean`, `Tang/SCMat.lean`, `Tang/SCCore.lean`,
`Tang/SCGuard.lean`, `Tang/InstanceSC1.lean` (`isTrivial_iff_mutEquivSC1`, `NSC1_eq : NSC1 = 4·mTP + 7`;
⟨a⟩ 23, ℤ² 55, S₃ 103), `Exec/PerProgramSC.lean` (`std_halts_iff_mutEquivSC1`,
`NStdSC1_eq : N = 192(Q+1)(nS+1) + 79`; Antihydra 4111, K211 122767, K215 125071). Notes in
`docs/size-reduction/journal-M.md`.

### Addendum (improved-gadget-3.txt, later part) — recorded, not scheduled
- **Periodic conjugation: 3 shared normals instead of 7.**
  - Set `d = ab` and `d_i = a^i d a^{-i}`. Then `θ(d_i) = d_{−i−1}^{-1}` (checked).
  - Shared normals `{ba⁴, aC, bC}` with `C = [d₀, d_{−1}^{-1}]`: `a⁴` and `C` become central, so all cross-commutators
    between `H = ⟨d₀,d₂⟩` and `H' = ⟨d₃,d₁⟩` are central.
  - This gives m = r + 6 and N = 4r + 26 (62 for KLR's r = 9).
  - Relies again on Ol'shanskii's CEP theorem (in `H₀ ⋊ (C₂×C₂)`), and on the structure claim
    `⟨a,b | a⁴, C⟩ ≅ (F(d₀,d₂) × F(d₁,d₃)) ⋊ C₄`, which needs a Reidemeister–Schreier proof.
- **Obstruction: reflection count ⇒ relator count.**
  - A k-generated `M ≤ F×F` with undecidable membership gives an undecidable group with ≤ k−2 relators, via Goursat and
    `Q = H₁/φ₁(ker φ₂)`.
  - So N < 50 in the 4m+2 architecture by list compression alone would give an undecidable 8-relator group.
  - Plausible; would need care.
- **Obstruction to signed doubling:** reflections with all Gram entries ≤ −2 generate a free product of involutions,
  which contains no ℤ², while Tang's group contains `(h,1), (1,h)`. Plausible.

## Lean plan, stage 2 (implementing agent, 2026-11-30)
**N = 4m + 4** (main `4m`, data rows `4`): ⟨a⟩ 20, ℤ² 52, S₃ 100; per program `N = 96q + 76 = 192(Q+1)(nS+1) + 76`
(Antihydra 4,108, K211 122,764, K215 125,068).

Design decisions:
- **Offsets** `L_ij = |A_ij|/2 + 4 + 2κ(i,j)`, `κ(i,j) = m·min(i,j) + max(i,j)` (injective on unordered pairs, so the
  smaller block-pair weight `4 + 2κ` identifies the pair). The matrix still satisfies `DHyp` (`FrameG.lean`), so
  `frame_iffG` applies and `det(E/2)` is odd for even `m` by the stage-1 argument (`mulVec_inj_of_dhyp`), with no change.
- **Base case** (`Aut(B0)`): an automorphism `σ` of `B0` maps mates to mates (opposite rows; the two members of a block
  have different weight rows since `A_ij ≠ 0`), induces a weight-preserving `τ` on `K` mapping blocks to blocks, fixes
  every block pair (smallest weight), hence every block (`m ≥ 3`), and flips all blocks or none. So the source Shape
  gives data `d = X` or `d = −X`. `decompGen` (Prop 5.1 without a base case) then yields `RowOrbit X Y ∨ RowOrbit (−X) Y`.
- **Mod-4 exclusion.** Correction to claim 6: products of reflections are `≡ I` *or* `≡ Smat` (`X ↦ −adj X`) mod 4
  (each `refl(vec g)` with `g ∈ Γ(4)` is `≡ Smat`, `Smat² = 1`), not always `≡ I`. `−L_w ≡ −I` is neither, so the
  `−X` case is excluded.
- **Self-freezing** (no guard): at the endpoint the main kernel equations give `Q P w_A − Q Qᵀ w_F = 0`, `QP = 0` for
  mate-constant rows, and the target data rows `f(L e_c)` are linearly independent, so `w_F = 0`; then as in stage 1
  (monotonicity, first-frozen-letter contradiction).
- **Gcd identification** of the 4 data vertices: scales `p_c = P, P+2, P+4, P+6` (odd, `P > K*/4`), F = ±2 among data
  rows, so each frozen row gcd is `4p_c` or `8p_c` (parity of the data), and these sets are disjoint for odd distinct `p`.

Files: `Tang/FrameQ.lean` (offsets, DHyp, EHyp, weight facts), `Tang/SC2Core.lean` (`decompGen`, `Aut(B0)`, ± base case),
`Tang/SC2Freeze.lean` (self-freezing, gcd identification), `Tang/SC2Mod4.lean` (mod-4 exclusion),
`Tang/InstanceSC2.lean` (`isTrivial_iff_mutEquivSC2`, `NSC2 = 4·mTP + 4`), `Exec/PerProgramSC2.lean`. (~1300 lines)

**Status (2026-11-30): stage 2 implemented and verified** (targeted `lake build`, no sorry/axiom/native_decide, axioms
propext/Classical.choice/Quot.sound): `Tang/FrameQ.lean`, `Tang/SC2Core.lean`, `Tang/SC2Freeze.lean`,
`Tang/SC2Mod4.lean`, `Tang/InstanceSC2.lean` (`isTrivial_iff_mutEquivSC2`, `NSC2_eq : NSC2 = 4·mTP + 4`; ⟨a⟩ 20,
ℤ² 52, S₃ 100), `Exec/PerProgramSC2.lean` (`std_halts_iff_mutEquivSC2`, `N = 192(Q+1)(nS+1) + 76`; Antihydra 4108,
K211 122764, K215 125068). Correction to claim 6: reflection products are `≡ I` or `≡ Smat` mod 4 (not always `≡ I`);
`−L_w ≡ −I` is neither, so the exclusion stands. Details in `journal-M.md`.

## Stage 3: paper-level check (implementing agent, 2026-11-30). Lean NOT started.
Target `N = 4m + 2` (two data rows `f(X₁), f(X₂)`, `L₀ = {[[a,0],[b,0]]}`). Notation: `W_D` the row group
generated by the `2m` row reflections (abstractly `*_{i} (ℤ/2)²`, since off-block `D ≤ −4`), `τ` the mate swap,
`C = ⟨π_i⟩` the full syllables (= centralizer of `τ`, by free-product normal form), `L = f(L₀)`, `S = f(V)`.

1. **Rigidity: the argument as written is invalid. The statement is open.**
   - **The flag step fails.** "`0 ⊂ L ⊂ L^⊥ ⊂ V` makes `g = h⁻¹τhτ` unipotent" only works in a 4-dimensional space,
     where `L^⊥ = L`.
     - In the `2m`-dimensional row space `W_D` preserves no nondegenerate form: `D` is singular for `m > 4`,
       because on the `τ = −1` part it acts as the rank-4 Gram matrix `A` of the normals.
     - `W_D` does preserve `B = Λ⁻¹ ⊕ 2·bil` on the invariant subspace `U = Sym ⊕ f(V)`, of dimension `m + 4`.
       Here `Λ` is the matrix of symmetric parts of the rows of `D`, and `τ = ±1` on the two summands. In `U`, `g`
       fixes `L` pointwise, but `L^⊥/L` has dimension `m`.
     - In general position `g = (h⁻¹τh)·τ` acts on `(f(V) + h⁻¹f(V))/L` by `[[−1,2],[2,−5]] ⊗ I₂`, with eigenvalues
       `−3 ± 2√2`. That is not unipotent, so "no nontrivial unipotents" does not conclude.
   - **Numerics** (actual `repNP` normals, `D = DmatQ`): no reduced `h ∉ C` with `hL ⊆ Anti` among 797k words of
     length ≤ 6 (`m = 4`), or among 1.33M words of length ≤ 4 (`m = 12`).
   - **Corrected sufficient statement.** The reduction only needs
     `(R′) hL ⊆ S ⇒ ∃ c ∈ C, c|_L = h|_L`.
   - **Reduction to `x₀`.** By D-adjointness (`⟨h(yD), u⟩ = ⟨y, h⁻¹(uD)⟩`, as in `frame_iffG`) and the invariance of
     `U`, the two-row hypothesis gives `anti(h x₀) = f(z_h)` with `z_h ∈ w L₀` (isotropic), where `x₀ = −𝟙ᵀD`. So
     `(R′)` follows from:

     **Conjecture (`x₀`-isotropy).** Write `h x₀ = s_h + f(z_h)` with `s_h ∈ Sym`. Then `bil(z_h, z_h) ≥ 0`, with
     equality iff `h ∈ C`. Equivalently, by invariance of `B`, `Λ⁻¹(s_h,s_h) ≤ Λ⁻¹(x₀,x₀)`.

     Numerics: `bil(z_h, z_h) > 0` for all 37k random non-`C` words tested (`m = 4, 12`). Tang's positivity invariant
     (`inv_stackG`) only gives `z_h ≠ 0`, not the sign. **No proof yet.**
2. **Membership: correct with `repNP`.**
   - `a₀ ↦ pad₀ pad₁ ↦ gmatH 0 = [[1,0],[4,1]]`.
   - `P = {b : e₁ᵀφ(b) = e₁ᵀ}` is abelian, so `P = ⟨pad₀ pad₁⟩`: it lies in the centralizer of a primitive element.
     Also `ab(pad₀ pad₁) ≠ 0`.
   - `M ⊆ {(x, y) : ab x + ab y = 0}` and `ab(w) = 0`, hence `b = 1`.
   - Lean needs a free-group centralizer lemma, or a ping-pong lemma for the `gmatH` family.
3. **Adjugate exclusion: correct.** The images of `L₀` would lie in the two different families, and a plane is in
   only one.
4. **Self-freezing and gcd: correct.**
   - Self-freezing: `QP = 0` holds for mate-constant rows, and the two target rows `f(L_w X_c)` are independent.
   - Gcd identification is simpler than stated. Take distinct primes `p₁ ≠ p₂ > K*/4`; the source data rows have
     an entry `±1`. Then the source frozen gcds are exactly `4p_c`, and the target gcds are multiples of `4p_{c'}`,
     so `c' = c`. No frozen–frozen block is needed.

**Decision:** stopped before Lean, as instructed. The only route found to `4m + 2` rests on the unproven
`x₀`-isotropy conjecture. Scripts: `lean/scratch-M/rigid.py`, `iso.py`, `iso2.py` (run `iso*.py` from the same directory as `rigid.py`); details in
`journal-M.md`.

## Stage 3: the x₀-isotropy conjecture is PROVED (coordinator, 2026-12-01)
Notation as above: W is the row group, C = ⟨π_i⟩, x₀ = −𝟙ᵀD.

**Coordinates.** Write row vectors in U = Sym ⊕ f(V) as x = sym(y) + f(z), so x_{(j,c)} = y_j + s_c·bil(z, v_j), with
s_0 = −s_1 = ±1. Row (j,ε) of D is n_{(j,ε)} = sym(λ_j) + s_ε f(v_j/2), where λ_jj = 1 and λ_ji = −L_ji. This works
because the antisymmetric part of D_{(j,ε),(i,c)} is s_ε s_c A_ji/2, and A_jj/2 = 1.

**Increment identity.** For a single row reflection r = r_{(j,ε)}:
- z ↦ z − (s_ε y_j + w_j)·v_j/2, where w_j = bil(z, v_j);
- since bil(v_j, v_j) = 2 (det v_j = 1),

  bil(z′, z′) − bil(z, z) = (s_ε y_j + w_j)(s_ε y_j − w_j)/2 = (y_j² − w_j²)/2 = **x_{(j,0)}·x_{(j,1)}/2**.

  This does not depend on ε.
- For a full syllable π_j = r_{(j,0)} r_{(j,1)}: the first half adds x_{(j,0)} x_{(j,1)}/2. The second half sees
  x_{(j,0)} negated and x_{(j,1)} unchanged (D_{(j,0),(j,1)} = 0), so it subtracts the same amount. Net change 0.
  Indeed π_j acts on z as refl(v_j).

**Positivity** (`FrameG.inv_stackG`, already in Lean). For a reduced syllable stack with head in block i, applied to
x₀ (all coordinates > 0), every coordinate outside block i is > 0. So when a new syllable in block j ≠ i is
left-multiplied, both x_{(j,0)} and x_{(j,1)} are > 0.

**Theorem.** Write h ∈ W in reduced syllable form h = σ_k ⋯ σ₁. Then

  bil(z_h, z_h) = Σ_{single syllables σ_t = r_{(j_t,ε)}} x_{(j_t,0)}(h_{t−1}x₀) · x_{(j_t,1)}(h_{t−1}x₀) / 2 ≥ 0,

with every term > 0. So bil(z_h, z_h) = 0 iff h has no single syllables, i.e. iff h ∈ C. ∎

**Numerics.** `x0iso_proof_check.py` (run with `lean/scratch-M/rigid.py` as its argument) checks the increment
identity, positivity before single syllables, and zero change for full syllables. 23,607 random steps at m = 4 and
m = 12: 0 failures.

**Reduction (R′) re-derived.**
- D-adjointness: r_s(yD) = (r_s* y)D, hence h(yD) = ((h⁻¹)* y)D.
- f(z)D = f(Φz), where Φ = Σ_i v_i bil(v_i, ·) is invertible because the normals span V. So
  2·bil(z_h, y) = −⟨𝟙, h⁻¹ f(y)⟩ for all y ∈ V.
- If h maps f(X_c) to f(L X_c) for the two data rows (L₀ = span X_c), then for y ∈ L·L₀ the vector h⁻¹f(y) is
  antisymmetric, so ⟨𝟙, ·⟩ = 0. Hence z_h ∈ (L L₀)^⊥ = L L₀, which is isotropic, so h ∈ C.
- Then h acts on f(V) by a reflection product M with M = L on L₀. The membership argument (parabolic stabilizer,
  abelianization) and adjugate exclusion finish.

**Consequence.** Stage 3 (two data rows, **N = 4m + 2**) is unblocked: Collatz 54, KLR 62, Ren 38 on the norm route.

**Lean plan.**
1. The lifted action on (y, Z = 2z) and its compatibility with `rowAct`.
2. The increment identity in integers: bil(Z′, Z′) − bil(Z, Z) = 2·x_{(j,0)}·x_{(j,1)}.
3. The sum over reduced stacks with `inv_stackG`.
4. The adjointness reduction.
5. The two-row frame theorem: membership needs P = Stab(e₁ᵀ) ∩ φ(F) = ⟨α⟩ for `repF2`; it may come from Ren's
   `FreeGroupCentralizer` or ping-pong.
6. The two-row quiver instance: self-freezing, distinct-prime gcds, no frozen–frozen block.

**Lean progress (2026-12-01, coordinator):**
- `Tang/Stage3/Iso.lean`: `x0_isotropy` / `x0_isotropy'`.
- `Tang/Stage3/Frame2.lean`: **`frame2_iff`**. For an isometry L, the rows f(e₀₀), f(e₁₀) are carried to f(L e₀₀),
  f(L e₁₀) iff some reflection product M agrees with L on L₀.

Both use standard axioms only (`lean/scratch-S3/AxiomsS3.lean`).

Remaining for N = 4m + 2:
- **(a) Two-row membership: DONE** (`Tang/Stage3/Member2.lean`, `RepJ.mem_NJ_iff_refl2`; it needs only level 4 plus faithfulness, no centralizer lemma). Original plan: M = L on L₀ ⇒ w ∈ N.
  - Use `prod_mem_OmegaJ`; the case Lhat(m)·Smat is excluded by the families argument.
  - For the case Lhat(m) = Lam(ρm₁, ρm₂): agreement on L₀ gives ρm₁ = ρw and ρm₂ ∈ Stab(e₁ᵀ). Then
    ab(m₁) + ab(m₂) = 0 and ab(w) = 0 give m₂ = 1, provided Stab(e₁ᵀ) ∩ ρ(F) = ⟨α⟩ for `repF2`.
- **(b) The two-row quiver instance:** adapt `InstanceSC2E` with R = Fin 2 data rows, distinct-prime gcds, and no
  frozen–frozen block.
- **(b) The two-row quiver instance: DONE.**
  - `Tang/Stage3/Freeze3.lean`: `gMutEquiv_self_iff3`, the gcd step via a unit entry instead of frozen partners.
  - `Tang/Stage3/Instance3.lean`: **`refl2_iff_mutEquivSC3E`**. For admissible injective E, an identity normal and an
    isometry L ≡ 1 (mod 4): some reflection product agrees with L on L₀ ⟺ the two **4m + 2**-vertex quivers are
    mutation equivalent. The data rows are f(e₀₀) and f(e₀₀ + e₁₀), the scales are 2m² + 5 and 2m² + 7, and −L is
    excluded mod 4.
  - Axioms: `lean/scratch-S3/AxiomsS3c.lean`.
- **The generic stage-3 layer is complete.** What remains is assembly per presentation: `normThm` +
  `mem_NJ_iff_refl2` + `refl2_iff_mutEquivSC3E`, plus `bil`-isometry of Lam(W, 1) and the E-injectivity from N3.
  This gives Collatz 54 and KLR 62.

