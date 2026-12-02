# Constructions zoo

Explicit quivers, gadgets and words that do something interesting. Status tags as in
[INVARIANTS.md](INVARIANTS.md). Scripts are in `docs/kernel-descent/`, `docs/size-reduction/numerics/` and
`docs/collatz/`.

## Gadgets (shift a frozen–frozen entry, restore everything else)

| name | size | data | effect | status |
|---|---|---|---|---|
| **Tang's gadget** | 4 active | oriented 4-cycle, weight 2; q_f = (2,−2,2,−2), q_g = (0,2,−2,0); word 0213 (= 1324 one-based) | G_fg += 8 per application. **Optimal**: no gadget has ≤ 3 active vertices | [Lean] `tang_gadget`, `min_gadget_size` |
| 3-vertex non-radical gadget | 3 (+1 outside) | P₀ = [[0,4,−2,2],[−4,0,2,−2],[2,−2,0,0],[−2,2,0,0]], word cabc + (ab) | (x,y) ↦ (−x, y+4x) | [num] `ig3_check.py` |
| 5-vertex charge-changing reflection | 5 | P with weights 16/4; word cabc + (ab) | (x,y,z) ↦ (−x, y+8x, z) | [num] `ig3_check2.py` |
| connected 4-vertex radical reflection | 8 | P_ij = 2 det(Z_i,Z_j); word cabd + (ab)(cd) | 2(xp+yr) ↦ 2(−xp+yr) | [num] `ig3_check.py` |
| flat 2-vertex reflection | 4 | weight-2 4-cycle; mutate 1, 3, swap | (x,y) ↦ (−x, y+2x) | [num] `ig3_check2.py` |

## Freezing and locking devices

| name | idea | status |
|---|---|---|
| self-freezing (SC2) | mate-constant data rows with QP = 0; their kernel coordinates stay 0, so they never mutate | [Lean] `Tang/SC2Freeze.lean` |
| row-gcd identification | distinct odd or prime scales give each data vertex its own gcd | [Lean] |
| **heavy triangles** | coefficient f → a → b → f of weight 16p_f; the private kernel equations force y_f = y_a = y_b, so the budget is too large to ever decrease | [Lean] `Tang/StrictPosTri.lean` |
| negative copies | add −q_f for each data row, so all row sums vanish (a positive kernel vector becomes possible) | [Lean] `Tang/StrictPosSC2.lean` |
| universal 4-vertex lock | weight-4 4-cycle, attachments λ_f(1,−1,1,−1); k = (1,0,1,0) gives Σλ_f v_f = 0 | [paper] + [num] |
| triple control | per block, control row (1,−2,1): every incomplete syllable is detected | [paper] |
| **five-coordinate self-cancelling block** | u = (2,−3,−1,4,−2), v = (−6,−4,2,3,5): complete blocks leave b_fg unchanged and incomplete ones escape forever | [num] identities; [paper] architecture (10m+2) |
| **four-coordinate weighted controller** | h = (1,3,2,4), u = (6,−2,6,−3), v = (1,3,−1,−2): weighted control (1,9,−2,−8) has no zero-sum subset; 8 mutations per reflection | [num] identities; [paper] architecture (34-vertex demo) |
| ReLU mutation gate | 11 vertices; conditional counter addition d ↦ d + max(λ, 0) in 8 mutations | [paper] (the prover checked 126 cases, up to 10²⁰⁰) |
| exponential capacity generator | 5 vertices (two pairs with weight 4 plus a frozen row): (M, N) ↦ (15M − 4N, 4M − N) | [paper] (follows from the linear pair-move rule) |
| **logarithmic correction gadget** | fixed 18-vertex ice quiver (16 active); shifts B_fg by 8n in O(log n) mutations with O(log n)-bit peaks (denominations 1, 2, 7, 26, 97, …) | [paper] (the prover replayed n = 10²⁰⁰ + 1); worth verifying |
| matching-sign kernel certificate | full column rank of a large skew pairing matrix from a cross-block matching (signs flipped) plus one block-sum marker per block, once H > N_aux·R_max; no dense linear algebra | [paper], elementary |
| directed counter network | 16m + 1 vertices; r_j += ε·C_ij·sgn(r_i) in 16 mutations, for any C_ij ∈ {−1, 0, 1} | [paper]; Lv = −2v checked by hand |
| constant-cost zero test | 49 vertices, 32 mutations, any counter size | [paper] (the prover tested to 10²⁰⁰) |
| clipped-shear stack | P₀(x,y) = (x, y+16x), P₁(x,y) = (x+16y, y), so Enc(2n+b) = P_b·Enc(n); conditional transfer by three clipped shears; two-push digits make bit-length Θ(k) | [paper] |
| tensor lanes | Z = abᵀ of the two stack vectors, one 4-coordinate lane per program state; guards have margin ∝ the whole configuration, which defeats the Lipschitz obstruction | [paper] (circuit level) |

## Registers (store and compute)

| name | size | what it computes | status |
|---|---|---|---|
| binary stack (prover) | 4 / 7 | push/pop bits through shears; the 7-vertex Collatz processor, which **permits shortcuts** | [paper] |
| Markov register | 3 | (u,v) ∈ ℤ² up to sign; words 31/32 are free shears | [num] |
| nonuniform flat register | 5 | v = (2,2,1,1,1); word 12 repeated gives q_t = (2+4t, −4t, …) | [num] `ig3_check3.py` |
| weight-4 4-cycle | 4 | ℤ (eigenvalue 7+4√3) | [num] |
| **P₅** | 5 | F₂, optimal corank 3 | [num] `register5_check.py` |
| P₅ ⊕ P₅ / joined | 10 / 11 | F₂ × F₂, optimal / optimal connected | [num] `register11_check.py` |
| rank-4 P₃ | 12 | 3 expanding eigenvalues; negative expanding eigenvalues | [num] `rank4_spectral_check.py` |
| amplified register | 14 | repeated visible eigenvalue | [num] `register14_check.py` |
| **four-batch register** | 16 / 24 | deliberately invisible relations; independent left and right multiplication on 2×2 matrices | [num] `register16_check.py` |
| invertible-E register with two data rows | 18 | the same computation with no markers (det E = 429981696); ABAB = identity, DABC = left multiplication by [[1,2],[2,5]] | [num] `register18_check.py` |
| **selector quiver** (five batches + 2 data rows + 1 selector row) | 23 | four instruction words fix the selector and restore the principal block. Visible group: a fiber product over the **nonabelian** quotient ⟨T, G \| G² = 1⟩ ≅ ℤ * C₂ [paper]. Selector stabilizer F₇ (labelled) [paper] | [num] `register23_check.py` (det E₁₀, kernel vector (3,3,57,17,17), restoration, selector fixed) |
| 19-vertex subgroup selector | 19 | exact selection of a subgroup by one signed hidden covector | [paper] |
| **27-vertex F₂×F₂ platform** | 27 | period-4 baseline plus helpers G, G² (leaf relations [G_i, G_{i+1}^k G_{i−1}^k] = 1). L = ⟨a, c²bc⁻²⟩ and R = ⟨cd, c·cd·c⁻¹⟩ commute and are free, so F₂×F₂ lies in the *common quotient*; dual-purpose helpers program the root independently | [paper]; algebra checked by hand; 4-point certificate [num] (`perm_certificates_check.py`) |
| improved two-helper platform | 27 | helpers G, G⁻¹ give [⟨a,b⟩, ⟨cd,dc⟩] = 1 with η exchanging the two groups, which is the infrastructure the single-norm encoding needs | [paper] |
| generalized leaf compiler | spare root plus leaf σ(t)·a·s·T centralizes an arbitrary relator; 2 relators at 31, 3 at 35 (tree selector) | [paper], CEP |
| binary Collatz machine quiver | 18 states, 28 rules; **48,435 vertices** after controller compression | [paper] + their checks; transducer and counts **[num]** |
| **four-batch baseline** | 19 | selector (0, 1, −372, 0) with 4 states and stabilizer ⟨A, D, BACAB, BDCDB⟩; visible quotient ⟨T, G \| [T², G]⟩ (nonabelian fiber product, F₂ × F₂ inside); correction lattice 64ℤ × 16ℤ. Replaces the 23-vertex five-batch baseline | **[num]** static checks (`baseline19_check.py`); words and loops prover-checked |
| **Pfaffian-engineered selector** | 19 | hidden weights with c_DA c_BC − c_DB c_AC + c_DC c_AB = 0 (18² + 24² = 30²) give DABC a 2-dim (−1)-eigenspace. Selector (0, −1480, 77, 3); visible group {X ↦ GᵃXGᵇ : a ≡ b mod 2} ≅ ℤ² | **[num]** char polys and selector (`pfaffian_selector_check.py`) |
| **shared-cycle selector** | 4k + 4 core states, k helpers | each helper adds one cycle (DA_iBC)² and imposes [g_i, G_j] = 1 (j = −1, 0, 1) and θ(g_i) = g_i⁻¹. Basis of the 59/47/43/35-vertex undecidable proposals | [paper]; prover samples (44 / 32 / 28 / 20 states) |
| octahedral initializer | — | K = ⟨b⟩ * S₄ with two helpers gives (F₂)³ ⋊ S₄ | [paper] |

## Undecidable and encoding quivers

| name | size | status |
|---|---|---|
| KLR explicit source `klrSource` | 244 (entries ~10²¹ bits) | [Lean] |
| strict positive-kernel source | 264 | [Lean] |
| Collatz source/targets | 196 (also 199, 388, 391) | [Lean]; exporter |
| per-program: Antihydra / K211 / K215 | 4,108 / 122,764 / 125,068 | [Lean] |
| ⟨a⟩ instances (SC2 / SC1 / mirror / trimmed) | 20 / 23 / 50 / 186 | [Lean] |
| 18-vertex exact-distance family [U^m,V^n] | 18 | upper bound [num]; lower bound conditional |
| small-cancellation Collatz / KLR | ~100 / ~124 | in progress |

## Certificates

- **Window certificates** for C′(1/6). Collatz: 6 words of length 66, windows of 10. KLR: 4 words of length 54,
  windows of 8. [Lean] `collatz_C6`, `klr_C6`.
- **Speyer–Thomas certificates** for mutation-acyclicity (decision-problem project). [Lean]
