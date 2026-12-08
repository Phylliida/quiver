# The polygon-area invariant of rank-two exchange matrices

Agent POLY, 2026-12-07. Wiki `INVARIANTS.md` row B4; `OBSTRUCTIONS.md` row "rank 2 and rank 4".
Source: `prover-logs/improved-gadget-3.txt` lines 9001–9234 (Theorems 1–3), reviewed in
`docs/kernel-descent/FLAT-DECIDABILITY.md` ("Invisible kernels and spectra"); numerical check
`docs/kernel-descent/polygon_check.py` (5,639/5,639). Everything below is formalized in Lean
(`lean/QuiverMutation/PolyArea/`, standard axioms only; see §6 for the map).

## 1. Statement

**Conventions.** `B = (b_ij)` is a skew-symmetric integer matrix on a finite index set `ι` (`|ι| = n`).
Identify `ℝ² = ℂ` and write `det(z, w) = Re z · Im w − Im z · Re w`. A **realization** of `B` is
`z : ι → ℂ` with `b_ij = det(z_i, z_j)` for all `i, j`.

* **Angular order.** `i ≺ j` iff `arg z_i < arg z_j`, where `arg ∈ (−π, π]` (`Complex.arg` = `atan2`, as in
  `polygon_check.py`; `arg 0 = 0`). Equal arguments force `det(z_i, z_j) = 0`, so ties never matter.
* `A_z(u) = Σ_{i ≺ j} b_ij u_i u_j` and `Q_z(u) = Σ_i u_i² − A_z(u)` for `u ∈ ℝ^ι`.
* **Kernel vectors**: real `u` with `Bu = 0`. If `rank B = 2` this space has dimension `n − 2`, and
  `Bu = 0 ⟺ Σ u_i z_i = 0` (since `(Bu)_i = det(z_i, Σ_j u_j z_j)` and the `z_i` span `ℝ²`): the vectors
  `u_i z_i`, concatenated in the angular order of the `z_i`, form a closed polygon and `A_z(u)` is twice its
  signed area.
* **Mutation at `k`.** `μ_k B` is the usual matrix mutation; the realization mutates by
  `z'_k = −z_k`, `z'_i = z_i + [b_ik]₊ z_k` (`i ≠ k`); kernel vectors are transported by Tang's rule
  `u'_k = Σ_j [b_kj]₊ u_j − u_k`, `u'_i = u_i` (`i ≠ k`) (`Tang/GMat.lean` `transport`, real entries).

**Theorem 0 (realization).** A skew-symmetric integer matrix has rank `≤ 2` iff it has a realization;
then one may take `z_i = (b_pi / b_pq, b_qi) ∈ ℚ²` for any `b_pq ≠ 0`.

**Theorem 1 (invariance).** If `z` realizes `B` and `u` is any real kernel vector of `B`, then `z'`
realizes `μ_k B`, `u'` is a kernel vector of `μ_k B`, and `Q_{z'}(u') = Q_z(u)`. Hence `Q` is invariant
along every mutation sequence. Moreover `Q_z(u)` (for `Bu = 0`) depends only on `B`, not on `z`.

**Theorem 2 (signature).** If `B` has rank `≤ 2` (realization `z`), there is a linear functional `φ` with
`Q_z(u) > 0` for every nonzero kernel vector `u` with `φ(u) = 0`. So `Q` is positive definite on a subspace
of `ker B` of codimension `≤ 1` (dimension `≥ r − 1`, `r = n − 2` the corank).

**Theorem 3 (one expanding direction).** Let `B` have rank `≤ 2` and let `(w, σ)` be a mutation loop:
a word `w = k_1 … k_m` and a permutation `σ` with `μ_w B = σ·B` (i.e. `(μ_w B)_{ab} = b_{σa,σb}`;
`σ = 1` is a restoring word). Let `R_w : ker B → ker B` be "transport along `w`, then relabel":
`(R_w u)_i = u^{(w)}_{σ^{-1} i}`. Then at most one complex root of the characteristic polynomial of `R_w`,
counted with algebraic multiplicity, has modulus `> 1`.

Remarks. (a) Theorem 1 needs no rank hypothesis beyond the existence of `z`; zero rows (`z_k = 0`) are
allowed. (b) For `n = 3` and the cyclic triangle `b_12 = x, b_23 = y, b_31 = c > 0`, the vectors positively
span, `1 ≺ 2 ≺ 3` after rotation, the kernel is spanned by `u = (y, c, x)` and
`A(u) = xyc − cyx + ycx = xyc`, so `Q(u) = x² + y² + c² − xyc`, the Markov constant (cf. `BBH/`).
(c) For general (non-normalized) `z`, mutation does not just "move `z_k`": vectors in the half-plane
`{det(·, z_k) > 0}` are sheared and may cross the cut of the `arg` order. The correct statement (proved,
§3.4) is: in the frame where `z_k` is a negative real number, the order of the `z_i` (`i ≠ k`) is unchanged
and `z_k` moves from the last position (`arg = π`) to `arg = 0`; and `Q` is rotation invariant on kernel
vectors (§3.2), so the frame is no loss of generality.

## 2. Realization (Theorem 0)

If `rank B ≤ 2` and `b_pq ≠ 0`, the `3 × 3` minor of `B` with rows `p, q, i` and columns `p, q, j` vanishes;
with skew-symmetry it equals `b_pq (b_pq b_ij − b_pi b_qj + b_qi b_pj)`, giving the Plücker relation
`b_pq b_ij = b_pi b_qj − b_qi b_pj`. Then `x_i = b_pi / b_pq`, `y_i = b_qi` satisfy
`x_i y_j − y_i x_j = b_ij`. (If `B = 0` take `z = 0`.) Conversely if `b_ij = x_i y_j − y_i x_j` then
`Bv = (y·v) x − (x·v) y ∈ span(x, y)`, so `rank B ≤ 2`.

## 3. Proof of Theorem 1

Write `b_ij = det(z_i, z_j)` throughout; `ang(i,j) = [arg z_i < arg z_j]`, so
`A_z(u) = Σ_{i,j} ang(i,j) b_ij u_i u_j`.

### 3.1 Sectors
Put `sec(z) = 0, 1, 2, 3` according as `Im z < 0`; `Im z = 0 ≤ Re z`; `Im z > 0`; `Im z = 0 > Re z`
(arguments in `(−π,0)`, `{0}`, `(0,π)`, `{π}`). Using `det(z,w) = |z||w| sin(arg w − arg z)`:

> **Lemma S.** `arg z < arg w` iff `sec z < sec w`, or `sec z = sec w ∈ {0, 2}` and `det(z, w) > 0`.

(Within an open half-plane the argument difference lies in `(−π, π)`, where `sin` has the sign of its
argument.) Consequently any map `h` with `sec(hx) = sec x` and `det(hx, hy) = det(x, y)` preserves
`A_z` termwise (`A_{h∘z} = A_z`); e.g. `h(x + iy) = (tx + sy) + i y/t`, `t > 0`.

### 3.2 Potential principle and rotations
> **Lemma P.** If `Bu = 0` and `P, P'` satisfy `P'_ij − P_ij = g_i − g_j` whenever `b_ij ≠ 0`, then
> `Σ P'_ij b_ij u_i u_j = Σ P_ij b_ij u_i u_j`.

Indeed the difference is `Σ_{i,j} (g_i − g_j) b_ij u_i u_j = Σ_i g_i u_i (Bu)_i + Σ_j g_j u_j (Bu)_j = 0`.

**Rotations.** Let `|c| = 1`. For `z_i ≠ 0`, `arg(c z_i) = arg c + arg z_i + 2π k_i` with `k_i ∈ ℤ`. If
`b_ij ≠ 0`, put `d = arg z_j − arg z_i`, `d' = arg cz_j − arg cz_i = d + 2π(k_j − k_i)`; both lie in
`(−2π, 2π) \ {0}`, so `k_j − k_i ∈ {−1, 0, 1}` and a three-case check gives
`[d' > 0] − [d > 0] = k_j − k_i`. Since `det(cz_i, cz_j) = b_ij`, Lemma P (with `g = −k`) gives
`A_{cz}(u) = A_z(u)` for kernel vectors. (This is the "choice of the starting point of the cyclic order".)

**Realization independence.** Let `z, w` realize the same `B`. If `B = 0` both forms are `Σ u_i²`. Else pick
`b_pq ≠ 0`; rotate `z, w` (allowed, above) so that `z_p, w_p` are positive reals. Then
`w_i = h(z_i)` for the real-linear map
`h(x) = (det(x, z_q)/b_pq) w_p + (det(z_p, x)/b_pq) w_q` (two-dimensional Cramer rule, using
`det(w_i, w_j) = det(z_i, z_j)`); a direct computation shows `Im h(x) = (|z_p|/|w_p|) Im x`,
`h(x) = (|w_p|/|z_p|) x` for real `x`, and `det(hx, hy) = det(x, y)` (Plücker). By §3.1, `A_w = A_z` on
kernel vectors.

### 3.3 Realization and kernel after mutation
Let `a_i = b_ik = det(z_i, z_k)` (so `a_k = 0`). For `i, j ≠ k`,
`det(z'_i, z'_j) = b_ij + [a_j]₊ a_i − [a_i]₊ a_j`, which equals the mutation formula
`b_ij + [b_ik]₊[b_kj]₊ − [−b_ik]₊[−b_kj]₊` (four sign cases), and `det(z'_k, z'_j) = −b_kj`. So `z'`
realizes `μ_k B`. Kernel: row `k` of `Bu = 0` says `Σ_j a_j u_j = 0`; with `S = Σ_j [b_kj]₊ u_j` one gets
`Σ_j det(z'_i, z'_j) u'_j = (Bu)_i + a_i(Σ_j [a_j]₊ u_j − S) = a_i Σ_j a_j u_j = 0` for `i ≠ k` (using
`[a]₊ − [−a]₊ = a`), and `= −(Bu)_k = 0` for `i = k`.

### 3.4 The computation
If `z_k = 0` then `z' = z`, `u'_k = −u_k`, and every term of `A` involving `k` vanishes: done. Otherwise
rotate (all of `det`, `z'`, `u'` are rotation-equivariant, and `Q` is rotation invariant on kernel vectors
by §3.2) so that `z_k = −r`, `r > 0`. Then `a_i = r Im z_i`; `z'_i = z_i` if `Im z_i ≤ 0`, and
`z'_i = z_i − a_i r` (same imaginary part, still in the upper half-plane) if `Im z_i > 0`;
`arg z_k = π`, `arg z'_k = 0`.

*Order.* For `i, j ≠ k`: sectors are unchanged; two lower vectors are unchanged; two upper vectors are moved
by the same shear `x ↦ x − r² Im x` (determinant preserved). By Lemma S, `ang'(i,j) = ang(i,j)`.

*Pointwise identity.* Write `[P] ∈ {0,1}`. For `i, j ≠ k`:
`ang'(i,j) b'_ij − ang(i,j) b_ij = ang(i,j)([a_j]₊a_i − [a_i]₊a_j) = [a_i < 0 < a_j] a_i a_j`
(the bracket vanishes unless the signs of `a_i, a_j` are strictly opposite; if `a_i > 0 > a_j` then
`z_i` is above and `z_j` below the axis, so `ang(i,j) = 0`; if `a_i < 0 < a_j`, `ang(i,j) = 1`).
Row/column `k`: `ang(k, j) = 0` (nothing exceeds `π`); `ang(i,k) b_ik = a_i` (if `a_i ≠ 0`, `arg z_i < π`);
`ang'(i,k) b'_ik = [a_i < 0](−a_i)` (`arg z'_i < 0 ⟺ Im z_i < 0`); `ang'(k,j) b'_kj = [a_j > 0] a_j`.

*Summation.* Put `p = Σ_{a_i<0} a_i u_i`, `q = Σ_{a_j>0} a_j u_j`. Row `k` of the kernel equation gives
`p + q = 0`, and `u'_k = Σ_j [−a_j]₊ u_j − u_k = −p − u_k`. Summing the pointwise identities,
`A_{z'}(u') − A_z(u) = pq + q u'_k − p u'_k − u_k (p + q) = −p² + 2p(p + u_k) = p² + 2p u_k`,
while `Σ u'² − Σ u² = u'_k² − u_k² = (p + u_k)² − u_k² = p² + 2p u_k`. Hence `Q_{z'}(u') = Q_z(u)`. ∎

(The source's sketch computes the same two contributions, "`−S²` from the shear and `2S u'_k` from the
moved edge"; with `S = −p` these are `pq = −p²` and `−2p u'_k`.)

## 4. Proof of Theorem 2 (replacing Brunn–Minkowski)

The source derives `A ≤ 0` on a hyperplane from the planar Brunn–Minkowski inequality (for a strictly
positive kernel vector, after doubling the configuration by `−z`). We give a self-contained elementary
proof by induction ("corner cutting", in the spirit of Thurston and Bavard–Ghys). Throughout `Bu = 0`
is used in the form `Σ_j b_xj u_j = 0` for each `x`.

For `S ⊆ ι` let `K_S` be the kernel vectors supported in `S`. **Claim:** for every `S` there is a linear `φ`
with `A_z(u) ≤ 0` for all `u ∈ K_S`, `φ(u) = 0`. (With `S = ι`: `Q(u) = |u|² − A(u) ≥ |u|² > 0` for
`u ≠ 0`, which is Theorem 2.) Let `A(x, y) = Σ ang(i,j) b_ij x_i y_j` (not symmetric) and
`A^s(x, y) = A(x, y) + A(y, x)`.

**Splitting lemma.** Let `m ∈ S`, `e ∈ K_S` with `e_m ≠ 0`, `A(e) ≤ 0`, and `A^s(u, e) = 0` for all
`u ∈ K_{S∖m}`. If the claim holds for `S ∖ m` (functional `φ'`) it holds for `S` with
`φ(u) = φ'(u − (u_m/e_m) e)`: for `u ∈ K_S`, `u' = u − t e ∈ K_{S∖m}` (`t = u_m/e_m`), and
`A(u) = A(u') + t A^s(u', e) + t² A(e) ≤ 0` when `φ(u) = 0`.

**Kernel rows.** For `Bu = 0` and any `x`: `A^s(u, δ_x) = Σ_j (ang(x,j) − ang(j,x)) b_xj u_j
= −2 h_x(u)` with `h_x(u) = Σ_j ang(j,x) b_xj u_j`, because `ang(x,j) + ang(j,x) = 1` when `b_xj ≠ 0`.
(Geometrically `h_x(u) = det(z_x, p_x)`, `p_x` the vertex of the polygon before the edge `x`.)

Induction on `|S|`, three kinds of steps:
1. **Zero vector** `z_m = 0`: `e = δ_m`. All terms vanish.
2. **Parallel pair** `z_{m'} = t z_m`, `t > 0`, `m ≠ m'`: `e = δ_{m'} − t δ_m`. Then `A(e) = 0` and
   `A^s(u, e) = 0` for every `u`, since `ang(·, m') = ang(·, m)`, `b_{·m'} = t b_{·m}`, etc.
3. **Corner**: `a, m, c ∈ S` nonzero with `arg z_a < arg z_m < arg z_c`, `arg z_c − arg z_a < π`, and no
   other index of `S` with argument strictly between `arg z_a` and `arg z_c`. Then
   `b_am, b_mc, b_ac > 0`; take the three-term relation `e = −b_mc δ_a + b_ac δ_m − b_am δ_c`
   (`b_mc z_a + b_ca z_m + b_am z_c = 0`). `e_m = b_ac ≠ 0` and
   `A(e) = b_am e_a e_m + b_ac e_a e_c + b_mc e_m e_c = −b_am b_mc b_ac < 0`. For `u ∈ K_{S∖m}`
   (so `u_m = 0`), consecutiveness gives `ang(j,c) u_j = ang(j,m) u_j` and
   `ang(j,a) b_aj u_j = ang(j,m) b_aj u_j` for all `j` (an index between `a` and `m` would be `m`; indices
   with the same argument as `a` have `b_aj = 0`). Hence `h_x(u) = Σ_j ang(j,m) b_xj u_j` for
   `x ∈ {a, m, c}`, and
   `A^s(u, e) = −2 Σ_j ang(j,m) (e_a b_aj + e_m b_mj + e_c b_cj) u_j = 0`, the bracket being
   `det(Σ e_x z_x, z_j) = 0`.

Now let `S` have no zero vectors and no parallel pairs; list `S` by increasing argument
`s_0, s_1, …` (`exists_enum`).
* `|S| ≥ 5`: if `arg s_2 − arg s_0 < π`, `(s_0, s_1, s_2)` is a corner; if `arg s_4 − arg s_2 < π`,
  `(s_2, s_3, s_4)` is; otherwise `arg s_4 − arg s_0 ≥ 2π`, impossible in `(−π, π]`.
* `|S| = 4`: corners `(s_0,s_1,s_2)` or `(s_1,s_2,s_3)` as above; otherwise take `φ(u) = u_{s_1}`.
  Then `u` is supported on `x = s_0, y = s_2, w = s_3`, with `b_xy ≤ 0` (gap `≥ π`), `b_xw < 0`
  (gap `> π`), `b_yw > 0` (gap `< π`). From `A(u) = b_xy u_x u_y + b_xw u_x u_w + b_yw u_y u_w` and row `w`
  (`b_xw u_x = −b_yw u_y`) one gets `A(u) b_xw = −b_xy b_yw u_y² ≥ 0`, so `A(u) ≤ 0`.
* `|S| ≤ 3`: `φ(u) = u_s` for any `s ∈ S` (or `φ = 0` if `S = ∅`). Then `u` is supported on two indices
  `x ≠ y` and row `x` gives `b_xy u_y = 0`, so every term of `A(u)` vanishes. ∎

(The induction only removes vectors, so the general case — `z` not positively spanning, arbitrary signs —
needs no doubling trick. For positively spanning directions this is the classical fact that the area form
on polygons with fixed edge directions has Lorentzian signature `(1, n−3)` [Thurston; Bavard–Ghys].)

## 5. Proof of Theorem 3

By Theorem 1 and realization independence, `R_w` preserves `Q` on `V = ker B`: if `z_w` is the mutated
realization, `z_w ∘ σ^{-1}` realizes `B`, and
`Q_z(R_w u) = Q_{z_w ∘ σ^{-1}}(u^{(w)} ∘ σ^{-1}) = Q_{z_w}(u^{(w)}) = Q_z(u)`. Polarize: the symmetric
form `S(x,y) = Σ x_i y_i − (A(x,y) + A(y,x))/2` has `S(x,x) = Q(x)` and `S(Rx, Ry) = S(x, y)`; by
Theorem 2, `S(x,x) > 0` on `ker φ ∖ 0`. Algebraic lemma (no limits needed):

> If `R` is an endomorphism of a finite-dimensional real space preserving a symmetric form `S` with
> `S(x,x) > 0` on `ker φ ∖ 0` (`φ` linear), then at most one complex root of `char_R`, with multiplicity,
> has modulus `> 1`.

Key fact: if `x, y` satisfy `S(x,x) = S(y,y) = S(x,y) = 0`, then `w = φ(y)x − φ(x)y ∈ ker φ` has
`S(w,w) = 0`, so `w = 0`; and `φ(x) = 0, S(x,x) = 0` force `x = 0`. Suppose two roots (with multiplicity)
of modulus `> 1`.
* **Non-real root** `λ = a + bi`, `b ≠ 0`, `|λ| > 1`: a complex eigenvector gives real `X, Y`, not both 0,
  with `RX = aX − bY`, `RY = bX + aY`. Invariance of `S` gives three linear equations in
  `p = S(X,X), q = S(Y,Y), r = S(X,Y)`; adding the first two, `(|λ|² − 1)(p + q) = 0`; then
  `(a²−b²−1)p − 2ab r = 0 = 2ab p + (a²−b²−1) r` with determinant `|λ² − 1|² ≠ 0`. So `p = q = r = 0`, and
  the key fact forces `X = Y = 0` (if `φ(X) ≠ 0` then `Y = cX` and `R` would have the real eigenvector
  `X` with eigenvalue `λ`).
* **Two distinct real roots** `r_1 ≠ r_2`, `|r_i| > 1`: eigenvectors `x_i`; `S(x_i,x_i)(r_i² − 1) = 0`,
  `S(x_1,x_2)(r_1 r_2 − 1) = 0`, so all vanish; the key fact makes `x_2` a multiple of `x_1`, impossible.
* **A real root** `μ`, `|μ| > 1`, of multiplicity `≥ 2`: the generalized eigenspace `U` has dimension
  equal to the multiplicity (`LinearMap.finrank_maxGenEigenspace_eq`), so `dim U ≥ 2`. With
  `T = R − μ`: if `T^a x = 0 = T^b y` then `S(x,y) = 0`, by induction on `a + b` from
  `(μ² − 1) S(x,y) = −S(Tx,Ty) − μ S(Tx,y) − μ S(x,Ty)`. Since `dim U ≥ 2 > dim im φ`, some
  `0 ≠ x ∈ U ∩ ker φ`, contradicting `S(x,x) = 0`. ∎

(The source argues with `R^{-n} x → 0` on the expanding generalized eigenspace; the algebraic version
avoids analysis and also covers non-invertible `R`.)

## 6. Lean map (`lean/QuiverMutation/PolyArea/`)

| statement | Lean |
|---|---|
| Thm 0 | `Realize.lean`: `plucker_of_rank_le_two`, `exists_rat_realization`, `exists_realization`, `rank_le_two_of_realizes`, `rank_le_two_iff_realizable` |
| Lemma S, P, rotations | `Basic.lean`: `arg_lt_iff_sec`, `sum_potential`, `ang_rot_potential`, `polyA_rot`, `polyQ_rot`, `polyA_map` |
| realization independence | `Indep.lean`: `polyA_indep`, `polyQ_indep`; `Theorems.lean`: `polyQ_eq_of_realizes` |
| mutation of `z`, order | `Mutation.lean`: `zmut`, `realizes_gmutate`, `zmut_arg_lt_iff_ne`, `zmut_arg_self` |
| transport | `Mutation.lean`: `rtransport` (`rtransport_intCast`: equals Tang's `transport` on `ℤ`-vectors), `isKerR_rtransport` |
| Thm 1 | `Mutation.lean`: `polyQ_zmut_of_negReal`, `polyQ_zmut`, `polyQ_gmutate`, `polyQ_gmutateSeq` |
| Thm 2 | `NegSD.lean`: `negSD_of_split`, `negSD_zero`, `negSD_dup`, `negSD_corner`, `negSD_all`, `polyQ_posDef_hyperplane`; `Theorems.lean`: `polyQ_posDef_codim_one`, `polyQ_posDef_subspace` |
| Thm 3 | `Spectral.lean`: `card_roots_norm_gt_one_le_one`; `Theorems.lean`: `loopL`, `loopL_mapsTo`, `polyQ_loopL`, `loop_card_expanding_le_one`, `loop_card_expanding_le_one_of_rank` |

## 7. Literature (quick search, 2026-12-07)

No occurrence of this invariant was found (searches: mutation-invariant quadratic forms for rank-two
exchange matrices / kernel vectors / polygon area; Markov-type invariants; quadratic forms on gradings).
Closest work:
* Beineke–Brüstle–Hille, Markov constant for 3-vertex quivers (the `n = 3` case, Remark (b)).
* Casals, *A binary invariant of matrix mutation* (arXiv:2311.03601): an Arf invariant over `F₂`.
* Felikson–Tumarkin: quadratic spaces / geometric realizations of rank-3 mutation classes
  (arXiv:1609.08828), and Seven's quasi-Cartan forms over `F₂`.
* Grabowski, *Graded cluster algebras* (arXiv:1309.6170): our kernel vectors are gradings and the
  transport is the mutation of gradings; no quadratic invariant of gradings is mentioned there.
* Chen–Li, mutation invariants of rank-2 cluster algebras (J. Algebra 2024; "rank 2" there means two
  mutable vertices, a different notion).
* The signature fact behind Theorem 2 (area form on polygons with fixed edge directions is Lorentzian):
  Bavard–Ghys, *Polygones du plan et polyèdres hyperboliques*, Geom. Dedicata 43 (1992); Thurston,
  *Shapes of polyhedra*; Fillastre, Enseign. Math. 57 (2011) (mixed area). Our corner-cutting proof is of
  this type but self-contained and covers arbitrary (signed, non-spanning) configurations.
Conclusion: plausibly new as a mutation invariant; expert confirmation still advisable.
