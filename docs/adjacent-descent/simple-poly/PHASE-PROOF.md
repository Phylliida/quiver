# PHASE: complete proof of the phase descent

Agent SDESC3, 2026-12-12. A self-contained proof of the working theorem of [PHASE-DESCENT](PHASE-DESCENT.md)
(rounded affine folds, phases): termination with an explicit `O(n³Z²)` phase bound and an `O(n²Z)` bound on
frame writes for **every** input, the shape of the output for every input, and recovery of the simple system on
valid frames. Arithmetic-operation and bit-size claims are proved separately (§11). Frame conventions follow
[SDESC-PROOF](SDESC-PROOF.md) §0.1 and §2; results already formalized in Lean are cited by name and not re-proved.
Exact checks: [`phase_check.py`](phase_check.py) (§12).

The coordinator's four points are §5.3 (the `L ≤ 0` fallback, `k ≥ 1`), §8 (calls: nondecreasing starting heights),
§2 (growth vector: leastness, primitive marks, clear-at-7, five-neighbour certificate) and Lemma 2.4 (least vectors of
positive definite components have entries `≤ 6`, proved from the affine classification without Dynkin tables).

## 0. Statement

### 0.1 Setting

`U` is an integral upper unitriangular `n × n` matrix, `h₀ ∈ ℤⁿ`, `H₀ = max_j |h₀,j| ≥ 1`, `Z = ⌊log₂ H₀⌋ + 1`
(so `H₀ < 2^Z`). The rule keeps the current Euler matrix `E` and height row `h`; a column operation `M` (integral,
`det M = ±1`) acts by `E ← MᵀEM`, `h ← hM`. With `A = E + Eᵀ` write `(u, v) = uᵀAv` and `h(v) = h·v` for
`u, v ∈ ℤⁿ` (current coordinates); `e_j` is the `j`-th unit column. Implicitly the current columns are the vectors
`b_j = M_tot e_j` of `ℤⁿ` with the form `U + Uᵀ` (the *ghost frame*); `(u, v)` is the ghost pairing of `M_tot u`
and `M_tot v`, and `h(v) = h₀(M_tot v)`.

A **block** is a set of pairwise obtuse labels; its Gram matrix is a symmetric integer matrix with diagonal 2 and
nonpositive off-diagonal entries (a symmetric GCM, Lean `UGFinitePlay.GCM`). PD, PSD, *affine* (connected, PSD,
singular) and *indefinite* (not PSD) are as in SDESC-PROOF §3. An affine block `J` has a unique primitive positive
null vector `d` (SDESC-PROOF Lemma 3.2, Lean `SimpleDesc.exists_affB`); by the classification
(`AffClass.affB_bound`, `AffClass.affB_classify` with `AffFamily.exists_delta_eq_one`) **`d ≤ 6`,
`‖d‖₁ ≤ 2|J| + 12`, and some `o ∈ J` has `d_o = 1`**. Every proper subset of `J` is PD
(`Affine.AffData.proper`, `Affine.AffData.of_connected`).

### 0.2 The rule PHASE

Deterministic choices are fixed for definiteness; **every proof below holds for arbitrary choices** at the places
marked *(any)*.

**Start.** Reject if some `h₀,j = 0`; negate the columns of negative height.

**Outer iteration.** If no two distinct labels pair positively, **return** `(E, h)`. Otherwise choose the pair
`(x, y)` as SDESC's `choosePair` (positive pairing, `h_x ≤ h_y`, minimizing `(h_y, −A_xy)`, then labels) *(any
pair minimizing the taller height)*. Put `H = h_y`. Reject if `h_x = h_y`. Let `S = {j : 2h_j ≤ H}` (so `y ∉ S`).

* **Close-pair move** (if `(e_y, e_j) ≤ 0` for all `j ∈ S`). Then `x ∉ S`. Let `R = (e_x, e_y)`. If `R = 1` replace
  column `y` by `e_y − e_x`. If `R = 2` do SDESC's pair division: `t = H − h_x`, `j = ⌊h_x/t⌋`; reject if
  `h_x − jt = 0`; columns `x, y` become `(1+j)e_x − je_y` and `−(j+2)e_x + (j+1)e_y`. If `R ≥ 3` reject.
* **Call** (otherwise): reduce `y` over `S` as below, obtaining `U_call ∈ ℤ^S_{≥0}` and a sign `ε`; replace column
  `y` by `ε(e_y − U_call)` (one frame write).

**Call.** `S` and its Gram matrix `G = (A_jl)_{j,l∈S}` are fixed during the call (no column changes until the
write). The *target* is `Y = e_y − U_call − T`, with signed height `h(Y)` and pairings `p_j = (Y, e_j)`, `j ∈ S`.
A *firing* at `i ∈ S` with amount `a` does `T_i ← T_i + a` (so `p ← p − aGe_i`, `h(Y) ← h(Y) − ah_i`); a *simple
firing* has `a = p_i > 0`. The call runs phases; each phase starts with `T = 0`, occupied set `A = ∅`, growth
vector `b = 0`, and pairings `p⁰`.

1. **Sweep.** `A₀ = {j ∈ S : p⁰_j > 0}`. If `A₀ = ∅`, the call ends (*exhausted*). Otherwise fire each `i ∈ A₀` once
   with its current pairing, in label order *(any)*, height check after each. Put `A = A₀`.
2. **Test and sort.** Insert the labels of `A₀` into the growth vector (§2) *(any order)*; if some insertion
   reports *indefinite*, the phase ends (**reset**). Otherwise sort every component `C` of `A` *(any order)*: if
   `C` is PD, simple-fire positive labels of `C` until none is left *(any order)*, height check after each firing;
   if `C` is affine with null vector `d` and some `p_i > 0` on `C`, perform the **affine operation** on `C`.
3. **Enlarge.** Choose a label `j ∈ S∖A` with `p_j > 0` (*sparse choice*: least such label with at most four
   neighbours in `A`, else least such label) *(any)*. If none exists, the call ends (*exhausted*). Simple-fire `j`
   (height check), insert it into the growth vector; if *indefinite*, the phase ends (**reset**); otherwise sort the
   component `C ∋ j` as in step 2 and repeat step 3.

**Height check** (after every firing of steps 1–3 and after each completed affine operation): if `h(Y) = 0` reject;
if `h(Y) < 0`: reject if `2|h(Y)| > H`, else set `ε = −1` and end the call; if `0 < 32h(Y) ≤ 31H` end the call
(`ε = 1`); otherwise continue. At a reset, `U_call ← U_call + T` and the next phase starts with `p⁰ ← p⁰ − GT`.
When the call ends, `U_call ← U_call + T` and the frame write uses the current sign (`ε = 1` unless flipped).

**Affine operation** on an affine component `J` (`m = |J|`) with null vector `d`, pairings `p = p_J`,
`L = −dᵀp = −(Y, d)`, `g = h(d)`:
* **Fold** (`L > 0`). Let `o ∈ J` be the least label with `d_o = 1`, `F = J∖{o}`, `C = G_FF` (PD). Solve
  `Cw = p_F` over `ℚ`; `f_o = 0`, `f_i = ⌊w_i/L + 1/2⌋` (a nearest integer) for `i ∈ F`;
  `t = Lf + (pᵀf − ½L·fᵀG_Jf)d`, `q = p − G_J t`. While some `q_i > 0` (least `i`) *(any)*: `t_i ← t_i + q_i`,
  `q ← q − q_iG_Je_i` (*corrections*). Then fire `t` (i.e. `T_J ← T_J + t`) and do one height check.
* **Fallback** (`L ≤ 0`). Let `i ∈ J` be the least label with `p_i > 0` *(any)*, `k = ⌊(h(Y)/2 − h_i)/g⌋`,
  `β = e_i + kd`, `a = (Y, β) = p_i − kL`. Fire `aβ` (i.e. `T ← T + aβ`) and do one height check. (It always ends
  the call, §5.3.)

**Growth vector** (clear-at-7, GROWTH-DESCENT "shorter implementation option"; §2). `b ∈ ℤ^S_{≥0}` is supported on
`A`. *Insert* `j`: set `b_j = 1` and let `C` be the component of `j` in `A ∪ {j}`; while some `l ∈ C` has
`(G b)_l < 0` (least such `l`) *(any)*: if `b_l = 6` report *indefinite*, else `b_l ← b_l + 1`. On stabilization
report *affine* (with `d = b_C`) if `(Gb)_l = 0` for all `l ∈ C`, else *PD*.

### 0.3 Theorem

For every input `(U, h₀)` (`n ≥ 1`):

1. **(Counts.)** PHASE terminates. It performs at most
   `N_it = D + n(D + 1)` outer iterations (frame writes, i.e. calls and close-pair moves), `D = 22nZ`, hence
   `N_it ≤ 23n²Z + n = O(n²Z)`; every call has at most `N_ph = 9242nZ + 231(Z + 8) + 1 = O(nZ)` phases, so there
   are at most `N_it·N_ph = O(n³Z²)` phases. Inside a phase there are at most `|S| ≤ n` insertions and `5n`
   growth increments, every PD sort has at most `4m²` firings, every fold at most `96m²` corrections
   (`m` the component size), and at most `n` affine operations.
2. **(Output.)** A returned `(E, h)` has `h > 0`, `A = E + Eᵀ` with diagonal 2 and nonpositive off-diagonal entries,
   and `E = M_totᵀUM_tot`, `h = h₀M_tot` with `M_tot ∈ GL_n(ℤ)`; the columns of `M_tot` and the unit vectors
   generate the same reflection group and each family consists of real roots of the other (as `descend_sound`).
3. **(Valid inputs.)** If `(U, h₀)` is valid (SDESC-PROOF Definition 2.3, Lean `SimpleDesc.Valid`: a generating
   real-root frame of a root system with simple system `Π` on which `h₀` is positive), PHASE never rejects and
   returns `Π` up to order.
4. **(Cost, §11, stated separately.)** `O(n⁵Z²)` exact arithmetic operations in total, `O(n²)` per phase, with
   polynomial bit lengths of all integers and rationals.

Items 1 and 2 use no validity. Nothing is assumed beyond `U, h₀` integral and `U` unitriangular.

## 1. Basic facts

**Lemma 1.1 (the shorter set).** At an outer iteration any two distinct labels of height `< H` pair `≤ 0` (a
positive pair among them would have taller height `< H`). In particular `S` is a block and `y ∉ S`. If `y` pairs
`≤ 0` with all of `S`, then `x ∉ S`, i.e. `H/2 < h_x < H` (equality `h_x = H` was rejected).

**Lemma 1.2 (moves).** Every frame write is a column operation with `det = ±1` preserving the unit diagonal of `E`;
heights stay positive integers, no slot's height increases, and the target's height decreases strictly; a
close-pair move leaves its target (and in a pair division both slots) at height `< H/2`.
*Proof.* Close-pair moves: `R = 1` is SDESC's ordinary reflection (`H' = H − h_x ∈ (0, H/2)`); `R = 2` is SDESC's
pair division with `t = H − h_x < H/2`, `j ≥ 1`, new heights `h_x − jt ∈ (0, t)` and `(j+1)t − h_x ∈ (0, t]`
(SDESC-PROOF Lemmas 1.1–1.2; Lean `pdivMat`, `diag_step`, `heights_step`). A call writes column `y` as
`ε(e_y − U_call)` with `U_call` supported on `S ∌ y`, so `det = ε`. Norm: by §6 the new column is a reflection
image of `e_y` (norm 2), so `E_yy = 1`. Height: `|h(Y_end)| < H` since a call performs at least one simple firing
(the first sweep is nonempty because `y` pairs positively with `S`), all subtractions are nonnegative (Lemma 5.1),
`h ≥ 1` on `S`, and a flipped value has `|h(Y)| ≤ H/2`. ∎

## 2. The growth vector (point (iii))

Fix a block `S` with Gram matrix `G`, `w_{jl} = −G_{jl} ≥ 0` (`j ≠ l`). For a connected `C ⊆ S` call `D ∈ ℤ^C` a
*dominant vector* of `C` if `D ≥ 1` and `G_C D ≥ 0`.

**Lemma 2.1 (sum of squares certificate).** If `C` is connected and `D > 0` (real) with `G_C D ≥ 0`, then for all `v`
`vᵀG_Cv = Σ_{j<l} w_{jl}D_jD_l(v_j/D_j − v_l/D_l)² + Σ_j D_j(G_CD)_j(v_j/D_j)²`. Hence `G_C` is PSD; it is PD
unless `G_CD = 0`, in which case `C` is affine and `ker G_C = ℚD`.
*Proof.* Expand using `(G_CD)_j = 2D_j − Σ_l w_{jl}D_l`. If `vᵀG_Cv = 0`, all ratios `v_j/D_j` agree along edges,
hence are a constant `c` (connected), and `c²Σ_jD_j(G_CD)_j = 0`. (Lean: `SimpleDesc.sos_identity` is the case
`G_CD = 0`.) ∎

**Lemma 2.2 (lower bound).** Let `C` be the component of `j` in `A ∪ {j}` during *Insert* `j`, and suppose (as an
induction hypothesis, Corollary 2.5) that before the insertion `b_{C'}` is a least dominant vector of every
component `C'` of `A`. If `D` is a dominant vector of `C`, then `b_C ≤ D` throughout *Insert* `j`.
*Proof.* Initially `b_j = 1 ≤ D_j`. For an old component `C' ⊆ C` and `l ∈ C'`,
`(G_{C'}D_{C'})_l = (G_CD)_l − G_{lj}D_j ≥ 0` (other old components are not adjacent to `C'`), so `D_{C'}` is
dominant for `C'` and `b_{C'} ≤ D_{C'}`. An increment at `l` happens only if `(Gb)_l < 0`; if `b_l = D_l` then
`(Gb)_l = 2D_l − Σ_{l'≠l} w_{ll'}b_{l'} ≥ (G_CD)_l ≥ 0` by `b ≤ D`, a contradiction; so `b_l + 1 ≤ D_l`. ∎

**Lemma 2.3 (affine least vector).** If `C` is affine with primitive null vector `d`, every dominant vector is a
positive integral multiple of `d`; so `d` is the least dominant vector, and `d ≤ 6` (`AffClass.affB_bound`).
*Proof.* `dᵀG_CD = 0` with `d > 0` and `G_CD ≥ 0` forces `G_CD = 0`, so `D ∈ ℚd`, and primitivity gives `D = cd`,
`c ∈ ℤ_{≥1}`. ∎

**Lemma 2.4 (point (iv): PD least vector).** If `C` is connected and PD, it has a least dominant vector `θ`;
`θᵀG_Cθ = 2` and `θ ≤ 6`.
*Proof.* Fix `j ∈ C` and run the uncapped addition process from `b = e_j`: while some `l ∈ C` has `(G_Cb)_l < 0`,
add `e_l`. `Q(b) = bᵀG_Cb` starts at 2, and an addition changes it by `2 + 2(G_Cb)_l ≤ 0`. As `G_C` is PD and
`Q` is even on integers, `Q(b) ≥ 2` for `b ≠ 0`; hence `Q(b) = 2` throughout and all states are nonnegative norm-2
vectors (positive roots of `G_C`). These are at most `4|C|²` (Lean `LinN.card_S_le`) and the coordinate sum
increases, so the process stops at some `θ ≥ 0` with `G_Cθ ≥ 0`, `Q(θ) = 2`. The support of `θ` is all of `C`: a
label `l ∉ supp θ` adjacent to `supp θ` would have `(G_Cθ)_l < 0`. By Lemma 2.2 (run from `e_j ≤ D`), every
dominant `D` satisfies `θ ≤ D`, so `θ` is least.
*Extension.* Adjoin a node `o` with `Ĝ_{oo} = 2`, `Ĝ_{lo} = Ĝ_{ol} = −(G_Cθ)_l ≤ 0`. This is a symmetric GCM on
`C ∪ {o}`, and `(θ, 1)` is a positive null vector: on `C`, `G_Cθ − G_Cθ = 0`; at `o`, `2 − θᵀG_Cθ = 0`. By Lemma
2.1 `C ∪ {o}` is PSD; it is connected since `G_Cθ ≠ 0` (`θᵀG_Cθ = 2`), and singular. So it is affine with null
vector `(θ, 1)`, which is primitive (a coordinate equals 1). `AffClass.affB_bound` gives `θ ≤ 6`. ∎

So the only use of the classification is the mark bound of affine diagrams (and a mark-1 node for the fold); no
table of Dynkin highest roots is needed (`θ` is the highest root).

**Corollary 2.5 (clear-at-7 is exact).** Assume the induction hypothesis of Lemma 2.2. *Insert* `j` reports
*indefinite* iff `C` is not PSD; it reports *affine* iff `C` is affine, and then `b_C = d`; it reports *PD* iff
`C` is PD. After a non-indefinite insertion, `b_C` is the least dominant vector of `C` (so the hypothesis
propagates; it holds trivially for `A = ∅`).
*Proof.* If `C` is PSD it is PD or affine and has a least dominant vector `D ≤ 6` (Lemmas 2.3, 2.4). By Lemma 2.2
`b_C ≤ D`, so no increment reaches 7; the coordinate sum increases and is bounded, so the loop stabilizes with
`G_Cb_C ≥ 0`, whence `b_C` is dominant and `b_C = D`. Lemma 2.1 decides the report. If `C` is not PSD the loop
cannot stabilize (Lemma 2.1) and the entries stay `≤ 6`, so it attempts a 7 after at most `5|C|` increments. ∎

During a phase `b` only increases and stays `≤ 6`, so a phase has at most `5|A| ≤ 5n` increments. Initializing `b`
at `1` on all sweep labels at once (as PHASE-DESCENT suggests) gives the same reports and vectors, by the same
lower bound with `b⁰ = 1 ≤ D`.

**Lemma 2.6 (five-neighbour certificate).** If `j ∉ A` has five distinct neighbours `l₁, …, l₅` in `A`, then
`A ∪ {j}` is not PSD: `u = 2e_j + Σ_k e_{l_k}` has `Q(u) = 8 + 10 + 2Σ_{k≠k'}G_{l_kl_{k'}} + 4Σ_kG_{jl_k} ≤ 18 − 20`.
Hence the sparse choice may end the phase without running *Insert* when the chosen label has `≥ 5` occupied
neighbours; the outcome is the same reset.

## 3. Affine blocks: roots and positive evaluations

Let `J` be an affine block, `m = |J|`, Gram matrix `G = G_J`, primitive null vector `d`, `o ∈ J` with `d_o = 1`,
`Q(u) = uᵀGu`. Let `𝒮 = {u ∈ ℤ^J : u ≥ 0, Q(u) = 2}` (nonnegative norm-2 vectors) and
`𝓑 = {v ∈ 𝒮 : v ≤ d}`.

**Lemma 3.1.** (a) An integral `u` with `Q(u) = 2` is `≥ 0` or `≤ 0` (`Affine.sign_coherent_aff`).
(b) Every `u ∈ 𝒮` is `v + kd` with `v ∈ 𝓑`, `k ∈ ℤ_{≥0}`.
(c) `|𝓑| ≤ 8m²`.
(d) Every `u ∈ 𝒮` is `w e_a` for a word `w` in the simple reflections `s_l = s_{e_l}` (`l ∈ J`), `a ∈ J`
(`Affine.descent`). In particular `e_i + kd ∈ 𝒮` for `k ≥ 0` and `s_{e_i+kd} = w s_a w⁻¹ ∈ W(J)`.
*Proof.* (b) Let `k` be maximal with `u − kd ≥ 0` and `v = u − kd`; `Q(v) = 2`. Then `v − d` has a negative
coordinate and norm 2, so `v − d ≤ 0` by (a). (c) If `v ∈ 𝓑` has `v_o = 0`, it is a positive root of the PD block
`J∖{o}`: at most `4(m−1)²` of them (`LinN.card_S_le`). Otherwise `v_o = 1` and `d − v ∈ 𝓑` has `(d−v)_o = 0`
(`Q(d − v) = Q(v)` as `d` spans the radical). ∎

For a functional `q ∈ ℤ^J` (in our use `q_j = (Y, e_j)`) call `−dᵀq` its *level* and let
`N(q) = {u ∈ 𝒮 : qᵀu > 0}` (`Affine.Nset`). A *firing* at `i` maps `q ↦ q − q_iGe_i` and adds `q_i e_i` to the
fired total `R`; it is *positive* if `q_i > 0`. A *sort* of `q` is a positive play ending with `q ≤ 0`
(`Affine.Sorted`).

**Lemma 3.2.** Let `q` have level `−L < 0`.
(a) `N(q)` is finite: `qᵀ(v + kd) = qᵀv − kL`, so `k < max_{v∈𝓑} qᵀv / L`.
(b) A positive firing at `i` removes exactly `e_i` from `N(q)` up to the bijection `s_i` (`Affine.Nset_fire`,
`Affine.Nset_fire_ncard`), so `|N(q)|` drops by one. `N(q) = ∅` iff `q ≤ 0` (`Affine.Nset_eq_empty_iff`). Hence every
positive play has length `≤ |N(q)|`, and every maximal positive play is a sort of length exactly `|N(q)|`.
(c) (**Uniqueness**, `Affine.sorted_unique`.) Any two sorts of `q` have the same extended action; in particular the
same final functional and the same fired total `R*(q) ∈ ℤ^J_{≥0}`. We call `R*(q)` the *sorted total*.

The level is invariant under firings (`Affine.evG_fire_delta`).

## 4. The rounded fold

Let `J` be affine, `p ∈ ℤ^J` of level `−L < 0`. The fold computes `w = C⁻¹p_F`, `f`, `t⁰ = Lf + c d` with
`c = pᵀf − ½L·Q(f)` (an integer: `Q(f)` is even), `q⁰ = p − Gt⁰ = p − LGf` (as `Gd = 0`), and then corrections
from `q⁰`. Write `t` for the returned total.

**Theorem 4.1.** `t = R*(p)`. In particular `t ≥ 0`, `t ≠ 0` if some `p_i > 0`, `p − Gt ≤ 0`, and the result is
independent of the choices of `o`, of rounding ties and of the correction order. The number of corrections is
exactly `|N(q⁰)| ≤ 96m²`.

The proof has three parts.

**4.1 Translations are words.** Work in the ambient lattice (current coordinates), where `Y` is the target,
`(Y, e_j) = p_j`, `(Y, d) = −L`, and `(d, e_j) = 0` for `j ∈ J`, `(d, d) = 0`. For `u` of norm 2 put
`s_u(v) = v − (v, u)u`. For `i ∈ J`, `α = e_i`, a direct computation (using `s_α d = d`, `s_α(α + d) = d − α`) gives
`s_α s_{α+d}(v) = v + (v, d)α − ((v, α) + (v, d))d` and `s_{α+d}s_α(v) = v − (v, d)α + ((v, α) − (v, d))d`.
In terms of the fired total `R` (defined by `v − v' = Σ_j R_j e_j`) at a vector with pairings `q` on `J` and level
`−L`:

* `τ_i := s_{e_i}s_{e_i+d}` (first `s_{e_i+d}`) has total `Le_i + (q_i − L)d`;
* `τ_i⁻¹ = s_{e_i+d}s_{e_i}` has total `−Le_i − (q_i + L)d`.

Both are words in `W(J)` by Lemma 3.1(d). Totals compose as `R(στ, q) = R(τ, q) + R(σ, q − GR(τ, q))`, and the level
is invariant. Let `Φ(f, q) = Lf + (qᵀf − ½L·Q(f))d`. Since `G` is symmetric and `Gd = 0`,
`Φ(f, q) + Φ(u, q − LGf) = Φ(f + u, q)`; with the two formulas above (`Φ(±e_i, q)`) induction on `Σ|f_i|` gives a
word `T_f ∈ W(J)` whose total at `p` is `Φ(f, p) = t⁰`. (`T_f` is the Eichler–Siegel translation; `Affine.shear` is
its block-local form.)

**4.2 Endpoint invariance.** *Lemma.* Let `q` have negative level and `i ∈ J`; let `q' = q − q_iGe_i` (a firing of any
sign). Then `R*(q) = q_ie_i + R*(q')`.
*Proof.* `q_i > 0`: prefix the letter `i` to a sort of `q'`. `q_i = 0`: `q' = q`. `q_i < 0`: then `q'_i = −q_i > 0`,
and `i` followed by a sort of `q` is a sort of `q'` (it returns to `q`), so `R*(q') = −q_ie_i + R*(q)` by
uniqueness (Lemma 3.2(c)); sorts exist by Lemma 3.2(a,b). ∎
By induction over the letters, for every word `E` in the simple reflections of `J`,
`R*(q) = R(E, q) + R*(q − GR(E, q))`. (The library's `Affine.isAct_word` is the matrix form of this under a
regularity hypothesis; the value form above needs none.) Apply it to `E = T_f`: `R*(p) = t⁰ + R*(q⁰)`. The
corrections are a maximal positive play from `q⁰`, i.e. a sort (Lemma 3.2(b)), with total `R*(q⁰)`. So `t = R*(p)`.
`R*(p) ≥ 0` as a sum of positive amounts, and it is nonzero if `p` has a positive coordinate (the sort is then
nonempty). This proves the first part of Theorem 4.1.

**4.3 At most `96m²` corrections.** Put `z_o = 0`, `z_F = w − Lf_F`. Since `|w_i/L − f_i| ≤ ½`, `‖z‖_∞ ≤ L/2`.
*Claim:* `q⁰ = Gz − Le_o`. On `F`: `(Gz)_F = C(w − Lf_F) = p_F − L(Gf)_F = q⁰_F` (as `f_o = z_o = 0`). Both sides
have `dᵀ(·) = −L` (`dᵀGz = 0`, `d_o = 1`), and `d_o ≠ 0` fixes the `o`-coordinate. For `v ∈ 𝓑`, with
`b_{jl} = −G_{jl}` and the integers `a_{jl} = d_lv_j − d_jv_l`, `(Gv)_j = Σ_{l≠j} b_{jl}a_{jl}/d_j` (subtract
`(v_j/d_j)(Gd)_j = 0`), so
`‖Gv‖₁ ≤ Σ_{j<l} b_{jl}|a_{jl}|(d_j + d_l)/(d_jd_l) ≤ 12Σ_{j<l} b_{jl}a_{jl}²/(d_jd_l) = 12Q(v) = 24`,
using `d ≤ 6`, `|a| ≤ a²` and the sum of squares `Q(v) = Σ_{j<l} b_{jl}d_jd_l(v_j/d_j − v_l/d_l)²`
(`SimpleDesc.sos_identity`). Hence for `u = v + kd ∈ 𝒮`:
`q⁰ᵀu = zᵀGv − Lv_o − kL ≤ (L/2)·24 − kL = (12 − k)L`.
So `N(q⁰) ⊆ {v + kd : v ∈ 𝓑, 0 ≤ k ≤ 11}`, `|N(q⁰)| ≤ 12·8m² = 96m²`, and by Lemma 3.2(b) the correction loop
performs exactly `|N(q⁰)|` firings. ∎

(The rounding only matters for the count; correctness holds for every integral `f`.)

## 5. Inside a call

Fix a call with target `y`, height `H`, block `S`, Gram matrix `G`. Times are the moments between operations.

**Lemma 5.1 (sign and support).** At all times `U_call ≥ 0` and `T ≥ 0`; `supp T ⊆ A`, `T_j ≥ 1` for `j ∈ A`, and
`A` is the set of labels fired in the current phase.
*Proof.* Simple firings add `p_i > 0` at a label which is or becomes occupied (sweep, insertion, PD sort inside a
component of `A`). A fold adds `t = R*(p_J) ≥ 0` on `J ⊆ A` (Theorem 4.1). A fallback adds `aβ`, `a ≥ 1`,
`β ≥ 0` on `J ⊆ A` (§5.3). ∎

**Lemma 5.2 (pairings).** (P1) While `j` has not fired in the current phase, `p_j` does not decrease.
(P2) If `p_j⁻ ≥ 1` is the value just before the first firing at `j` in the phase, then at every later time of the
phase `p_j ≥ p_j⁻ − 2T_j > −2T_j`.
(P3) At the phase start `p⁰_j ≤ T_j` at the end of a completed sweep, for every `j`: if `p⁰_j > 0` then `j ∈ A₀`
and its sweep firing alone has amount `≥ p⁰_j` by (P1).
*Proof.* Each operation adds some `ΔT ≥ 0` (Lemma 5.1) and changes `p_j` by `−(GΔT)_j = −2ΔT_j + Σ_{l≠j}w_{jl}ΔT_l`
(`w = −G` off the diagonal), which is `≥ 0` if `ΔT_j = 0` and `≥ −2ΔT_j` in general. ∎
In the sweep each label of `A₀` stays positive until its own firing, by (P1).

**Lemma 5.3 (shape).** After step 2 and after every completed step 3, `A` is PSD and `p ≤ 0` on `A`. Sorting a PD
component `C` takes at most `4|C|²` firings (`LinN.play_length_sq`: the firings are a positive play of `p_C` on
`G_C`). A sorted affine component is never sorted again in the phase: a later insertion adjacent to it is
indefinite (SDESC-PROOF Lemma 3.3: `Q(2d + e_u) ≤ −2`). So a phase has at most `n` affine operations.
*Proof.* Components of `A` are pairwise non-adjacent, so operations on one component and the insertion firing of
`j` change `p` only on that component, on `j`'s new component, and outside `A`. PD sorting ends with no positive
label; a fold ends with `p_J − G_Jt ≤ 0` (Theorem 4.1); a fallback ends the call (§5.3). Growth reports are exact
(Corollary 2.5). ∎

### 5.3 The affine operation (point (i))

**Lemma 5.4.** At an affine operation on `J` (null vector `d`, `g = h(d)`), `32h(Y) > 31H` and `g < h(Y)/4`. In the
fallback (`L ≤ 0`, `p_i > 0`): `k ≥ 1`, the pivot `β = e_i + kd` has `h(Y)/4 < h(β) ≤ h(Y)/2`, `a = p_i − kL ≥ 1`,
and the new signed height is `< 3h(Y)/4 ≤ 31H/32`, so the call ends (rejecting, flipping or dropping).
*Proof.* The operation follows a firing or test whose height check passed, so `32h(Y) > 31H`. Every `j ∈ J ⊆ A`
has `T_j ≥ 1` (Lemma 5.1), and `U_call, T ≥ 0`, so
`Σ_{j∈J} h_j ≤ Σ_j (U_call + T)_j h_j = H − h(Y) < H/32`. With `d ≤ 6`:
`g = Σ_J d_jh_j ≤ 6Σ_J h_j < 6H/32 < (31H/32)/4 < h(Y)/4`.
Fallback: all heights are `≥ 1` and `d ≥ 1`, so `h_i ≤ d_ih_i ≤ g`. Hence `h(Y)/2 − h_i ≥ h(Y)/2 − g > g`, and
`k = ⌊(h(Y)/2 − h_i)/g⌋ ≥ 1`. By the floor, `h_i + kg ≤ h(Y)/2` and `h_i + kg > h(Y)/2 − g > h(Y)/4`. As `L ≤ 0`
and `k ≥ 0`, `a = (Y, e_i) + k(Y, d) = p_i − kL ≥ p_i ≥ 1`. Then `h(Y) − a·h(β) < h(Y) − h(Y)/4`. ∎

(The fallback is a single reflection: `Y − aβ = s_β(Y)` since `(β, β) = 2`, `β ∈ 𝒮_J`.)

**Lemma 5.5 (finiteness of a phase and of a call).** A phase has at most `|S|` insertions, `5n` growth increments,
`4m²` firings per PD sort, `96m²` corrections per fold and at most `n` affine operations (§2, Lemma 5.3,
Theorem 4.1); hence it ends. Every phase of a call except possibly the last performs a simple firing, which lowers
`h(Y)` by at least 1; the call ends once `32h(Y) ≤ 31H`. So every call ends (the polynomial count is §9).

## 6. Soundness on every input (item 2)

Every operation applied to the target during a call is an element of `W(S) = ⟨s_{e_j} : j ∈ S⟩` acting on the
ambient lattice (current coordinates, form `A`): a simple firing at `i` is `s_{e_i}`; a fold is `T_f` (a word in
`W(J)`, §4.1) followed by simple reflections (the corrections); a fallback is `s_β` with `β ∈ 𝒮_J`, a conjugate of
a simple reflection by Lemma 3.1(d). Hence `Y_end = w e_y` with `w ∈ W(S)`, `y ∉ S`, and the written column is
`ε w e_y`. In the ghost frame this is the move `b_y ↦ ±w b_y` with `w` in the group generated by the reflections in
the other columns; SDESC's frame invariant is preserved by such moves and sign changes (Lean `MoveInv.word`,
`MoveInv.signs`). Close-pair moves are SDESC moves (`R = 1`: reflection of `b_y` in `b_x`; `R = 2`: pair division,
`MoveInv.pdiv_string`). The start is SDESC's start. So item 2 holds exactly as in `SimpleDesc.descend_sound`
(the returned frame is obtuse by the return condition, heights are positive by Lemma 1.2).

## 7. Valid inputs (item 3)

Assume `(U, h₀)` valid with simple system `Π`. By §6 every frame met is a generating real-root frame of the same root
system; each current column (ghost) is a real root, positive since its height is positive. Facts used (SDESC-PROOF
§2): (F1) real roots are sign-coherent in `Π`, so real roots have nonzero height and positive height iff positive;
(F2) for `w ∈ W`, only finitely many positive roots are sent negative; (F3) there are finitely many positive roots of
bounded height (`h₀(π) ≥ 1` on `Π`); and the pair discriminant (Lemma 2.4 there, Lean `Valid.pair_pos`):
`h(u)² + h(v)² − (u, v)h(u)h(v) > 0` for distinct positive real roots `u, v`.

**Lemma 7.1 (signed height inequality).** Let `J ⊆ S` be an affine block with null vector `d`, `g = h(d)`, and let
`u` be a real root with `(u, d) = −L < 0`. Then `h(u) > −g/L`. In particular, for the target `Y` and any `w ∈ W(J)`,
`h(wY) > −g/L` (as `wd = d`, `(wY, d) = (Y, d)`).
*Proof.* For `k ≥ 0` and `i ∈ J`, `e_i + kd ∈ 𝒮_J` is a real root (Lemma 3.1(d)) of height `h_i + kg > 0`, so a
positive root; these are pairwise distinct. `s_u ∈ W` sends `e_i + kd` to `s_u(e_i) + k·s_u(d)`, distinct real roots,
all but finitely many positive by (F2). So `h(s_ue_i) + k·h(s_ud) > 0` for infinitely many `k`, whence
`h(s_ud) ≥ 0`; equality would give infinitely many distinct positive roots of one height, contradicting (F3). Now
`s_ud = d − (d, u)u = d + Lu`, so `0 < h(s_ud) = g + L·h(u)`. ∎

**Lemma 7.2 (no rejection).** On valid inputs PHASE never rejects.
*Proof.* Zero heights: real roots have nonzero height (F1). Equal-height positive pair `u ≠ v`: the discriminant
forces `(u, v) = 1`, and then `s_uv = v − u` is a real root of height 0. Close-pair move: `H/2 < h_x < H` (Lemma
1.1); `R ≥ 3` would give `H² + h_x² − 3Hh_x < 0` (the left side is negative at `h_x = H/2` and decreasing on
`[H/2, H]`); a pair-division output of height 0 is a real root of height 0. Inside a call: a zero target height is a
real root of height 0. Flip guard for a simple firing at `i` (`b = h_i ≤ H/2`, `a = p_i`, `Y ≠ e_i` since `Y` has
`e_y`-coordinate 1, `32h(Y) > 31H` before the firing): the discriminant gives `ab − h(Y) < b²/h(Y) ≤ 8H/31 < H/2`.
Fold: by Lemma 7.1, a negative final height has absolute value `< g/L ≤ g < 6H/32 < H/2` (Lemma 5.4). Fallback:
`β` is a positive real root distinct from `Y`, `b = h(β) ≤ h(Y)/2`, so `ab − h(Y) < b²/h(Y) ≤ h(Y)/4 < H/2`. ∎

**Output.** When PHASE returns, the frame is an obtuse `ℤ`-basis of positive real roots generating `W(Π)`, hence
`Π` up to order (SDESC-PROOF Lemma 2.6; Lean `output_simple`, via `dyer_simple_system`). With item 1 (termination)
this is item 3.

## 8. Counting outer iterations (point (ii))

Number the outer iterations `τ = 0, 1, …` (calls and close-pair moves that do not reject). Let `y_τ` be the target and
`H_τ` its height at the start of iteration `τ`, `H'_τ` its height after the write. Iteration `τ` is a **drop** if
`32H'_τ ≤ 31H_τ` and a **non-drop** otherwise. By Lemma 1.2 close-pair moves and flipped calls are drops, so a
non-drop is a call that ended *exhausted* (all pairings of the final target with `S` are `≤ 0`) with
`31H_τ < 32H'_τ < 32H_τ`.

**Lemma 8.1 (drops).** There are at most `Σ_j bin(h₀,j) ≤ 22nZ − n < D` drops, where `bin(v) = ⌊log₂ v²²⌋`.
*Proof.* Slot heights never increase (Lemma 1.2) and stay `≥ 1`. At a drop the target slot goes from `v` to
`v' ≤ 31v/32`, so `v'²² ≤ (31/32)²²v²² < v²²/2` (`2·31²² < 32²²`), and its bin drops. `v ≤ H₀ < 2^Z` gives
`bin(v) ≤ 22Z − 1`. ∎

**Lemma 8.2 (nondecreasing starting heights).** If iteration `τ` is a non-drop and iteration `τ + 1` exists (i.e.
PHASE neither returns nor rejects at step `τ + 1`), then `τ + 1` is a drop or `H_{τ+1} ≥ H_τ`.
*Proof.* Put `y = y_τ`, `H = H_τ`, `H' = H'_τ`, `S = S_τ`; only column `y` changed. Before `τ` every positive pair
had taller height `≥ H` (minimality). After `τ`: pairs not containing `y` are unchanged; `y` pairs `≤ 0` with `S`
(exhausted). Suppose the minimal taller height `H₂` of iteration `τ + 1` is `< H`. Its chosen pair is new, so it
contains `y` and some `c ∉ S`, `c ≠ y`; both have height `> H/2` (`2h_c > H`, `H' > 31H/32`) and `≤ H₂`. Let
`S₂ = {j : 2h_j ≤ H₂} ⊆ S` and let `y₂ ∈ {y, c}` be the taller one. A positive pair `(y₂, j)` with `j ∈ S₂` has
taller height `≤ H₂ < H`, so it contains `y`: if `y₂ = y` then `j ∈ S`, contradicting exhaustion; if `y₂ = c` then
`j = y ∉ S₂` (`2H' > H > H₂`). So `y₂` pairs `≤ 0` with `S₂` and iteration `τ + 1` is a close-pair move, a drop (or a
rejection, excluded). ∎

**Corollary 8.3.** A run of consecutive non-drops has length `≤ n`; hence PHASE performs at most
`D + n(D + 1) = N_it` iterations.
*Proof.* In a run `τ₁ < τ₂ < ⋯` of non-drops, `H_{τ₁} ≤ H_{τ₂} ≤ ⋯` by Lemma 8.2. If `y_{τ_a} = y_{τ_b}`, `a < b`,
then at the start of `τ_b` this slot has height `≤ H'_{τ_a} < H_{τ_a} ≤ H_{τ_b}`, a contradiction. So the targets
are distinct. Runs are separated by drops, so there are at most `#drops + 1` runs. ∎

This is the shape of `SimpleDesc.Run.no_return` (Lemma 4.2(b) of SDESC-PROOF): there the frozen lower bins play the
role of exhaustion.

## 9. Counting phases in a call

Fix a call (`H`, `S`, `G`). Phases `φ = 1, 2, …` have starting pairings `pᶠ` and subtractions `Tᶠ ≥ 0`. A phase
*continues* if it ends at a reset; then `p^{φ+1} = pᶠ − GTᶠ`, all its sweep firings were performed, and its final
target height is positive, so `Σ_j Tᶠ_j h_j < H ≤ H₀` and `Tᶠ_j < H₀ < 2^Z`. Every phase except the last continues.

A **witness** is a pair `(K, v)` with `K ⊆ S`, `|K| ≤ 10`, `v ∈ ℤ^K`, `1 ≤ v ≤ 231`, `Σ_{j∈K} v_jG_{jl} ≤ −1` for all
`l ∈ K` (Lean `UGCharge.Witness G K v 231`). Its *score* at phase `φ` is `σᶠ(K, v) = Σ_{j∈K} v_jpᶠ_j`.

**Lemma 9.1 (score growth).** For a continuing phase `φ` and any witness,
`σ^{φ+1} − σᶠ = −Σ_{j∈K} v_j(GTᶠ)_j ≥ Σ_{l∈K} Tᶠ_l ≥ 0`.
*Proof.* `−Σ_{j∈K}v_j(GT)_j = −Σ_l T_l Σ_{j∈K}v_jG_{jl}`; for `l ∈ K` the inner sum is `≤ −1`, for `l ∉ K` it is
`≤ 0` (`G_{jl} ≤ 0`, `l ≠ j`), and `T ≥ 0`. ∎

**Lemma 9.2 (reset witness).** If phase `φ` continues, its final occupied set `A` is not PSD (Corollary 2.5, Lemma
2.6), so it contains a witness `(K, v)` with `K ⊆ A` (`UGPattern.pattern_lemma`). Every `j ∈ K` has fired in `φ`,
so by (P2) the pairings at the end of `φ` satisfy `p^{φ+1}_j > −2Tᶠ_j` on `K`.

**Lemma 9.3.** A call has at most `9242·nZ` continuing phases whose starting scores are `≤ 0` for **every** witness,
and at most `231(Z + 8)` other continuing phases. Hence at most `N_ph = 9242nZ + 231(Z + 8) + 1` phases.
*Proof.* (a) By Lemma 9.1 the set of phases at whose start all scores are `≤ 0` is an initial segment `Φ₀`. To each
continuing `φ ∈ Φ₀` attach a witness `(K_φ, v_φ)` from Lemma 9.2, a maximizer `i_φ` of `Tᶠ` on `K_φ`, and the dyadic
`r_φ = 2^⌊log₂ Tᶠ_{i_φ}⌋` (`Tᶠ_{i_φ} ≥ 1`), so `r_φ ≤ Tᶠ_i < 2r_φ` and `r_φ ∈ {1, 2, …, 2^{Z−1}}`. Fix a label
pair `(i, r)` with occurrences `φ₁ < ⋯ < φ_c` and witness `(K, v) = (K_{φ₁}, v_{φ₁}) ∋ i`. At the end of `φ₁`:
`σ^{φ₁+1}(K, v) > −2·231·Σ_{j∈K}T^{φ₁}_j ≥ −2·231·10·2r = −9240r`. Each `φ_k`, `1 < k < c`, raises this score by
`≥ T^{φ_k}_i ≥ r` (Lemma 9.1, `i ∈ K`); other phases do not lower it; and at the start of `φ_c ∈ Φ₀` it is `≤ 0`.
So `(c − 2)r < 9240r`, `c ≤ 9241`. There are `≤ |S|·Z < nZ` pairs `(i, r)`.
(b) After `Φ₀`, fix a witness with positive score `P_φ = σᶠ(K, v) ≥ 1` at the first phase after `Φ₀`; by Lemma 9.1
it stays positive. For a continuing `φ`, (P3) gives `P_φ ≤ 231Σ_{j∈K}[pᶠ_j]_+ ≤ 231Σ_{j∈K}Tᶠ_j`, hence
`P_{φ+1} ≥ P_φ + Σ_{j∈K}Tᶠ_j ≥ (232/231)P_φ` and `P_φ ≤ 231Σ_jTᶠ_jh_j < 231H₀ < 2^{Z+8}`. Since
`(232/231)^{231} ≥ 2` (Bernoulli), `c'` continuing phases after `Φ₀` give `2^{(c'−1)/231} ≤ P < 2^{Z+8}`, so
`c' ≤ 231(Z + 8)`. The last phase adds 1. ∎

Validity is not used: the count holds for every trial.

## 10. Proof of item 1

By Lemma 5.5 every phase and every call ends, and by Corollary 8.3 there are at most `N_it` iterations, so PHASE
terminates. Each call has at most `N_ph` phases (Lemma 9.3), so there are at most `N_it·N_ph` phases. Numerically
`N_it ≤ 22nZ + n(22nZ + 1) ≤ 23n²Z + n` and `N_ph ≤ 9473nZ + 1849`, so the number of phases is
`≤ (23n²Z + n)(9473nZ + 1849) = O(n³Z²)`; the number of frame writes is `≤ 23n²Z + n = O(n²Z)`. The per-phase
bounds are Lemma 5.5. ∎

## 11. Arithmetic operations and bit sizes (item 4, stated separately)

Cost model: one unit per exact integer or rational operation; bit lengths are bounded separately. Not formalized.

**Per phase `O(n²)`.** (a) Phase start: `p⁰ − GT` and the sweep with dense updates, `O(n²)`. (b) Growth: at most `5n`
increments (§2), each updating `(Gb)` on the neighbours of one label and scanning `C`, `O(n)`; each insertion
`O(n)` to find its component. (c) Local firings: in a PSD set every label has at most four neighbours counted with
weight (Lemma 2.6), so a simple firing updates `O(1)` occupied pairings; outside labels are evaluated lazily as
`p_j = p⁰_j + Σ_{i∈A} w_{ji}T_i`. On a component `C` of the last PSD occupied set of the phase all firings at `C`
form one positive play of `p_C` on `G_C` (firings elsewhere do not touch `p_C`), so a PD component has `≤ 4|C|²`
firings in the whole phase (`LinN.play_length_sq`); an affine component has `≤ 4(m−1)²` firings before its last
vertex enters (a positive play on the PD block `J∖{last}`), one insertion firing, one affine operation, and is not
touched again (Lemma 5.3). Summing, `O(n²)` firings, `O(1)` each with a queue of positive labels. (d) An affine
operation costs `O(m²)`: `G_FF` is a forest with simple edges (a cycle or a double edge in a PD block has a
non-positive norm vector), solved by the leaf-to-root recurrence `P_v = Π_c D_c`,
`D_v = 2P_v − Σ_c P_c(P_v/D_c)`, `B_v = p_vP_v + Σ_c B_c(P_v/D_c)` with `D_vw_v = B_v + P_vw_{parent}` (here
`D_v = det G_{sub(v)} > 0`, a principal minor of a PD matrix; exact divisions) and back substitution, `O(m)`
operations; `fᵀGf`, `t⁰` and `q⁰` in `O(m²)`; at most `96m²` corrections of `O(1)` each (affine blocks have degree
`≤ 4`). (e) Sparse choice: keep for each outside label its number of occupied neighbours and up to four of them;
after each enlargement, update in `O(n)` and scan the labels with `≤ 4` occupied neighbours in `O(n)`. When none is
positive, evaluate all outside labels once in `O(n²)`: either none is positive (the call ends) or the chosen label
has `≥ 5` occupied neighbours and the phase ends by Lemma 2.6.

**Per frame write `O(n²)`:** the outer pair selection and the new row and column `y` of `E` (`E'_{yc} = ε(E_{yc} −
Σ_lU_lE_{lc})`, `E'_{yy} = 1`). Total `O(n²)·(N_it·N_ph + N_it) = O(n⁵Z²)`.

**Bits.** Heights stay in `[1, H₀]`. In a committed call `Σ_l U_{call,l}h_l = H − h(Y_end) ≤ 3H/2` (a flip leaves
`|h| ≤ H/2`), so `‖U_call‖₁ ≤ 3H₀/2` and a call multiplies `max|E|` by at most `1 + 3H₀/2`; pair divisions by at most
`(2H₀ + 3)²` (SDESC-PROOF §10). After `N_it` writes, entries have `O(log s + N_itZ) = O(log s + n²Z²)` bits,
`s = max(1, max|U|)`. Inside a call, `‖U_call + T‖₁ < 3H₀/2 + H₀` up to the last operation, so pairings have
polynomial size; the fold's `w = G_FF⁻¹p_F` has denominators dividing `det G_FF` (a determinant of an ADE forest, at most
`(m+1)^m`) and numerators of size `|p|·m^{O(m)}`, i.e. `O(bits(p) + m log m)` bits, and `f`, `t⁰`, `q⁰` inherit polynomial bit lengths; corrections and the final
subtraction are bounded by the same `3H₀/2` budget except in a final failing trial, where one fold or firing of
polynomial size precedes the rejection.

## 12. Exact checks

[`phase_check.py`](phase_check.py) (integers and `Fraction` only; generators imported read-only from
[`sdesc_check.py`](sdesc_check.py)). Run `python3 -I phase_check.py 40 11` and `… 40 12`; all checks pass.

**Folds (part A).** Twelve affine blocks (`Ã₁` with a double edge, `Ã₂, Ã₃, Ã₄, Ã₆`, `D̃₄, D̃₅, D̃₆, D̃₈`, `Ẽ₆, Ẽ₇,
Ẽ₈`), randomly relabelled, 40 functionals of negative level per block and seed, entries up to `2^200`. Per fold:
`t ≥ 0`, final functional `≤ 0` and `= p − Gt`; corrections `= |N(q⁰)| = Σ_{v∈𝓑, q⁰ᵀv>0} ⌈q⁰ᵀv/L⌉ ≤ 96m²` with every
layer `k ≤ 11`; `q⁰ = Gz − Le_o`, `‖z‖_∞ ≤ L/2`; the same `t` for every mark-1 vertex `o`, both rounding ties, and the
tree solve of §11 against Gaussian elimination. Per block: `|𝓑| ≤ 8m²`, `‖Gv‖₁ ≤ 24` on `𝓑`. Against ordinary
positive sorting (entries `≤ 300`): 290 and 288 comparisons (0.94M and 1.32M ordinary firings) gave identical totals
and endpoints. Maximum corrections/`m²`: `56/81` and `86/81`.

**The loop (part B).** Ranks 3–8, 20 inputs per rank and family and seed. Families: valid frames (random acyclic
models and Hurwitz words), long affine strings (`2^4 … 2^140`), *repeated resets* (an edge of weight
`w ∈ {3, 4, 7, 22, 100}`, a target `e_3 + r` with `r` an alternating root and `h_3 ∈ {2^20, 2^60, 2^200}`), and
arbitrary triangular trials. Checked: valid inputs never reject and return the simple system with `E = MᵀVM`;
growth reports equal exact PSD/PD tests, affine reports give the primitive null vector, PD least vectors `≤ 6`; every
reset set is indefinite; (P2), (P3), `Σ_jT_jh_j < H` on continuing phases; `4g < h(Y)` at affine operations; PD sorts
`≤ 4m²`; in-loop folds against ordinary sorting; the five-neighbour certificate; Lemma 8.2 after every non-drop;
iteration and per-call phase counts within §10. Totals for seeds 11 / 12: valid 724 / 767 frame writes; affine
strings 485 / 540; repeated resets 567 / 441 writes, 888 / 737 phases, 335 / 313 resets, at most 7 phases per call;
arbitrary trials 108 / 110 rejections and 12 / 10 obtuse returns.

**PHASE-DESCENT's table (part C).** The affine-string family with seed 3714 (360 frames): 1,753 frame writes, 384
folds, 47 fallbacks, one five-neighbour certificate, all simple systems recovered. The fold and fallback counts equal
those of PHASE-DESCENT; its 1,754 writes and 443 corrections differ by one write and by the correction count, which
depends on the choice of the mark-1 vertex and of the rounding (the corrections are exactly `|N(q⁰)|`, and `q⁰`
depends on `f`), not on correctness.

## 13. Relation to PHASE-DESCENT, and what was made explicit

No gap was found in the working theorem; the following steps of the note are proved here in full.

* *Growth vector* (§2). Leastness with merging components (Lemma 2.2), the exactness of the clear-at-7 test
  (Corollary 2.5), the primitive marks on affine components (Lemma 2.3) and the five-neighbour certificate (Lemma
  2.6). The note cites "every positive semidefinite component admits such a `D` with entries at most 6"; for PD
  components this is Lemma 2.4, proved from the affine mark bound alone: the least vector is a positive root `θ`
  with `θᵀGθ = 2`, and adjoining a node `o` joined by `−Gθ` gives an affine diagram with null vector `(θ, 1)`.
* *Fold* (§4). Endpoint invariance is proved in value form (no regularity hypothesis), via the explicit totals of
  `τ_i^{±1}` and the cocycle identity for `Φ`; the correction count is exactly `|N(q⁰)|`.
* *Fallback* (Lemma 5.4, point (i)). `k ≥ 1` uses `h_i ≤ g` (all heights `≥ 1`, `d ≥ 1`) and `g < h(Y)/4`.
* *Signed height inequality* (Lemma 7.1). As in the note; the strictness uses finitely many positive roots of
  bounded height.
* *Calls* (§8, point (ii)). The drop count uses `bin(v) = ⌊log₂ v²²⌋`; nondecreasing starting heights (Lemma 8.2)
  give at most `n` non-drops between drops (Corollary 8.3), the shape of `SimpleDesc.Run.no_return`.
* *Resets* (§9). The constants: at most `9241` per `(i, r)` and `231(Z + 8)` positive-score continuing phases.
* The classification of affine diagrams is used only for `d ≤ 6` (Lemmas 2.3, 2.4, 5.4 and §4.3) and for a node of
  mark 1 (the fold).
