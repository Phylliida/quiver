# LPB: a phase bound linear in Z for the phase descent on valid inputs

Agent LPB2, 2026-12-13. A complete proof of the working theorem of
[LINEAR-PHASE-BOUND](LINEAR-PHASE-BOUND.md) for the exact rule `descendPh` of
`lean/QuiverMutation/SimpleDesc/PhaseRule.lean` (= PHASE of [PHASE-PROOF](PHASE-PROOF.md) §0.2). Facts that are
already formalized are cited by their Lean names and not re-proved. Exact checks: [`lpb_check.py`](lpb_check.py)
(§10).

What differs from the note: the endpoint lemma is proved from `d ≤ 6` alone (no affine classification beyond
`AffClass.affB_bound`) and with a closed-form estimate; the flip case of the deficit is split by the sign of the
score with the needed height factor proved for each kind of flip; the pair-division case is done for both slots;
propagation is in aggregate form with `≤ 10n − 1` exceptional resets per segment; the time unit is the outer
frame write throughout; the phase count is defined as the number of evaluations of `Ctx.phase`.

## 0. Statement

### 0.1 Setting and the phase count

`U` is an integral `n × n` matrix with unit diagonal (`n ≥ 1`), `h₀ ∈ ℤⁿ`, and `(U, h₀)` is **valid**:
`SimpleDesc.Valid U h₀ P` for some `P` (a generating real-root frame of the root system of `U + Uᵀ` whose simple
system `Π = cols P` has `h₀ > 0` on it; PHASE-PROOF §0.3 item 3). `H₀ = max_j |h₀,j| ≥ 1`, and `Z ≥ 1` is any
integer with `H₀ < 2^Z` (e.g. the bit length `Z = ⌊log₂ H₀⌋ + 1`).

The rule is `descendPh F U h₀ fuel` with any fuels. Its outer loop `loopPh` performs **outer iterations**
`τ = 0, 1, …` (`stepPh`), each either returning, rejecting, or making one **frame write** (a *call*, which runs
`Ctx.callLoop`, or a *close-pair move*). A call runs `Ctx.phase` repeatedly: an evaluation returning `.reset` is a
**reset** and the call continues with the next evaluation; any other outcome ends the call. So a call with `r`
resets evaluates `Ctx.phase` exactly `r + 1` times.

**Definition (phase count).** `Φ` = the total number of evaluations of `Ctx.phase` during the run
`= #calls + #resets`. A phase evaluation is *empty* if `posList W = []` (it returns `.stop W 1` at once; this can
only be the last evaluation of a call, and never the first, because a call is entered only when the target pairs
positively with `S`). The note's count "nonempty phases including the last phase of a call" is `≤ Φ`; it equals
`Φ` minus the number of calls ending with an empty sweep.

### 0.2 Theorem

**Theorem LPB.** For valid `(U, h₀)` as above and any fuels `F`, `fuel`, the run `descendPh F U h₀ fuel` performs

`Φ = #calls + #resets ≤ 45n²Z + 20 051 470 n³Z ≤ 20 051 515 n³Z < 2²⁵ n³Z`

phase evaluations. (With fuels satisfying `PhaseFuelOK F n Z` and `fuel > 22n(n+1)Z + n` the run is complete:
`descendPh_terminates`, and it returns the simple system: `descendPh_valid`, `descendPh_sound`. Smaller fuels give a
prefix of that run, so the same bound holds.)

**Corollary LPB-L (every trial with a phase limit).** Let `descendPhL` be `descendPh` with one global counter of
phase evaluations which **rejects** when a call asks for phase number `N_lim + 1`, where
`N_lim = 2²⁵n³Z` (with `Z` computed from `h₀`). Then:
1. on **every** input `descendPhL` evaluates `Ctx.phase` at most `N_lim` times and makes at most
   `22n(n+1)Z + n ≤ 45n²Z` frame writes (the outer count, PHASE-PROOF Corollary 8.3, Lean `Phi_step`, holds on every
   input);
2. on **valid** inputs the counter never fires, so `descendPhL` produces exactly the run of `descendPh` and returns
   the simple system up to order.
With `O(n²)` arithmetic operations per phase and per outer iteration (PHASE-PROOF §11, not formalized) this gives
`O(n⁵Z)` exact operations on every trial.

*Proof of the corollary from the theorem.* Item 1 is the construction plus the existing outer count (validity is not
used there). Item 2: the counter only reads the number of phase evaluations; by Theorem LPB the unlimited run on a
valid input performs `≤ 20 051 515 n³Z < N_lim` of them, so the limited run never rejects and coincides with it. ∎

The rest of this note proves Theorem LPB. Plan: every reset gets a witness, a charge label and an amount `u_R`
(§3); a deficit `V` in height units, attached to a witness, is nonincreasing along the tracked slot (§4, using the
endpoint lemma of §2); resets are grouped by a reference time measured in outer writes (§5); inside a group all
but few resets have a bounded charge (§6); dyadic scales of `u_R` give the count (§7).

## 1. Setup and facts used

**Time.** Outer iterations are numbered `τ = 0, 1, …`; *time `τ`* is the state (frame `E`, heights `h`) at the start
of iteration `τ`, so write `τ` takes time `τ` to time `τ + 1`. Slots are the labels `1..n`; `x_k(τ)` is the current
column of slot `k` (as a vector of the ghost frame, PHASE-PROOF §0.1) and `h_k(τ)` its height. Inside a call the
moments between operations are ordered after time `τ` and before time `τ + 1`. Pairings `(·,·)` and heights `h(·)`
of ghost vectors do not depend on the coordinates.

**Frame facts** (PHASE-PROOF §§1, 6–8; Lean `FInv`, `stepPh_frame`, `descendPh_valid`, `Phi_step`).
- (F1) Every column `x_k(τ)` is a real root of height `h_k(τ) ≥ 1`, hence a **positive** real root (valid input:
  `Valid.root_sign`). Inside a call the target `Y = e_y − W` is a real root (`PhaseValid.legal_root`); it is positive
  while `h(Y) > 0`. On valid inputs nothing is rejected (`descendPh_valid`).
- (F2) Heights never increase; the target of a write strictly decreases (Lemma 1.2).
- (F3) At an outer iteration with pair `(x, y)` and `H = h_y`: `H` is the least taller height of a positive pair,
  so any two distinct slots of height `< H` pair `≤ 0` (Lemma 1.1). `S = {j : 2h_j ≤ H}` is pairwise obtuse.
- (F4) A write `τ` is a **drop** if the written target falls to `≤ 31/32` of its height. Close-pair moves and
  flipped calls are drops; a pair division moreover lowers the shorter slot `x` to `h_x − j t ≤ h_x/2` (it is
  `< t` and `≤ h_x − t`). Hence every write that changes a slot's column without being a drop **for that slot** is
  a call on that slot that ended exhausted and unflipped; its new column is the final target `Y_end`, i.e. the old
  column minus a nonnegative combination of columns of `S`. There are fewer than `22nZ` drops (Lemma 8.1, via
  `bin22`): a drop lowers `bin22(h_k) = ⌊log₂ h_k²²⌋` of its slot, and `bin22 < 22Z` initially.
- (F5) The number of outer iterations is `N_it ≤ 22n(n+1)Z + n ≤ 45n²Z` (`Phi_step`, `descendPh_terminates`:
  the potential `Phi = (n+1)·Σ bin22 + psi ≤ 22n(n+1)Z + n` decreases at every write).

**Call facts** (PHASE-PROOF §5, §9; Lean `TP`, `TR`, `QC` in `PhaseTP.lean`, `callLoop_trace`, `PhaseCount`). Fix a
call with target slot `y`, height `H`, block `S`, Gram matrix `G = G_S`. Every operation adds a vector `ΔW ≥ 0`
supported on `S` (`TP.mono`, `TP.supp`, `TP.inS`). For a reset with phase total `T = W' − W₀` and final occupied
set `A`:
- (C1) `T ≥ 0`, `supp T ⊆ A ⊆ S`, and `T_l ≥ 1` on `A` (`TP.fired`).
- (C2) `p_l(end) ≥ 1 − 2T_l > −2T_l` for `l ∈ A` (`TP.p2`, P2).
- (C3) `p_l(start) ≤ T_l` for every `l ∈ S` (`p3_all`, P3).
- (C4) `32h(Y_end) > 31H` (`TP.big`) and `A` is not PSD (`TR`).
- (C5) **Witness** (`reset_witness`, `UGPattern.pattern_lemma`): `K ⊆ A`, `1 ≤ |K| ≤ 10`, `v ∈ ℤ^K`,
  `1 ≤ v ≤ 231`, `Σ_{i∈K} v_i G_{il} ≤ −1` for `l ∈ K` (`UGCharge.Witness`). A connected component `K'` of `K`
  (graph of nonzero `G` entries) with `v|_{K'}` is again a witness, since `G_{il} = 0` for `i ∈ K∖K'`, `l ∈ K'`.
  **We always use a connected witness**; then every member is within 9 edges of every other.
- (C6) **Score step** (Lemma 9.1, `score_step`). For a witness `(K, v)` with `K ⊆ S` and any `ΔW ≥ 0` supported on
  `S`, the score `σ = Σ_{i∈K} v_i p_i` changes by `−Σ_l ΔW_l Σ_{i∈K} v_i G_{il} ≥ Σ_{l∈K} ΔW_l ≥ 0`
  (inner sum `≤ −1` on `K`, `≤ 0` off `K` by obtuseness of `S`).

**Root facts on valid frames.**
- (R1) *Pair discriminant* (`Valid.pair_pos`): distinct positive real roots `u, w` have
  `h(u)² + h(w)² − (u, w)h(u)h(w) > 0`. For a reflection `z = aβ − Y` with `a = (Y, β)` this gives
  `h(z) = a h(β) − h(Y) < h(β)²/h(Y)`.
- (R2) *Signed height inequality* (Lemma 7.1, used in `PhaseValid.aff_valid` via `lemma71_arith`): a fold ending
  negative leaves `0 < h(z) < g/L ≤ g` for `z = −Y_end`, and `g < h(Y)/4` at every affine operation (Lemma 5.4,
  `PhaseValid.g_bound`).
- (R3) *Positivity* (`Lin28.pe_bound`): let `σ_i (i ∈ K)` be pairwise obtuse positive real roots with Gram matrix
  `G_K` and `(K, v)` a witness; put `b = Σ v_i σ_i`. Then `(ρ, b) h(ρ) < h(b)` for **every** real root `ρ`.
- (R4) *Imaginary direction* (`Lin28.imaginary_direction_wired`): same `K, v, b`; put `P(u) = (u, b)`. For distinct
  positive real roots `x, y` with `a = (y, x) ≥ 2` and `h(x) < h(y)`: `P(y) ≤ μ_a P(x)`,
  `μ_a = (a + √(a² − 4))/2 ≥ 1`.

(R3), (R4) are stated in Lean for `cartan B` with a positive functional and `PosSys = WPos`; they transfer to the
valid frame exactly as `Valid.pair_pos` transfers `pair_pos_std` (change of basis by `P`, `Valid.trRoot`,
`Valid.height_eq`, `Valid.cartan_eq`). This wiring is part of the Lean plan (§9), not a new mathematical step.

**Consequence used throughout (tallness).** If `(K, v)` is a witness of current columns and `u` is a positive
real root with `h(u) ≥ max_{i∈K} h_i`, then
`P(u) < h(b)/h(u) ≤ 231·10·max_K h_i / h(u) ≤ 2310` (by (R3) when `P(u) > 0`; trivial otherwise).

## 2. The signed endpoint lemma

Let `J` be a connected affine block (Gram matrix `G = G_J`, symmetric, diagonal 2, off-diagonal `≤ 0`), `d` its
primitive positive null vector (`Gd = 0`), and `w_ab = −G_ab ≥ 0` for `a ≠ b`. By `AffClass.affB_bound`, `d ≤ 6`.
This is the only property of affine diagrams used in this section.

**Lemma 2.1 (sum of squares).** For `t ∈ ℝ^J` and `r = t/d` (coordinatewise),
`tᵀGt = Σ_{a<b} w_ab d_a d_b (r_a − r_b)²`.
*Proof.* `(Gd)_a = 0` gives `2d_a = Σ_{b≠a} w_ab d_b`, so `Σ_a 2t_a² = Σ_a (t_a²/d_a) Σ_{b≠a} w_ab d_b
= Σ_{a<b} w_ab (d_b t_a²/d_a + d_a t_b²/d_b)`. Subtracting `Σ_{a≠b} w_ab t_a t_b = Σ_{a<b} 2w_ab t_a t_b` gives
`Σ_{a<b} w_ab d_a d_b (r_a² + r_b² − 2r_a r_b)`. ∎

**Lemma 2.2 (marks are concave along paths).** Let `u_0, …, u_m` be a simple path in the graph of `J` (consecutive
vertices adjacent, all distinct) and `δ_k = d_{u_k}`. Then `δ_{k−1} + δ_{k+1} ≤ 2δ_k` for `0 < k < m`. Hence `δ` is
nondecreasing up to some index and nonincreasing after it; with `μ = max_k δ_k`, every *flat* edge
(`δ_k = δ_{k+1}`) has `δ_k = μ`, and `Σ_{nonflat k} |1/δ_k − 1/δ_{k+1}| = 1/δ_0 + 1/δ_m − 2/μ`.
*Proof.* `2δ_k = Σ_{b≠u_k} w_{u_k b} d_b ≥ w_{u_k u_{k−1}} δ_{k−1} + w_{u_k u_{k+1}} δ_{k+1} ≥ δ_{k−1} + δ_{k+1}`
(the two neighbours are distinct, adjacent: `w ≥ 1`, and all terms are `≥ 0`). So the differences
`δ_{k+1} − δ_k` are nonincreasing; a zero difference has only `≥ 0` before and `≤ 0` after, so it sits at the
maximum. `1/δ` is then nonincreasing to `1/μ` and nondecreasing after; its total variation is the stated sum (flat
edges contribute 0). ∎

**Lemma 2.3 (bounded coordinates).** Let `t ∈ ℤ^J`, `t ≥ 0`, `Q = tᵀGt ≤ 6`, and `t_j ≤ 3` for some `j ∈ J`.
Then `t_i ≤ 31` for every `i ∈ J`.
*Proof.* Take a simple path `j = u_0, …, u_m = i` (`J` is connected; `m = 0` is trivial). For its edges
`e = (a, b)` put `c_e = w_ab d_a d_b (r_a − r_b)² ≥ 0`; by Lemma 2.1 `Σ_e c_e ≤ Q ≤ 6`. Let `μ` be as in Lemma 2.2,
`C₁ = Σ_{nonflat} c_e`, `C₂ = Σ_{flat} c_e`, `Ψ = Σ_{nonflat} 1/(d_a d_b)`.
- Flat edge (`d_a = d_b = μ`): `|r_a − r_b| = |t_a − t_b|/μ` and `c_e = w_ab (t_a − t_b)² ≥ |t_a − t_b|` (integers),
  so `|r_a − r_b| ≤ c_e/μ`.
- Nonflat edge: `|r_a − r_b| = (c_e / (w_ab d_a d_b))^{1/2} ≤ c_e^{1/2} (d_a d_b)^{−1/2}`, and
  `1/(d_a d_b) ≤ |d_a − d_b|/(d_a d_b) = |1/d_a − 1/d_b|`, so `Ψ ≤ 1/d_j + 1/d_i − 2/μ` by Lemma 2.2.

By Cauchy–Schwarz and `√(C₁Ψ) ≤ C₁/μ + μΨ/4` (AM–GM),
`r_i ≤ r_j + Σ_e |r_a − r_b| ≤ 3/d_j + √(C₁Ψ) + C₂/μ ≤ 3/d_j + 6/μ + (μ/4)(1/d_j + 1/d_i − 2/μ)`.
Multiplying by `d_i` and using `1 ≤ d_j`, `d_i ≤ μ ≤ 6`:
`t_i ≤ d_i(3 + μ/4)/d_j + 6d_i/μ + μ/4 − d_i/2 ≤ d_i(5/2 + μ/4) + 6 + μ/4 ≤ 11μ/4 + μ²/4 + 6 ≤ 31.5`.
`t_i` is an integer, so `t_i ≤ 31`. ∎

(The note bounds `t_i ≤ 27` for `d_i ≤ 3` by `|r_a − r_b| ≤ c_e` and treats `d_i ≥ 4` with the tripod tables;
the estimate above covers all `d_i` at once and needs only `d ≤ 6`.)

**Lemma 2.4 (signed endpoint).** On a valid frame, let one operation of a call take the target `Y` (positive,
`32h(Y) > 31H`) to `Y'` with `h(Y') < 0`, so the call ends and writes `z = −Y'`. Then `z` is a positive real root,
`z ≠ Y`, **`(Y, z) ≥ 2`**, and **`h(z) < h(Y)/2`**.
*Proof.* `z` is a real root (F1) of positive height, so positive; `h(z) ≤ H/2 < h(Y)` (flip guard), so `z ≠ Y`.

*(a) A reflection* `z = aβ − Y`, `a = (Y, β) ≥ 1`: a simple firing (`β = e_i`, `i ∈ S`, `h(β) ≤ H/2`) or the
fallback (`β = e_i + kd`, `h(Y)/4 < h(β) ≤ h(Y)/2`, `a = p_i − kL ≥ 1`, Lemma 5.4). Then `(Y, z) = a² − 2`; `a = 1`
would give `h(z) = h(β) − h(Y) < 0`. So `a ≥ 2` and `(Y, z) ≥ 2`. By (R1) `h(z) < h(β)²/h(Y)`: for a simple firing
`< H²/(4h(Y)) < 8H/31 < (8/31)(32/31)h(Y) < h(Y)/2`; for the fallback `≤ h(Y)/4`.

*(b) A fold* on an affine component `J ⊆ A` with `L = −(Y, d̂) ≥ 1` (`d̂ = Σ d_i e_i`): `Y' = Y − t̂`,
`t̂ = Σ_{i∈J} t_i e_i`, `t ≥ 0` (Lemma 5.1 / `TP.mono`; the fold equals the endpoint of positive firings, Theorem 4.1,
`EndTot.nonneg`), `q_i = (Y', e_i) ≤ 0` on `J` (the corrections stop only then), and `−dᵀq = L` (`Gd = 0`,
`lev_invar`). Since `t̂ = Y + z` and `(Y, Y) = (z, z) = 2`:
`Q := tᵀG_J t = (t̂, t̂) = 4 + 2(Y, z)` and `−qᵀt = −(Y', t̂) = (z, Y + z) = Q/2`.
Suppose `(Y, z) ≤ 1`, i.e. `Q ≤ 6`. As `q ≤ 0`, `d ≥ 1` and `−dᵀq ≥ 1`, some `q_j ≤ −1`, and the nonnegative terms
of `Σ(−q_i)t_i = Q/2 ≤ 3` give `t_j ≤ 3`. Lemma 2.3: `t ≤ 31` on `J`. Every `i ∈ J ⊆ A` has fired in this phase
(`TP.fired`) and all subtractions are nonnegative with heights `≥ 1`, so `Σ_{i∈J} h_i ≤ H − h(Y)`. Hence
`h(Y) + h(z) = h(t̂) ≤ 31 Σ_{i∈J} h_i ≤ 31(H − h(Y)) < h(Y)` (as `32h(Y) > 31H`), i.e. `h(z) < 0`, a contradiction.
So `(Y, z) ≥ 2`. Height: `h(z) < g/L ≤ g < h(Y)/4` by (R2). ∎

**Corollary 2.5.** In the situation of Lemma 2.4, for every witness `(K, v)` of current columns,
`P(Y) ≤ μ P(z)` with `μ ≥ 1` (by (R4) with `x = z`, `y = Y`, `a = (Y, z) ≥ 2`, `h(z) < h(Y)`).

## 3. Resets, witnesses and charges

For each reset `R` let `τ_R` be the outer iteration of its call, `ℓ = ℓ_R` the target slot, `H_R = h_ℓ(τ_R)`,
`S_R`, `A_R`, `T^R` as in §1, `(K_R, v_R)` a **connected** witness with `K_R ⊆ A_R` (C5), and `Y_R` the target at the
end of its phase (positive, `32h(Y_R) > 31H_R`). The **charge label** `j_R ∈ K_R` maximizes `T^R` on `K_R`, so
`T^R_{j_R} ≥ 1` (C1). The **amount** is the positive integer `u_R = h(Y_R)·T^R_{j_R}`. With the current columns
`x_a = x_a(τ_R)` put

`b_R = Σ_{a∈K_R} v_a x_a,   P_R(u) = (u, b_R),   V_R(u) = h(u)·(4620 − P_R(u))`.

**Lemma 3.1.** `0 < V_R(Y_R) ≤ 9240 u_R`.
*Proof.* `Y_R` is positive with `h(Y_R) > H_R/2 ≥ max_{K_R} h_a`, so `P_R(Y_R) < 2310` (tallness, §1). By (C2),
`P_R(Y_R) = Σ_{a∈K_R} v_a p_a(end) > −2·231·Σ_{K_R} T^R_a ≥ −462·10·T^R_{j_R}`. Hence
`0 < 4620 − P_R(Y_R) < 4620(1 + T^R_{j_R}) ≤ 9240 T^R_{j_R}`. ∎

## 4. The deficit is nonincreasing while the witness survives

**Definition 4.1 (failure).** For a reset `R` on slot `ℓ` with witness `K = K_R`, its **failure** `f(R)` is the least
`τ ≥ τ_R` such that write `τ` changes the column of some `a ∈ K`, or leaves `h_ℓ(τ+1) < 2h_a(τ+1)` for some
`a ∈ K`; such an `a` is a *failing member*. If there is none, `f(R) = ∞` (a fictitious failure after the run).

**Lemma 4.2 (survival).** For `τ_R ≤ τ ≤ f(R)` (and `τ` a time of the run): `x_a(τ) = x_a(τ_R)` and
`2h_a(τ) ≤ h_ℓ(τ)` for all `a ∈ K`. In particular every call on `ℓ` at such a time has `K ⊆ S_τ`, `(K, v_R)` is a
witness of current columns there, and `b_R` is fixed.
*Proof.* At `τ_R`, `K ⊆ S_R` gives `2h_a ≤ H_R`; no write before `f(R)` breaks either property. ∎

The **tracked vector** `ξ` after `R`: inside a call on `ℓ` it is the current target; at other moments it is the column
`x_ℓ`. The **tracking range** of `R` consists of all moments from the end of `R`'s phase up to, but excluding, the
write `f(R)`; it includes all operations of the call `f(R)` before its write.

**Lemma 4.3 (monotone deficit).** In the tracking range of `R`, `ξ` is a positive real root with
`h(ξ) ≥ max_K h_a`, so `P_R(ξ) < 2310` and `V_R(ξ) > 0`; and `V_R(ξ)` is nonincreasing.
*Proof.* Tallness: inside a call on `ℓ` (where `K ⊆ S`), `h(ξ) > 31H/32 > H/2 ≥ h_a`; elsewhere `h_ℓ ≥ 2h_a`
(Lemma 4.2). We use the **elementary step**: if `h(u') ≤ h(u)`, `h(u') > 0`, `P(u') ≥ P(u)` and
`4620 − P(u) ≥ 0`, then `V(u') ≤ h(u')(4620 − P(u)) ≤ V(u)`. Write `P = P_R`, `V = V_R`. The steps are:

1. *An operation of a call on `ℓ` keeping the target positive* (firing, fold, fallback, including whole phases):
   `u' = u − Σ_l ΔW_l x_l` with `ΔW ≥ 0` on `S ⊇ K`; (C6) gives `P(u') ≥ P(u) + Σ_K ΔW ≥ P(u)`, heights decrease:
   elementary step. The unflipped write of such a call sets `x_ℓ` to the final target: `ξ` does not change.
2. *A flipping operation of a call on `ℓ`* (`Y ↦ −z`, the call writes `z`): Corollary 2.5 gives `P(Y) ≤ μP(z)`,
   `μ ≥ 1`. If `P(Y) ≤ 0` then `P(z) ≥ P(Y)` (clear if `P(z) ≥ 0`; else `μP(z) ≤ P(z)`), and `h(z) < h(Y)`:
   elementary step. If `P(Y) > 0` then `P(z) ≥ P(Y)/μ > 0` and, by Lemma 2.4, `h(z) < h(Y)/2`:
   `V(z) < 4620h(z) < 2310h(Y) < (4620 − P(Y))h(Y) = V(Y)`.
3. *A write of another slot* `k ≠ ℓ` that does not change `ℓ`: `ξ` is unchanged, and `b_R` is unchanged unless
   `k ∈ K`, which would be the failure.
4. *A close-pair move with `ℓ` the target* `y` (shorter partner `x`, `H/2 < h_x < H`, `(x, y) ∈ {1, 2}`). For
   `a ∈ K`: `h_a ≤ h_ℓ/2 = H/2 < h_x`, so the pair `(x, x_a)` has taller height `< H` and pairs `≤ 0` (F3); thus
   `P(x) ≤ 0`, and `x ∉ K`.
   - Pairing 1: `y' = y − x`, `P(y') = P(y) − P(x) ≥ P(y)`, `h(y') < h(y)`: elementary step.
   - Pairing 2: `t = y − x`, `j = ⌊h_x/h(t)⌋ ≥ 1`, `y' = (j+1)t − x = (j+1)y − (j+2)x`, so
     `P(y') ≥ (j+1)P(y)` and `h(y') ≤ h(t) ≤ h(y)/(j+1)` (as `h(y) = h_x + h(t) ≥ (j+1)h(t)`). If `P(y) ≥ 0`:
     elementary step. If `P(y) < 0`: `V(y') ≤ (h(y)/(j+1))·(j+1)(4620 − P(y)) = V(y)`.
5. *A close-pair move with `ℓ` the shorter slot* `x` (target `y ≠ ℓ`, `h_y > h_ℓ ≥ 2h_a`, so `y ∉ K`).
   Pairing 1 leaves `x` unchanged. Pairing 2: `x' = x − jt = (j+1)x − jy`; by (R4) with `(y, x) = 2`, `μ₂ = 1`,
   `h(x) < h(y)`: `P(y) ≤ P(x)`, so `P(x') ≥ P(x)`; `h(x') < h(x)`: elementary step.

All "before" vectors in these steps are in the tracking range, hence tall with `4620 − P > 0`. ∎

**Lemma 4.4 (payment).** Let `R` be a reset on slot `ℓ` with charge label `j`. Let `𝓡` be a set of resets
`R' ≠ R` on `ℓ` that lie in the tracking range of `R` (their phase starts after `R`'s phase ends and ends before
the write `f(R)`) and have `j_{R'} = j`. Then `Σ_{R'∈𝓡} u_{R'} < V_R(Y_R) ≤ 9240 u_R`.
*Proof.* For `R' ∈ 𝓡` its call has `K_R ⊆ S` (Lemma 4.2), so (C6) for the witness `(K_R, v_R)` and the phase
subtraction `T'` gives `P(end) − P(start) ≥ Σ_{K_R} T'_a ≥ T'_j`, and
`V(start) − V(end) = (h_s − h_e)(4620 − P_s) + h_e(P_e − P_s) ≥ h(Y_{R'}) T'_j = u_{R'}`. Between these phases `V`
does not increase (Lemma 4.3) and it stays positive. Summing, `Σ u_{R'} < V_R(Y_R)`; Lemma 3.1. ∎

## 5. Groups by reference time (time = outer writes)

**Definition 5.1.** For a slot `ℓ`, `𝓛_ℓ` is the set of times `τ` of calls on `ℓ` containing at least one reset
(*listed calls*). For a reset `R` on `ℓ`, its **reference time** is `ref(R) = max{τ ∈ 𝓛_ℓ : τ ≤ f(R)}` (well
defined: `τ_R ∈ 𝓛_ℓ`, `τ_R ≤ f(R)`). The **group** `G = (ℓ, t)` is the set of resets `R` on `ℓ` with `ref(R) = t`;
`t_G = t` and `s_G = min_{R∈G} τ_R`, so `s_G ≤ t_G` are both listed. A group is the *last* on `ℓ` if `t_G = max 𝓛_ℓ`.

**Lemma 5.2 (a group lies in the tracking ranges of its members).** If `R₁, R₂ ∈ G` and `R₁` precedes `R₂`, then
`R₂` lies in the tracking range of `R₁`.
*Proof.* `τ_{R₂} ≤ t_G ≤ f(R₁)`. If `τ_{R₂} < f(R₁)`, the whole call `τ_{R₂}` precedes the write `f(R₁)`; if
`τ_{R₂} = f(R₁)`, `R₂` is an operation of the call `f(R₁)` before its write, which the range includes. ∎

**Lemma 5.3.** The number of groups is `g ≤ #calls ≤ N_it ≤ 45n²Z` (distinct groups have distinct `(ℓ, t)`, `t` a
call on `ℓ`).

**Lemma 5.4 (anchors; overlap).** For each `R` choose an **anchor** `a_R ∈ K_R`: a failing member of `f(R)` if
`f(R) < ∞`, any member otherwise. For each slot `ℓ` and time `τ`, at most `n − 1` groups `G` on `ℓ` have
`s_G ≤ τ < t_G`. (Lean `LinN.Resets.overlap_le` has this shape.)
*Proof.* Let `G₁, G₂` on `ℓ` with `t₁ < t₂` both satisfy it, and `R_i` the first reset of `G_i`. As `t₂ ∈ 𝓛_ℓ`,
`t₂ > t₁ = ref(R₁)` forces `f(R₁) < t₂`, in particular `f(R₁) < ∞`; and `f(R₁) ≥ t₁ > τ ≥ s_{G₂} = τ_{R₂}`. If
`a_{R₁} = a_{R₂} = a`, then `a ∈ K_{R₂}` and the write `f(R₁) ≥ τ_{R₂}` changes `x_a` or leaves `h_ℓ < 2h_a`, so it
is a failure for `R₂`: `f(R₂) ≤ f(R₁) < t₂ = ref(R₂) ≤ f(R₂)`, a contradiction. So these groups have pairwise
distinct anchors of their first resets, all in `S`-sets, hence `≠ ℓ`. ∎

**Definition 5.5.** `A(τ) = Σ_k log₂ h_k(τ)` (nonincreasing, `0 ≤ A ≤ n log₂ H₀ < nZ`). For a group `G = (ℓ, t)`:
`D_G = log₂(h_ℓ(s_G)/h_ℓ(t)) ≥ 0`. If `G` is not last on `ℓ`, let `u_G = min{τ ∈ 𝓛_ℓ : τ > t}`,
`λ_G = A(t) − A(u_G) ≥ 0` and `M_G = 2^{D_G + 1 + 2λ_G}`; for the last group on `ℓ`, `M_G = H₀`.

**Lemma 5.6 (anchor ratio).** For `R ∈ G` with anchor `a`: the column of `a` is constant on `[τ_R, f(R)]`, and
`h_ℓ(s_G) ≤ M_G·h_a`.
*Proof.* Constancy is Lemma 4.2. For the last group, `h_ℓ(s_G) ≤ H₀ ≤ H₀h_a`. Otherwise `t ≤ f(R) < u_G` (if
`f(R) ≥ u_G` then `ref(R) ≥ u_G`), and `a` fails at the write `φ = f(R)`; `h_a(t) = h_a`.
- *`a` unchanged, `h_ℓ(φ+1) < 2h_a`:* `log₂(h_ℓ(t)/h_a) < 1 + log₂(h_ℓ(t)/h_ℓ(φ+1)) ≤ 1 + A(t) − A(φ+1)
  ≤ 1 + λ_G` (all heights nonincreasing, `φ + 1 ≤ u_G`).
- *`a` changed by write `φ`:* apply the causal chain lemma `LinN.causal_chain_N` on the window `[t, φ+1]` with
  `S* = {k : h_k(t) < h_ℓ(t)}`, `H = h_ℓ(t)`. At time `t` the iteration is a call on `ℓ` with least taller height
  `h_ℓ(t)`, so `S*` is pairwise nonpositive (F3); slots outside `S*` have height `≥ H`; `a ∈ S*` since
  `2h_a(t) ≤ h_ℓ(t)`; `a` changes in the window. Result: `log₂(h_ℓ(t)/h_a) ≤ 1 + 2(A(t) − A(φ+1)) ≤ 1 + 2λ_G`.
  The hypotheses `CausalHypN` hold with time = outer writes, `Pos` = positive pairing and `Comp τ` = "write `τ` is
  a pair division": heights are positive and nonincreasing (F2); a call on `y` changes only `y`, and `y` pairs
  positively with some `j ∈ S`, `h_j ≤ H/2`; pairing 1 changes only `y`, partner `x`, `h_x < h_y`; a pair division
  changes `x` and `y`, with partners `x` for `y` (`h_x < h_y`) and `y` for `x` (`h_y < 2h_x`, a `Comp` step), and
  its new heights satisfy `h_x' + h_y' = h(t)`, so `4h_x'h_y' ≤ h(t)² < h_x h_y` (`h(t) < h_x < h_y`), which is
  `comp_drop`.
In both cases `h_ℓ(s_G)/h_a = 2^{D_G}·h_ℓ(t)/h_a ≤ 2^{D_G+1+2λ_G} = M_G`. ∎

**Lemma 5.7 (sums).** `Σ_G D_G < n²Z`, `Σ_{G not last} λ_G < n²Z`, `Σ_G log₂ M_G < g + 3n²Z + nZ`.
*Proof.* `D_G = Σ_{s_G≤τ<t_G} log₂(h_ℓ(τ)/h_ℓ(τ+1))`; by Lemma 5.4 each `τ` is counted for at most `n − 1` groups
on `ℓ`, so `Σ_{G on ℓ} D_G ≤ (n − 1) log₂ H₀`, and over the `n` slots `< n²Z` (`LinN.Resets.sum_dG`). For fixed `ℓ`
the windows `[t_G, u_G)` of the non-last groups are disjoint, so `Σ_{G on ℓ} λ_G ≤ A(0) − A(end) < nZ`
(`LinN.Resets.sum_lamG`); over the slots `< n²Z`. Finally
`Σ log₂ M_G ≤ Σ_{not last}(D_G + 1 + 2λ_G) + n log₂ H₀ < n²Z + g + 2n²Z + nZ`. ∎

## 6. Segments and aggregate propagation

A **slot drop** is a pair `(τ, k)` such that write `τ` changes `x_k` and `32h_k(τ+1) ≤ 31h_k(τ)`. Each slot drop
lowers `bin22(h_k) ≥ 0` (`bin22_lt`), so there are at most `Σ_k bin22(h_k(0)) < 22nZ` slot drops (a pair division
counts for both of its slots, cf. (F4)).

**Definition 6.1.** List the resets of a group `G = (ℓ, t)` chronologically. Cut the list between consecutive members
`R, R'` whenever some write `τ` with `τ_R ≤ τ < τ_{R'}` is a slot drop of `ℓ`. The maximal uncut runs are the
**segments** of `G`. (Resets of one call are never separated; all resets of a dropping call precede the cut.)

**Lemma 6.2.** There are at most `g + (n−1)·22nZ ≤ 67n²Z` segments.
*Proof.* The windows `[τ_R, τ_{R'})` of consecutive members are disjoint and lie in `[s_G, t_G)`, so the cuts of `G`
inject into slot drops `(τ, ℓ)` with `s_G ≤ τ < t_G`. By Lemma 5.4 each slot drop of `ℓ` serves at most `n − 1`
groups on `ℓ`. So the cuts number `< (n − 1)·22nZ`, and the segments `≤ g + 22n²Z ≤ 67n²Z` (Lemma 5.3).
(`LinN.Resets.sum_segs` has this shape.) ∎

**Lemma 6.3 (only nonnegative subtractions).** Let `R_1, …, R_m` be a segment. Between the start of the phase of
`R_1` and the end of the phase of `R_m`, the tracked vector `ξ` of `ℓ` changes only by subtracting `c·x_k(τ)` with
`c ≥ 0` and `k ∈ S_τ`, where `τ` is the call on `ℓ` performing the subtraction.
*Proof.* Every write `τ ∈ [τ_{R_1}, τ_{R_m})` lies in a window of consecutive members, so it is not a slot drop of
`ℓ`; by (F4) a write that changes `x_ℓ` there is an exhausted unflipped call on `ℓ`, whose operations are
nonnegative subtractions and whose write is its final target. Inside the call `τ_{R_m}` the operations up to the end
of `R_m` are nonnegative subtractions (a flip would end that call before `R_m`). ∎

**Definition 6.4.** For `1 ≤ a ≤ b ≤ m` and a label `i`, `Coef_i[a, b]` is the total coefficient subtracted at
label `i` from `ξ` between the start of the phase of `R_a` and the end of the phase of `R_b` (all intervening
operations included, of every call on `ℓ`). It is monotone in the window. Put `M = M_G`, and for `0 ≤ d ≤ 9`,
`a ≤ m − d`: label `i` **qualifies at `a` at depth `d`** if `i ∈ K_{R_a}` and `Coef_i[a, m − d] ≤ 5^d M`.

**Lemma 6.5 (depth 0).** The anchor `α` of `R_a` qualifies at `a` at depth 0.
*Proof.* The window lies in `[τ_{R_a}, t_G] ⊆ [τ_{R_a}, f(R_a)]`, where `x_α` is constant (Lemma 4.2). All
subtracted terms have nonnegative height (Lemma 6.3) and `ξ` stays positive, so
`Coef_α[a, m]·h_α < H_{R_a} ≤ h_ℓ(s_G) ≤ M h_α` (Lemma 5.6). ∎

**Lemma 6.6 (propagation).** Let `i` qualify at `a` at depth `d ≤ 8`, and let `a < b ≤ m − d − 1` with `i, j`
adjacent in the connected witness `K_{R_b}`. Then `j` qualifies at `b` at depth `d + 1`.
*Proof.* Let `C = 5^d M` and `p_i = (ξ, x_i)`; `x_i` is constant on `[τ_{R_a}, t_G]` and `i ∈ S` for every call on
`ℓ` there (Lemma 4.2). At the end of `R_a`, `p_i > −2T^{R_a}_i ≥ −2C` (C2; `T^{R_a}_i ≤ Coef_i[a, m−d] ≤ C`). At the
start of `R_{m−d}` (which follows the end of `R_a` as `a < m − d`), `p_i ≤ T^{R_{m−d}}_i ≤ C` (C3). In between, each
subtraction `c·x_k(τ)` (Lemma 6.3) changes `p_i` by `−c(x_k, x_i)`: this is `−2c` for `k = i`, `≥ 0` for `k ≠ i`
(`S_τ` is obtuse), and `≥ c` for `k = j` from the start of `R_b` on (`x_j` is constant from `τ_{R_b}` to `t_G`, and
`(x_j, x_i) ≤ −1` is an edge of `K_{R_b}`). The subtractions at `j` counted by `Coef_j[b, m−d−1]` lie in this
interval, and the total at `i` there is `≤ Coef_i[a, m−d] ≤ C`. Hence
`3C > p_i(start R_{m−d}) − p_i(end R_a) ≥ −2C + Coef_j[b, m−d−1]`, i.e. `Coef_j[b, m−(d+1)] < 5^{d+1}M`. ∎

**Lemma 6.7 (bounded charges).** Call `R_b` **marked** if it is the first reset of the segment at which some pair
(label, depth) qualifies. If `b ≤ m − 9` and `R_b` is unmarked, then `T^{R_b}_k ≤ 5^9 M` for all `k ∈ K_{R_b}`, so
`u_{R_b} < 5^9 M_G·h_ℓ(s_G)`.
*Proof.* Let `α` be the anchor of `R_b` and `δ(k)` the distance from `α` in the connected graph `K_{R_b}`
(`δ ≤ 9`). By induction on `δ`, `k` qualifies at `b` at depth `δ(k)`: `δ = 0` is Lemma 6.5; if `k` is adjacent to
`k'` with `δ(k') = δ(k) − 1 ≤ 8` qualifying at `b` at depth `δ(k')`, the first reset `a` at which `(k', δ(k'))`
qualifies has `a < b` (`R_b` is unmarked), and Lemma 6.6 (`b ≤ m − 9 ≤ m − δ(k') − 1`) gives the claim. Then
`T^{R_b}_k ≤ Coef_k[b, m − δ(k)] ≤ 5^9 M`, and `u_{R_b} = h(Y_{R_b}) T^{R_b}_{j} < H_{R_b}·5^9 M ≤ h_ℓ(s_G)·5^9 M`. ∎

**Lemma 6.8 (exceptional resets).** Each segment has at most `10(n−1) + 9 ≤ 10n − 1` resets that are marked or among
its last nine; in total fewer than `(10n − 1)·67n²Z ≤ 670n³Z`.
*Proof.* Each pair (label `≠ ℓ`, depth `0..9`) marks at most one reset; Lemma 6.2. ∎

## 7. Total

Call the other resets **regular**. For a regular `R` in `G = (ℓ, t)`:
`(31/32) h_ℓ(t) ≤ (31/32) H_R < h(Y_R) ≤ u_R < 5^9 M_G h_ℓ(s_G)` (`τ_R ≤ t`, heights nonincreasing; Lemma 6.7).
So its **scale** `k(R) = ⌊log₂ u_R⌋` takes at most `log₂(5^9·(32/31)) + log₂ M_G + D_G + 2 < 23 + log₂ M_G + D_G`
values in `G` (`log₂(5^9·32/31) < 20.95`).

**Lemma 7.1.** For fixed `G`, charge label `j` and scale `k`, at most `18480` regular resets of `G` have
`j_R = j` and `k(R) = k`.
*Proof.* Let `R₁` be the first. Every other one, `R'`, follows `R₁` in `G`, so lies in its tracking range
(Lemma 5.2), and `j_{R'} = j`. By Lemma 4.4, `#others·2^k ≤ Σ u_{R'} < 9240 u_{R₁} < 9240·2^{k+1}`, so
`#others ≤ 18479`. ∎

**Proof of Theorem LPB.** Charge labels are `≠ ℓ`, so by Lemmas 7.1, 5.7, 5.3:
`#regular ≤ 18480(n − 1) Σ_G (23 + log₂ M_G + D_G) < 18480 n (23g + g + 3n²Z + nZ + n²Z)
≤ 18480 n (24·45 + 5) n²Z = 18480·1085 n³Z = 20 050 800 n³Z`.
With Lemma 6.8, `#resets < 20 051 470 n³Z`, and `#calls ≤ 45n²Z` (F5). Hence
`Φ = #calls + #resets ≤ 20 051 515 n³Z < 33 554 432 n³Z = 2²⁵ n³Z`. For a run cut short by fuel, all of the above
applies to the performed prefix (failures after its end are fictitious). ∎

## 8. Remarks

- **Where validity enters.** Only through (F1), (R1)–(R4), the absence of rejections, and the endpoint lemma (whose
  contradiction uses `h(z) > 0` for the positive root `z`). On arbitrary trials the global counter of Corollary LPB-L
  replaces this proof; PHASE-PROOF §9 still bounds each call by `O(nZ)` phases without validity.
- **Constants.** The bottleneck is `18480 · 1085`: `9240·2` from Lemma 3.1 and dyadic scales; `1085 = 24·45 + 5`
  from the outer-write count `45n²Z` (`22n(n+1)Z + n`). Nothing here was optimized.
- **No hypotheses beyond the setting.** Every step is proved here or is a formalized Lean fact (§1 list); the only
  classification input is `d ≤ 6` (`AffClass.affB_bound`) and the pattern lemma (`UGPattern.pattern_lemma`).

## 9. Lean plan (Phase 2; not started)

**Phase count (new definitions, `SimpleDesc/PhaseLinCount.lean`).** Counters mirroring the existing recursions, so
that nothing in `PhaseRule.lean` changes:
- `Ctx.callCnt F : ℕ → Vec n → ℕ`: `0` at fuel `0`; otherwise `1 + callCnt F k W'` if `c.phase F W = .reset W' _`,
  else `1`. (Exactly the evaluations of `Ctx.phase` made by `callLoop F k W`.)
- `stepCnt F E h` (= `c.callCnt F F.phases 0` in the call branch of `stepPh`, else `0`), `loopCnt F fuel E h`
  (sum along `loopPh`), `descendPhCnt F U h₀ fuel` (after the sign normalization of `descendPh`).
- Headline: `descendPh_phases_le : Valid U h₀ P → (∀ i, U i i = 1) → (∀ j, |h₀ j| < 2^Z) → 1 ≤ Z →
  descendPhCnt F U h₀ fuel ≤ 2^25 * n^3 * Z` (all `F`, `fuel`).
- Limit variant `descendPhL F U h₀ fuel N`: thread a global budget through `callLoop`/`loopPh`, `.rejected` when a
  phase is requested with budget `0`. Lemmas: `descendPhL_cnt_le` (every input: evaluations `≤ N`, by construction)
  and `descendPhL_eq` (`descendPhCnt ≤ N → descendPhL … N = descendPh …`, simulation by induction); with the headline,
  on valid inputs `descendPhL … (2^25 n³Z) = descendPh …`.

**Run trace (`PhaseLinTrace.lean`).** A `Run` record of a complete (or fuel-cut) execution: outer states
`(E_τ, h_τ, Mt_τ)` with `FInv`, the step kind, and for each call the list of phases `(W₀, A, W₁)` with `TR` for resets
(from a terminating analogue of `callLoop_trace`) and a strengthened end predicate for flipped calls: the state just
before the flipping operation and its kind (simple firing / fold / fallback). The strengthened end predicate is a new
instance of the generic `ElemT` induction of `PhaseTGen.lean` (choose `Q` to carry the pre-flip state).

**Pieces, in dependency order, with existing Lean to reuse.**
1. `R3/R4` on valid frames: wire `Lin28.pe_bound`, `Lin28.imaginary_direction_wired` through `Valid` exactly as
   `Valid.pair_pos` wires `pair_pos_std` (`Valid.trRoot`, `Valid.height_eq`, `Valid.cartan_eq`).
2. §2 endpoint lemma: sum of squares (finite sums), concavity along a `SimpleGraph.Walk.IsPath` in the support graph
   of `G_J` (`Affine.AffData` gives `Gd = 0`, `AffClass.affB_bound` gives `d ≤ 6`), Cauchy–Schwarz
   (Mathlib `Finset.sum_mul_sq_le_sq_mul_sq`) and the AM–GM step over `ℚ`/`ℝ`; then the
   fold-flip case using `lev_invar`, `EndTot.nonneg`, `legal_root`, `g_bound`, `lemma71_arith`.
3. §§3–4 deficit: `score_step` generalized from whole phases to any nonnegative increment; Lemma 3.1 from `TP.p2`;
   Lemma 4.3 by cases on the step kind (`stepPh` branches, `pdivMat`, `colOp`), Lemma 4.4.
4. §5 groups in outer-write time: `LinN.causal_chain_N` applies as is (`CausalHypN` checked per step kind; the pair
   division gives `comp_drop`). `LinN.GroupsN` (`Resets`, `overlap_le`, `sum_dG`, `sum_lamG`, `sum_segs`) cannot be
   instantiated directly: its `phase_quiet`/bin hypotheses assume a time unit in which the target's bin is constant
   during a phase, which fails inside a call (the target falls by up to `1/32`). Plan: a copy `PhaseLinGroups.lean`
   of the needed `GroupsN` arguments with the failure predicate of Definition 4.1 (`h_ℓ < 2h_a` instead of bins) and
   several resets per outer time (resets indexed by `(τ, φ)`).
5. §6 aggregate propagation: new (`LinN.Certificate.SegHyp` is per firing). Needs only the cumulative call
   subtractions of slot `ℓ` (sums of `W` of calls) and (C2), (C3) (`TP.p2`, `p3_all`).
6. §7 dyadic count: adapt `LinN.Geometric` (scales, `≤ 18480` per scale), then the arithmetic of the total.

**Honest estimate.** About 4 000–6 000 lines of new Lean (`PhaseLin*.lean`), comparable to the whole `Phase*.lean`
development (5 700 lines): count/limit definitions and simulation 300; trace with pre-flip state 700–900; endpoint
lemma 500–700; wiring of (R3)/(R4) 200; deficit and payment 500; groups/anchors/causal wiring 900–1 200; propagation
600; geometric count and totals 400. Riskiest parts: the pre-flip end predicate (re-running the `ElemT` induction),
the path/Cauchy–Schwarz proof of Lemma 2.3, and re-deriving the `GroupsN` overlap/segment sums for the new time model.
Several agent sessions; no new axioms or hypotheses are needed (the statement assumes only `Valid` and
`|h₀| < 2^Z`).

## 10. Exact checks (`lpb_check.py`)

`python3 -I lpb_check.py 12 20261213` (27 s; integers and fractions only; imports `phase_check.py` and
`sdesc_check.py` read-only). All checks pass.

- **Part A, affine blocks** (`Ã₁, Ã₂, Ã₃, Ã₄, Ã₆, D̃₄, D̃₅, D̃₆, D̃₈, Ẽ₆, Ẽ₇, Ẽ₈`): Lemma 2.2 on every simple path;
  Lemma 2.3 by exhaustive enumeration of all `275 453` vectors `t ≥ 0` with `tᵀGt ≤ 6` and some `t_j ≤ 3`
  (all roots `j`): the sum-of-squares identity holds, every `t_i` is at most the closed-form path bound (maximum
  `31.5`), and the largest coordinate that occurs is **30** (so `31` is nearly sharp). On `4 217` random rounded
  folds (relabelled blocks, functionals up to `2⁴⁰`): `Q = 2pᵀt = −2qᵀt`, level preserved, and in the `810` cases
  with `Q ≤ 6` some `q_j ≤ −1` has `t_j ≤ 3` and `t ≤ 31` (largest `7`).
- **Part B, runs** (the rule re-implemented from `PhaseRule.lean` with an event trace; every run agrees with
  `phase_check.phase_descend` in status, frame, heights, numbers of phases, resets and writes; every valid input
  returns its simple system). Families: `valid` (72 runs, `n = 3..8`), `affine` strings (72), `reset` (72, edge
  weights 3–100), `multi` (60; several long alternating roots in different slots, heights huge or comparable, so
  resets also recur across calls), `foldflip` (36; a constructed target whose rounded fold ends negative, all
  affine types, `n ≤ 10`), `sharp` (the rank-3 family of the note, `m ≤ 300`; exactly `⌈m/2⌉` nonempty phases in
  the first call, as claimed there).
  - `Φ = #calls + #resets` always; **max `Φ/(n³Z)` = 0.049** (valid family); max `#resets/(n³Z)` = 0.013 (sharp).
    Totals: 2 811 phase evaluations, 861 resets, 2 093 writes.
  - Lemma 2.4 at all `69` flips (`33` simple firings, `36` folds): `(Y, z) ≥ 2` (smallest `7`; folds `≥ 4 328`),
    `2h(z) < h(Y)`, and the sharper per-kind height bounds. (No fallback flip occurred; on valid frames the
    discriminant forces `a ∈ {3, 4}` there.)
  - Lemmas 3.1, 4.3, 4.4 for all `861` resets, with the witness a non-PSD component of the reset set and its exact
    Perron vector, `V(u) = h(u)(2Σv − P(u))`: tallness before every step, `V` nonincreasing over `28 567` operations
    and `33` close-pair writes of tracking ranges, payments at `13 611` later resets (9 of them in later calls), and
    the total-payment bound.
  - Lemma 5.3–5.6 (`≤ n − 1` overlapping groups per slot and time, anchor ratio exactly), Lemma 6.2, Lemma 6.3 (only
    exhausted unflipped calls change the slot inside a segment), Lemma 6.7 for the `192` regular resets
    (`T ≤ 5⁹M` on the witness), Lemma 7.1 (at most 1 regular reset per group, label and scale here).

The checks exercise the statements, not the global proof: the regular resets come almost only from the sharp family,
and the families are far from the constants (`Φ/(n³Z) ≤ 0.05` against `2²⁵`).
