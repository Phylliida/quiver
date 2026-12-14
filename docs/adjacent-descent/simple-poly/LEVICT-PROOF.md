# LEVICT: complete proof of persistent sorting by local eviction

Agent LEVICT, 2026-12-13. A complete paper proof of the working theorem of
[LOCAL-EVICTION](LOCAL-EVICTION.md) (the user's note): the rule is defined precisely as a variant of the call loop
of PHASE ([PHASE-PROOF](PHASE-PROOF.md) §0.2, Lean `descendPh`), and every claim of the note is proved or
explicitly classified as an implementation-level (RAM-model) statement. The counting argument reuses
[LPB-PROOF](LPB-PROOF.md) (agent LPB2; cited as *LPB x.y*) wherever it applies verbatim and redoes the parts that
depend on the schedule. Exact checks: [`levict_check.py`](levict_check.py) (§10).

**Summary of what differs from the note** (details in §9): the eviction rule is stated for *any* connected
non-PSD `K ∋ x` of size `≤ 10` (the proof extracts the weighted witness itself); uniqueness of finite (PD)
endpoints is proved from `Affine.sorted_unique` by a one-node extension (the note only names "diamonds"); the
service guarantee is proved with an explicit event/admission inequality (`≤ n − 2 + k` events in `k` consecutive
admissions); the delayed certificate is written out with exact windows; the null-vector deficit `V_J` needs its own
positivity and imaginary-direction lemmas (the witness versions do not apply since `G_J d = 0`), proved here; the
large-sort level drop is in fact `L' < L/16`; the incidence constant comes out as `348 b²n³Z` (the note's cutoff
`4096 b²n³Z` is therefore safe); the event constant is `20 053 882 n³Z < 2²⁵n³Z`.

## 0. Statement

### 0.1 Setting

As in PHASE-PROOF §0.1 and LPB §0.1: `U` integral upper unitriangular `n × n` (`n ≥ 1`), `h₀ ∈ ℤⁿ`,
`H₀ = max_j |h₀,j| ≥ 1`, `Z ≥ 1` any integer with `H₀ < 2^Z` (e.g. `Z = ⌊log₂ H₀⌋ + 1`). The state is the Euler
matrix `E` and height row `h`; `A = E + Eᵀ`, `(u, v) = uᵀAv`, `h(v) = h·v`; `e_j` are the unit columns (the current
columns of the ghost frame). A *block* is a set of pairwise obtuse labels; PD/PSD/affine/indefinite as in
PHASE-PROOF §0.1. **Valid** means `SimpleDesc.Valid U h₀ P` (a generating real-root frame of the root system of
`U + Uᵀ` whose simple system `Π` has `h₀ > 0` on it).

### 0.2 The rule LEVICT

**Start and outer iteration:** exactly as PHASE (PHASE-PROOF §0.2): reject a zero height, normalize signs; return if
no two labels pair positively; choose the pair `(x₀, y)` minimizing the taller height `H = h_y`, reject if
`h_{x₀} = h_y`; `S = {j : 2h_j ≤ H}` (`y ∉ S`, `|S| ≤ n − 1`); close-pair move if `(e_y, e_j) ≤ 0` for all `j ∈ S`,
otherwise a **call** on `y`. Only the call differs from PHASE.

**Call.** `S` and `G = G_S` are fixed. The call keeps:
- `U_call ∈ ℤ^S` (accumulated subtraction); the *target* is `Y = e_y − U_call`, with signed height `h(Y)` and
  pairings `p_j = (Y, e_j)`, `j ∈ S`;
- the **resident set** `A ⊆ S` and, for `i ∈ A`, its **residence total** `W_i` (the subtraction at `i` since its
  last admission);
- an **admission counter** `k` (admissions so far in this call) and a **snapshot** `Σ ⊆ S`.

A *firing* at `i ∈ S` with amount `a` does `U_call,i += a` (so `p ← p − aGe_i`, `h(Y) ← h(Y) − ah_i`) and, if
`i ∈ A`, `W_i += a`; a *positive firing* has `a = p_i > 0`. The **height check** is PHASE's: if `h(Y) = 0` reject; if
`h(Y) < 0`, reject when `2|h(Y)| > H`, else set `ε = −1` and end the call (*flip*); if `0 < 32h(Y) ≤ 31H` end the
call (`ε = 1`, *stop*); otherwise continue. When the call ends, column `y` is written as `ε(e_y − U_call)` (one frame
write). Initially `U_call = 0`, `A = ∅`, `k = 0`. The call repeats the following **selection step** (the moments at
the start of a selection step are the *selection times*):

1. **Exhaustion.** If `p_j ≤ 0` for all `j ∈ S`, end the call (`ε = 1`, *exhausted*).
2. **Choice of the entrant `x`.** If `k ≡ 0 (mod n)` a new *block* starts: set `Σ = {j ∈ S : p_j > 0}`. If some
   `j ∈ Σ` has not been admitted since the start of the current block, let `x` be such a `j` *(any)* (*service*);
   otherwise let `x` be any label with `p_x > 0` (*fill*; the cost analysis of §8 takes one with the fewest
   resident neighbours).
3. **Pruning.** While `G_{A∪{x}}` is not PSD: choose `K` with `x ∈ K ⊆ A ∪ {x}`, `K` connected in the graph of `G`
   (edges = nonzero off-diagonal entries), `|K| ≤ 10` and `G_K` not PSD *(any; exists by Lemma 3.2)*, and **evict**
   `K ∖ {x}`: `A ← A ∖ K` (the `W_i`, `i ∈ K ∖ {x}`, are discarded). Each such step is one **event**. Pruning changes
   neither `U_call` nor `Y`, `p`, `h`, `E`.
4. **Admission.** `A ← A ∪ {x}`, `W_x = 0`, fire `x` with amount `p_x`, `k ← k + 1`, height check.
5. **Sort of the new component.** Let `J` be the component of `x` in the graph of `G_A`. `G_J` is PSD and connected
   (Lemma 3.1), hence PD or affine.
   - *PD:* while some `i ∈ J` has `p_i > 0`, fire `i` with amount `p_i` *(any `i`)*, height check after each firing.
   - *Affine*, null vector `d`, `L = −dᵀp_J`, `g = h(d)`: if `L > 0`, **fold**: fire the sorted total `t = R*(p_J)`
     (§2; any method that returns it), then one height check. If `L ≤ 0` and some `p_i > 0` on `J`, **fallback**
     exactly as PHASE (`i` such a label *(any)*, `k' = ⌊(h(Y)/2 − h_i)/g⌋`, `β = e_i + k'd`, `a = p_i − k'L`, fire
     `aβ`, height check). If `L ≤ 0` and `p_J ≤ 0`, nothing.
   Then go to 1.

The note's run-time devices (bulk PD evaluation with one replay, coordinate sorts, lazy exterior pairings, degree
buckets) are *implementations* of steps 2–5 and do not change the semantics; they are specified and proved in
§§2, 6, 8. The *(any)* places are arbitrary in all statements except the cost bound (§8), which fixes them.

### 0.3 Theorem

**Theorem LEVICT.** For every input `(U, h₀)` and all choices at the *(any)* places:

1. **(Termination, soundness, outer count.)** LEVICT terminates; it makes at most `N_it = 22n(n+1)Z + n ≤ 45n²Z`
   frame writes; a returned `(E, h)` has `h > 0`, `A` obtuse with diagonal 2, `E = M_totᵀUM_tot`, `h = h₀M_tot`,
   `M_tot ∈ GL_n(ℤ)`, and the columns of `M_tot` and the unit vectors generate the same reflection group, each family
   consisting of real roots of the other (as PHASE-PROOF §0.3 item 2).
2. **(Valid inputs.)** If `(U, h₀)` is valid, LEVICT never rejects and returns `Π` up to order.
3. **(Counts on valid inputs.)** The number of events is `≤ 20 053 882 n³Z < 2²⁵n³Z`, and the number of admissions
   is `≤ (n − 1)·N_it + 9·#events < 2²⁸n³Z`.
4. **(Coordinate sorts.)** For a connected block `J` of type `A_m`, `D_m`, `Ã_{m−1}` or `D̃_{m−1}` and a functional
   `p` (of level `−L < 0` in the affine case), the coordinate procedures of §6 return the sorted total `R*(p)` and the
   final functional `p − G_J R*(p)`, i.e. exactly the endpoint of every positive sort.
5. **(Operations; RAM model, stated separately.)** With the implementation of §8, LEVICT uses `O(n⁴Z)` exact
   arithmetic operations on valid inputs, on integers and rationals of polynomial bit length. With the two cutoffs
   of §8.3 (`2²⁵n³Z` events, `4096·b²n³Z` committed continuing-large-sort size, `b = ⌈log₂(2n)⌉`), it uses
   `O(n⁴Z)` operations on **every** input, and on valid inputs the cutoffs never fire (the run is unchanged).

**Status.** Items 1–4 and the mathematical content of item 5 (the event/admission counts, the large-sort lemma, the
incidence bound `Σ|J| < 348b²n³Z` over continuing large sorts, the small-sort bucket bound, the bounded-degree and
witness-size facts) are proved here completely, using only formalized Lean facts, results proved in PHASE-PROOF /
LPB-PROOF, and the formalized affine classification `AffClass.affB_classify` (used only in §6/§8, never for
correctness or counts). The
data-structure bookkeeping of item 5 (lists with handles, buckets, unit-cost arithmetic, bit lengths as PHASE-PROOF
§11) is argued at the usual algorithm-analysis level and is not a candidate for formalization (§8).

## 1. Facts used

**From PHASE-PROOF** (proved there; Lean names where formalized): Lemma 1.1 (the labels of height `< H` are pairwise
obtuse; `S` is a block, `y ∉ S`); §2 growth vector: Lemma 2.1 (sum-of-squares certificate), Lemma 2.4 (a connected PD
block has a least dominant vector `θ ≥ 1` with `θᵀG θ = 2`, and the one-node extension by `θ` is affine),
Corollary 2.5 (the clear-at-7 test, also when started from `b = 1` on a whole connected set), Lemma 2.6 (five
distinct neighbours ⇒ not PSD); §3: `d ≤ 6` and a mark-1 node (`AffClass.affB_bound`, `AffClass.affB_classify`),
proper subsets of an affine block are PD (`Affine.AffData.proper`), Lemma 3.1 (`e_i + kd` are norm-2 positive
vectors and `s_{e_i+kd} ∈ W(J)`; sign coherence), Lemma 3.2 (`N(q)` finite at negative level, positive firings remove
one element, `Affine.Nset_fire_ncard`; uniqueness `Affine.sorted_unique`); Theorem 4.1 (the rounded fold returns
`R*(p)`); Lemma 7.1 (signed height inequality) and the valid-frame facts quoted in §7 there.

**From LPB-PROOF:** (F1)–(F5), (R1)–(R4), the tallness consequence (§1), Lemma 2.4 / Corollary 2.5 (signed
endpoint), Lemmas 4.2–4.3 (survival, monotone deficit), Definitions/Lemmas 5.1–5.7 (groups, anchors, overlap,
anchor ratio via `LinN.causal_chain_N`, sums), 6.1–6.3 (segments, only nonnegative subtractions).

**Lean:** `UGPattern.pattern_lemma` (a non-PSD subset `P` of a symmetric GCM contains `K`, `1 ≤ |K| ≤ 10`, with a
`Witness A K v 231`: `1 ≤ v ≤ 231`, `Σ_{i∈K} v_i G_{il} ≤ −1` for `l ∈ K`), `LinN.play_length_sq` (positive plays on
a PD GCM have `≤ 4m²` firings), `Affine.sorted_unique`.

**What those proofs use about a call.** Inspecting PHASE-PROOF §§1, 5.3, 6–8 and LPB §§2, 4–6, the only properties
of the inner call loop that they use are:

- (CA1) every operation of a call fires a vector `ΔU ≥ 0` supported on `S`: a positive firing at one label, a fold
  `R*(p_J) ≥ 0` on a block `J ⊆ S`, or a fallback `aβ` (`a ≥ 1`, `β ≥ 0` on `J`);
- (CA2) every operation acts on `Y` by an element of `W(S)` (a simple reflection, the fold's word, `s_β`);
- (CA3) at every affine operation on `J`, every `j ∈ J` has already been fired in this call, and the preceding
  height check passed (`32h(Y) > 31H`);
- (CA4) a call ends exhausted (`p ≤ 0` on `S`) or right after a failed height check; its first operation is a
  positive firing (it exists since `y` pairs positively with some `j ∈ S`);
- (CA5) height checks follow every simple firing and every completed affine operation.

LEVICT has (CA1)–(CA5): pruning performs no operation; step 4 is a positive firing (`p_x > 0` by the choice of `x`;
Lemma 3.3 for service choices); step 5 consists of positive firings (PD), `R*(p_J)` (Theorem 4.1 of PHASE-PROOF, or
§6 below) or PHASE's fallback; every `j ∈ J ⊆ A` was fired at its admission (CA3); step 1 is exhaustion. So
PHASE-PROOF Lemma 1.2, Lemma 5.4, §6, Lemmas 7.1–7.2, §8 and LPB Lemma 2.4, Corollary 2.5, Lemma 4.3 apply to LEVICT
**verbatim**; this is used below without repeating the proofs.

## 2. Sorts: uniqueness, invariance, bulk evaluation

Let `J` be a connected PSD block (`G = G_J`, `m = |J|`), `q ∈ ℤ^J`. A *firing* at `i` maps `q ↦ q − q_iGe_i` and adds
`q_ie_i` to the fired total; it is *positive* if `q_i > 0`. A *sort* of `q` is a positive play ending with `q ≤ 0`.
For a word `E` (a sequence of firings of any sign) write `R(E, q)` for its fired total; the final functional is
`q − G R(E, q)` and totals compose (PHASE-PROOF §4.1).

**Lemma 2.1 (finite endpoints are unique).** Let `J` be PD. Every positive play has at most `4m²` firings; sorts
exist; any two sorts of `q` have the same fired total `R*(q) ≥ 0` and the same final functional.
*Proof.* Length: `LinN.play_length_sq`; so a maximal positive play is a sort. Uniqueness: let `θ` be the least
dominant vector of `J` and `Ĵ = J ∪ {o}` the extension of PHASE-PROOF Lemma 2.4 (`Ĝ_oo = 2`,
`Ĝ_lo = Ĝ_ol = −(Gθ)_l ≤ 0`); it is an affine block with null vector `δ̂ = (θ, 1)` (`AffData`: GCM, PSD and
proper by PHASE-PROOF Lemma 2.1, positive null vector). Let `w, w'` be sorts of `q` with totals `R, R'`, and put
`q̂ = (q, c)`, `c = min(Ĝ_{o·}R, Ĝ_{o·}R', −θᵀq − 1)`. Firing at `l ∈ J` changes the `J`-coordinates of `q̂` exactly as
it changes `q`, so `w` is a positive play of `q̂` on `Ĝ`; its final `o`-coordinate is `c − Ĝ_{o·}R ≤ 0`; so `w` (and
likewise `w'`) is a sort of `q̂`. The level is `δ̂ᵀq̂ = θᵀq + c ≤ −1 < 0` and `N(q̂)` is finite (PHASE-PROOF Lemma
3.2(a)). `Affine.sorted_unique` gives equal extended actions, in particular `R = R'` and equal final functionals. ∎

For affine `J` and `q` of level `−L = dᵀq < 0`, PHASE-PROOF Lemma 3.2 gives the same statement with `R*(q)` (sorts
exist, have length `|N(q)|`, unique total). In both cases call `R*(q)` the **sorted total**; `R*(q) = 0` iff `q ≤ 0`.

**Lemma 2.2 (endpoint invariance).** In both cases (PD; affine at negative level), for every word `E` in the
firings of `J`: `R*(q) = R(E, q) + R*(q − G R(E, q))`. In particular, **if a word takes `q` to a functional `≤ 0`,
its fired total is `R*(q)` and its final functional is the final functional of every sort.**
*Proof.* PHASE-PROOF §4.2 verbatim (it uses only existence and uniqueness of sorts, now available in the PD case by
Lemma 2.1; firings preserve the level). For the second sentence, `R*(q') = 0` when `q' ≤ 0`. ∎

**Lemma 2.3 (PD step by bulk evaluation with one replay).** Step 5 on a PD component may be implemented as follows
without changing the run: compute `t = R*(p_J)` by any method; if `32(h(Y) − Σ_J t_jh_j) > 31H`, fire `t` at once
(no check fails); otherwise run positive firings with height checks from the pre-sort state (*replay*); the call
then ends during the replay.
*Proof.* Every positive play from `p_J` is a prefix of a sort (Lemma 2.1: maximal plays are sorts), each firing
lowers `h(Y)` strictly (amount `≥ 1`, `h_j ≥ 1`), and every sort ends with total `t` (Lemma 2.1). If the endpoint
passes the check, every intermediate height is larger and passes too, so for every order the rule fires exactly
`t`. Otherwise the rule's own positive play (the replay) cannot reach the endpoint without failing a check first, so
it ends the call; the replay *is* the rule. ∎

So after step 5 either the call has ended or the component has been sorted by its sorted total: **`p_J ≤ 0`** and
the fired vector is `R*(p_J)` (PD by Lemma 2.3, fold by Theorem 4.1, `L ≤ 0` with `p_J ≤ 0`: nothing to do).
Moreover the affine fold is checked only at its endpoint, exactly as in PHASE.

## 3. Inside a call

Fix a call (`y`, `H`, `S`, `G`). No validity is used in this section.

**Lemma 3.1 (invariants).** At every selection time:
- (I1) `G_A` is PSD; (I2) `p_i ≤ 0` for `i ∈ A`;
- (I3) for `i ∈ A`: `W_i ≥ 1` and `p_i ≥ 1 − 2W_i > −2W_i`;
- (I4) every firing so far fired a vector `ΔU ≥ 0`, and every positive coefficient at a label `i` was fired while
  `i ∈ A` (counting `x` as resident from its insertion, which precedes its firing).
Also, in step 5, `J` is connected and `G_J` is PSD.
*Proof.* Induction over the steps; initially `A = ∅`. Pruning ends with `G_{A∪{x}}` PSD and deletes labels from `A`
without changing `p`; principal submatrices of PSD matrices are PSD, so (I1)–(I3) persist. After the insertion
`A' = A ∪ {x}` is PSD and its component `J ∋ x` is connected and PSD. The firing of `x` and step 5 fire `ΔU ≥ 0`
(CA1) supported on `J ⊆ A'`, so (I4). Residents outside `J` are not adjacent to `J`, so their pairings do not
change. Step 5 either ends the call or leaves `p_J ≤ 0` (end of §2; the fallback always ends the call by
PHASE-PROOF Lemma 5.4, whose hypotheses are (CA3)). For (I3): at its admission `i` had `p_i^- ≥ 1` (fill: by choice;
service: Lemma 3.3), so its firing has amount `≥ 1` and `W_i ≥ 1`. Every later operation changes `p_i` by
`−2ΔU_i + Σ_{l≠i} w_{il}ΔU_l ≥ −2ΔU_i` (`w = −G ≥ 0` off the diagonal), and by (I4) `ΔU_i` is added to `W_i`. So
`p_i ≥ p_i^- − 2W_i`. ∎

**Lemma 3.2 (witnesses).** Suppose at step 3 that `G_{A∪{x}}` is not PSD (with `G_A` PSD).
(a) A set `K` as required in step 3 exists.
(b) For every such `K` there is a **connected witness** `(K', v)`: `x ∈ K' ⊆ K`, `K'` connected, `|K'| ≤ 10`,
`v ∈ ℤ^{K'}`, `1 ≤ v ≤ 231`, `Σ_{i∈K'} v_iG_{il} ≤ −1` for all `l ∈ K'`; and `K' ∖ {x} ≠ ∅`.
(c) If `x` has five distinct neighbours `l₁, …, l₅ ∈ A`, then `K = {x, l₁, …, l₅}` with `v_x = 9`, `v_{l_k} = 4` is
a connected witness.
(d) An inclusion-minimal non-PSD subset of `A ∪ {x}` is connected, contains `x`, has at most 10 elements, and carries
a witness on all of it. One pass of "drop a vertex if the rest stays non-PSD" over any non-PSD set produces one.
*Proof.* A witness set is not PSD: `vᵀG_Kv = Σ_l v_l(Σ_i v_iG_{il}) ≤ −Σ v < 0`. (b) `UGPattern.pattern_lemma`
applied to `P = K` gives a witness `(K'', v)`, `K'' ⊆ K`, `|K''| ≤ 10`; `K''` is not PSD while `A` is PSD, so
`x ∈ K''`. The component `K'` of `K''` containing `x` with `v|_{K'}` is again a witness (LPB (C5): `G_{il} = 0` for
`i ∈ K'' ∖ K'`, `l ∈ K'`). As `K'` is not PSD and `G_{xx} = 2 > 0`, `|K'| ≥ 2`. (a) Apply the same to
`P = A ∪ {x}`; the component `K'` is a valid `K`. (c) `(G_Kv)_x ≤ 18 − 4·5 = −2` and
`(G_Kv)_{l_k} ≤ 8 − 9 = −1` (all other terms `≤ 0`). (d) A disconnected set has a block-diagonal Gram matrix, and if
it is not PSD some block is not; so a minimal one is connected; it is not inside `A`, so it contains `x`; the
witness `K'' ⊆ K` from the pattern lemma is non-PSD, so `K'' = K` by minimality. The one-pass claim: if dropping
`u` from an intermediate set `P₁` gave a PSD set, then for the final `P₂ ⊆ P₁`, `P₂ ∖ {u} ⊆ P₁ ∖ {u}` is PSD. ∎

For the proof we fix, at every event `r`, a connected witness `(K_r, v_r)` inside the evicted set plus `x` (Lemma
3.2(b)). Its **old members** `K_r ∖ {x_r}` are residents at the event and are evicted by it; the **incoming**
member `x_r` has not yet fired in this admission. Distinct events of one admission have disjoint old members.

**Lemma 3.3 (snapshot service).** Let a block start at selection time `s` with snapshot `Σ`. Until a label
`j ∈ Σ` is admitted, `j ∉ A` and `p_j ≥ p_j(s) > 0`. Hence a service choice has `p_x > 0`; the call cannot end
exhausted while a member of `Σ` is unserved; and unless the call ends after a failed height check, the first
`|Σ| ≤ n − 1` admissions of the block are exactly the admissions of the members of `Σ`, each fired with amount
`≥ p_j(s)`.
*Proof.* At `s`, (I2) gives `Σ ∩ A = ∅`. While `j ∉ A`, nothing is fired at `j` (I4), so `p_j` changes by
`Σ_{l≠j} w_{jl}ΔU_l ≥ 0`. Service choices take precedence in the block, `|Σ| ≤ |S| ≤ n − 1 < n`. ∎

**Lemma 3.4 (service guarantee).** If `p_i > 0` at a selection time `s` (in particular at an event, whose state is
that of the selection time of its admission), then `i` is admitted, and fired with amount `≥ p_i(s)`, in one of the
`2n` admissions beginning with the one started at `s`, unless the call ends earlier after a failed height check.
*Proof.* Until it is admitted, `i ∉ A` and `p_i ≥ p_i(s) > 0` (as in Lemma 3.3), so the call does not end exhausted.
If `i` is not admitted in the remaining admissions of the current block (at most `n`, counting the one started at
`s`), it is positive at the next block start, hence in that snapshot, and it is admitted among the first `n − 1`
admissions of that block (Lemma 3.3). ∎

**Lemma 3.5 (events versus admissions).** Every event evicts between 1 and 9 residents. Any `k ≥ 1` consecutive
admissions of one call contain at most `n − 2 + k` events; in particular `2n` consecutive admissions contain fewer
than `3n` events. A call with `E_c` events has at most `(n − 1) + 9E_c` admissions.
*Proof.* `|K ∖ {x}| ≤ 9`, and `≥ 1` since `K` is non-PSD and `G_{xx} = 2`. At the start of the first of the `k`
admissions `|A| ≤ |S| ≤ n − 1`; up to the last event among them at most `k − 1` insertions occur; every event
removes a resident. Admissions = insertions = final `|A|` + removals `≤ (n − 1) + 9E_c`. ∎

**Lemma 3.6 (calls end).** Every selection step terminates (at most `n − 1` events; step 5 has at most `4m²`
firings or one affine operation), and every admission lowers `h(Y)` by at least 1. As the call ends once
`32h(Y) ≤ 31H`, it has at most `⌊H/32⌋ + 1` admissions; so every call ends. ∎

## 4. Termination, soundness and valid inputs (items 1, 2)

By §1, LEVICT satisfies (CA1)–(CA5), so the following hold verbatim: PHASE-PROOF Lemma 1.2 (every write is a
unimodular column operation preserving the unit diagonal; heights stay positive integers, never increase, and the
target strictly decreases), §6 (soundness: every call applies `±w ∈ W(S)` to `e_y`; close-pair moves are SDESC moves;
`MoveInv.word`, `MoveInv.signs`, `MoveInv.pdiv_string`), Lemma 8.1 (fewer than `22nZ` drops), Lemma 8.2 and Corollary
8.3 (at most `N_it = 22nZ + n(22nZ + 1)` outer iterations; they use only that a non-drop call ended exhausted).
With Lemma 3.6 every call ends, so LEVICT terminates within `N_it` writes and item 1 holds.

For item 2, PHASE-PROOF Lemma 7.2 applies verbatim: zero heights and equal-height pairs are impossible on valid
frames; for a simple firing the flip guard holds by the pair discriminant (`Y ≠ e_i`, `32h(Y) > 31H` before it); for
a fold by Lemma 7.1 and `g < 6H/32` (PHASE-PROOF Lemma 5.4 via (CA3)); for the fallback as there. A returned frame
is an obtuse basis of positive real roots generating `W(Π)`, hence `Π` up to order (PHASE-PROOF §7, Lean
`output_simple`). **Evictions do not change the frame:** they touch only `A` and the bookkeeping, never `U_call`,
`E`, `h` (step 3). ∎

## 5. Counting events (item 3)

Valid input throughout; time, slots, columns `x_k(τ)`, heights `h_k(τ)`, drops and the tracked vector `ξ` are as in
LPB §1, §4 (outer iterations `τ`; moments inside a call are ordered between `τ` and `τ + 1`). The state at an event
is the state of the selection time of its admission (pruning changes nothing but `A`).

### 5.1 Charges and the deficit

For each event `r`: `τ_r` is its call, `ℓ = ℓ_r` the target slot, `H_r = h_ℓ(τ_r)`, `S_r`, `(K_r, v_r)` the
connected witness fixed after Lemma 3.2, `x_r` the incoming member, `O_r = K_r ∖ {x_r} ≠ ∅` the old members, `Y_r`
the target at the event: positive with `32h(Y_r) > 31H_r` (the call start has `h = H`; otherwise the last height
check passed). The **charge label** `j_r ∈ O_r` maximizes `W(r)` on `O_r` (`W_{j_r}(r) ≥ 1` by (I3)); the
**amount** is `u_r = h(Y_r)·W_{j_r}(r)`. With the current columns put `b_r = Σ_{a∈K_r} v_a x_a(τ_r)`,
`P_r(u) = (u, b_r)` and `V_r(u) = h(u)(4620 − P_r(u))`.

**Lemma 5.1.** `0 < V_r(Y_r) ≤ 9240u_r`.
*Proof.* `h(Y_r) > H_r/2 ≥ max_{K_r} h_a`, so `P_r(Y_r) < 2310` (LPB tallness). By (I3) and `p_x > 0`:
`P_r(Y_r) = v_xp_x + Σ_{a∈O_r} v_ap_a > −462Σ_{O_r}W_a ≥ −462·9·W_{j_r} > −4620W_{j_r}`. So
`0 < 4620 − P_r(Y_r) < 4620(1 + W_{j_r}) ≤ 9240W_{j_r}`. ∎

**Failure, survival, tracking range, monotone deficit:** LPB Definition 4.1, Lemmas 4.2, 4.3 with "reset `R`" read as
"event `r`" and "end of `R`'s phase" read as "the moment of `r`". The proofs use only (CA1)–(CA5) (§1): (C6) for any
`ΔU ≥ 0` on `S ⊇ K_r`, LPB Lemma 2.4/Corollary 2.5 for flips, and the close-pair steps.

**Remark (a precision in the tracking range).** LPB Lemma 4.3 asserts tallness of `ξ` on the whole tracking range,
which includes the operations of the call `f(R)` before its write; the moment just after a *stopping* operation of
that call (a failed height check `0 < 32h ≤ 31H`) can have `ξ` shorter than `2max_K h_a`. Every use (payments,
propagation, here and in LPB) only needs moments before some later reset/event of the same group, and these are
tall: inside a continuing call `h(ξ) > 31H/32`, and after the stopping operation of an earlier call `ξ` is the column
written by a write `< f(R)`, so `h_ℓ ≥ 2h_a` (LPB Lemma 4.2). We therefore read **tracking range** as ending just
before the operation that ends the call `f(r)`; Lemmas 4.3, 5.2 and (G1) are unaffected. (Reported to the
coordinator; LPB-PROOF is not edited.)

**Lemma 5.2 (payment through residences).** Let `r` be an event on `ℓ` with charge label `j`, and `𝓡` a set of
events `r' ≠ r` on `ℓ` in the tracking range of `r` with `j_{r'} = j`. Then `Σ_{r'∈𝓡} u_{r'} < V_r(Y_r) ≤ 9240u_r`.
*Proof.* For `r' ∈ 𝓡`, `j` is an old member of `K_{r'}`, hence resident just before `r'`; let `ρ(r')` be that
residence (from `j`'s last insertion to `r'`). Since `j ∈ O_r` was evicted at `r`, `ρ(r')` begins after `r` (in the
same call `j` must be re-admitted; a later call starts with `A = ∅`). A residence ends at the unique event evicting
`j`, so the `ρ(r')` are pairwise disjoint and lie in the tracking range. Inside `ρ(r')` the call is on `ℓ`, `K_r ⊆ S`
(survival), every operation fires `ΔU ≥ 0` on `S` and none flips (the call continues to `r'`). By (C6) for
`(K_r, v_r)`, `P_r(after) − P_r(before) ≥ ΔU_j`, so
`V_r(before) − V_r(after) = (h_b − h_a)(4620 − P_b) + h_a(P_a − P_b) ≥ h_a·ΔU_j ≥ h(Y_{r'})·ΔU_j`
(`4620 − P_b > 0` by tallness; heights along `ξ` do not increase and the operation precedes `r'`). Summing over
`ρ(r')`: a drop `≥ h(Y_{r'})W_j(r') = u_{r'}`. Elsewhere `V_r(ξ)` does not increase and it stays positive (Lemma
4.3). Lemma 5.1. ∎

### 5.2 Groups and segments

LPB Definition 5.1 with **listed calls** = calls on `ℓ` containing at least one event, and the reference time
`ref(r) = max{listed τ ≤ f(r)}`, groups `G = (ℓ, t)`, `s_G`, `t_G`. Then LPB Lemmas 5.2–5.7 and 6.2–6.3 hold verbatim
(their proofs use only that each event has a call `τ_r` on `ℓ`, a nonempty tracked set `K_r ⊆ S_{τ_r}`, the failure
of Definition 4.1, (F1)–(F5) and `LinN.causal_chain_N`; events of the call `f(r)` precede its write). In particular:
- (G1) a later event of the same group lies in the tracking range of an earlier one;
- (G2) `g ≤ N_it ≤ 45n²Z` groups; anchors `a_r` with `h_ℓ(s_G) ≤ M_Gh_{a_r}` and `x_{a_r}` constant on `[τ_r, f(r)]`;
- (G3) `Σ_G D_G < n²Z`, `Σ_G log₂M_G < g + 3n²Z + nZ`;
- (G4) at most `67n²Z` segments; between the first and the last event of a segment `ξ` changes only by subtracting
  `c·x_k(τ)`, `c ≥ 0`, `k ∈ S_τ`, `τ` a call on `ℓ`.

### 5.3 The delayed certificate

Fix a segment of a group `G` with events `1, …, m` in chronological order (events of one admission in their order),
`M = M_G`, `B = 4n`, `c_d = m − dB` (`0 ≤ d ≤ 9`). For events `a ≤ b` let `Coef_i[a, b)` be the total coefficient
subtracted at label `i` from `ξ` between the moments of events `a` and `b` (all operations of all calls on `ℓ` in
between; `0` if `a, b` are in one admission); it is monotone under shrinking the window. For an event `c`,
`p_i(c) = (ξ, x_i)` at the moment of `c`. Label `i` **qualifies at event `a` at depth `d`** if `a ≤ c_d`, `i ∈ K_a`
and `Coef_i[a, c_d) ≤ 5^dM`.

**Lemma 5.3 (depth 0).** The anchor `α` of event `a` qualifies at `a` at depth 0.
*Proof.* The window lies in `[τ_a, t_G] ⊆ [τ_a, f(a)]`, where `x_α` is constant (G2). All subtracted terms have
nonnegative coefficients and positive heights (G4) and `ξ` stays positive, so
`Coef_α[a, m)·h_α < h(Y_a) ≤ H_a ≤ h_ℓ(s_G) ≤ Mh_α`. ∎

**Lemma 5.4 (residence bound).** If `i` qualifies at event `a` at depth `d`, and `a < r ≤ c_d` with `i ∈ K_r`, then
`p_i(r) > −2·5^dM`, and if `i` is old at `r` then `W_i(r) ≤ Coef_i[a, c_d)`.
*Proof.* At `a`, `i ∈ K_a` is either old (evicted at `a`) or incoming (inserted only after the event `a`). If `i` is
old at `r`, its residence current at `r` therefore began after the moment of `a` (within one admission an evicted
label is not in any later `K`, and an incoming label stays incoming), so `W_i(r) ≤ Coef_i[a, r) ≤ Coef_i[a, c_d)`
and `p_i(r) > −2W_i(r)` by (I3). If `i` is incoming at `r`, `p_i(r) ≥ 1`. ∎

**Lemma 5.5 (pairing at the next cutoff).** Let `0 ≤ d ≤ 8`, `r ≤ c_{d+1}`, `i ∈ K_r` and `Coef_i[r, c_d) ≤ C`.
Then `p_i(c_{d+1}) ≤ C`.
*Proof.* Assume `p_i(c_{d+1}) > 0`; let `κ` be the call of event `c_{d+1}`. We show that `i` is fired, with amount
`≥ p_i(c_{d+1})`, after the moment of `c_{d+1}` and before that of `c_d`; then
`p_i(c_{d+1}) ≤ Coef_i[c_{d+1}, c_d) ≤ Coef_i[r, c_d) ≤ C`.
*Case 1: `c_d` is in `κ`.* Let `α₀, …, α_k` be the admissions of `κ` from the one containing `c_{d+1}` to the one
containing `c_d`. They contain at least `c_d − c_{d+1} + 1 = 4n + 1` events, so `n + k − 1 ≥ 4n + 1` (Lemma 3.5),
i.e. `k ≥ 3n + 2`. Hence `α₀, …, α_{2n−1}` are completed, firings included, before `α_k` starts, and the call does not
end before `c_d`. By Lemma 3.4, `i` is admitted and fired in one of them, after the events of `α₀`.
*Case 2: `c_d` is in a later call.* Events `c_{d+1}`, `c_d` are in one segment, so `κ`'s write is not a slot drop of
`ℓ`; a stop or a flip would be one (F4), and valid inputs never reject, so `κ` ended exhausted. By Lemma 3.4 `i`
stays positive until admitted, so it was admitted and fired in `κ` after `c_{d+1}`. ∎

**Lemma 5.6 (propagation).** Let `0 ≤ d ≤ 8`, let `i` qualify at depth `d` at event `a`, let `a < r ≤ c_{d+1}`,
`i ∈ K_r`, and let `j` be adjacent to `i` in `K_r`. Then `j` qualifies at `r` at depth `d + 1`.
*Proof.* Put `C = 5^dM`. `Coef_i[r, c_d) ≤ Coef_i[a, c_d) ≤ C`, so `p_i(r) ≥ −2C` (Lemma 5.4) and
`p_i(c_{d+1}) ≤ C` (Lemma 5.5). Between the moments `r` and `c_{d+1}`, `ξ` changes by subtractions `c·x_k(τ)` with
`c ≥ 0`, `k ∈ S_τ` (G4); `x_i`, `x_j` are constant there and `i, j ∈ S_τ` (survival of `K_r` up to `f(r) ≥ t_G`); each
subtraction changes `p_i` by `−2c` if `k = i`, by `≥ 0` if `k ≠ i` (`S_τ` obtuse), by `≥ c` if `k = j`
(`(x_j, x_i) = G_{ji} ≤ −1`). So `C − (−2C) ≥ p_i(c_{d+1}) − p_i(r) ≥ −2Coef_i[r, c_{d+1}) + Coef_j[r, c_{d+1})
≥ −2C + Coef_j[r, c_{d+1})`, i.e. `Coef_j[r, c_{d+1}) ≤ 5C`; with `r ≤ c_{d+1}` and `j ∈ K_r` this is
qualification at depth `d + 1`. ∎

**Lemma 5.7 (bounded charges).** Call event `b` **marked** if it is the first event of the segment at which some pair
(label, depth) qualifies. If `b ≤ c_9` and `b` is unmarked, then `W_k(b) ≤ 5^9M` for every old member `k` of `K_b`;
hence `u_b ≤ 5^9M_G·h_ℓ(s_G)`.
*Proof.* Let `α` be the anchor of `b` and `δ(k) ≤ 9` the distance from `α` in the connected graph `K_b`. By induction on
`δ`: every `k ∈ K_b` qualifies at `b` at depth `δ(k)`, and the first qualification of `(k, δ(k))` is at an event
`a_k < b`. For `δ = 0` use Lemma 5.3; the first qualification is `≤ b` and `≠ b` (unmarked). For the step take
`k' ~ k` with `δ(k') = δ(k) − 1 ≤ 8`; Lemma 5.6 (with `a = a_{k'} < b ≤ c_9 ≤ c_{δ(k')+1}`) gives qualification of
`(k, δ(k))` at `b`, and again its first one is `< b`. Then Lemma 5.4 with `a = a_k` gives `W_k(b) ≤ 5^{δ(k)}M`.
Finally `u_b = h(Y_b)W_{j_b}(b) ≤ H_b·5^9M ≤ h_ℓ(s_G)·5^9M`. ∎

**Lemma 5.8 (exceptional events).** A segment has at most `10(n − 1)` marked events (labels of `S ⊆ [n] ∖ {ℓ}`,
depths `0..9`) and `9B = 36n` events after `c_9`; over all segments fewer than `46n·67n²Z = 3082n³Z`. ∎

### 5.4 Totals

Call the other events **regular**. For regular `r ∈ G = (ℓ, t)`:
`(31/32)h_ℓ(t) ≤ (31/32)H_r < h(Y_r) ≤ u_r ≤ 5^9M_Gh_ℓ(s_G)`, so the **scale** `⌊log₂u_r⌋` takes fewer than
`log₂(5^9·32/31) + 2 + log₂M_G + D_G < 23 + log₂M_G + D_G` values in `G`.

**Lemma 5.9.** For fixed `G`, charge label `j` and scale `k`, at most 18 480 regular events of `G` have `j_r = j` and
scale `k`.
*Proof.* Let `r₁` be the first; every other one follows it in `G`, so lies in its tracking range (G1) and has charge
label `j`. Lemma 5.2: `#others·2^k ≤ Σu < 9240u_{r₁} < 9240·2^{k+1}`, so `#others ≤ 18 479`. ∎

**Proof of item 3.** Charge labels lie in `S ∌ ℓ`, so by Lemma 5.9, (G2), (G3):
`#regular ≤ 18 480(n − 1)Σ_G(23 + log₂M_G + D_G) < 18 480n(24g + 3n²Z + nZ + n²Z) ≤ 18 480·1085·n³Z
= 20 050 800n³Z`. With Lemma 5.8: `#events < 20 053 882n³Z < 2²⁵n³Z = 33 554 432n³Z`. Lemma 3.5 summed over the
calls: `#admissions ≤ (n − 1)N_it + 9#events < 45n³Z + 180 484 938n³Z < 2²⁸n³Z`. ∎

(As in LPB nothing was optimized; e.g. Lemma 5.1 holds with `8778` in place of `9240`.)

## 6. Coordinate sorts (item 4)

**Types.** A connected affine block is, up to relabelling, `Ã₁` (two nodes, entry `−2`), a cycle `Ã_{m−1}`
(`m ≥ 3`), a two-ended fork `D̃_{m−1}` (`m ≥ 5`) or `Ẽ₆, Ẽ₇, Ẽ₈`, with the standard marks (`AffClass.affB_classify`,
formalized). A connected PD block `J` is its extension `Ĵ` (Lemma 2.1) minus a mark-1 node, hence a path `A_m`, a
one-ended fork `D_m` (`m ≥ 4`) or `E₆, E₇, E₈`. Bounded-size types (`m ≤ 9` or `E`, `Ẽ`, `Ã₁`) use the PHASE
routines (plain positive play, the rounded fold), correct by Lemma 2.1 and PHASE-PROOF Theorem 4.1. The
identification of `J` with the standard model below (the path order) is found by a walk in `O(m)`.

**Models.** `u_1, …, u_r` is the standard basis of `ℚ^r` with the dot product.
- `A_m`: `r = m + 1`, `α_i = u_i − u_{i+1}` (`1 ≤ i ≤ m`) — a path.
- `D_m`: `r = m`, `α_i = u_i − u_{i+1}` (`i < r`), `α_r = u_{r−1} + u_r` — `α_r` meets only `α_{r−2}`: a one-ended fork.
- `Ã_{m−1}`: `r = m`, finite part `A_{r−1}` (`α_1, …, α_{r−1}`), `θ = u_1 − u_r`, `α_0 := −θ`; marks all 1 — a cycle.
- `D̃_{m−1}`: `r = m − 1 ≥ 4`, finite part `D_r`, `θ = u_1 + u_2`, `α_0 := −θ` (meets only `α_2`); marks 1 at
  `0, 1, r−1, r`, else 2 — a two-ended fork.
In each case the Gram matrix of the `α_i` is `G_J` (direct computation), and in the affine cases
`Σ_{i∈J} d_iα_i = 0` (`θ = Σ_{i∈F} d_iα_i`, `F = J ∖ {0}`).

**Coordinates of a functional.** For `p ∈ ℤ^J` choose `λ ∈ ℚ^r` with `p_i = λ·α_i` for `i ∈ F` (all `i` in the finite
types): by running differences, plus in `D` the last sum (`λ_r = (p_r − p_{r−1})/2`), plus in the `A`-types the
normalization `Σλ = 0` (for `A_m` any normalization works). In the affine types `d_0 = 1` and `dᵀp = −L` give
automatically **`p_0 = −L − λ·θ`**. Conversely `(λ, L)` determines `p`.

**Lemma 6.1 (firings in coordinates).** A firing of any sign at `i ∈ J` with amount `a = p_i` replaces `λ` by
`λ − aα_i` and keeps `L`; for `i ∈ F` this is the Euclidean reflection `s_{α_i}λ`, for `i = 0` it is `λ ↦ λ + p_0θ`
(the affine reflection in `λ·θ = −L`). Hence for every word `E`: `λ − λ_E = Σ_{i∈J} R_i(E, p)α_i`.
*Proof.* For `j ∈ F`: `p'_j = p_j − aG_{ji} = (λ − aα_i)·α_j`; for `j = 0` in the affine case use `L' = L` and
`p'_0 = −L − λ'·θ` (both sides have `dᵀp' = −L` since `Gd = 0`). ∎

**Lemma 6.2 (words available).** (a) `A`, `Ã`: every permutation of the coordinates is a word in `α_1, …, α_{r−1}`
(adjacent swaps). (b) `D`, `D̃`: every signed permutation with an even number of sign changes is a word in the
`D_r` reflections (`s_{α_r}s_{α_{r−1}}` negates the last two coordinates; conjugate by permutations). (c) Affine
types: for every `k` in the finite root lattice `Q` — `{k ∈ ℤ^r : Σk = 0}` for `Ã`, `{k ∈ ℤ^r : Σk even}` for
`D̃` — the translation `λ ↦ λ − Lk` is a word.
*Proof.* (c) PHASE-PROOF §4.1: `τ_i = s_{e_i}s_{e_i+d}` (a word in `W(J)` by PHASE-PROOF Lemma 3.1(d)) has total
`Le_i + (q_i − L)d`, which by Lemma 6.1 moves `λ` by `−Lα_i − (q_i − L)Σ_jd_jα_j = −Lα_i`; `τ_i⁻¹` moves it by
`+Lα_i`. The `α_i` (`i ∈ F`) generate `Q`: successive differences give all sum-zero vectors, and in `D_r`
`2u_r = α_r − α_{r−1}` gives all even-sum vectors. ∎

**The procedures** (input `p`, output `q`; then the total by Lemma 6.4).
- `A_m`: `λ'` = `λ` sorted increasingly.
- `D_m`: `a_1 ≥ ⋯ ≥ a_r ≥ 0` the absolute values of `λ` sorted decreasingly; `λ' = (−a_1, …, −a_{r−1}, εa_r)` with
  `ε = ±1` such that the number of negative entries of `λ'` has the parity of that of `λ` (any `ε` if `a_r = 0`).
- `Ã_{m−1}` (`L > 0`): `X = λ/L`, `f_i = X_i − ⌊X_i⌋ ∈ [0, 1)`, `s = Σf_i = −Σ⌊X_i⌋ ∈ {0, …, r−1}`; `I` = indices of
  the `s` largest `f_i` (ties any); `k_i = ⌊X_i⌋ + [i ∈ I]`, `ρ = X − k`; `X'` = `ρ` sorted increasingly.
- `D̃_{m−1}` (`L > 0`): `X = λ/L`, `k` = nearest integers (ties any), `ρ = X − k`; if `Σk` is odd, at an index `i*`
  of largest `|ρ_i|` replace `k_{i*}` by `k_{i*} + sign(ρ_{i*})` (either sign if `ρ_{i*} = 0`); then `X'` = the `D_r`
  signed sort of `ρ` (as for `D_m`).
- Output `λ' = LX'` in the affine cases, and `q_i = λ'·α_i` (`i ∈ F`), `q_0 = −L − λ'·θ`.

**Theorem 6.3 (item 4).** In each case `q ≤ 0`, `q` is reached from `p` by a word, hence (Lemma 2.2) `q` is the
final functional of every sort of `p` and the fired total of that word is `R*(p)`. Moreover `‖λ'‖_∞ ≤ L` in the
affine cases.
*Proof.* `A_m`: sorting is a permutation (Lemma 6.2(a)); `q_i = λ'_i − λ'_{i+1} ≤ 0`.
`D_m`: `λ'` is an even signed permutation of `λ` (match coordinates by absolute value; if all `λ_i ≠ 0` the number
of sign changes is `≡ ν + ν'` (mod 2), `ν, ν'` the numbers of negative entries, which is even by the choice of `ε`;
if some `λ_i = 0` then `a_r = 0` and a sign change at that coordinate is free). `q_i = −a_i + a_{i+1} ≤ 0` (`i ≤ r−2`),
`q_{r−1} = −a_{r−1} − εa_r ≤ 0`, `q_r = −a_{r−1} + εa_r ≤ 0`.
`Ã`: `Σk = Σ⌊X_i⌋ + s = 0`, so `λ ↦ λ − Lk = Lρ` is a word (Lemma 6.2(c)), followed by a permutation. With
`f_(1) ≤ ⋯ ≤ f_(r)`, the residuals are `f_(1..r−s)` and `f_(r−s+1..r) − 1`, so `max ρ − min ρ ≤ f_(r−s) − f_(r−s+1) + 1
≤ 1` (or `< 1` if `s = 0`). Then `X'` is nondecreasing (`q_F ≤ 0`) and `q_0 = −L + L(X'_r − X'_1) ≤ 0`. Also
`ρ ∈ [−1, 1)`.
`D̃`: after the correction `Σk` is even (a word by Lemma 6.2(c), then an even signed permutation). All `|ρ_i| ≤ 1/2`
before the correction; the corrected entry has `|ρ_{i*}| = 1 − μ`, `μ` the old maximum, and the others are `≤ μ ≤ 1/2`;
so the two largest absolute residuals sum to `≤ max((1 − μ) + μ, 2μ) ≤ 1`. The signed sort gives `q_F ≤ 0` (as for
`D_m`) and `q_0 = −L − L(X'_1 + X'_2) = −L + L(a_1 + a_2) ≤ 0` (positions 1, 2 are `< r`). All `|X'_i| ≤ 1`. ∎

**Lemma 6.4 (totals).** (a) If `J` is PD, `R*(p)` is the unique solution of `G_Jt = p − q`. (b) If `J` is affine with
`L > 0`, put `w_0 = 0` and solve `G_{FF}w_F = p_F − q_F` (`G_{FF}` PD); then
`R*(p) = w + cd`, `c = (pᵀw − ½wᵀG_Jw)/L`.
*Proof.* (a) `G_J` is invertible. (b) **Norm identity:** for every word `E`, `R = R(E, p)` satisfies
`RᵀG_JR = 2pᵀR` (one firing with amount `a = p_i`: `2a² = 2ap_i`; composition: if `R₁` takes `p` to `p₁ = p − GR₁`
and `R₂` continues, `(R₁+R₂)ᵀG(R₁+R₂) = 2pᵀR₁ + 2R₁ᵀGR₂ + 2p₁ᵀR₂ = 2pᵀ(R₁ + R₂)`). `t = R*(p)` satisfies `G_Jt = p − q`;
`G_J(t − w)` vanishes on `F` and hence also at `0` (`dᵀG_J = 0`, `d_0 = 1`), so `t − w ∈ ker G_J = ℚd`
(PHASE-PROOF Lemma 2.1): `t = w + c'd`. Then `tᵀG_Jt = wᵀG_Jw` and `2pᵀt = 2pᵀw − 2c'L`, so `c' = c`. ∎

Integrality and nonnegativity of the result are automatic (`R*(p)` is a total of a positive play). The bit lengths:
`λ` has denominators dividing `r` (A-types) or `2` (D-types), `X` additionally `L`; `w` has denominators dividing
`det G_{FF}` (PHASE-PROOF §11).

**Lemma 6.5 (run structure).** In step 5, the functional `p_J` just after the entrant's firing has at most four
positive entries, so `λ_1, …, λ_r` consists of at most five maximal nondecreasing runs.
*Proof.* Before the firing `p ≤ 0` on `J ∖ {x}` (I2); the firing makes `p_x < 0` and raises only neighbours of `x`, of
which there are at most four in the PSD block `J` (PHASE-PROOF Lemma 2.6). A descent `λ_i > λ_{i+1}` (`1 ≤ i < r`)
means `p_i > 0`. ∎

## 7. Large sorts and their incidences

Only folds (`L > 0`) on components of the unbounded affine types `Ã_{m−1}`, `D̃_{m−1}` are classified. With `λ`
the coordinates (§6) of `p_J` just after the entrant's firing, the fold is **large** if `‖λ‖₂² > 256mL²` and
**small** otherwise; it is **continuing** if the call continues after its height check.

**Lemma 7.1 (small sorts).** For a small fold, `Σ_i|X_i| ≤ 16m` (`X = λ/L`).
*Proof.* `‖X‖₂² ≤ 256m` and `r ≤ m`, so `Σ|X_i| ≤ √r‖X‖₂ ≤ 16m` (Cauchy–Schwarz). ∎

**Lemma 7.2 (large sorts subtract a lot everywhere).** A large fold with total `t = R*(p_J)` has
`min_{i∈J} t_i > 64mL`.
*Proof.* By Lemma 6.1, `λ − λ' = Σ_{i∈J}t_iα_i`, and the `α_i` have Gram matrix `G_J`, so
`Q := tᵀG_Jt = ‖λ − λ'‖₂²`. As `‖λ'‖₂ ≤ √r‖λ'‖_∞ ≤ √mL` (Theorem 6.3) and `‖λ‖₂ > 16√mL`, `Q > 225mL²`. The norm
identity (Lemma 6.4) and `q = p − G_Jt` give `−qᵀt = Q/2`. Since `q ≤ 0`, `d > 0`, `−dᵀq = L`:
`Q/2 = Σ_i(−q_i)d_i(t_i/d_i) ≤ L·max_i(t_i/d_i)`. By the sum of squares (LPB Lemma 2.1)
`Q = Σ_{a<b} w_{ab}d_ad_b(t_a/d_a − t_b/d_b)²` with `w_{ab}d_ad_b ≥ 1` on edges; along a simple path (`≤ m − 1` edges)
Cauchy–Schwarz bounds the variation of `t/d` by `√(mQ)`. With `Q = κ²mL²`, `κ > 15`:
`t_i ≥ t_i/d_i ≥ Q/(2L) − √(mQ) = mL(κ²/2 − κ) > 97mL`. ∎

**Lemma 7.3 (positivity and imaginary direction for a null vector).** On a valid frame let `J ⊆ S` be an affine block
of current columns `x_j`, `d` its primitive null vector, `δ = Σ_{j∈J}d_jx_j`, `P_δ(u) = (u, δ)`.
(a) For every real root `u`: `(u, δ)h(u) < h(δ)`.
(b) For distinct positive real roots `y, z` with `h(z) < h(y)` and `a = (y, z) ≥ 2`: `P_δ(y) ≤ μ_aP_δ(z)`,
`μ_a = (a + √(a² − 4))/2`.
*Proof.* (a) As PHASE-PROOF Lemma 7.1: `x_i + kδ` (`k ≥ 0`) are real roots (PHASE-PROOF Lemma 3.1(d) in the
ambient lattice) of height `h_i + kh(δ) > 0`, so positive and pairwise distinct; `s_u` maps them to the distinct real
roots `s_ux_i + k·s_uδ`, all but finitely many positive (finitely many inversions); so `h(s_uδ) ≥ 0`, and `= 0` would
give infinitely many positive roots of height `h(s_ux_i)`, impossible. So `0 < h(s_uδ) = h(δ) − (δ, u)h(u)`.
(b) Let `c_0 = 0`, `c_1 = 1`, `c_{k+1} = ac_k − c_{k−1}`; `c_{k+1}² − ac_kc_{k+1} + c_k² = 1` for all `k`, and the
vectors `u_k = c_ky − c_{k+1}z` are real roots (alternately applying `s_y`, `s_z` to `y`). `c_k → ∞` and
`c_{k+1}/c_k → μ_a`. The pair discriminant (R1) with `h(y)/h(z) > 1` gives `h(y)/h(z) > μ_a`, so
`h(u_k) = c_k(h(y) − (c_{k+1}/c_k)h(z)) → ∞`. By (a), `c_kP_δ(y) − c_{k+1}P_δ(z) < h(δ)/h(u_k)`; divide by `c_k` and
let `k → ∞`. ∎

(The witness versions (R3), (R4) do not apply to `δ`, since `G_Jd = 0` is not `≤ −1`; this lemma replaces them.)

**Grouping.** Let `𝓛` be the set of continuing large folds of a run on a valid input. Each `σ ∈ 𝓛` has a call
`τ_σ` on a slot `ℓ`, support `J_σ ⊆ S_{τ_σ}` (`m_σ = |J_σ|`), level `L_σ`, null vector `d_σ`. Use `J_σ` as the tracked
set: failure, survival, (restricted) tracking range, listed calls (= calls on `ℓ` containing a member of `𝓛`),
groups, `s_G, t_G, D_G, M_G`, anchors and segments exactly as in §5.2. The bounds (G1)–(G4) hold (the proofs never
use the size or the indefiniteness of the tracked set): at most `45n²Z` groups, `Σ D_G < n²Z`,
`Σ log₂M_G < g + 3n²Z + nZ`, at most `67n²Z` segments.

**Lemma 7.4 (anchor).** For `σ ∈ G` with anchor `a`: `64m_σL_σ < h_ℓ(s_G)/h_a ≤ M_G`.
*Proof.* Lemma 7.2 at `a`; the call continues, so `t_ah_a < h(Y_before) ≤ H_σ ≤ h_ℓ(s_G)`; (G2). ∎

**Lemma 7.5 (null-vector deficit).** For `σ ∈ 𝓛` with `J = J_σ`, `m = m_σ`, `δ = Σ_J d_jx_j(τ_σ)` put
`V_σ(u) = h(u)(8m − (u, δ))`. On the tracking range of `σ`:
(a) `(ξ, δ) < 4m`, so `V_σ(ξ) > 0`;
(b) `V_σ(ξ)` does not increase;
(c) an operation of a call on `ℓ` firing `ΔU ≥ 0` without flipping lowers `V_σ(ξ)` by at least
`h(ξ_after)·Σ_{k∈N(J)}ΔU_k`, where `N(J)` is the set of labels of `S ∖ J` adjacent to `J`;
(d) just after `σ`, `V_σ(ξ) = h(ξ)(8m + L_σ)`.
*Proof.* (a) Lemma 7.3(a) and `d ≤ 6`: `(ξ, δ) < h(δ)/h(ξ) ≤ 6m·max_J h_j/h(ξ) ≤ 6m·16/31 < 4m` (tallness as in the
remark of §5.1: `max_J h_j ≤ H/2 < (16/31)h(ξ)` inside a continuing call, `≤ h(ξ)/2` elsewhere).
(b), (c) LPB Lemma 4.3 with `P_δ`, `8m`, `4m` in place of `P`, `4620`, `2310` and Lemma 7.3 in place of (R3)/(R4):
for a nonnegative operation `P_δ(ξ') − P_δ(ξ) = −Σ_kΔU_k(x_k, δ)`, where `(x_k, δ) = (G_Jd)_k = 0` for `k ∈ J`, `≤ 0` for
`k ∈ S ∖ J` (obtuse) and `≤ −1` for `k ∈ N(J)` (an integer with a negative term); then the elementary step. A flip
`Y ↦ −z` has `(Y, z) ≥ 2`, `h(z) < h(Y)/2` (LPB Lemma 2.4), and Lemma 7.3(b) gives `P_δ(Y) ≤ μP_δ(z)`; split by the
sign of `P_δ(Y)` exactly as LPB. Close pairs: the shorter partner `x` pairs `≤ 0` with every `x_j`, `j ∈ J`
(F3), so `P_δ(x) ≤ 0`; pairing 2 with `ℓ` shorter uses Lemma 7.3(b) with `μ_2 = 1`. (d) After the fold
`(ξ, δ) = dᵀq = −L_σ`. ∎

**Lemma 7.6 (consecutive incidences).** Fix a group `G` and a label `i`; let `σ, σ' ∈ G` be consecutive among the
members of `G` whose support contains `i`, with **recorded values** `ν = h(8m + L)` and `ν' = h'(8m' + L')`, the
values of Lemma 7.5(d) just after `σ`, `σ'`. Then:
(a) `ν' ≤ ν`; (b) if `J_{σ'} ≠ J_σ`, then `ν' < (9/64)ν`; (c) if `J_{σ'} = J_σ` and `σ, σ'` lie in one segment, then
`L' < L/16`.
*Proof.* `σ'` lies in the tracking range of `σ` (G1). (b) `J' = J_{σ'}` is affine, so it is not a proper subset of
`J = J_σ` (proper subsets of an affine block are PD); it is connected and meets `J` in `i`, so some `k ∈ J' ∖ J` is
adjacent to `J`, i.e. `k ∈ N(J)` at the call of `σ'`. By Lemma 7.2, `σ'` fires `t'_k > 64m'L'` at `k` and does not flip,
so by Lemma 7.5: `0 < V_σ(after σ') ≤ ν − 64h'm'L'`, whence `ν > 64h'm'L' ≥ (64/9)ν'` (`8m' + L' ≤ 9m'L'`).
(a) If `J' = J`, `V_{σ'} = V_σ` (same `δ` by survival) and Lemma 7.5(b); otherwise (b).
(c) Between the end of `σ` and the entrant's firing of `σ'` (inclusive), `ξ` changes only by nonnegative
subtractions (G4) and no fallback occurs (a fallback ends its call by a stop or a flip, a slot drop). Expand every fold
in this window into a positive play with the same total (Lemma 2.1, PHASE-PROOF Lemma 3.2). Each step is then either
a positive simple firing at some `k ∈ J`, with amount `(ξ, x_k) > 0`, or a subtraction `c·x_k`, `c ≥ 0`,
`k ∈ S ∖ J`. Let `q = ((ξ, x_j))_{j∈J}`, `L(ξ) = −(ξ, δ)`. Exterior steps lower `L` by `−c(x_k, δ) ≥ 0`, inside steps
keep it, and `L = L' ≥ 1` at the end, so `L ≥ 1` throughout. On the box `𝓑 = {v ∈ ℤ^J : 0 ≤ v ≤ d, vᵀG_Jv = 2}` put
`Φ = max(0, max_{v∈𝓑}qᵀv)`; `Φ = 0` after `σ` (`q ≤ 0`). An inside firing at `k` with amount `a = q_k` replaces `q` by
`q − aG_Je_k`; `s_k` permutes `𝓑 ∖ {e_k, d − e_k}` (it preserves norm, positivity off `e_k`, and commutes with
`v ↦ d − v`) with `q'ᵀv = qᵀ(s_kv)`, and changes the values `a, −L − a` at `e_k, d − e_k` to `−a, a − L`, both `< a`;
so `Φ` does not increase. An exterior step raises each `qᵀv` (`v ∈ 𝓑`) by `−cΣ_jv_j(x_k, x_j) ≤ −cΣ_jd_j(x_k, x_j)`, the
level loss. Hence at the entrant's firing of `σ'`, `Φ ≤ L − L'`. Every positive root `v` of the PD block
`F = J ∖ {0}` lies in `𝓑` (`v − d` has norm 2 and a negative `0`-coordinate, so `v − d ≤ 0` by sign coherence), as does
`d − v`; so `qᵀv ≤ L − L'` and `qᵀv = −L' − qᵀ(d − v) ≥ −L`. The vectors `u_a − u_b` (`a < b`), and in `D̃` also
`u_a + u_b`, are `Σ v_iα_i` with such `v` (`u_a − u_b = α_a + ⋯ + α_{b−1}`;
`u_a + u_b = (α_a + ⋯ + α_{r−2}) + (α_b + ⋯ + α_{r−1}) + α_r` for `b < r`, `α_a + ⋯ + α_{r−2} + α_r` for `b = r`). Hence
`|λ_a − λ_b| ≤ L`, and `Σλ = 0` (`Ã`) or `|λ_a + λ_b| ≤ L` (`D̃`) gives `‖λ‖_∞ ≤ L`, `‖λ‖₂² ≤ mL²`. Largeness of `σ'`
needs `‖λ‖₂² > 256mL'²`, so `L' < L/16`. ∎

**Theorem 7.7 (incidences).** On a valid input, `I := Σ_{σ∈𝓛}|J_σ| ≤ ¼(869 + 477b + 45b²)n³Z < 348b²n³Z`, where
`b = ⌈log₂(2n)⌉`.
*Proof.* Fix `G` and `i`; let `σ_1, …, σ_N` be the members of `G` containing `i` and `ν_1 ≥ ⋯ ≥ ν_N` their recorded
values (Lemma 7.6(a)). By Lemma 7.4, `L_1 < M_G/64`, so `ν_1 ≤ h_ℓ(s_G)(8n + M_G/64)`; and
`ν_N ≥ 9h(ξ) > 9·(31/32)h_ℓ(t_G)`. With `8n + M ≤ 16nM`:
`Λ := log₂(ν_1/ν_N) < D_G + log₂(8n + M_G) − 3 ≤ D_G + log₂M_G + log₂n + 1 ≤ D_G + log₂M_G + b`.
Cut the list into **pieces** at every support change and every segment boundary. Support changes number at most
`Λ/log₂(64/9) ≤ Λ` (Lemma 7.6(b)), segment boundaries at most `s_G − 1`, so there are at most `s_G + Λ` pieces. Inside a
piece `σ_u, …, σ_w` the level drops by a factor `> 16` per step (Lemma 7.6(c)), and
`L_u/L_w ≤ (8m + L_u)/L_w ≤ (ν_u/ν_w)(8m + L_w)/L_w ≤ (1 + 8n)ν_u/ν_w` (heights do not increase, `L_w ≥ 1`). So
`w − u ≤ ¼(log₂(1 + 8n) + log₂(ν_u/ν_w))`, and the `log₂(ν_u/ν_w)` telescope to at most `Λ`. With
`log₂(1 + 8n) ≤ 3 + b`:
`N ≤ (s_G + Λ)(1 + (3 + b)/4) + Λ/4`.
Sum over at most `n` labels and over the groups, using `Σs_G ≤ 67n²Z` and
`ΣΛ < Σ D_G + Σ log₂M_G + gb < (50 + 45b)n²Z`:
`I ≤ (n/4)[(7 + b)·67 + (8 + b)(50 + 45b)]n²Z = ¼(869 + 477b + 45b²)n³Z`. As `b ≥ 1`, this is `< 348b²n³Z`. ∎

## 8. Operation count and cutoffs (item 5)

Cost model (as PHASE-PROOF §11): one unit per exact integer or rational operation, comparison, or pointer step;
bit lengths are bounded separately. This section is algorithm analysis, **not** a formalization target; its
mathematical inputs are the counts of §§5, 7 and the lemmas below, which are proved.

### 8.1 Implementation and per-step costs

The *(any)* places are fixed as follows: fill takes a positive outsider with the fewest resident neighbours; pruning
takes the star witness of Lemma 3.2(c) while `x` has `≥ 5` resident neighbours, and otherwise the set produced by
Lemma 3.2(d) from the radius-9 ball around `x`; PD components are sorted by Lemma 2.3 with the coordinate endpoint.

**Data.** For every `j ∈ S`: the resident flag, the list of resident neighbours with handles and its length
`deg_A(j)`; outsiders in buckets by `deg_A` (doubly linked); `W_i` and the current pairing `p_i` for residents; a
**base vector** `β ∈ ℚ^S` with `p_j = β_j − Σ_{i∈A, G_{ji}≠0} G_{ji}W_i` for every `j ∈ S` (initially `β = p(start)`; at
the eviction of `i` do `β ← β − G_{·i}W_i` and drop `W_i`); `U_call` and `h(Y)`.

**Bounded degree.** Every resident has at most four resident neighbours (PHASE-PROOF Lemma 2.6, `A` is PSD), so in
`A ∪ {x}` with `deg_A(x) ≤ 4` all degrees are `≤ 5`.

**Costs** (`m = |J|`):
- insertion or eviction: `O(n)` (scan one column of `G` to update neighbour lists, degrees, buckets; at an eviction
  also `β`);
- a firing at a resident: `O(1)` (its `≤ 5` resident neighbours); outsiders are evaluated lazily from `β` in
  `O(1 + deg_A(j))`;
- **pruning test**: if `deg_A(x) ≥ 5`, the star (`O(1)`). Otherwise the component `C ∋ x` of `A ∪ {x}` by search over
  the neighbour lists and the growth vector from `b = 1` on `C` (PHASE-PROOF Corollary 2.5 with the all-ones start):
  at most `5|C|` increments of `O(1)` each, `O(n)`. If indefinite: a connected witness of size `≤ 10` containing `x`
  lies in the ball of radius 9 around `x` (Lemma 3.2(a)), which has at most `1 + 5Σ_{k<9}4^k = 436 906` vertices; one
  pass of Lemma 3.2(d) over the ball, each test by the growth vector on the components, costs an absolute constant.
  So every event costs `O(n)` and the final (PSD) test of an admission `O(n)`;
- **selection**: at a block start evaluate all outsiders, `O(n²)`; a service choice `O(n)`; a fill choice scans the
  buckets by increasing degree until the first positive outsider: if it has `r` resident neighbours this costs
  `O(n(1 + r))`, and pruning then makes `≥ ⌈(r − 4)/5⌉` star events (each removes exactly five neighbours of `x`), so
  the cost is `O(n)` per admission plus `O(n)` per event. A scan finding nothing (exhaustion) costs `O(n²)`, once per
  call;
- **step 5**: bounded types `O(1)`. `A_m`, `D_m`: `λ` by running differences, at most five runs (Lemma 6.5) merged in
  `O(m)` (for `D` each run split at `0` gives two monotone lists of absolute values), the parity, `q`, and the total by
  the tree elimination of PHASE-PROOF §11(d) (`J` is a tree), all `O(m)`; then commit `O(m)`, or the replay of Lemma
  2.3 (`≤ 4m²` firings of `O(1)`), which happens at most once per call. Small `Ã`, `D̃`: Lemma 8.1, `O(m)`; large: a
  comparison sort, `O(m log(2m))`; the totals by Lemma 6.4 with the tree `F`, `O(m)`. Fallback `O(m)`;
- per call: setup and the frame write `O(n²)` (PHASE-PROOF §11); per close-pair move `O(n²)`.

**Lemma 8.1 (bucket merge).** For a small fold the sorted residual list of §6 is computed in `O(m)`.
*Proof.* `Ã`: within one nondecreasing run of `X` the entries with a common integer part `⌊X_i⌋ = β` are contiguous
and have nondecreasing fractional parts. Distribute the (at most five) runs into buckets `β`
(`|β| ≤ max|X_i| + 1 ≤ 16m + 1`, Lemma 7.1, so an array suffices) and merge the `≤ 5` sorted stretches inside each
bucket: `O(m)`. Then merge the bucket lists into one list, processing buckets in order of decreasing `|β|`, each merged
into the running result at cost `O(|result| + |bucket|)`. An element of bucket `β` takes part in at most `2|β| + 2`
merges, so the cost is `O(Σ_i(|⌊X_i⌋| + 1) + max|β|) = O(m + Σ|X_i|) = O(m)`. Subtracting 1 from the `s` largest
fractional parts and re-sorting is a rotation. `D̃`: the same with nearest integers and residuals `ρ_i ∈ [−½, ½]`;
splitting each stretch at `ρ = 0` gives monotone lists of `|ρ|`; the parity correction changes the first entry, which
is re-inserted in `O(m)`. ∎

### 8.2 Valid inputs

Summing: `O(n²)` per call and per close-pair move (`≤ 45n²Z` of them); `O(n)` per admission (`< 2²⁸n³Z`, item 3) and
per event (`< 2²⁵n³Z`); `O(n²)` per snapshot (at most one per call plus one per `n` admissions); `O(n log(2n))` for
the at most one call-ending large fold per call; and for continuing large folds
`Σ_{σ∈𝓛} O(m_σ log(2m_σ)) = O(b·I) = O(b³n³Z)` by Theorem 7.7. As `log³(2n) = O(n)`, the total is
**`O(n⁴Z)`**. Without Theorem 7.7 (comparison sorting at every affine sort) the same accounting gives
`O(n⁴Z log(2n))`. Bit lengths: `U_call ≥ 0` and `Σ_lU_{call,l}h_l < 3H₀/2` up to the last operation of a call, as in
PHASE-PROOF §11; the coordinate data have denominators dividing `rL` or `2L`, and `w` dividing `det G_{FF}`.

### 8.3 Every input: two cutoffs

Add two global counters, computed from `n` and `Z` at the start (`b = ⌈log₂(2n)⌉`):
- **event limit:** reject when an event would make the number of events exceed `N_ev = 2²⁵n³Z`;
- **incidence limit:** reject when a fold that is large and continuing (known after its height check) would make the
  sum of `|J|` over such folds exceed `N_inc = 4096b²n³Z`.

**Corollary 8.2.** With both limits, LEVICT uses `O(n⁴Z)` operations on every input; on valid inputs the limits
never fire and the run is exactly that of LEVICT.
*Proof.* Nothing in §§3, 6, 8.1 and PHASE-PROOF §8 uses validity: at most `N_it` writes, admissions
`≤ (n − 1)N_it + 9N_ev` (Lemma 3.5), per-step costs as in 8.1 (Lemma 7.1 holds by the definition of small), the
continuing large folds cost `O(b·N_inc)` plus one rejected fold, and the bit-length argument of PHASE-PROOF §11 is
validity-free. On valid inputs `#events < 20 053 882n³Z < N_ev` (item 3) and the counted sum is `I < 348b²n³Z < N_inc`
(Theorem 7.7). ∎

## 9. Gaps in the note and how they were closed

1. **Finite endpoints** (§3 of the note: "finite root count and commuting and three-letter braid diamonds"): proved by
   reduction to the formalized affine uniqueness via the one-node extension (Lemma 2.1); endpoint invariance for PD
   blocks follows (Lemma 2.2); the bulk/replay equivalence is Lemma 2.3.
2. **Witnesses** (§1): any connected non-PSD `K ∋ x`, `|K| ≤ 10`, is allowed; the weighted witness is extracted inside
   it (Lemma 3.2(b)); the minimal-set and one-pass shrinking claims are proved (Lemma 3.2(d)).
3. **Service guarantee** (§2): proved with the exact inequality `≤ n − 2 + k` events in `k` admissions (Lemmas
   3.3–3.5); its use in the certificate needs a case split — the next cutoff in the same call, or in a later call, in
   which case the earlier call ended exhausted because the segment has no slot drop (Lemma 5.5).
4. **Payment** ("their sum is at most `9240u` even if the later witnesses differ"): proved through pairwise disjoint
   residences of the charge label, each paying its own amount (Lemma 5.2).
5. **Tracking range**: LPB Lemma 4.3 overstates tallness at the moment after the stopping operation of the failing
   call; harmless, restricted range used (remark in §5.1; reported).
6. **Null-vector deficit** (§6 of the note: "signed height positivity", "imaginary-direction inequality follows"): the
   formalized (R3)/(R4) are for witnesses (`G_Kv ≤ −1`) and do not cover `δ` (`G_Jd = 0`); Lemma 7.3 proves both for
   `δ` from the valid-frame facts, and Lemma 7.5 the monotonicity, including the exterior payment.
7. **Same support**: the intervening operations include folds on *other* affine components overlapping `J`; they are
   expanded into positive firings of the same target, so the box argument applies (Lemma 7.6(c)); the drop is
   `L' < L/16`.
8. **Different supports**: the exterior neighbour `k ∈ J' ∖ J` exists because `J'` is connected, meets `J`, and is not
   a proper subset (Lemma 7.6(b)).
9. **Classification**: only the formalized affine classification `AffClass.affB_classify` is needed; the PD list
   follows by the extension (§6).
10. **Constants**: events `< 20 053 882n³Z` (note: `(18481·1130 + 46·67)n³Z`), admissions `< 2²⁸n³Z` (note:
    `O(n³Z)`), incidences `< 348b²n³Z` (note: cutoff `4096b²n³Z`, which is valid).

No step of the note was found false; no hypothesis beyond validity is used.

## 10. Exact checks

[`levict_check.py`](levict_check.py) (integers and fractions only; imports `phase_check.py`, `sdesc_check.py`
read-only; `python3 -I levict_check.py [trials=60] [seed=74841]`, about 2.5 minutes). It implements LEVICT exactly as
in §0.2 with its own copy of PHASE's outer loop, the witness choice of §8.1, bulk PD evaluation with replay, and the
coordinate sorts of §6, and checks the statements listed in its docstring at run time.

**Part A, seed 74841, 60 trials per rank 3–8 and family:** 1 943 runs — 360 valid (random models + Hurwitz words),
360 affine strings, 360 alternating-reset frames, 360 arbitrary triangular trials, 300 tall affine strings, 180 theta
graphs (two cycles sharing an edge), 23 dense stars of ranks 8–30. Every valid run returned the simple system with
`E = MᵀVM` (and PHASE on the same input did too); the arbitrary trials gave 327 rejections and 33 obtuse outputs.
6 717 calls, 13 919 admissions, 2 176 events (2 157 ball-shrunk minimal witnesses, 19 stars; 453 events left a
nonempty resident set); largest events/`(n³Z)` ratio `7/1152`; service delay at most 14 admissions (bound `2n`);
Lemma 3.5 on every window; invariants (I1)–(I3) and the exterior pairing formula at every selection time (`n ≤ 12`);
PD sorts: 815 by coordinates, each equal to a random-order positive play, 730 committed and 85 replayed (Lemma 2.3);
affine folds: 772 by coordinates (equal to the rounded fold and, where feasible, to plain sorting) and 332 bounded-type
folds; 137 fallbacks; 705 large folds (all with `min t > 64mL`), 283 continuing with 1 144 incidences; Lemma 7.5
(`(ξ, δ) < 4m`, `V_J` nonincreasing at writes and folds) for all live trackers; Lemma 7.6(b) on 78 pairs. A second seed
(20261213) passed with 2 207 events, 97 replays, 282 continuing large folds, Lemma 7.6(b) on 70 pairs.
**Not exercised in runs:** Lemma 7.6(a,c) (no two continuing large folds on the same support inside one tracking
range occurred: with `L = 1` the lemma itself forbids a second one in a segment), and `E`-type PD components.

**Part B, seed 87413:** 1 296 coordinate sorts through 54 Euclidean coordinates (324 each of `A_m`, `D_m`, `Ã`, `D̃`;
functionals with at most four positive entries in 70% of cases, arbitrary otherwise): totals and final functionals equal
to the rounded fold (affine) and to plain positive sorting in 913 feasible cases; the 299 small affine sorts were also
sorted by the bucket merge of Lemma 8.1 (participation count within `Σ(2|β_i| + 2)`, `Σ|X_i| ≤ 16m`); the 349 large
ones satisfied `min t > 64mL`.

**Part C, seed 90541:** 168 walks (4 810 steps) on `Ã`/`D̃` blocks from a sorted functional, by positive inside
firings and nonnegative exterior raises: `Φ ≤ L − L'` on the box (2 608 exhaustive box checks, `m ≤ 9`),
`‖λ‖_∞ ≤ L` at every step, and all 276 large states had `L' < L/16`.

These checks test the rule and the local lemmas; they do not verify the global counting argument (which is proved in
§§5, 7).

## 11. Lean plan (Phase 2; not started)

Existing Lean to reuse: `SimpleDesc/PhaseRule.lean` building blocks (`Ctx`, `Ctx.p`, `Ctx.ht`, `Ctx.fire`, `Ctx.chk`,
`hcheck`, `growLoop`, `comp`, `Ctx.pdSort`, `Ctx.affOp` with `foldT`/`corrLoop`, `Ctx.nbr`), the PHASE proofs
(`PhaseSound`, `PhaseValid`, `PhaseOuter`, `PhaseTP`, `PhaseTGen`; 7 300 lines in all), `Affine.sorted_unique`,
`Affine.Nset_fire_ncard`, `UGPattern.pattern_lemma`, `LinN.play_length_sq`, `AffClass.affB_classify`,
`LinN.causal_chain_N`, and (when it exists) LPB's Phase-2 development (`PhaseLin*.lean`). `PhaseRule.lean` is not
parameterized by the call, so LEVICT needs its own copy of `stepPh`/`loopPh`/`descendPh` around a new call loop.

**Step 1 — correctness (items 1, 2).** `SimpleDesc/Levict/Rule.lean`: the call state (target `W`, residents `A`,
residence totals, admission counter, snapshot, served set), the selection step (exhaustion, service/fill choice),
pruning with a *specified* eviction choice (e.g. the least `K` in a fixed order among the connected non-PSD subsets
of `A ∪ {x}` containing `x` of size `≤ 10`; any such choice is covered by Lemma 3.2), admission, and step 5 built
from `pdSort`/`affOp` (fallback included); fuel-bounded loops as in PHASE. Proofs: invariants (I1)–(I4) (Lemma 3.1);
the call satisfies (CA1)–(CA5); then copies of `stepPh_frame`, `descendPh_sound`, `descendPh_valid`,
`descendPh_terminates`, `Phi_step` for the new outer loop, re-using the PHASE lemmas that are stated per operation
(`TP`-style predicates for nonnegative increments, `legal_root`, `aff_valid`, `g_bound`, `lemma71_arith`). Lemma 2.1
(PD uniqueness by the extension) is needed only if step 5 is specified by the sorted total rather than by a play;
specifying it by a play (as `pdSort` does) avoids it. **Estimate 2 500–4 000 lines, 1–2 sessions.** Risk: the
fuel/termination bookkeeping of the nested loops (the pruning loop inside the admission loop).

**Step 2 — event and admission count (item 3).** Needs a run trace with events: for every event its call, witness
(from `pattern_lemma`, connected component), old members with residence totals, and the selection-time state. New
pieces: Lemmas 3.3–3.5 (snapshot service, service guarantee, events per admissions), Lemma 5.1, the residence
payment (Lemma 5.2), the delayed certificate (Lemmas 5.3–5.7, cumulative coefficients over the tracked slot), the
dyadic count (Lemma 5.9) and the totals. The group/segment layer (failures, reference times, anchors, overlap, `D`,
`λ`, `M`, segments, `causal_chain_N` wiring, monotone deficit, signed endpoint lemma) is exactly LPB's and should be
written once, generically over "items with a call on a slot, a nonempty tracked set in `S`, and a failure"; LEVICT then
instantiates it twice (events; continuing large folds). **Estimate 3 000–5 000 lines beyond LPB's shared layer,
2–4 sessions; it should start after LPB's Phase 2 provides that layer** (otherwise add LPB's 4 000–6 000).

**Step 3 — operation count (item 5).** Formalizable and worth doing: the coordinate sorts (§6: models, Lemma 6.1,
words for translations and even signed permutations, endpoint invariance, Theorem 6.3, Lemma 6.4; ~1 500–2 500 lines),
Lemma 7.2, and the incidence bound Theorem 7.7 (Lemma 7.3 null-vector positivity/imaginary direction via the
dihedral sequence — new, Lemma 7.5, the box argument of Lemma 7.6(c) on top of `Affine.Nset`, the piece count;
~2 500–3 500 lines on the shared group layer). **Not** recommended: the RAM-level `O(n⁴Z)` statement itself (it needs an
instrumented implementation with a cost semantics for lists, buckets and merges); state instead the counted
quantities (`#events`, `#admissions`, `Σ|J|` over continuing large folds) as the formal content of item 5, with the
cutoffs as in LPB's `descendPhL`. **Estimate 4 000–6 000 lines, 2–3 sessions.**

**Order and total.** Correctness first (independent of LPB), then the counts after LPB's shared layer, then the
coordinate sorts and incidences. Roughly 10 000–15 000 new lines in total, no new axioms or hypotheses (only `Valid`
and `|h₀| < 2^Z`).
