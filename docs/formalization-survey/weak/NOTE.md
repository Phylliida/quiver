# Weak-source and flat decidability: referee-level proofs (agent WEAK)

Source: prover log `prover-logs/improved-gadget-3.txt` lines 2192–3147, summarized in
`docs/kernel-descent/FLAT-DECIDABILITY.md` (claims 1–5). This note checks every step of the argument for
Theorems 1–4 of that log and gives complete proofs. **Verdict: all claims used for Theorems 1–4 are correct as
stated.** The proof of Theorem 2 below is a reorganisation of the prover's (a potential function replaces the
"alternating contributions" bookkeeping); it is the version that is formalized. The decision procedure formalized
for Theorem 3 is not the prover's bounded search but an equivalent, cheaper one (descent to weak sources, then one
flat-orbit enumeration, §7); the prover's search is also proved correct (§8).

## 0. Setting and notation

* `B ∈ ℤ^{n×n}` skew-symmetric; **all-even** means every entry is even. Mutation `μ_k` is the usual one:
  `μ_k(B)_ij = −B_ij` if `k ∈ {i,j}`, else `B_ij + corr(B_ik, B_kj)` with `corr(x,y) = [x]₊[y]₊ − [−x]₊[−y]₊`.
* For `v ∈ ℤⁿ`: budget `S_k(B,v) = Σ_j [B_kj]₊ v_j`; transport `T_k(B,v) = v + (S_k(B,v) − 2v_k) e_k`.
  If `(Bv)_k = 0` then `μ_k(B) T_k(B,v) = Bv` (charge conservation), `Σ_j [−B_kj]₊ v_j = S_k(B,v)`, and the step is
  an involution on states `(B,v)` (Lean: `Tang/GMat.lean`, `Tang/Normalize.lean`).
* A **state** is `(B,v)` with `B` all-even skew and `Bv = 0`. The step at `k` is **nondecreasing** if
  `2v_k ≤ S_k`, **strict** if `<`, **flat** if `S_k = 2v_k`, a **descent** if `S_k < 2v_k`.
  A flat step leaves `v` unchanged. `(B,v)` is a **weak source** if `v > 0` (all coordinates) and every step is
  nondecreasing; a **strict source** if moreover every step is strict (KDesc).
* `MutEquiv B B'`: `μ_w(B) = B'_π` for some word `w` and permutation `π` (`B'_π(a,b) = B'(πa, πb)`).

**Tang's Lemma 4.1 (non-strict), formalized** (`Tang.normalize`, `Tang.bubble`). Let `(B,v)` be a state with
`v ≥ 0` and all steps nondecreasing. (Bubble) If `w` is a nondecreasing path from `(B,v)` and the step at `k` after
`w` is a descent, then some word of length `|w| − 1` reaches the same *state* as `wk`. Consequently every word has a
nondecreasing representative with the same end state, and a word of minimal length among those reaching a given
state is itself nondecreasing.

## 1. Lemma 1 (flat rows) — claim 2: correct

Let `(B,v)` be a state, `v > 0`, `k` flat. For every `m`: `|B_km| v_m ≤ 2v_k`.
*Proof.* If `B_km > 0`: `B_km v_m ≤ S_k = 2v_k`. If `B_km < 0`: `|B_km| v_m ≤ Σ_j [−B_kj]₊v_j = S_k = 2v_k`. ∎

Consequences. (a) `|B_km| ≤ ⌊2v_k / v_m⌋ ≤ C := max_{a,b} ⌊2v_a / v_b⌋` (≤ the log's `⌈2v_max/v_min⌉`).
(b) If `B_km ≠ 0` then (evenness) `2v_m ≤ |B_km|v_m ≤ 2v_k`: `v_m ≤ v_k`; if `v_m = v_k` then `|B_km| = 2`.
(c) **Exhaustion.** If `B_km ≠ 0` and `v_m = v_k`, then `|B_km| v_m = 2v_k`, so `m` alone fills its side: if
`B_km > 0` then `B_km' ≤ 0` for all `m' ≠ m`; if `B_km < 0` then `B_km' ≥ 0` for all `m' ≠ m`.
(d) **No contribution through an equal-weight neighbour.** If moreover `i, j ≠ m`, `i,j ≠ k`, then
`corr(B_ik, B_kj) = 0`: a nonzero `corr` needs `B_ki = −B_ik` and `B_kj` nonzero of opposite signs, and the one with
the sign of `B_km` vanishes by (c).

## 2. Lemma 2 (parity graph) — claim 1: correct

For all-even `B`, `μ_k(B)_ij ≡ B_ij (mod 4)` for all `i,j`: negation fixes residues of even numbers mod 4, and
`corr(x,y) = [x]₊ y + x[−y]₊` is a sum of products of two even numbers. Hence `Γ = {{i,j} : B_ij ≡ 2 mod 4}` is
mutation invariant. With (b): if a flat `l` has `B_lk ≠ 0` and `v_k = v_l` then `{k,l} ∈ Γ`.

## 3. Theorem 1 (weight levels commute) — correct

If the step at `i` is flat at `B` and the step at `j` is flat at `μ_i B`, with `v_i ≠ v_j`, then `B_ij = 0`, both
steps are flat at `B` in the other order, and `μ_jμ_i B = μ_iμ_j B`.
*Proof.* If `B_ij ≠ 0`, (b) at `i` gives `v_j ≤ v_i`; `(μ_iB)_ji = −B_ji ≠ 0` and (b) at `j` gives `v_i ≤ v_j`.
So `B_ij = 0`; then row `j` of `μ_i B` equals row `j` of `B` (so `S_j` is unchanged), symmetrically for `i`, and
mutations at indices with zero mutual entry commute. ∎
**Sorting.** Every flat word `w` from `(B,v)` can be replaced by a flat word `w'` with the same end matrix, letters
among those of `w`, and weights `v_{w'_1} ≤ v_{w'_2} ≤ …` (insertion sort: insert the last letter by moving it left
past letters of strictly larger weight, one swap at a time). Different weight blocks therefore never interact.

## 4. Theorem 2 (finite flat orbits) — correct, with an explicit bound

**Theorem 2.** Let `(B,v)` be a state with `v > 0`, `C = max_{a,b} ⌊2v_a/v_b⌋`. Every matrix `B'` reachable from
`B` by flat steps satisfies `|B'_ij| ≤ max(|B_ij|, C) + nC²` for all `i,j`.

**Block lemma.** Let `A` be a state matrix (vector `v`), `i ≠ j`, `R` a flat word from `A` all of whose letters
have the same weight `h` and lie outside `{i,j}`. Put `L = letters(R)`, `X_k(A) = corr(A_ik, A_kj)`,
`G = {k ∈ L : A_km ≢ 2 (mod 4) for all m ∈ L∖{k}}` and `Φ(A) = 2A_ij + Σ_{k∈G} X_k(A)`. Then along `R`:
(i) `Φ` is invariant; (ii) `|X_k|` is invariant for `k ∈ G`; (iii) `|X_k(A)| ≤ C²` for `k ∈ G`.
Hence `|μ_R(A)_ij − A_ij| ≤ |G|·C² ≤ |L|·C²`.

*Proof.* Consider one step at `l ∈ L` (flat) from an intermediate matrix `A'`; by Lemma 2, `G` is the same set when
computed from `A'`. Since `l ∉ {i,j}`: `μ_l(A')_ij = A'_ij + X_l(A')`.
* For `k ∈ G`, `k ≠ l`: `A'_lk = 0`. Otherwise (b) at `l` (equal weights) gives `|A'_lk| = 2`, a Γ-edge between
  `k` and `l ∈ L∖{k}`, contradicting `k ∈ G`. Then `μ_l` does not change row `k` at columns `i, j`
  (`μ_l(A')_ik = A'_ik + corr(A'_il, 0)`, `μ_l(A')_kj = A'_kj + corr(0, A'_lj)`), so `X_k` is unchanged.
* If `l ∈ G`: `X_l(μ_l A') = corr(−A'_il, −A'_lj) = −X_l(A')`, so `Φ` changes by `2X_l − 2X_l = 0`.
* If `l ∉ G`: there is `m ∈ L∖{l}` with `A'_lm ≡ 2 (mod 4)`, so `A'_lm ≠ 0`, `v_m = v_l`, and `m ∉ {i,j}`
  (`m ∈ L`); by (d), `X_l(A') = 0`, so `A'_ij` and `Φ` are unchanged.
This proves (i), (ii). For (iii): `k ∈ G ⊆ L` occurs in `R`, say `R = R₁ k R₂`; by (ii)
`|X_k(A)| = |X_k(μ_{R₁}A)|`, and at that matrix `k` is flat, so `|X_k| ≤ |A_ik||A_kj| ≤ C·C` by (a).
Finally `2(μ_R(A)_ij − A_ij) = Σ_{k∈G}(X_k(A) − X_k(μ_R A))` with each term of size ≤ `2C²`. ∎

*Proof of Theorem 2.* Fix `i ≠ j` (diagonal entries are 0). Sort the word (§3): `w'` flat, same end. Split
`w' = P·Q` where `Q` is the longest suffix avoiding `i, j`. If `P ≠ ∅`, its last letter `x ∈ {i,j}` is flat at the
matrix before it, so after it `|·_ij| = |·_xy| ≤ C` (`y` the other index; (a)); if `P = ∅` the value is `B_ij`.
So `|B''_ij| ≤ max(|B_ij|, C)` at the start of `Q`. `Q` is sorted; cut it into maximal constant-weight blocks
`Q = R_1 ⋯ R_s` (distinct weights, hence disjoint letter sets) and apply the block lemma to each:
`|B'_ij − B''_ij| ≤ Σ_t |letters(R_t)| C² ≤ |letters(Q)| C² ≤ nC²`. ∎

*Comparison with the log.* The log runs the same argument per weight block (after the last `i/j` mutation in the
block) and adds the block bounds, `max(max(a,C)+n₁C², C) + n₂C² = max(a,C) + (n₁+n₂)C²`. Its key sentence "no other
mutation in the remainder can change the row of a contributing vertex `k`" is right: a mutation at `l` changes row
`k` only if `A_lk ≠ 0` at that time, which (equal weights) forces a Γ-edge `kl`; at a contributing time of `k`, every
equal-weight Γ-neighbour of `k` is a nonzero neighbour filling one side, hence lies in `{i,j}` by (c), and `i,j` are
not mutated again. The potential `Φ` is the same bookkeeping in invariant form. The sharper `v = 𝟏` bound
`max(|B_ij|,2) + 4c_ij` (claim 3) follows the same way: with `v = 𝟏` a vertex in `G` contributing to `(i,j)` has
Γ-neighbour set exactly `{i,j}` and `|X_k| = 4`.

**Finite search.** With `K = max(max_{ij}|B_ij|, C) + nC²`, the flat orbit lies in the box `|b_ij| ≤ K`, which has
`(2K+1)^{n²}` points. A breadth-first closure (add all flat neighbours, stop when nothing new appears) starting from
`B` stops after at most `(2K+1)^{n²}` rounds and returns exactly the flat orbit.

## 5. Theorem 4 (shortest words are flat) — correct

**Theorem 4.** Let `(B,v)` be a weak source (any corank). Let `B*` satisfy: for every `x ∈ ℤⁿ` with `B*x = 0` and
`x > 0`, `S_k(B*,x) ≥ 2x_k` for all `k` (implied by the log's "universally nondecreasing on the nonnegative
kernel"; rational `x` reduce to integer `x` by scaling). Then `B ~ B*` iff `B*_π` is reachable from `B` by **flat**
steps (with respect to `v`) for some `π`.

*Proof.* (⇐) clear. (⇒) Among all words `w` with `μ_w B = B*_π` for some `π`, take one of minimal length; let
`s₀ = (B,v)`, `s₁ = s₀·w = (B*_π, u)`.
1. `w` is nondecreasing from `s₀`: otherwise split at its first descent and apply Bubble: a word of length
   `|w| − 2` reaches the same state, hence the same matrix — contradicting minimality.
2. So `u ≥ v > 0`, `B*_π u = 0`; by the hypothesis (applied to `u∘π⁻¹` for `B*`, budgets are relabelling
   equivariant), `s₁` has all steps nondecreasing and `u ≥ 0`.
3. `w^rev` goes from `s₁` back to `s₀` (steps are involutions on states). If it were not nondecreasing from `s₁`,
   Bubble would give `w''` of length `|w| − 2` with `s₁·w'' = s₀`; then `s₀·(w'')^rev = s₁`, contradicting minimality.
4. Along a nondecreasing path the coordinate sum increases by `Σ(S_k − 2v_k) ≥ 0`. Forward: `Σu ≥ Σv`; backward:
   `Σv ≥ Σu`. So every excess is 0: every step of `w` is flat. ∎

*The log's proof* is the same; "read the same shortest word backwards, it is again a shortest word" is made
precise by step 3 (minimality is only used against words from `s₀`, so relabellings cause no trouble).

**Corollary W (weak sources of a corank-1 class form one flat orbit).** If `(S,v)` and `(S',v')` are weak sources,
`dim_ℚ ker S' = 1` and `S ~ S'`, then `S'_π` is flat-reachable from `S` for some `π`. *Proof.* Positive kernel
vectors of `S'` are positively proportional to `v'` (one-dimensional kernel), and weak budgets are invariant under
positive scaling, so `S'` satisfies the hypothesis of Theorem 4. ∎

## 6. Positivity and descent from a weak source

**Lemma P.** If `(S,v)` is a weak source then every state `(S,v)·w` has vector `≥ v` (coordinatewise).
*Proof.* Normalize `w` (same end state); coordinates never decrease along a nondecreasing path. ∎

**Lemma D (greedy descent).** Let `(S,v)` be a weak source, `w` a word, `B = μ_w S`, and `q > 0` any positive kernel
vector of `B` with `dim ker B = 1`. Greedy descent from `(B,q)` (mutate at any descent; transport) stays strictly
positive, stops after fewer than `Σq` steps, and stops at a weak source `(T,p)`.
*Proof.* `q` is positively proportional to the transported vector `u = ((S,v)·w).v` (one-dimensional kernel):
`aq = bu`, `a,b > 0`. Descents and descent paths are invariant under positive scaling. A descent path `d` from
`(B,q)` is (after scaling by `a`) a path from `(S,bv)·w`, whose end `(S,bv)·(wd)` is `≥ bv > 0` by Lemma P; so all
coordinates stay positive. Each descent lowers the coordinate sum by at least 1 and the sum stays ≥ n ≥ 1, so
`|d| < Σq`. A stopped run has no descent: all budgets weak. ∎

## 7. Theorem 3 and the formalized decision procedure

**Theorem 3.** Let `B` be all-even skew of corank 1 with a positive kernel vector `v` with weak budgets (equivalently,
its primitive positive kernel generator has weak budgets: budgets scale). Then `B ~ B*` is decidable, uniformly in
`B*` (and in fact uniformly in `B`).

**Procedure (`wkDecide B B'`).** For `X ∈ {B, B'}`: check skew and all-even; compute a positive kernel vector `q`
from a nonzero adjugate column (`KDesc.posKer`; exists iff `adj X ≠ 0` and `ker X` has a positive vector); run
greedy descent with fuel `Σq`; accept `X` with output `(T_X, p_X)` if the end state is a weak source. Accept the pair
iff both are accepted and `(T_{B'})_π` lies in the flat orbit of `(T_B, p_B)` for some `π` (breadth-first closure,
§4).

**Correctness.** Let `𝒲` = matrices mutation equivalent to a weak source with one-dimensional kernel.
`wkDecide B B' = true ⇔ B ∈ 𝒲 ∧ B ~ B'`. (⇒) The descents and the flat path are mutation words, and
`dim ker` is invariant (nonzero adjugate is invariant). (⇐) Lemma D (after moving the relabelling of `B ~ S` onto the
source, which is again a weak source) gives the outputs `(T_B,p_B)`, `(T_{B'},p_{B'})`: weak sources, corank 1,
`T_B ~ B ~ B' ~ T_{B'}`. Corollary W and the completeness of the closure (Theorem 2) finish. Theorem 3 is the case
`B` itself a weak source (then `B ∈ 𝒲`). This generalizes `KDesc.kdDecide_iff` (strict sources: the flat orbit is
a single point).

## 8. The log's bounded search (also correct)

Take `v` primitive. If `μ_w B = B*_π` then the end vector `u'` of the normalized word is a positive kernel vector of
`B*_π`, and it is primitive: transport is linear and, on kernel vectors, invertible over ℤ (its inverse is the
transport back), so it preserves the set of common divisors of the coordinates. With corank 1 this pins down
`u' = u∘π`, `u` the primitive positive generator of `ker B*`. Strict steps raise the sum by ≥ 1 and flat steps keep
it, so there are at most `Σu − Σv` strict steps, and all intermediate vectors lie between `v` and `u∘π`. Between
strict steps the matrices lie in the finite flat orbits of Theorem 2 (with the current vector); after a strict step
entries grow at most by `|b| ↦ |b| + |b|²`. So the search tree is finite, with a computable bound, and complete by
normalization. (The strict-step bound is formalized as `exists_nonDec_strictCount_le`; the search itself is not,
since the procedure of §7 needs no strict-step enumeration.)

## 9. Audit of the claims in FLAT-DECIDABILITY.md

| claim | verdict |
|---|---|
| 1. Γ (entries ≡ 2 mod 4) invariant | correct (Lemma 2) |
| 2. flat vertices cannot point up; `\|P_kj\| = 2` at equal weight | correct (Lemma 1); paths/cycles: each flat vertex has ≤ 2 equal-weight Γ-neighbours (one per side, by (c)) |
| Theorem 1 (weight blocks commute, any block order) | correct (§3) |
| 3. Theorem 2 bound `max(\|P_ij\|, C) + nC²`, `C = ⌈2v_max/v_min⌉` | correct; holds even with `C = max ⌊2v_a/v_b⌋` |
| 4. Theorem 3 (bounded search; `Σu − Σv` strict steps) | correct (§8); primitive vectors are preserved by transport |
| 5. Theorem 4 (shortest word flat) | correct (§5) |

No corrections were needed.

## 10. Lean map (`lean/QuiverMutation/KDescWeak/`, all `#print axioms`: propext, Classical.choice, Quot.sound)

| note | Lean | file |
|---|---|---|
| §0 flat steps, states | `FlatAt`, `FlatPath`, `Kst`, `run_of_flatPath` | `Flat.lean` |
| Lemma 1 (a)–(d) | `flat_abs_mul_le`, `flatC`, `flat_abs_le_C`, `flat_le_of_ne`, `flat_abs_eq_two`, `flat_exhaust`, `flat_corr_zero` | `Flat.lean` |
| Lemma 2 | `mutate_emod_four`, `mutateSeq_emod_four` | `Flat.lean` |
| Theorem 1 | `flat_comm`, `flat_insert`, `flat_sort` | `Flat.lean` |
| block lemma | `Phi`, `isoSet`, `block_step`, `block_run`, `block_bound` | `Orbit.lean` |
| Theorem 2 | `split_block`, `sorted_bound`, `split_last`, **`flat_entry_bound`**, `flatBound`, `flat_inBox` | `Orbit.lean` |
| Bubble / shortening | `shorten_of_not_nonDec`, `nonDecPath_sum_le`, `nonDecPath_flatPath` | `Shortest.lean` |
| Theorem 4 (prop.) | `IsWeakSource`, `UnivNonDec`, `PosNonDec`, **`flat_of_mutEquiv`**, `mutEquiv_iff_flat` | `Shortest.lean` |
| Corollary W, Lemma P | `posNonDec_of_weakSource`, `flat_of_weakSources`, `weakSource_run_ge` | `Shortest.lean` |
| §8 strict-step bound | `strictCount`, `strictCount_le`, `exists_nonDec_strictCount_le` | `Shortest.lean` |
| closure (BFS) | `newNbrs`, `closure`, `closure_sound`, `closure_closed` | `Closure.lean` |
| flat orbit | `flatOrbit` (fuel `(2K+1)^(n²)`), **`mem_flatOrbit`** | `Decide.lean` |
| Theorem 4 (decision) | `flatDecide`, `flatDecide_sound`, `flatDecide_iff_of_posNonDec`, **`flatDecide_iff`** | `Decide.lean` |
| Lemma D, §7 | `wkSource`, `wkSource_sound`, `wkSource_complete`, `wkMem_iff`, `InWK`, `inWK_normal_form` | `Decide.lean` |
| Theorem 3 (decision) | `wkDecide`, **`wkDecide_iff`** (unconditional), **`weakSource_decide_iff`** | `Decide.lean` |
| tests | Markov orbit 2; 5-vertex register orbit 4; flat 5-/7-cycles orbits 11/29 (Lucas); corank-2 strict source orbit 1 | `Tests.lean` |
