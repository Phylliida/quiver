# Evasion search: a loop that the rank-1-triple detector misses

2026-11-20/21. Adversarial search agent. Journal: `evasion-journal.md`. Scripts and logs:
`evasion/`. Notation as in `TERMINATION.md` (T§…) and `TERMINATION-PROOF.md` (P§…, P-Thm …). Not
refereed.

## Answer

**There is a detector-evading loop, and it is certified.** The candidate patch ("return False if three
current vectors have pairwise Gram entries ±2 with product +8", with or without R1) does **not** make
the user's program halt.

```
U8 = [[1,-2,-1,-1,-1,-1,-1, 1],
      [0, 1, 1, 1, 1, 1, 1,-3],
      [0, 0, 1, 0, 0, 0, 0,-1],
      [0, 0, 0, 1, 0, 0, 0,-1],
      [0, 0, 0, 0, 1, 0, 0,-1],
      [0, 0, 0, 0, 0, 1, 0,-1],
      [0, 0, 0, 0, 0, 0, 1, 3],
      [0, 0, 0, 0, 0, 0, 0, 1]]
```

* **What happens.** `is_mutation_acyclic(U8)` at the default `s = 2^{1/18}` never returns. By Theorem T
  and T-Lemma 2.4(b) the same holds at every rational `s ≠ 1`.
* **What the patch sees.** At no state of the run do three vectors have pairwise Gram entries `±2` with
  product `+8`, and R1 never fires. Both are certified at `s = 2^{1/18}`; the triple part also at
  `s = 28/25`.
* **A second certified example** is the rank-9 `U9` of §4.
* **A third, numerical example** is the rank-10 `U10` of §4. Its block has period 3 and `ker B = 0`.
* **Certificate.** `evasion/certify_tubular.py` prints "ALL TUBULAR CHECKS PASSED". It combines exact
  algebra, an exact finite BFS and an interval replay of 28 steps with Theorem T (§2), which is proved
  by hand below. Beyond that it uses T-Lemma 2.4(c), and P-Thm 2.1(i) for the R1 part; neither has been
  refereed.
* **Numerics.** The step counts grow linearly with precision: 1221 / 2652 / 5909 / 10071 steps at
  60 / 120 / 240 / 480 digits. The outside vectors never move; each run ends in a precision-noise stall.
* **The input is NO.** `B8 = U8ᵀ − U8` is NO by `decide()`; the vortex and subquiver filters do not see
  it. SELECT rejects `B8` ("type none"), so the orchestrator's pipeline never runs the descent on it.

**Mechanism: a tubular `K = 0` block.** Positions 0–5 hold a positive semidefinite block. It is the
6-vertex "squid": a Kronecker pair (0,1) plus four orthogonal arms. Its form is of tubular type
(2,2,2,2) (elliptic `D₄^{(1,1)}`). In detail:
* `A` has rank 4 and a radical `R` of rank 2;
* the block's Coxeter transformation `c_M` is an involution;
* `P = Im(1 − c_M)` (rank 4) lies in `ker B ⊂ V`, so `ψ_s ≡ 0` on `P` for **every** `s`.

This is the rank-2-radical analogue of the Markov `K = 0` block of D/E, but `A|_M` has rank 4, not 1. The
block's vectors fall into `D₄` root classes modulo `R`. A rank-1 triple would need three vectors in one
class, and that never happens. All `|Gram|` entries inside the block are `≤ 2`, so R1 has nothing to
test there. Block–outside pairs are excluded exactly (§3).

**R3 fires on it at step 0.** Here `S` = the block is positive semidefinite and
`(1 − c_S)span(S) = P ⊂ V` (P-Thm 6.2). So any sound patch needs at least the semidefinite-null-subset
test R3, here on a 6-element subset, not just rank-1 triples. This matches P-Cor 3.2: `rk A|_M = 4 ≤ dim V = 4`.

**At SELECT's order: no evading loop found** (§5).
* Every clean tubular block we found has a mutation-acyclic quiver. At SELECT's order the induced block
  form was Lorentzian (5,1,0) in 2191/2191 samples, never positive semidefinite, so the mechanism cannot
  start. This fits SELECT ordering an acyclic block quiver in its seed class.
* In 8944 NO inputs with planted tubular blocks that pass SELECT (17 612 runs), no run was infinite.
* In the kerB family at SELECT's order (prior counterexample E), every infinite run contains a rank-1
  triple, so the detector catches all of them (see the table).

**`V = 0` (regime (a)): nothing found** (§6).
* We generated 4.1·10⁵ `U` (ranks 4–8: random, signature-biased, mutation walks, even, Lorentzian-planted)
  and ran the ~2.8·10⁵ with eigen data. None gave a non-terminating run without a rank-1 triple: every
  flag was triple-caught, an eigen artifact, a short non-generic run, or a finite translation.
* An `s`-scan of 3714 `V = 0` inputs gave 540 step-count spikes in `s`. All 485 that were post-processed
  are finite `α = 2` translations near a tie.

## 1. Counterexample U8: data

| item | value | how checked |
|---|---|---|
| `χ_c` | `(x+1)⁴(x⁴ − 15x³ + 32x² − 15x + 1)`, the same quartic as counterexample E | exact |
| `ρ` | `12.5437544345815…`, real, simple, strictly dominant; second modulus ≈ 1.83; `1/ρ` is the unique smallest modulus | exact isolation + intervals (`CC.spectral`) |
| `V = ker h(c)` | `= ker B = P`, dim 4, spanned by `(−1,−1,2,0,0,0,0,0)` and the analogous vectors for arms 3, 4, 5; supported on the block | exact |
| block form `A_G` | PSD, corank 2; `R = ⟨(−1,−1,0,0,0,0), (1,−1,1,1,1,1)⟩` | exact (alternating charpoly) |
| `c_G² = 1`; `P = Im(1−c_G) = ker(G^T − G)`; `P ∩ R = 0` | yes | exact |
| `ω₁₂ = χ(d₁,d₂)` | `2 ≠ 0`, so `χ|_R` is nondegenerate skew | exact |
| norm-2 vectors in `P ∩ Z⁶` | none (Fincke–Pohst on the Gram of a Z-basis) | exact |
| outside columns `X₆, X₇` | orthogonal to `P`, so `P ⊂ ker B` | exact |
| `V ∩ span(e₀..e₅) = P`; `e₆, e₇ ∉ V` | yes, so the slope of `ψ` on the block is irrational at `s = 2^{1/18}` (T-Lemma 2.4(c)) and at rational `s ≠ 1` (T-Lemma 2.4(b)) | exact |
| decider | `B8` NO (`decide`), SELECT "type none" | `evasion/select_check.py` |

**Numerics.** These use `evasion/core.py`: exact integer Gram/heights with a fixed-point beacon. The
detector and R1 are evaluated on every state.

| `s` | 60 digits | 120 digits | 240 digits | triple / R1 |
|---|---|---|---|---|
| `2^{1/18}` | 1221 | 2652 | 5909 (480 digits: 10071) | never |
| `28/25` | 2040 | 3446 | 7661 | never |
| `2` | 1172 | 2635 | 5500 | never |
| `1/2` | 1856 | 2583 | 5332 | never |

**What the certificate checks** (`evasion/certify_tubular.py`, output ends "ALL TUBULAR CHECKS PASSED").
* **Part 1:** the hypotheses (T1)–(T4) below, exactly.
* **Part 2:** (T5), the spectrum, and (T6) via `V ∩ span(block) = P`.
* **Part 3:** BFS over block configurations (exact, every slope). 58 configurations, no stall, no
  rank-1 triple, no zero vector.
* **Part 4:** interval replay at `s = 2^{1/18}` (28 steps) and at `28/25` (21 steps). Every move is a
  block move, there is no triple, and R1 is decided false. The replay continues until every block height
  is below `m = min{ψ(r) : r ∈ F₆ ∪ F₇}`, where `F_j = {r : 0 < ψ̂·r ≤ H, |c_j·r| ≤ 2}` has 19 / 22
  points. After that, `|G_{a j}| > 2` for every block vector, so no triple can involve an outside vector.
* **Part 5:** R1 is excluded at all later times, exactly.
  * By P-Thm 2.1(i), R1 on a block–outside pair needs `λ₊(γ)λ₋(e_j) = λ₋(γ)λ₊(e_j)`, which is the K-linear
    equation `ν_j·r(γ) = 0` with `ν_j ∈ K²`.
  * Both `ν₆` and `ν₇` have Q-independent coordinates, so no nonzero rational `r(γ)` solves it.
  * The fixed pair `(e₆, e₇)` (`α = 3`) fails the same identity.

## 2. Theorem T (tubular `K = 0` block at the front)

Let `U` be `n×n` integer upper unitriangular, `G` its leading `k×k` block, and `M = span_Z(e₀..e_{k−1})`.
Write `c_G = −G^{-1}G^T`, `R = rad(G + G^T)` and `P = Im(1 − c_G)`. Assume:

* **(T1)** `A_G = G + G^T` is PSD of corank 2.
* **(T2)** `c_G² = 1`. Then `P` is the `(−1)`-eigenspace and `R` the `(+1)`-eigenspace, so `P ∩ R = 0`
  and `P = ker(G^T − G)`.
* **(T3)** `χ(d₁,d₂) ≠ 0` for a basis `d₁, d₂` of `R`.
* **(T4)** `P` contains no vector of `A`-norm 2.
* **(T5)** Every outside column `X_j = U[0..k−1, j]` is orthogonal to `P`. Equivalently `P ⊂ ker B`; then
  `P ⊂ V` and every `ψ_s` vanishes on `P`.
* **(T6)** The rational kernel of `ψ` on `M_Q` is exactly `P_Q`. At the user's `s` this says
  `V ∩ M_Q = P_Q`.

Then the user's first-found run never stops, and it only ever moves positions `0..k−1`.

*Proof.*

1. **Splitting of `χ`.** For `x, y ∈ M`, `χ(y, c_M x) = −χ(x, y)` (direct from `c = −U^{-1}U^T`).
   * On `P` (`c = −1`) this makes `χ` symmetric, so `χ|_P = A|_P/2`.
   * On `R` (`c = 1`) it makes `χ` skew; call it `ω`.
   * For `p ∈ P` and `δ ∈ R`: `χ(δ,p) = χ(p,δ)` from the identity, and `χ(p,δ) = −χ(δ,p)` from
     `A(p,δ) = 0`, so both vanish.
   * Hence `χ(u,v) = A(u,v)/2 + ω(u_R, v_R)`.
2. **The τ-line.**
   * Put `r(v) = (χ(d₁,v), χ(d₂,v)) ∈ Z²`. It kills `P`, and `det[r(u), r(v)] = ω₁₂·ω(u_R, v_R)`.
   * By (T5)/(T6), `ψ|_M = ⟨ψ̂, r(·)⟩` with `ψ̂` of irrational slope.
   * Take a state whose block sits at positions `0..k−1`, with heights `h_a > 0`. For `a < b`,
     `G_ab = χ(γ_a,γ_b) = G_ab/2 + ω_ab`.
   * Write `r_a = t_a w + h_a n` with `ψ̂·w = 0`, `ψ̂·n = 1`, and set `τ_a = t_a/h_a`. Then
     `G_ab = K·h_a h_b (τ_a − τ_b)` for a constant `K ≠ 0`. On U8, `K = −1`, checked to 120 digits.
3. **Block moves are always possible.**
   * `|G_ab| ≤ 2` inside the block (PSD).
   * For a candidate with `α = 1`: if neither move were admissible, then `h_a ≥ 2h_b` and `h_b ≥ 2h_a`,
     which is impossible.
   * For `α = 2`, a tie means `γ_a − γ_b ∈ R ∩ P = 0`.
   * A new vector `γ_b − αγ_a` has `A`-norm 2, so it is not in `P` (T4). By (T6) its height is nonzero, so
     all heights stay positive after normalization.
   * So the first-found move is at the first candidate pair.
4. **Combinatorics.**
   * `G_ab = 0` iff `τ_a = τ_b`.
   * For block positions `a < b`: `a ≺ b` iff `τ` is not constant on `[a,b]`.
   * Block candidates are exactly the pairs across a single step of the τ-sequence that goes the right
     way (`sgn K·(τ_a − τ_b) > 0`).
5. **No stall.**
   * Without a candidate, `sgn K·τ` is monotone, so all block entries `G_ab ≤ 0`: the block is obtuse.
   * Then its Gram matrix is the Euler matrix of an acyclic quiver with a PSD Tits form, whose components
     are Dynkin or Euclidean.
   * `R` is spanned by null roots of distinct components, so `χ|_R = 0`. This contradicts (T3).
6. **Outside pairs are never chosen.**
   * For an outside `j`, `G_{aj} = φ_j(γ_a)` with `φ_j = χ(·, e_j)`, and `φ_j` kills `P` (T5). So
     `G_{aj} = ⟨c_j, r_a⟩ = h_a (c_j·w)(τ_a − θ_j)`, for some `c_j ∈ Q²` and `θ_j = −(c_j·n)/(c_j·w)`.
   * If `c_j = 0`, then `G_{·j} ≡ 0`.
   * Otherwise `c_j·w ≠ 0`, because the slope is irrational.
   * Let `(a_B, b_B)` be the first block candidate and `e` the last position of `a_B`'s τ-run.
   * For a block position `a < a_B`: `τ_a ≠ τ_e`, so `a ≺ e`. Also `τ_e ≠ τ_{e+1}`, so `G_{ej} ≠ 0` or
     `G_{e+1,j} ≠ 0`, hence `e ≺ j`. So `(a, j)` is not wiggle-adjacent.
   * Every other block–outside pair, and every outside–outside pair, comes after `(a_B, b_B)` in the
     scan.
7. **Induction.** The move permutes positions inside `[a_B, b_B]`, so the block stays at the front, the
   outside vectors stay fixed, and all heights stay positive. ∎

**Remarks.**
* The block run is exactly the first-found run of the isolated block with the functional `ψ|_M`. Its
  states modulo `SL(r(M))` are determined by the Gram matrix, because the Plücker coordinates of the
  `r`-vectors are `ω₁₂·G_ab/2`. That is why a finite BFS (58 configurations for U8's block) covers every
  slope at once.
* Heights tend to 0 numerically (`Z` = the whole block). The proof does not need this.
* (T2) is what makes `χ|_P` symmetric, and so gives the τ-line.
  * For the enumerated `k ≤ 6` blocks of period 3, 4, 5 or 6 (`A₂, A₃, A₄, D₄` types), (T4) fails as well:
    real roots in `P` give zero heights (§4).
  * The larger tubular squids (k = 8, 9, 10; periods 3, 4, 6) satisfy (T4). But `χ|_P` is not symmetric
    there, so the proof does not apply as written, and their infinite runs are numerical only.
* At least two independent attached outside columns are needed. With a single attaching direction `δ₀`,
  `ψ|_M ∝ χ(δ₀,·)` is rational, (T6) fails, and the runs hit exact zero heights (`n8scan`, §4). So
  `n = 8` is minimal for this construction.

## 3. Why the candidate patch misses it

| rule | fires on U8? | reason |
|---|---|---|
| rank-1 triple | **never** | Inside the block: BFS over all reachable configurations. With outside vectors: none during the 28-step replay; afterwards `|G_{aj}| > 2` by the finite sets `F_j`. The pair `(6,7)` has entry 3 |
| R1 | **never** | Inside the block `|α| ≤ 2`. Block–outside: the ratio-line `ν_j` is Q-independent (exact). Pair `(e₆,e₇)`: excluded exactly |
| R3 | at step 0 | `S` = block: PSD, and `(1−c_S)span S = P ⊂ V` |

The obvious repair is to add R3, or its cheap special case "a PSD subset `S` with `Im(1−c_S) ⊂ V`".
Size-bounded versions are not enough for small bounds.
* The tubular squids of types (3,3,3), (2,4,4) and (2,3,6) are clean blocks of size 8, 9 and 10:
  * PSD of corank 2, with `c_G` of period 3, 4 and 6;
  * no vector of norm ≤ 2 in `P` (Fincke–Pohst);
  * their isolated runs are precision-dependent with no triple (`evasion/squid_test.py`, 5/5 each).
* So a size-bounded R3 needs subsets of size at least 10. Theorem T's proof covers only period 2, so for
  these three types the evidence is numerical.

P-Thm 6.2(b) makes the full R3 complete for semidefinite `Z`-regimes.

## 4. The tubular family: how it was found and how common it is

* **Theory step.** A semidefinite `Z`-lattice with heights going to 0 needs `ψ(M)` dense, and `ψ` kills
  `(1−c_M)M`, which has rank `rk A|_M`. So the corank must be at least 2.
  * `A₁+A₁` quotients split into χ-orthogonal Kronecker pairs, which tie.
  * Rank 1 is Markov.
  * So the targets are corank-2 blocks with an irreducible quotient root lattice.
* **Key planting observation.** `P = Im(1−c_G)` is always `c_G`-invariant. If the outside columns are
  orthogonal to `P`, then `c` acts on `P` as `c_G`, and `P ⊂ V` for every such `U`. The ker-B case is
  `c_G = −1` on `P`.
* **Enumeration** (`sdenum.py`, `proot.py`; blocks from root tuples, entries `|·| ≤ 2`):

| k | quotient `L` | corank-2 classes | periodic, triple-free, no `e_i ∈ P` | `P` free of real roots |
|---|---|---|---|---|
| 4 | A₂ / A₁+A₁ | 13 / 7 | 3 (period 3) / 0 | 0 (roots in `P`; zero heights at steps 1–7) |
| 5 | A₃ / A₂+A₁ / A₁³ / A₂ (corank 3) | 280 / 80 / 25 / 40 | 39 (period 4) / 0 / 0 / 0 | 0 |
| 6 | D₄ | 4300 | 539: period 2 (40), 4 (61), 6 (438) | **period 2: all 40 clean**; periods 4, 6: none |
| 6 | A₄ / A₃+A₁ / A₂+A₂ / A₂+2A₁ / 4A₁ / A₃, A₂+A₁ (corank 3) | 6185 / 1830 / 355 / 285 / 65 / 1815, 375 | 404 (period 5) / 0 / … / 0 | none |

* **Isolated blocks** (`iso_block.py`, `ψ = χ(δ,·)` with `δ` a random irrational radical vector,
  60/120/240 digits):
  * k=4 A₂ classes stall on ties, or produce zero heights and rank-1 triples.
  * All 40 D₄ period-2 classes gave **800/800 precision-dependent runs with no triple and no zero
    height**: step counts about `19·D`.
  * The 131 period-4/5/6 classes with NO quivers produced zero heights within 1–4 steps and stopped
    (6–19 steps). Their long runs all contain triples.
* **Full plantings** (`plant_sd.py`: 40 classes × n = 8, 9, 10 × 150 random `X = G^Tδ`, `Y`):
  * 4726 runs had valid eigen data (13274 eigen ties or complex `ρ`).
  * 1587 runs were precision-dependent (DIFF) or hit the cap with no triple: 164 block-only, the rest
    with outside moves.
  * 2969 runs did contain a rank-1 triple. Usually `±2` outside entries form one with block vectors,
    and the detector catches these.
  * A sample of 40 of the triple-free runs with outside moves: in 38/38 with valid eigen data, the
    outside vectors move only after the block heights fall below `10^{−D/3}`.
  * A second example, also **certified** (`certify_tubular.py cand_U9.txt 6`: ALL TUBULAR CHECKS PASSED):
    `U9 = [[1,0,0,-1,-1,0,0,-2,-1],[0,1,0,-1,-1,0,0,-2,-1],[0,0,1,-1,-1,0,0,-2,-1],[0,0,0,1,2,-1,1,4,2],[0,0,0,0,1,-1,1,0,0],[0,0,0,0,0,1,0,2,1],[0,0,0,0,0,0,1,2,-2],[0,0,0,0,0,0,0,1,1],[0,0,0,0,0,0,0,0,1]]`
    (n = 9, reversed squid). It runs 1148 / 2296 / 5292 steps at 60 / 120 / 240 digits, with no
    triple. `B9` is NO (vortex), and SELECT says "Lambda empty".
* **The 40 period-2 block quivers** are about 34 distinct 6-vertex quivers, all mutation-acyclic (YES);
  the squid is acyclic. The tubular form appears only for non-topological orders of the block.
* **Larger tubular types** (`squid_test.py`). Squid forms: a Kronecker pair plus arms of lengths
  `p_i − 1`.
  * (3,3,3), k = 8: PSD of corank 2, period 3, `P` clean.
  * (2,4,4), k = 9: same, period 4.
  * (2,3,6), k = 10: same, period 6.
  * In all three, the isolated runs (`ψ = χ(δ,·)`, irrational `δ ∈ R`) are infinite numerically, with
    no triple.
  * Planted into a full `U` (`squid_plant.py`), the (3,3,3) squid also loops at the user's `s`:
    `U10 = [[1,-2,-1,0,-1,0,-1,0,-4,2],[0,1,1,0,1,0,1,0,7,-5],[0,0,1,-1,0,0,0,0,1,-1],[0,0,0,1,0,0,0,0,1,-1],[0,0,0,0,1,-1,0,0,1,-1],[0,0,0,0,0,1,0,0,1,-1],[0,0,0,0,0,0,1,-1,1,-1],[0,0,0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,0,0,1,3],[0,0,0,0,0,0,0,0,0,1]]`.
    * It runs 1573 / 3327 / 6756 steps at 60 / 120 / 240 digits; the outside vectors never move, and
      there is never a triple. This is numerical only.
    * `χ_c = (x²+x+1)³(x⁴ − 27x³ + 88x² − 27x + 1)`, and `V = P` has dimension 6 while **`ker B = 0`**.
      `P` lies in `V` through the `Φ₃` factor, not through `ker B`.
    * So a repair that only looks at `ker B`, as suggested in T§10.3, would miss it: the full `V` is
      needed.
    * `B10` is NO (it has a BBH Markov triangle on vertices 1, 8, 9, but the run never forms a rank-1
      triple). SELECT says "type none".

## 5. SELECT's order

| family (NO inputs passing SELECT) | inputs / runs | result |
|---|---|---|
| tubular B-level planting (`select_plant.py`; outside rows in `rowspace(B_II)`, so `P ⊂ ker B` at every order), n = 8, 9, 10 | 8944 / 17 612 (180 000 generated; 39 732 YES inputs passing SELECT not run) | all halt. The flags were 50 short beacon artifacts (see §7) and 2 finite `α = 2` translations at `s = 28/25` (5704 steps, and ≈ 3.2·10⁴ steps with gap `1.2·10⁻⁴`) |
| induced block form at SELECT's order (`sel_blockform.py`) | 2191 | always Lorentzian (5,1,0), never PSD |
| kerB family (`sel_kerb.py`, n = 6, 7; the family of E): 92 000 generated | 123 / 246 | 181 non-halting runs (DIFF/CAP), **all** with a rank-1 triple (the detector fires); 0 without |

So at SELECT's order the tubular mechanism needs a periodic PSD block whose quiver is **not**
mutation-acyclic and whose `P` has no real roots. Within `k = 6`, `|entries| ≤ 2` there is none:
* all clean blocks have YES quivers;
* all NO-quiver periodic blocks have real roots in `P`.

For the larger tubular types (k = 8, 9, 10) only the squid forms were tested, and only as isolated
blocks. Their quivers are acyclic like the k = 6 squid. Periodic PSD blocks of size 8–10 with
non-acyclic quivers and a clean `P` were **not** searched for. That is the open direction at SELECT's
order.

## 6. Coverage at the algebraic `s` (all runs record the detector and R1 on every state)

| search (`evasion/`) | `U` tested | flagged (DIFF/CAP) | after recheck with the fixed beacon |
|---|---|---|---|
| `hunt.py rand`, n = 4 (W 2,3,4), 5 (2,3), 6 (2,3), 7, 8 (W 2) | 186 000 generated / 140 747 with eigen data | 172 | triple-caught, non-generic short runs, `w·x = 0` artifacts, or finite translations |
| `hunt.py sig` (≥ 2 positive and ≥ 2 negative eigenvalues of A), n = 5–8 | 76 000 / 37 505 | 20 | same |
| `hunt.py walk` (mutation walks, random order), n = 5–7 | 45 000 / 31 589 | 12 | same |
| `hunt.py even` (A off-diagonal even: entries 0, ±2, ±4), n = 5–7 | 59 401 / 41 074 | 224 | all triple-caught or artifacts, except 3 precision-independent caps that terminate |
| `hunt.py lor3` (Lorentzian rank-3 front block), n = 5–7 | 45 000 / 32 797 | 21 | same |
| **total** | **≈ 4.1·10⁵ / ≈ 2.8·10⁵** | 449 (392 distinct) | 216 have `w·x = 0` or a tie (the user's code asserts); 121 triple-caught; 4 short non-generic runs; 17 precision-independent caps that **terminate** after `α = 2` translations of 4549–27962 steps. **No evasion** |
| `sscan.py` (`V = 0` only, n = 4, 6, 8): 300-point `s`-grid on [0.25, 4], spikes refined 3 levels | 3714 `V = 0` inputs (n = 4: 2750, n = 6: 801, n = 8: 163) | 540 spikes | all 485 post-processed spikes (`spike_post.py`, 60 vs 120 digits, cap 2·10⁴) are precision-independent finite `α = 2` near-tie translations, with `Z = ∅` at the refined `s`. No `|Z| ≥ 3` indefinite and no `Z = ∅` infinite mechanism |
| tubular plantings (`plant_sd`, `n8two`) | ≈ 2.2·10⁴ trials | ≈ 1600 precision-limited without a triple | all `V ≠ 0` (dim `V` ≥ 4): the mechanism of §2 |

**Regimes (a) Z = ∅ and (a) |Z| ≥ 3 indefinite with `V = 0`.** No instance was found.
* At `V = 0` no infinite run turned up at any order or at any of the tested `s`.
* The spikes in `s` (long finite runs) are all caused by Kronecker-type `α = 2` translations whose gap
  goes to zero at a tie.
* P-Question 1′ stays open, with more evidence for termination.

**Regime (b) with `V ≠ 0` and no rank-1 triple.** It exists: Theorem T, U8. Pair traps (R1) at the
algebraic `s` were not found; they would need the degenerate case of P-Thm 2.1, with `n ≥ 5` and
`μ ∈ K⁺`. Larger affine-type blocks with a rank-1 radical (D̃-type) cannot give vanishing heights, since
the corank must be at least 2 (§4).

## 7. Side findings

* **Beacon bug.** `robust_beacon.beacon` normalizes by the "first entry above `10^{−dps/2}`" in absolute
  terms. At some precisions it picks a noise entry, or misjudges `w·x ≈ 0`.
  * Example: an n = 10 input gave `w·x = 30.4` at 100 and 280 digits and `−112.9` at 160 digits.
  * The resulting flags are not real precision dependence. They accounted for all 50 short
    SELECT-order flags and 216 hunt flags.
  * `core.beacon_rel` uses a relative threshold and returns `wx=0` when the user's assertion would fire.
    All flags were rerun with it.
* **Non-generic loops.** Inputs with a real root in `V` (`ψ` vanishes on it for every `s`) give zero
  heights. A zero-height vector is inert in the exact program; all such runs seen here were short or
  triple-caught. A "zero height → NO" rule is sound (P-Lemma 6.1(a)) but is not part of the candidate
  patch.
* **Finite but long runs.** All long precision-independent runs (caps up to 4·10⁵ steps) were
  `α = 2` translations. Some end with a huge overshoot move (`α` up to 93943).

## 8. Scripts (`docs/adjacent-descent/evasion/`)

* `core.py`: exact-integer simulator of `descend_adjacent` with fixed-point beacon, detector/R1/zero
  recording, `beacon_rel`, `vdata` (exact `V`).
* `certify_tubular.py`: the certificate for U8 (Theorem T hypotheses, BFS, interval replay, R1).
* `bfs_block.py`: renormalization BFS over block configurations (exact, every slope).
* `sdblocks.py`, `sdlist.py`, `sdenum.py`, `proot.py`, `classq.py`: enumeration and classification of
  semidefinite blocks.
* `iso_block.py`, `plant_sd.py`, `n7scan.py`, `n8scan.py`, `n8two.py`: isolated-block runs and plantings.
* `select_plant.py`, `select_check.py`, `sel_blockform.py`, `sel_kerb.py`: SELECT's order.
* `hunt.py`, `recheck.py`, `captail.py`, `sscan.py`, `sscan_lib.py`, `spike_post.py`: broad hunts and
  `s`-scans.
* `trace_block.py`, `configs.py`, `outside_margin.py`: mechanism analysis.
* Logs: `evasion/logs/`. Candidate matrices: `cand_U8.txt`, `cand_U9.txt`.
