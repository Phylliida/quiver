# REPORT: accelerated braid descent at O⁺ (2026-11-30)

*Saved by the main session from the helper's final message; the harness blocked the helper from writing it. The code,
data, NOTES.md, data/analysis.md and data/potential.md are in this folder (commit c0b70bc).*

## 1. Assessment

**No wrong answers.** The two-test procedure (select's λ₊ test, then descent at O⁺ with rel=+1 in mode (a) or
(a)+(b)) gave no wrong answer on the 1401 instances with known truth (1146 YES, 255 NO).
* **YES:** all 1146 pass λ₊ and reach an acyclic G.
* **NO, rejected before any descent (224):**
  * λ₊ fails: 29;
  * no Λ-order: 17;
  * the Coxeter polynomial at the Λ-order is not wild: 178, all decided NO.
* **NO, rejected by the descent (31):** λ₊ passes, then the descent gets STUCK after 0–30 macro-steps.
* **Caps:** none in modes (a) or (a)+(b). The only rel=+1 mismatches are 211 caps of the unaccelerated baseline
  (mode 0): U_k 43, affine 168.
* **Unknown truth:** 64 YES answers whose decider timed out at 60 s. Rerun at 900 s: 18 YES, 46 still timed out,
  0 NO.

**No criterion failures.**
* No NO quiver reached an acyclic form at a λ₊-passing order. This was checked at O⁺ for every instance, and at
  every λ₊-passing order for all rank-4/5 quivers of family 4 (`orders_check.py`).
* Every YES quiver of rank ≤ 5 in families 2 and 4 has exactly one λ₊-passing order that reaches acyclic, and it is
  O⁺.

**(a) alone suffices on every family.** Worst macro-steps in mode (a):

| family | X range | worst macro-steps | growth in X | plain moves it stands for |
|---|---|---|---|---|
| U_k, j ≤ 60 | up to 61 | 1 | none | k/2 = 2^(X−2), up to 5.8·10^17 |
| Ã₂/D̃₄ stretches by 2^j | up to 127 | 33 | none (fit p = 0.10); set by the mixing mutations | up to 3.5·10^18 |
| deep mutations, n = 3..7 | up to 3454 | 53 | ≈ log X (p = 0.27) | the same; plain is already small |
| braid-built window stretches, at the built order U′ | up to 298 | 31 | none (p = 0.05) | up to 1.7·10^18 |
| composed stretches, at U′ | up to 1412 | 35 | none visible | up to 1.6·10^10 |

* The longest accelerated run took 0.14 s.
* Deep mutations are easy because the bit size grows exponentially in the mutation length L, so the descent needs
  about log X steps.

**(b) is never needed.** It fired only on hyperbolic 2-blocks, with window length L = 1 and K ≤ 5 repeats. Inside
every affine stretch (Ã₂, Ã₃, D̃₄, Kronecker, single or composed), the first-found descent reaches a pair with
G_ab = 2, and (a) takes the whole stretch in one macro.

**No family grows faster than polynomially.** The reference decider, by contrast, is exponential on affine
stretches: it timed out for U_k with j ≥ 23 and on 180 of the 360 affine-stretch instances.

**The relative sign of λ₋ matters; s does not.**
* rel=+1 is the adj.sage / ExactOrder normalisation: χ_U(x,x) > 0 for λ₊ + λ₋ = χ_U(x,−), i.e. J = ψU⁻¹ψᵀ > 0. It
  works everywhere.
* rel=−1 gets STUCK on 679 YES instances, including every U_k and every affine-stretch instance. These are all
  strategy failures: the same order reaches acyclic with rel=+1.
* Six values of s gave identical outcomes on 491 instances.

**Only the Perron class works.** FN Q′ (YES) also passes λ₊ at four non-Λ orders, (0,3,1,2), (0,3,2,1), (3,0,1,2) and
(3,0,2,1), where ρ = φ⁴ (the Fomin–Neville congruence with Q).
* There the descent gets STUCK, and `braid_bfs` with entries ≤ 12 finds nothing.
* At select's O⁺ = (3,1,0,2), U is already acyclic.

**The sign test is essential.** 147 decided-NO quivers have a built order that lies, by construction, in the braid
orbit of an acyclic form. The descent there reaches acyclic, but λ₊ fails at that order in all 147 cases.

## 2. Conventions

* **Order:** O⁺ = `select(B)['+']['od']`, with U_ab = −b_{σ(a)σ(b)}. X is the maximum bit size of the entries of U.
* **Beacon:** ψ = s·λ₊ + rel·s⁻¹·λ₋, built from `ExactOrder.lp/lm` with ρ refined by Newton's method. s² = 2^(1/(n+1)),
  and ψ is normalised to max|ψ_k| = 1.
* **Move rule:** identical to adj.sage's `descend_adjacent`.
  * Pairs are taken in lexicographic order; only wiggle-adjacent pairs with G_ab > 0 count.
  * For each pair, moved = b (inverse) is tried before moved = a (forward). The new vector is sign-normalised.
  * Not used from adj.sage: its shadow/flip NO-certificates, its entry cap and its final `certify`.
* **Stops:** YES when G is acyclic up to a sign change D (parity union-find after every macro), STUCK, CAP (10⁵ macros
  or 60 s), ZERO (exact zero height).
* **Exactness:** W and G are exact integers. Every sign the rule uses is certified against the bound
  errh = n·max|w|·10^(6−dps), with dps doubled when a value is too close; the maximum reached was 2304 digits. Exact
  ties ψ(u) = 0 are detected in ℚ(ρ); this happened 18 times, all on NO instances.
  * The first version tied precision to the size of W only. That produced a false STUCK on a deep YES instance, where
    heights reach 10^−200. It is kept in `old/`.
  * Sanity check: 50 large-X runs repeated with a 3000-digit floor gave identical end states.
* **(a) Euclid run:**
  * Repetitions always have sign −1.
  * The run length is K = ⌈H₀/|ψ(t)|⌉ − 1, from one division.
  * The first j where the plain rule would choose differently is found exactly, by evaluating the rule next to every
    root of the degree ≤ 2 polynomials it depends on.
  * The terminal move is included in the same macro.
* **(b) Fast-forward:** triggered when a window of L ≤ 6n macros repeats twice with equal descriptors, equal window
  matrix T and an unchanged Gram block. The skip length comes from exponential search plus bisection on a replay
  predicate, with four random spot checks. The predicate is exact only at the sampled k; no spot check ever failed.
* **End states:** identical to the baseline (outcome, final W, plain-move count) in all finished comparisons.
  * Runner data: 980 (O⁺) + 484 (U′) per accelerated mode.
  * Extra `check=True` runs: 551 compared, 0 mismatches.

## 3. NO instances (rel=+1)

| family | λ₊ fails | no Λ-order | non-wild | STUCK (macros min/median/max) |
|---|---|---|---|---|
| impostor batch (18) | 7 | 2 | 6 | 3 (0/1/3) |
| FN Q | 0 | 0 | 0 | 1 (2) |
| random rank 4 (29 NO) | 10 | 4 | 11 | 4 |
| random rank 5 (36 NO) | 11 | 10 | 9 | 6 |
| deep mutations of NO quivers (24, X up to 1422) | 0 | 0 | 7 | 17 (4/15/30) |
| braid-built NO (86) | 0 | 1 | 85 | 0 |
| composed-stretch NO (61) | 1 | 0 | 60 | 0 |

Nothing hit the cap.

## 4. Potential study

This covers 3970 runs and 26,554 macro-steps (base rule, modes a and ab, at O⁺ and U′); the full tables are in
`data/potential.md`. A macro-step is forward when the first vector of the pair moves, inverse when the second does.

**P3 = Πh_a is the best direction-neutral potential.**
* It never rises.
* A single step can leave it essentially unchanged ("stall").
* Over every window of n consecutive macro-steps it fell by a constant factor; the weakest drop was ×0.62. By rank n
  the worst window-of-n ratio was:

  | n | 3 | 4 | 5 | 6 | 7 |
  |---|---|---|---|---|---|
  | worst ratio | 0.025 | 0.39 | 0.62 | 0.10 | 0.024 |

* Over every window of 2n steps it fell by at least ×0.0022.

**P4 with weights decreasing in position (P4f):** the plan's claim holds for adjacent moves.
* Forward hyperbolic moves (|g| ≥ 3) always dropped it by ≥ 0.19 decades, consistent with log₁₀(3/2) = 0.176.
* Euclid jumps always dropped it by ≥ 0.74 decades, and P3 by ≥ ×0.30, so a height is more than halved.
* Counting forward |g| ≥ 2 moves including Euclid, adjacent ones always dropped ≥ 0.41 decades. Wiggled ones (pair not
  adjacent) rose up to +17.8 decades.
* It rose on inverse moves: up to +336 decades for |g| ≥ 3, +60 for |g| = 1, +10 for |g| = 2.
* The mirror weights (P4r) behave the other way round: inverse hyperbolic moves always drop ≥ 0.85 decades.
* A wiggle-invariant P4 (best over the poset's linear extensions) does not help.

**The other candidates** (Σh, max h, Σh², the Gram sizes, ‖w‖, P8) either have worst ratio 1 over every window, or
rise by large factors.

**Endpoints:**
* J is positive on every YES run, and its drift along a run is about 10^−33.
* min h at the end lies between 10^(−1.98X) and 10^(−0.15X), and h ≤ 1 at the start, so the "≥ 2^(−poly)" condition
  holds empirically.
* J gives only upper bounds: min h_end² ≤ J·10^(−0.57) and Π h_end ≤ 1.17·J^(n/2). No lower bound f(J, n) exists in
  the data: Π h_end goes down to J^(n/2)·10^(−399). J itself ranges from 10^(−1.23X) to 10^(0.55X).
* Together with the window drop, this suggests a bound of order n²X macro-steps.

**Simply-laced (|g| = 1) episodes:**
* The longest was 19 macros, and none exceeded n². None were periodic; (b) never fired on them.
* Short episodes (length ≤ n) can raise P4f by up to +56 decades.
* Episodes of length between n and n² always ended with a net P4f drop (at least 4.9 decades).

**Variant move rules (mode a, YES instances):**

| rule | reached YES at O⁺ | reached YES at U′ |
|---|---|---|
| forward only | 584/1158 | 255/744 |
| inverse only | 563/1158 | 243/744 |
| Lovász c = 1/2 | 538/1158 | 162/744 |
| Lovász c = 3/4 | 582/1158 | 234/744 |
| forward + Lovász 1/2 | 509/1158 | 130/744 |
| forward first, inverse as fallback | 1159/1159 | 744/744 |
| best relative drop | 1159/1159 | 744/744 |

* The one-direction and Lovász-type rules leave about half the YES instances STUCK.
* The two complete variants still need inverse moves and stalls; P3 per window of n stays bounded (×0.65 and ×0.83).

### 4.1 Failure cases

**Near-swaps (stalls).** A move whose pivot is tiny relative to the moved vector (median ratio 10^−5.8, down to
10^−107) leaves Πh unchanged and only reorders the pair. Such steps make up 18–21% of |g| = 1 steps, 1–3% of |g| ≥ 2
steps, and none of the Euclid or fast-forward steps. Within the next n macros, P3 always dropped by at least 1.7
decades.
* **Example 1.** n=4, O⁺ of `bb A2~|v2 inv=0 j=24 mix=2`.
  * Heights (log₁₀): (−8.71, 0, −7.95, 0).
  * G = [[1, −50331648, 0, −50331650], [0, 1, 1, 1], [0, 0, 1, −1], [0, 0, 0, 1]].
  * Move: forward with g = 1 on positions (1,2), giving heights (−8.71, −7.95, 0, 0). P3 changes by −10^−8.
  * Next macro: Euclid with k = 25,165,822, P3 changes by −15.6 decades.
* **Example 2.** n=4, U′ of `bb A2~|v2 inv=1 j=8 mix=2`.
  * Heights: (−5.77, −8.67, 0, −2.88).
  * G = [[1, −1, −1533, −2], [0, 1, 586755, 766], [0, 0, 1, 766], [0, 0, 0, 1]].
  * Move: inverse with g = 586755, giving heights (−5.77, −0.0005, −8.67, −2.88). P3 changes by −0.0005, while P4f
    rises by about +8.7 decades.
  * Next macro: P3 changes by −5.30.
* **Variant tested:** forbidding stalls (Lovász rule) loses completeness, so these moves are needed.

**Wrong-direction moves for one-sided weights.** No fixed position weighting drops on every step: P4f rises on
inverse moves and P4r on forward moves. One-direction rules are incomplete, while forward-first is complete.

**Wiggles.** Commuting reorderings inside a move raise P4f by up to +17.8 decades, even on forward |g| ≥ 2 moves.

## Files

* `accel_descent.py`: the engine (modes 0/a/ab, the variant rules, potential logging).
* Instance generators: `families.py` (families 1–4), `braid_built.py` (built window stretches), `multi_stretch.py`
  (composed stretches).
* `runner.py` and `analysis.py` produce `data/analysis.md`.
* `pot_runner.py` and `potential_analysis.py` produce `data/potential.md`; `stall_examples.py` prints the explicit
  failure states.
* Checks: `verify_endstates.py`, `verify_prec.py`, `svariants.py`, `orders_check.py`, `decide_long.py`,
  `manystretch_probe.py`.
* Data in `data/`; the running log is `NOTES.md`.
