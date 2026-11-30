# Toward a simple polynomial-time algorithm (2026-11-30, plan)

**Goal (user).** A polynomial-time algorithm for mutation-acyclicity that is *simple*. Polynomial time is already
proved (`decidePoly`, Lean, cost ≤ (n+s+3)^272), but that algorithm is complex. Its complexity sits in the
acceleration machinery:
* ACCEL-R thick moves;
* affine macros (alcove location, Kac translations for Ã/D̃/Ẽ, shears, prefix families);
* a grid of 4(2n+1) functionals;
* caps with Liouville bounds;
* exact arithmetic in ℤ[ρ].

## 1. Where a naive algorithm blows up

1. **Orders (n!).** Solved simply. The SELECT *Perron rule*: compute one eigenvector `z⁺` at any order class, then
   reverse every edge joining vertices of opposite sign. This gives the unique class O⁺ that passes the λ₊ test
   (`docs/moonshots/select/REPORT.md`, findings 1–2; the theorems `select`, `chain` and P are in Lean).
2. **Long descents.** Steps are exponential in the bit size: the `U_k` family needs k/2 moves under *any* move
   sequence. Acceleration is unavoidable, and this is the crux.
3. **Coxeter windows.** The number of shifts until signs stabilize. This only matters for frame-type tests and is
   avoided below.

## 2. A two-test criterion at one order [PROVED in Lean: `Frames/TwoTest.lean`, `two_test_iff_U` (commit dd475a9)]

**Claim.** For connected B of wild type, B is mutation-acyclic ⟺ there is an order σ such that, with U = U(B,σ) and
λ₊ the left ρ-eigenvector of c_U:
* **(i) sign test:** λ₊ has no zero entry and StOk(U, η·sgn λ₊) for some η = ±1;
* **(ii) root frame:** U = LᵀVL for some acyclic Euler form V and integral L whose columns are real roots of V.
  Equivalently (Igusa–Schiffler), U lies in the signed braid orbit of an acyclic Euler form.

**Proof sketch.**
* **(⇐)** No zero entries in λ₊ = (ℓ⁺∘L)/a forces Q (the quiver of V) to be connected. Q is wild because the
  Coxeter polynomials agree.
  * For large m, sgn Φ^m L e_k = sgn ℓ⁺(Le_k) = sgn(a)·sgn λ₊(e_k) (Perron limit, `lem:psigns`(c)).
  * So with g = η·sgn(a), the rows r_k = gΦ^mLe_k satisfy StOk. Lemma `lem:shift` turns this into a certificate,
    and Proposition `prop:cert` concludes.
* **(⇒)** The τ-shift lemma (`lem:tau`, Lean `select_exists_lambda_cls`) gives a seed whose c-vector frame L
  satisfies StOk(U, sgn(ℓ⁺∘L)), where sgn(ℓ⁺∘L) = sgn(a)·sgn λ₊.
* By SELECT the order class is O⁺. So the algorithm checks (i) and (ii) at **one** order class.

**Soundness is free.** Any sequence of braid moves that reaches an acyclic Gram matrix gives a root frame. So,
given (i), *any* reduction heuristic gives sound YES answers. Only completeness and halting depend on the strategy.

**Evidence.**
* `simple-poly/fn_test.py`, `braid_bfs.py`, `crit_batch.py` on the 24 decided rank-4 batch quivers: 0 mismatches.
  * 13 of the 18 NO quivers fail (i) at every order, so they are rejected with no search.
  * The other 5 NO quivers pass (i) at some order, but no acyclic form appears in the braid orbit (BFS with entries
    ≤ 12).
  * All 6 YES quivers reach an acyclic form at an order passing (i).
* Fomin–Neville Q (NO) passes (i) at its proper orders (3,0,1,2) and (3,0,2,1), with ρ = φ⁴ ≈ 6.854. Its braid orbit
  has no acyclic form up to entries 16 (2,354 states). Its partner Q' has ρ ≈ 17.06, so the congruence is at a
  different order.
* The BFS is bounded, so this is evidence, not proof.

## 3. The crux: braid reduction in polynomial time

At O⁺ we must decide (ii) in time poly(n, s). The natural strategy is ψ-guided braid descent with acceleration and
a budget:
* `ψ = λ₊ − uλ₋` for generic u, from the slice chamber theorem.
* Repeatedly apply the braid move that lowers the total ψ-height.
* Answer YES at an acyclic Gram matrix, and NO when stuck or when the budget runs out.

**Candidate simple accelerations.**
* **(a) Euclid steps.** A power σ_a^k of a single braid generator on an affine pair (Gram entry ±2) is linear in k,
  so k comes from one floor division. Hyperbolic pairs (|entry| ≥ 3) shrink geometrically. Finite pairs take ≤ 3
  steps.
* **(b) Periodic fast-forward.** When a block of moves repeats with the Gram matrix of the active block unchanged,
  its action on the other vectors is a fixed unipotent matrix M (quadratic in k). Find the exit time by repeated
  squaring plus bisection, or by solving the quadratic.
  * This handles Ã₂-type stretches, where no pair is affine, without any classification of affine types.

**Open lemma (the poly bound).** At O⁺ of a mutation-acyclic wild B, the descent with (a)+(b) reaches an acyclic
Gram matrix within poly(n, s) macro-steps. ACCEL-R proves n¹³X² macro-steps for its own strategy and macros; the
question is whether simple macros keep a polynomial count.

## 4. Proposed phases

1. **DONE: the two-test criterion is in Lean** (`two_test_sound`, `two_test_complete`, `two_test_iff_U`, `sign_test_from_U`,
   `two_test_complete_U`, which puts σ in Λ(B) and passes the λ₊ test for every left ρ-eigenvector). Standard axioms only;
   the closure check passes with `--strict`.
2. **Experiments.** Implement ψ-descent at O⁺ with (a), then (a)+(b). Measure macro counts against bit size on:
   * the `U_k` family;
   * deep mutations of random wild acyclic quivers (large entries);
   * built Ã₂/D̃₄ stretches;
   * the NO quivers (how they get stuck).
3. **Poly bound.** Prove it, or write a prover prompt with the measured data, then formalize in Lean.

## 5. Anticipated potential (LLL analogy) [mine, on paper, 2026-11-30; to be tested]

**Setting.** The basis is w_1..w_n with heights h_a > 0. A move at (a,a+1) on the pair (x,y) with g = G_{a,a+1} is
* **forward:** (x,y) ↦ (y, x'), with x' = ±(x − g y);
* **inverse:** (x,y) ↦ (y', x), with y' = ±(y − g x).

**Position-weighted product.** Take P4 = Σ_a c_a log h_a with weights decreasing in position (c_a − c_{a+1} = 1), the
analogue of LLL's product of prefix Gram determinants.

**Forward descending moves.** Put α = h_y/h_x and β = h_{x'}/h_x < 1. Then ΔP4 = (c_a − c_{a+1}) log α + c_{a+1} log β.
* **g ≥ 2, x' = x − gy positive:** α < 1/g ≤ 1/2, so ΔP4 ≤ −log 2, a constant-factor drop.
* **g ≥ 3, sign-flipped x':** α < 2/g ≤ 2/3, so ΔP4 ≤ −log(3/2).
* **g = 2, flipped:** α can be close to 1. This is exactly the affine arithmetic progression x' = 2y − x.
  * A Euclid jump compresses the whole run, and the jumped height is < min(h(δ), H − h(δ)) ≤ H/2. So it halves.
  * Check that the weighted form still drops when the jump is counted as one step.
* **|g| = 1 (finite pairs):** α can lie in (1,2). Then ΔP4 ≈ (c_a − c_{a+1}) log α > 0 is possible, so the potential can
  rise.

**Inverse moves are the wrong direction for these weights.** ΔP4 = c_a log β − (c_a − c_{a+1}) log α with α = h_x/h_y < 1,
so P4 can increase. Either restrict the move rule to one direction (as LLL only makes swaps satisfying the Lovász
condition), or use weights that depend on the direction. Experiments must show whether one-direction descent stays
complete.

**Expected shape of the speed proof.**
* Every macro-step with |g| ≥ 2 (including Euclid jumps) lowers P4 by at least a constant.
* Moves with |g| = 1 group into simply-laced episodes:
  * finite (Dynkin) episodes have polynomially many moves (at most the number of positive roots), with a bounded rise
    in P4;
  * affine (Ã/D̃/Ẽ) episodes need a fast-forward. This matches ACCEL-R's PD and PSD macros.
* P4 is at most poly(bits) at the start and at least −poly at the YES endpoint (slice-simple heights; J bound).
* Together these would bound the number of macro-steps by a polynomial.

## 6. Experiment results (2026-11-30, `simple-poly/REPORT.md`, commit c0b70bc)

* **Correctness:** the two-test procedure gave no wrong answer on 1401 instances with known truth (1146 YES,
  255 NO). There were no criterion failures, and O⁺ is the only λ₊-passing order that reaches acyclic.
* **Euclid steps (a) suffice on every family; fast-forward (b) is never needed.** Inside every affine stretch (Ã₂,
  Ã₃, D̃₄, Kronecker), the first-found descent reaches a pair with G = 2, and one Euclid jump takes the whole stretch.
* **Macro-steps:** at most 53 at X up to 3454, growing like log X.
* **Relative sign:** rel=+1, i.e. J = ψU⁻¹ψᵀ > 0, is needed. With rel=−1 the descent gets STUCK on YES instances.
* **Potential:** P3 = Πh_a never rises, and it drops by a constant factor over every window of n macro-steps (worst
  ×0.62). Endpoint heights are ≥ 10^(−2X). This suggests about n²X macro-steps.
* **Single steps can stall** (near-swaps with a tiny pivot), so no per-step potential works. One-direction and
  Lovász-type rules are incomplete. The forward-first rule with inverse fallback, and the best-relative-drop rule, are
  complete.
* **Next:** a prover prompt for the window lemma (P3 drops by a constant factor per n macro-steps) and the endpoint
  lower bound.
