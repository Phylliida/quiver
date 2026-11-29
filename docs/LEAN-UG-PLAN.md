# Lean plan: the polynomial-time procedure, axiom-free

Goal (user, 2026-11-28): everything proved in Lean with only `propext`, `Classical.choice`, `Quot.sound`.

## Done (`lean/QuiverMutation/UGCharge.lean`, standard axioms only)
* `L_fire_ge`, `L_fire_ge_add`: the charging scalar of a witness never decreases at a legal firing and grows
  by at least the fired value inside the witness.
* `L_start_le`, `neg_le_L_end`: the two-sided estimate over an interval in which every witness node fires.
* `count_bound`, `charge_count`: at most `2m + 2` such intervals when `M^(m+1)·Bn < (M+1)^m`.
* `phase_count`, `step_count`: a play cut into phases, every phase but the last charged to a witness from a
  family `W`, has at most `(|W|·(2m+2) + 1)·P` steps if each phase has at most `P` steps.

## Still needed for UG with polynomial `c(r)`
1. **Witness vectors.** Every minimal non-PSD principal subset `K` of a symmetric GCM is connected, has
   `|K| ≤ 10`, and carries an integral `v` with `1 ≤ v ≤ M = 10!·3^10`, `Σ_{i∈K} v_i A_ij ≤ −1`.
   * `|K| ≤ 10` is the classification of hyperbolic diagrams. It rests on the classification of connected
     PSD symmetric GCMs (Dynkin and affine; Smith's theorem). Mathlib has only `ADEInequality`.
   * The bound on `v`: LP vertex plus Cramer, after truncating weights at 3.
2. **Phase length.** A positive-firing play on a finite-type component has at most `|Φ⁺| ≤ max(r², 120)`
   firings (it is a reduced word). This needs the finite root system and its size, again via the ADE
   classification.
3. **The concrete strategy** (`REDUCE` of `docs/STOPPING-CONDITION.md`): define it, and prove that its phases
   satisfy the hypotheses of `step_count` (the invariant: every node of `P` has fired and has position ≤ 0).
   Affine components: existence of a legal play to exhaustion or a T-position (finite, since height drops).
4. **Integration.** Feed `U_r(X) = c(r)(X+1)` into `Accel.accel_count` (already in Lean) and the caps.
5. **Complexity statement** (optional, larger): a cost-model theorem in the style of `DecideCost.lean`, which
   would also need the closed-form affine macro.

## Update (round 10): items 1–2 now have elementary proofs
`docs/adjacent-descent/PROVER-INSIGHTS.md` round 10:
* item 1: minimal non-PSD sets have at most 16 nodes, by explicit test vectors on a few subgraphs (a 1-2-6
  tripod, cycles, the star `(2;1,1,1,1)`, a `D̃` tree); charging vectors with `M = 16!·3^16`;
* item 2: positive definite plays have at most `C(s+3,3)` firings, by degree-3 interpolation on the integral
  norm-2 vectors (no root systems; only `x ≠ 0 → xᵀAx > 0` on integer vectors is needed).
Plan: formalize item 2 first (cleanest), then the graph lemma of item 1, then the charging vectors (LP vertex,
or `v = ±adj(A_K)·1` if `A_K⁻¹ ≤ 0` can be shown).

## Progress 2026-11-28 (night)
* `UGFinitePlay.lean`: **item 2 done** (`play_length`: at most `(s+1)³` firings; standard axioms only).
* **Witness vectors without LP/Perron.** The inequality `Σ_{i∈K} v_i a_ij ≤ −1` (with `v ≥ 0`) survives adding
  edges or heavier weights. So it suffices to give explicit integral vectors on the *patterns* that the round-10
  case analysis produces. All patterns have one, verified exactly, with **largest entry 231** (so `M = 231`):
  pair of weight `≥ 3`; weight-2 pair plus a pendant; `C_g` plus a pendant (`g = 3..8`); `K_{1,5}`; `K_{1,4}` plus
  a pendant at a leaf; the trees `T(1,2,6)`, `T(1,3,4)`, `T(2,2,3)`; `D̃_{d+4}` plus a pendant (`d = 1..9`, at a
  leaf or an interior path vertex). Data: `docs/lean-ug/witvecs.json` (script `witvec2.py`).
  (In the one-branch-vertex case, a non-PSD `T(a,b,c)` contains `T(1,2,6)`, `T(1,3,4)` or `T(2,2,3)`, by the
  inequality `Σ 1/(arm+1) < 1`; the PSD ones get explicit `u > 0` with `Au ≥ 0`.)
* **Remaining for item 1:** the structural lemma "a connected non-PSD GCM contains one of the patterns (as a
  subgraph with weights at least the pattern's)". It is elementary graph theory (shortest cycles, trees,
  branch vertices, arm lengths), likely to be done via Mathlib's `SimpleGraph`, and it is the largest piece
  left in UG.

## Progress 2026-11-28 (late night, after compaction)
* `UGStrategy.lean`: **UG strategy theorem done** (`ug_strategy`, standard axioms). From `P = ∅`, height
  `h₀ ≤ μ·B`, node heights `≥ μ`: the phase strategy reaches a T-position with at most
  `n + (n+1)·(n+1)^d·(2m+2)` selections, `m = M·(⌊log₂(M·B)⌋+1)` (`mexp`, via `(M+1)^M ≥ 2M^M`), and at
  most as many macro blocks. Hypothesis: every non-PSD set contains a nonempty set of `≤ d` nodes with a
  witness of bound `M` (the pattern lemma, `d = 10`, `M = 231`). `|W| ≤ (n+1)^d` by `card_small`.
* `AccelUG.lean`: **bridge done** (standard axioms, modulo the pattern lemma).
  * `MacroUG` is an honest macro-step: a nonempty play against a PSD subset `P ⊆ S`, stopping at the first
    T-position or when `P` is exhausted. The old `sys` counted any whole play as one macro-firing.
  * `sysUG` / `call_map`: runs with these reductions are runs of `sys`, so `accelr` applies.
  * `red_ug`: the strategy on `↥S` with the Gram matrix reduces `y` with `≤ ubd |S| B` PSD macros. The
    segment from one selection to the next is one PSD macro (`group_steps`).
  * `accel_run_ug`: from every valid state with heights `≤ H₀`, a complete run that ends at `Π_φ`, with
    `c ≤ nX + Σ_{r<n} ubd(r,B)(nX+1)` macro-steps, `X = log₂(H₀/h_min)`, `H₀ ≤ h_min·B`.
* `UGPattern.lean`: the pattern lemma, being formalized by the helper per `docs/lean-ug/PATTERN-PLAN.md`
  (classification-free case analysis, 17 patterns, `≤ 10` nodes, `M = 231`).

## Road to "mutation-acyclicity is in P" in Lean (after the pattern lemma)
1. **Polynomial descent count at a good value.** Instantiate `accel_run_ug` with `B := Q` (wild acyclic),
   `φ := φ_u` (`u` δ-good), `h_min :=` the simple-root lower bound of `Gstar.heights`, and `H₀ :=` the initial
   height bound. Prove `log(H₀/h_min) ≤ poly(n, log β)` (Lemma `caps` in log form, from `Sizes`, `NuBound`,
   `Liouville`). Result: the number of macro-steps is polynomial.
2. **Macro computability.** PD components: `UGFinite.play_length` (`≤ (r+1)³` firings). Affine components:
   the closed-form macro (prover prompt `PROVER-PROMPT-AFFINE-MACRO.md`, pending).
3. **Exact arithmetic.** The heights are in `ℚ(ρ^{1/(2n+1)})`; the all-integer version is the prompt
   `PROVER-PROMPT-RATIONAL.md` (pending).
4. **Cost-model theorem** in the style of `DecideCost.lean`, but with bit sizes: a `Costed` procedure that is
   correct and polynomial. `DecideCost` is unit-cost RAM with an exponential bound, so it does not suffice.

## Update: pattern lemma done; UG and the ACCEL-R count are unconditional (2026-11-28)
* `UGPattern.lean` (1481 lines, by the helper): `pattern_lemma`. Every non-PSD principal subset of a symmetric
  GCM contains a nonempty set of `≤ 10` nodes with a witness of bound `231`. `ug_strategy_uncond` is UG with no
  hypothesis beyond `GCM`. The plan's step 5 (global acyclicity) turned out to be unnecessary; see
  `docs/lean-ug/PATTERN-NOTES.md`.
* `AccelPoly.lean`: `pat_gram`, `accel_run_poly`, `accel_poly'`, `accel_at_good'`, with no pattern hypothesis.
* `AccelUG.pd_play_length`: a play against a positive definite set has at most `(|P|+1)³` firings.
* `Tests/Axioms.lean` lists these. Scan of the whole library: 8378 constants, standard axioms only.
* Next on the road to P: items 1–4 above. Item 1 (caps in log form) is the next one that can be done now.
