# Blueprint: "mutation-acyclicity is in P" in Lean

Status 2026-11-29. Everything below must use only the standard axioms.

## Already in Lean (standard axioms)
* UG with polynomial bounds, classification-free: `UGPattern.ug_strategy_uncond`.
* ACCEL-R with honest macro-steps, polynomial count: `Accel.accel_run_poly`, `accel_poly'`, `accel_at_good'`.
  A macro-step is a thick move or a PSD macro (`MacroUG`). PD macros have at most `(|P|+1)³` firings
  (`pd_play_length`).
* The exact SELECT theory (Theorems `select`, `chain`, P), Theorem A (certificates), the checker, and
  `decideC` (exponential, unit-cost).

## Item 1. Caps in log form (done up to closed-form constants)
Goal: at a δ-good grid value, an explicit natural `BN n β` with `log₂ BN = poly(n, log β)` such that the
hypothesis `max_a |ψ(e_a)| ≤ η·h_*·BN` of `accel_at_good'` holds.
1. `ratio_le` (real algebra, Q-frame). For a real root `x` with `ℓ^±(x) ≠ 0`:
   `|φ_u(x)| ≤ √u·√(|ℓ⁺y⁺|)·√K·(r^{-1/2} + r^{1/2})`, with `K = |ℓ⁺(x)ℓ⁻(x)|/|ℓ⁺y⁺|` and `r = u|ℓ⁻(x)|/|ℓ⁺(x)|`.
2. `K_transport`: `K(Q, L e_a) = K(U, e_a)` (`L c_U = Φ L`, `ℓ⁻ = χ(y⁺, ·)`), so `K ≤ Kc n β` by `KBound.K_le`.
3. `r` in input terms: with `λ₊ = κ₊ ℓ⁺∘L` and `λ₋ = κ₋ ℓ⁻∘L` (Lemma `scale`), `r_a = |λ₋(e_a)|/(s²|λ₊(e_a)|)`.
   For adjugate-row `λ±`: `|λ±(e_a)| ≤ X₁` (sizes) and `≥ X₁^{1−n}` (Liouville). `s ∈ [1, ρ]`.
4. `δ ≥ δ_*` (Lemma `goods` with `lower`(a), in `Sizes`); `nuLow` closed form.
5. Closed form `BN` and `log₂ BN ≤ poly`. Model it on `SimpleComputable.XN` / `closed_le_XN`.

**Done (`AccelCaps.lean`, standard axioms):** `ratio_le`, `accel_caps` (caps via `K_a`, `r_a`), `K_transport`
(`K_a ≤ Kc n β'`), `r_eq` (`r_a = |λ₋(e_a)|/(s²|λ₊(e_a)|)`), `accel_input` (caps from `lo ≤ |λ±(e_a)| ≤ hi`,
`1 ≤ s ≤ R`). What remains, with the algorithm: the bounds `lo, hi` for adjugate-row `λ±` (`AdjBounds`,
`liouville_poly`), and the closed form with its log bound.

## Item 2. Affine macro
The math is done (round 13, R13.2: elementary, via negative-level sorting, shears and a prefix family). An
empirical audit is running (`docs/moonshots/polytime/affine-elem/`). Lean comes later: its correctness proof
is elementary but long (finite root list modulo δ, shears, uniqueness of the sorting action, prefix family).

## Item 3. Exact arithmetic
The math is done (round 13, R13.1). **Done in Lean:**
* `ExactRoot.dominance_test`: `CoeffPos f(a+X) ↔ a > ρ`;
* `ExactSign.sign_oracle`: exact sign, including zero, of `G(t)` from a rational `a` near `t`. Liouville goes
  through the block-cyclic matrix `cyc`.
* `ExactSearch.bisect_spec`, `floorSearch_log`.

Remaining: the least-exponent certificate search and the bit size of `c^u` (poly + `u log ρ`; the exponent
may be exponential, so `‖c‖^u` is not enough). The pieces to formalize were:
* `D(a) ⟺ a > ρ`: positivity of the coefficients of `f(a+X)`, using dominance over real parts. Mathlib has
  polynomial factorization over ℝ into linear and quadratic factors.
* The sign oracle: Liouville for algebraic integers `F(t)` of degree `≤ nq` (`Liouville.lean`,
  `LiouvillePoly.lean` exist), plus a derivative bound for the evaluation error.
* Exact floor by binary search. Least-exponent certificate search, with powers reduced modulo `f`.
* Bit-size bound for `K^u` via `adj(I − ZK)/det(I − ZK)`.

## Item 4. Bit-cost theorem
* **Cost model.** Unit-cost operations together with a bit-size invariant: every integer handled has at most
  `poly(n, log β)` bits. Total bit time is then (unit ops) × poly. Extend the `Costed` monad of
  `DecideCost.lean` with a size bound carried in the proofs, not in the data.
* **Program, computable Lean.**
  * SELECT: winding order (`WindingOrder.lean`), spectral type, `λ±` sign tests (via the sign oracle).
  * For each grid value `j`, ACCEL-R with caps `T_cap`, `E_*`:
    * thick moves;
    * REDUCE (PSD tests of `≤ n × n` integer matrices by fraction-free elimination);
    * PD macros by simulation;
    * affine macros by the elementary algorithm.
  * The certificate: the least `m`, then `Certify` by the existing checker.
  * The finite/affine (UNIT) branch: the one-vertex extension algorithm (round 12). Its correctness needs
    Seven's admissible-companion facts, which are not yet in Lean.
* **Correctness.**
  * YES: by the checker (existing).
  * NO: at the good grid value the exact run equals the real-number run (the sign oracle is exact), which ends
    within the caps (items 1 and 2 with `accel_at_good'`) and certifies (Theorems `selectdecide`, `certexists`).
* **PSD tests without elimination.** `A_P` is PSD iff no `K ⊆ P` with `|K| ≤ 10` carries a witness
  `v ∈ [1, 231]^K`. One direction is `UGPattern.pattern_lemma`; the other holds because a witness gives
  `vᵀAv < 0`. The search is polynomial (`O(r¹⁰)` sets times a constant `231¹⁰` vectors) and needs no new
  proof. A practical implementation would use fraction-free elimination instead, which would need its own
  correctness proof.
* **Order of work:**
  1. item 1;
  2. the sign oracle and root isolation (item 3);
  3. the cost model and computable ACCEL-R with REDUCE and PD macros;
  4. the affine macro in Lean;
  5. the certificate stage;
  6. SELECT;
  7. the UNIT branch (Seven).
