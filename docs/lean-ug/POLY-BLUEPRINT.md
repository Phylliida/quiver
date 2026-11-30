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

## Item 4, step 3: computable ACCEL-R (design, 2026-11-29)
Done so far: `UGRel.ug_rel` (UG for every legal run) and `AccelRel.red_rel` (any legal REDUCE run is a chain of
`≤ ubd` PSD macros).
* **A. Oracle and basic queries** (`AccelImpl.lean`).
  * `Oracle φ`: exact `sign φ(v)` and `sign(φ(x)φ(y) − 2φ(a)φ(b))` (the thick test), with costs. It is
    instantiated later by `ExactSign.sign_oracle`.
  * Computable `normPos`, comparisons, top, positive pairs, `macroNew`. The Euclidean quotient comes from
    `floorSearch` on `[0, 2E*+1]`, with predicate `φ(x − bδ) ≥ 0`.
* **Entry cap `E*`.**
  * The implementation aborts when an entry exceeds `E*`, which bounds all bit sizes at every parameter.
  * At the good parameter, Lemma `caps`(a) applies: with `C` the coordinates of the `e_a` in the chamber basis,
    `|C| ≤ R = H₀/h` and `det C = ±1`, so `w₀ = ±adj C` has entries `≤ (n−1)! R^{n−1}`. Every positive root of
    height `≤ H₀` then has entries `≤ n! Rⁿ`. The true quotient lies in `[0, 2E*]`.
* **B. REDUCE.**
  * The selection fires the least positive node.
  * The PSD test is the witness search.
  * Blocks are simulated with fuel `(r+1)³ + 1` (`pd_play_length`). If the fuel runs out, `P` is singular: call
    the affine macro on the component of the selected node. Its spec: the endpoint of a legal play inside `C`,
    stopping at the first T-position or at exhaustion, given as an existence statement.
  * The output is a legal relational run, so `red_rel` gives `≤ ubd` macros.
* **C. Main loop** with a macro-step budget, by well-founded recursion on `(budget, |I|)`. Sub-calls return
  `{b // b ≤ budget}`. NoProgress aborts.
* **D. Assembly.** At the good parameter with `budget ≥ T_cap`, the implementation follows a `Call` of
  `sysUG` (double induction, as in `accel_exists_ug`). So it succeeds, ends at `Π_φ` (`accel_end`), and uses
  `≤ T_cap` macro-steps (`accelr` via `call_map`). At every parameter its cost is `poly × budget`.
* **Progress (2026-11-29).** Stage A (`AccelImpl`) and stage B (`AccelReduce`, `AccelReduceProof.reduce_correct`)
  are done. The PSD test is `UGTest.psdTest_iff`.
* **Stage C design.**
  * `accelC budget I Γ` charges 1 per thick move and `k + 1` per episode, by well-founded recursion on
    `(budget, |I|)`. Sub-calls return their remaining budget as a subtype.
  * Entry cap `E`: abort if an entry exceeds `E`. This gives the bit sizes, and `divK ∈ [0, 2E+1]` at the good
    run.
  * At the good run the charge is `c + #episodes`. Counting the episodes is `cost_le` with `U ≡ 1`, on a copy
    of the system whose reductions count `1`, so `#episodes ≤ n(B + 1)`.
* **Stages C/D done (2026-11-29).**
  * `AccelLoop.accelC`: the main loop.
  * `AccelLoopProof.accel_impl`: the loop follows a run of `sysUG2`.
  * `accel_impl_poly`: with any budget `≥ c`, `c ≤ nX + Σ(ubd(r,B)+1)(nX+1)`, the computable loop returns the
    simple system `Π_φ`.
  * Hypotheses still to discharge:
    1. `hcap`: entries `≤ E` and `DivOK` at the good run (Lemma `caps`(a), entries via `w₀ = ±adj C`);
    2. `hAff`: `AffSpec` for the affine macro (the helper is formalizing it in `lean/QuiverMutation/Affine/`);
    3. a concrete exact oracle from `ExactSign`, `ExactRoot`, `ExactSearch` and the `LinAlg` charpoly/adjugate;
    4. cost bounds: `accelC`/`reduceC` cost `≤ poly × budget`.
  * After that: the outer algorithm (SELECT, grid values `s_j`, certificate stage, UNIT branch) and the
    top-level theorem.
* **LinAlg kit (helper, done):** `LinAlg/` gives the Berkowitz charpoly, the adjugate polynomial matrix
  `adj(XI − A)` and the determinant, equal to Mathlib's, with cost `O((n+1)⁸ (bits E + 1)²)` and explicit bit
  bounds.
* **Transport layer (found 2026-11-29).**
  * The proofs run ACCEL-R in Q-coordinates (acyclic `Q`, functional `φ_u`). The algorithm knows only the
    input: the companion `U` at the selected order, with Gram `U + Uᵀ` (quasi-Cartan, not a GCM), and
    `ψ = sλ₊ + s⁻¹λ₋`.
  * We need **equivariance**: for an isometry `L` (`Lᵀ cartan(Q) L = U + Uᵀ`) with `ψ = η φ_u ∘ L`, `η > 0`,
    every piece of the computable loop commutes with `L`:
    * pairings, firings, `macroNew`/`divK`, the thick test, the T-test, the PSD test (equal Gram matrices);
    * the oracle answers: `sign ψ(v) = sign φ_u(Lv)`.
  * So `accelV` in input coordinates equals `L⁻¹ ∘ accelV(Q, L·Γ)`.
  * Entry caps must hold for input-frame entries. Use the same `w₀ = ±adj` argument with the chamber basis in
    input coordinates (`L⁻¹w₀`).
* **Concrete oracle.**
  * List polynomials over ℤ with `eval` matching `Polynomial.aeval`.
  * `λ±(e_a)` as polynomials in `ρ^{±1} = t^{±q}` (`LinAlg` adjugate).
  * `ψ(v)·t^{N}` as an integer polynomial `G_v(t)`.
  * `t` approximated by bisection with `D(a^q)` (Taylor shift of the `LinAlg` charpoly), then
    `ExactSign.sign_oracle`.
* **Concrete oracle done (2026-11-29, `ExactOracle.lean`, standard axioms).**
  * `rootTest_iff` and `bracket_spec`: exact bracketing of `t = ρ^{1/q}` from the integer charpoly.
  * `signOf_spec`: the exact sign of `V` from any integer coefficient list `G` with `G(t) = t^M V`.
  * `psiF` (descent functional from the adjugate data `B_k`, row `r`) with `eval_Gv`, `eval_Gquad`.
  * `mkOracle`: an `Accel.Oracle (psiF Bs r q j t)`, with costs `signCost`.
  * Still to connect: `psiF` equals `s λ₊ + s⁻¹ λ₋` with `λ±` adjugate rows (left eigenvectors), and through
    `L` it is `η φ_u` (proportionality to `ℓ±∘L`). That connection is part of the transport layer.
* **Transport layer done (2026-11-29, standard axioms).**
  * The computable defs are generic over the pairing `A`: `macroNewC O A`, `thickC O A`, `posR A`, `fireAt A`,
    `tposC O A`, `reduceC O A`, `accelC O A affM cap E Ub`. The cap test `cap` is a parameter; the algorithm uses
    `capOK E` in its own frame. The Q-frame proofs instantiate `A := cartan B`.
  * `AccelTransport.lean`: `FrameChange A A' T φ ψ η` (`Tᵀ A T = A'`, `ψ = η φ∘T`, `η > 0`). Every primitive commutes
    with `Γ ↦ T∘Γ`, and so does the loop: `accelC_tr`. This needs `cap (T∘Γ) = cap' Γ` and
    `affM (T∘Γ) = T∘affM' Γ`, but no inverse of `T`.
  * `AccelInput.lean`:
    * `accel_input_run`: the input-frame loop follows `accel_impl_poly`.
    * `hcap_in`: the entry cap in input coordinates, through the chamber basis `T⁻¹w₀ = ±adj(w₀⁻¹T)`.
    * `accel_input_good`: at a good `u`, the input-frame loop `accelC O' (U+Uᵀ) affM' (capOK E) E Ub` from
      `normPos ψ e_a` returns `T⁻¹Π_φ` within `n log₂B + n(ubd(n,B)+1)(n log₂B+1)` charged steps, for
      `E ≥ B·n!·max(1,B)ⁿ`.
  * Still open in this layer:
    * the affine macro must be generic over `A` and come with its equivariance lemma (`haff`);
    * `hψ` for `mkOracle`'s functional `psiF`.
* **Caps inside REDUCE and the cost of the loop (2026-11-29, standard axioms).**
  * `simBlock` and `reduceC` test `cap` at every step. When `simBlock` runs out of fuel it reports completion on
    a state that fails the cap, so the affine macro only receives capped states. The good run is unaffected:
    heights only drop along partial runs (`PRun.height_le`).
  * `AccelCost.lean`:
    * Every oracle query made from a capped state has entries `≤ qV = (n²a + 8)(E+1)³`, with `|A_ij| ≤ a`.
    * Per-primitive costs.
    * `cost_reduceC_le`: `≤ b · cRedStep`.
    * `cost_accelC_le`: on **every input**, the loop with budget `b` on `I` costs
      `≤ cIter · ((b+1)(|I|+1) + |I|)`, by a two-part induction (successful calls `≤ cIter·((b−b')(|I|+1)+|I|)`).
    * Hypotheses: oracle calls on `qV`-small vectors cost `≤ C_o`, and the affine macro on capped states costs
      `≤ C_a`.
  * Not charged, as noted in the module doc: the done-test and the cap test cost `O(n⁴)` per call.
  * Remaining cost inputs:
    * `C_o` for `mkOracle` on `qV`-small vectors (`signCost` with the bit sizes);
    * `C_a` for the affine macro (helper);
    * closed forms for `E`, `Ub` and the budget, and `a` from `U + Uᵀ`.
* **Oracle cost on small vectors (2026-11-29, `ExactCost.lean`, standard axioms).**
  * Sizes of list-polynomial operations.
  * `G_v` has length `≤ 2N+1` and norm `≤ W = 2·len·n·V·β`. `G_xG_y − 2G_aG_b` has length `≤ 4N+2` and norm
    `≤ 3W²`.
  * `signCost_le`: the charge is monotone in length and norm.
  * `cost_lin_le` / `cost_quad_le`: every `mkOracle` query on vectors with entries `≤ V` costs
    `≤ oracleCost = signCostB … (4N+2) (3W²)`.
  * With `V = qV(n, a, E)`, this discharges `hlin`/`hquad` of `cost_accelC_le`.
  * Still to do: an explicit polynomial bound on `signCostB` in the bit sizes, which needs `Nat.size` estimates.

## Outer algorithm: plan (2026-11-29)
`decideP B`: polynomial-time, sound through the existing checker (`checkC` / `Certificate.check`, as in
`decideC_correct`). For each candidate order `σ` (SELECT):
1. **Spectral data.**
   * `U = companionAt B σ`, `Φ = reflProd (U+Uᵀ) simple`, `f = charpoly Φ` (`LinAlg` Berkowitz), and the adjugate
     coefficients `Bs` of `adj(XI − Φ)` (`LinAlg.adjC`).
   * Bracket `ρ` and `t = ρ^{1/q}` (`Exact.bracket_spec`).
   * Unit branch (`ρ = 1`, finite/affine): Seven's companions, still missing in Lean.
2. **Functional.**
   * `λ₊` = row `r₊` of `adj(ρI − Φ) = Σ_k B_k ρ^k`, and `λ₋` = row `r₋` of `adj(ρ⁻¹I − Φ)`, with rows chosen
     nonzero by exact zero tests.
   * Every row is a multiple of the left eigenvector (`AdjEigen.adjugate_simple_eig`), but the relative sign of
     `λ₊`, `λ₋` against the normalization of `Transport.transport` (`lp + lm = χ(x₀,·)`, `χ(x₀,x₀) > 0`) is
     unknown. **Try `ε ∈ {±1}` (`ψ = s λ₊ + ε s⁻¹ λ₋`) and the overall sign `±ψ`** (`TheoremBpT` already uses
     `−ψ`). That costs a factor 4.
   * Needed: `psiF` with two rows `r₊ ≠ r₋` allowed and the sign `ε` (extend `Gv`: `mono(N+e) w ± mono(N−e) w`),
     plus an oracle for `−ψ` (negate `lin`; `quad` is unchanged).
   * **`hψ` lemma:** for some `ε`, sign `±` and `κ`, `ev(±psiF_ε) v = η·ev (phiU sd u) (T v)` with `η > 0` and
     `u = −κ₋/(κ₊ s²)`. Ingredients: `adjugate_simple_eig`, `Transport.transport`, `DerivedModel.transport_axis`.
3. **Grid.** `s_j = t^j`, `j < J = poly`. The select/chain theory gives a δ-good `u(s_j)` at the right order
   (Theorems `select`, `chain`, P; check which Lean statements give `hgood` with explicit `δ`).
4. **ACCEL-R.** `accelC O' (U+Uᵀ) affM' (capOK E) E Ub budget univ (normPosC-start)` with the closed-form `E`,
   `Ub`, budget (`accel_input_good`). The cost on every input is `cost_accelC_le` plus `ExactCost.oracleCost`.
5. **Certificate.**
   * From the returned `Γ''` (`T Γ'' = w₀ Δ` up to order), compute the least `m` with sign-coherent
     `Γ''`-coordinates of `c^m e_k` (`Certexists.certexists_plus/minus`; round-13 least-`m` search, sizes via
     `adj(I−ZK)/det(I−ZK)`).
   * Then `checkC`. Soundness is the checker; completeness is `accel_input_good` + `certexists`.
6. **Top level.** `decideP_correct : (decideP B).val = true ↔ MutationAcyclic B` and
   `decideP_cost ≤ poly(n, log β)`. The cost needs log-size bounds for `Bn`, `E`, the Liouville data and
   `oracleCost` (`Nat.size` estimates).
* **ψ link done (2026-11-29, `PsiLink.lean`, standard axioms).**
  * `adj_coxeter_inv`: `adj(ρ⁻¹I − Φ)` is rank one along `y⁻ℓ⁻ᵀ`, from `ρ⁻¹I − Φ = (−ρ⁻¹Φ)(ρI − Φ⁻¹)` and
    `adj_coxInv`.
  * `adjugate_conj`, `conj_rank_one_apply`.
  * **`psiF_phiU`**:
    * Hypotheses: `hgram`, `hcox`, adjugate data `Bs` with `adj(μI − Φ_in) = Σ_m B_m μ^m`, `t^q = ρ`, and
      nonzero `ρ`/`ρ⁻¹` rows `r₊`, `r₋`.
    * Conclusion: signs `σ, ε ∈ {±1}` and `κ, A > 0`, independent of `j`, with
      `σψ_j = t^j κ · φ_{A/t^{2j}} ∘ L` for every grid index `j`.
  * So one of the four sign choices satisfies `hψ` of `accel_input_good`, with `η = t^jκ` and `u = A/t^{2j}`.
  * The oracle for `σψ` is `mkOracle`, or `Oracle.neg` of it.
* **Affine macro (helper) committed:** `Affine.affMacro A O S y`, generic over `A`, with
  `affMacro_affSpec` (`AffSpec` at `cartan B`). `accelC` passes `affM (I.erase y) y` to `reduceC`.
  `AccelAffine.accel_input_affine` plugs the macro in; its only remaining hypothesis is the macro's frame change
  (helper working on it).
* **Grid done (2026-11-29, `Grid.lean`):** `exists_good_grid`.
  * With `t^{2n+1} = ρ`, i.e. `q = 2n+1`, and any `A > 0`, some `j ≤ 2n` makes `u_j = A/t^{2j}` `δ`-good, with
    `δ = log ρ/(2(2n+1))`.
  * Proof: Lemma `goods` and `tu(m,i) = ρ^{2m} tu(0,i)`.
  * With `psiF_phiU`, this gives `hgood` and `hψ` of `accel_input_good` at one of `4·(2n+1)` (sign, grid)
    choices.

## Status and next steps (2026-11-29, evening)
**Correctness chain in Lean** (all with standard axioms):
1. `candidate` / `seedOrder` give the order `σ` and `L` (`hgram`, `hcox`, roots, generation).
2. `psiF_phiU` gives the signs and `σψ_j = t^jκ φ_{A/t^{2j}}∘L`.
3. `exists_good_grid` gives a `δ`-good `j ≤ 2n` with `q = 2n+1`.
4. `accel_input_affine`: the computable input-frame loop with `Affine.affMacro` returns `T⁻¹ Π_φ` within the
   polynomial budget.

Note `η√u = κ√A`, which does not depend on `j`.

**Cost:** `cost_accelC_le` on every input, plus `oracleCost`. The affine macro's cost on every input is still open.

**Open, in order:**
1. **(helper, running)** A fueled affine macro `affMacroF A O X S y`. It needs a cost bound on every input and
   `AffSpec` under heights `≤ hmin·2^X`. This needs R1 (completeness of the fast path) and R2 (polynomial
   parameters).
2. **Closed-form constants.** `Bn` (from `accel_input`'s `hBn`): `Kc(n,β')`, `ν_low`, `lo/hi` for the adjugate rows
   (`AdjBounds`, `liouville_poly`), `R ≥ s = t^j`, a lower bound on `log ρ` for `δ`, and `β` from `candidate`
   (`Σ b² ≤ n + tr Φ_in`). Then `E`, `Ub`, the budget, and `log₂` of each bounded polynomially.
3. **SELECT.** Polynomially many candidate orders `σ` (check `WindingOrder.lean` and the select/chain/P theorems).
4. **mkOracle inputs.** The `LinAlg` charpoly and adjugate (`Bs` with `hBs`), the bracket of `t`, the matrix `c` with
   eigenvector `w` (Liouville), and the rows `r±` by exact zero tests.
5. **Certificate stage.** The least `m` (`certexists_plus/minus`) and `checkC`.
6. **UNIT branch** (`ρ = 1`: finite/affine). This needs Seven's companions.
7. **Top level:** `decideP_correct`, `decideP_cost`.
* **Fueled affine macro done (2026-11-29, helper + coordinator, standard axioms).**
  * `Affine.affMacroF A O S y X`:
    * cost on every input `≤ CFP n a (size E) X Co`, an explicit polynomial (`cost_affMacroF_le_poly`), for
      oracle calls on vectors `≤ Vq n a E X` costing `≤ Co`;
    * frame change: `affMacroF_tr`;
    * correctness: `affMacroF_affSpecH_le` (`AffSpecH` at `H = φ(Γ₀ y)` under heights `≤ h_min 2^X`), proved
      through R1, the completeness of the fast path (`Complete1–7`).
  * `reduce_spec`, `reduce_correct` and `accel_impl` now need only `AffSpecH S y Γ₀ (φ(Γ₀ y))`, because partial-run
    heights only drop.
  * **`AccelAffineF.accel_input_affineF`**: the input-frame loop with `affMacroF` and fuel `X` (`B ≤ 2^X`) returns
    `T⁻¹Π_φ` within the polynomial budget.
  * Still to do for the macro: tie `Vq n a E X` to the oracle size used by `ExactCost`, and combine its cost with
    `cost_accelC_le`.
* **Oracle inputs done (2026-11-29, `OracleData.lean`):** `seed_oracle_inputs`.
  * `fch = berk n Φ_in` is monic of degree `n`, with root `ρ`, and dominates its complex roots (`sd.maximal`).
  * `c = Φ_in` has eigenvector `L⁻¹y⁺`.
  * `S = rowS Φ_in` (`eig_le_rowS`: `ρ ≤ rowS − 1`).
  * Together these give all hypotheses of `mkOracle` with bracket `[0, S]`.
* **Combined cost (`AccelCostF.cost_accelC_affF`):** the loop with `affMacroF` costs at most
  `cIter n Co E (CFP n a (size E) X Co) Ub · ((b+1)(|I|+1)+|I|)` on every input.
* Helper running: closed-form caps (`CapsClosed.lean`).
* **Closed-form caps done (2026-11-29, helper, `CapsClosed.lean`, standard axioms).**
  * `Caps.caps_closed_height`:
    * takes the seed data, `hroots`, and `|U i k| ≤ βin` for the companion at the selected order;
    * gives, at `psiF_phiU`'s signs and `exists_good_grid`'s `j`, the cap `|σψ_j(e_a)| ≤ H` with `H` exactly the
      `caps_height` expression at `Bn = BnC n βin`;
    * also gives the seed weight bound `wT n βin`.
  * `size_BnC`: `Nat.size (BnC n β) ≤ 103 (n+1)⁵ (size β + 1)`.
  * Ingredients:
    * `cC^{1−n} ≤ |λ±(e_a)| ≤ cC` (`adj_rows`, `adjVal_lower`);
    * `ρ − 1 ≥ (Λ+1)^{1−n}`, which gives `δ`;
    * `inv_nuLow_le`.
* **End to end at a seed order (2026-11-29, `SeedRun.lean`, standard axioms):** `seed_run`.
  * Setting: seed data of an acyclic connected wild quiver, `L`, `U` with `|U| ≤ βin`, the adjugate data from
    `LinAlg.adjC`, and `t^{2n+1} = ρ`.
  * Conclusion: there exist rows `r±`, signs `σ, ε` and `j ≤ 2n` such that, for any exact oracle of `σψ_j`, fuel
    `X` (`BnC ≤ 2^X`), cap `E ≥ BnC·n!·max(1,BnC)ⁿ` and `Ub ≥ ubd(r, BnC)`, the computable input-frame loop with
    `affMacroF` returns `Γ''` with `LΓ'' = w₀Δ` within `n log₂BnC + n(ubd(n,BnC)+1)(n log₂BnC + 1)` charged
    steps.
  * `log₂ BnC = O((n+1)⁵ log βin)`.
  * Its cost on every input is `cost_accelC_affF`.
  * Remaining for the top level:
    * the certificate stage, i.e. a quantitative least `m`;
    * SELECT, i.e. getting from the input to a seed order;
    * the UNIT branch;
    * assembling `decideP`, including instantiating the oracle (`seed_oracle_inputs` + `mkOracle`/`Oracle.neg`)
      and its polynomial cost.
* **Certificate stage done (2026-11-29, helper, `CertStage.lean`, standard axioms).**
  * The `∃ w₀` of `accel_input_good` / `accel_input_affine(F)` / `seed_run` is unconstrained, so those
    conclusions are weak. `accel_input_good_at` / `accel_input_affineF_at` pin `w₀` to `gstar`'s chamber frame.
  * `CertStage.cert_stage` (setting of `seed_run`) gives:
    * the full run conclusion;
    * a triangular obtuse chamber order `π'`;
    * entries of `P⁻¹c^m e_k` at most `ρ^{|m|}·BnC` for every `m`;
    * the `λ₊` test: at every `m` with `cCⁿρ² < ρ^{2m}` the certificate `cert U P hU g' m τ` passes
      `Certificate.check (Uᵀ − U)`;
    * the `λ₋` test: the same at `−m`.
  * `cert_stage_plus/minus`: the check passes at `mStar` and at some `m₀ ≤ mStar` with entries `≤ Rc`.
  * Sizes: `Nat.size mStar ≤ 11(n+1)³(size β+1)` and `Nat.size Rc ≤ 113(n+1)⁵(size β+1)`.
  * `Reachable` is not needed: `gset_core` and `check_of_signs` use only that the `r_k` are real roots
    (`chamber_order`).
  * Entries at `mStar` itself are not polynomial (e.g. Kronecker with `b ≥ 3`).
  * **Algorithm design:**
    * a capped doubling search `m = 1, 2, 4, …`: compute `c^m e_k` by repeated squaring, then `checkC`. The first
      success has `m ≤ 2m₀`, so entries are `≤ ρ^{2m₀}BnC ≤ (Λ²cCⁿ)²BnC`;
    * stop when entries exceed that cap;
    * the permutation `τ` and the sign `g'` are existential in `cert_stage`, so the algorithm must compute them,
      e.g. order by sign pattern and try both `g'`. This still needs a lemma.
* **SELECT done (2026-11-29, helper, `SelectLambda/SelectSigns/SelectStage.lean`, standard axioms):**
  `select_stage`.
  * `candidates B'` is computable, with length `≤ 1`. It computes:
    * `o₀ = Sel.lambdaOrder B' 0 ∈ Λ(B')`, by winding step (2) (`kap_period`) and Bellman–Ford;
    * the exact Perron signs `Sel.perronSign`, via `Exact.signOf`;
    * the Perron-rule linear extension `Sel.perronExt`.
  * For skew connected `B'` mutation equivalent to a connected wild acyclic `B⁰`, that order is a seed order
    (`SeedHyps`, the hypotheses of `seed_run` / `cert_stage`) and passes the `λ₊` test (`PassPlus`).
  * Theorem M and Theorem 2 are not used.
  * Every linear extension of a passing orientation works (`isTransport_sameOr`, `stOk_sameOr`).
* **Remaining for the top level:**
  * computing the certificate's `τ`, `g′`, and the capped doubling search over `m`;
  * the `ρ = 1` UNIT branch (finite/affine; Seven) and non-connected inputs (componentwise);
  * `decideP` assembly: SELECT, then sign/row/grid loops (`4·n²·(2n+1)` runs), then ACCEL with `mkOracle`, then the
    certificate and `checkC`;
  * correctness: soundness from the checker, completeness from `select_stage` + `cert_stage`;
  * total polynomial cost.

## decidePW: the procedure for connected wild inputs (2026-11-29, helpers, standard axioms)
* `RawO` refactor (d57e2bd): the loop and the fueled macro run on a spec-free oracle.
* `DecideWild*.lean`:
  * `decidePW_sound`: `true` implies `MutationAcyclic`, through the checker.
  * `decidePW_complete`: for connected `B'` mutation equivalent to a connected wild acyclic seed, the answer is
    `true`.
  * Steps of `decidePW`:
    1. SELECT, then the Berkowitz charpoly and adjugate;
    2. `4n²(2n+1)` (rows, signs, `j`) runs of `accelC` with `Exact.rawOracle`;
    3. the triangular order (`tri_order`), the Neumann-series inverse, and the capped doubling search over `m`;
    4. `τ` = the stable sign partition, then `checkC`.
* **Cost:** `cost ≤ (n+s+3)^269 + (n+s+3)^23 · 2^((n+s+3)^14)`, with `s = size(maxAbs B')`.
  * The exponential term is the checker's real-root test (`isRealRootC`, descent with fuel = height).
  * Certificate entries have polynomial *bit size* but exponential *value*, and plain descent can take that many
    steps (Kronecker-type components).
  * **Open: a polynomial-time real-root test** for certificate rows. Options:
    * an accelerated descent, in the spirit of ACCEL-R (Euclid-like jumps on rank-2 blocks);
    * a soundness proof that skips the root test, because the rows come from the run's reflections.
  * SELECT is not charged yet (no costed `candidates`).
* **Other open items:**
  * the UNIT branch (Dynkin/Euclidean seeds; BGZ/Seven);
  * disconnected inputs (componentwise, as in `decideSimpleC`; `disconnected_split`, `mutationAcyclic_glue`).
* **Costed SELECT done (2026-11-29, helper, `SelectCost.lean`):**
  * `candidatesC` (value equal to `candidates`), with cost `≤ 2^19 (n+1)^18 (size β+1)^3`;
  * every integer handled has `≤ 4(n+1)³(size β+1) + 1` bits (`select_bits`);
  * `decidePWS` is `decidePW` with SELECT charged (`val_decidePWS`, `cost_decidePWS_le`).
  * So for connected wild inputs the only non-polynomial cost left is the checker's real-root descent
    (`PROVER-PROMPT-REALROOT.md`).
* **Real-root test solved mathematically (R14, prover-logs-13).**
  * Plan: a classification-free formalization.
    * gap from `pattern_lemma`, with constant `ε < 1/231`;
    * positive definite folds from `pd_play_length`;
    * affine folds, reusing the fueled affine macro or a direct alcove fold;
    * terminal acceptance by the mixed-sign norm argument.
  * Then `checkC′` with the new test, value equal to `checkC`, and `decidePW′` with polynomial cost.

## The finite/affine branch and the top level (2026-11-29, late; standard axioms)

**Wild branch, now polynomial.** The root-test helper replaced the exponential descent in the checker
(`RootTest.lean`, `CheckRoot.lean`, `DecideWildRoot.lean`).
* `rootTestC_iff`: the test accepts exactly the real roots.
* `cost_decidePW'_poly`: the cost is at most `PolW' n s = 2^19(n+1)^18(s+1)^3 + (n+s+3)^269 + (n+s+3)^122`.

**UNIT branch: the mathematics is complete** (R12.1, Seven's companions, all from `thmP`/`seedOrder`):
* **Companion facts.**
  * `UnitAdmissible.cGram_admissible`: the c-vector companion is admissible.
  * `UnitPSD`: it is positive semidefinite when the Cartan form is, and every seed has `|b| ≤ 2`.
  * `UnitUnique.admissible_unique`: admissible companions are unique up to signs (no connectivity needed).
* **Blocking.**
  * `UnitBlockCycle`: a blocked source game closes a non-oriented chordless cycle through `v` (`block_cycle`).
  * `ancestor_cycle`: every positive vertex with a nonzero strict ancestor lies on such a cycle. This closes a
    gap in the round-12 claim that the positive vertex is unique.
  * `UnitBlock.blocking_radical`: such a cycle carries an isotropic vector.
* **The isotropic invariant** `RadAt S v` (`UnitRad`).
  * It survives every mutation away from `v`.
  * It gives positive definiteness off `v`, corank at most 1, and the transfer to the pivot.
  * `UnitBase.rad_base`: it holds at some vertex of every seed of finite or affine type.
* **The pivot.**
  * `UnitPivot.pivot_aT`: the explicit companion `Dmat` is the true one up to signs.
  * `UnitPivotGame.dform_mutate`: the pivot form survives the second game (green keeps the signs, red flips
    `k`).
  * `game2_noblock`: the second game never blocks.
* **Restriction** (`UnitRestrict`). Intermediate games on proper vertex sets reduce to full games on
  `restrictM`. `cartan_restrict_pd` makes the Cartan form of the acyclic part positive definite.
* **Interface** (`UnitCompSys`).
  * `CompSys B` packages the invariants the algorithm needs.
  * `compSys_of` builds it for every input of finite or affine type, by relabelling the c-vector companions.

**Top level** (`DecideConn`, `DecideComp`, `DecideTop`), parametrized by a finite/affine decider `D`:
* **Connected inputs.** `decideConnC_iff` runs `D` and `decidePW'`. An acyclic seed is either positive
  semidefinite (`compSys_of`) or wild (`isWild_of_not_psd`).
* **Splitting.** `mutationAcyclic_iff_split` splits along a closed vertex set, using computable submatrices.
* **Components.** `decideCompC_iff` decides any skew input by recursing over connected components.
  `cost_decideCompC_le` bounds the cost by `n((n+1)^4 + PD + PolW')`.

**Remaining.**
* A helper is writing the computable algorithm `decideUnitC`, with soundness, completeness from `CompSys`, and
  a cost bound.
* Then the final assembly: `decideP := decideCompC decideUnitC` and a closed-form cost bound.

## DONE: mutation-acyclicity is in P (2026-11-29, commit 6afc763, standard axioms)

`DecideFinal.mutationAcyclic_in_P`. For every skew-symmetric `B : Mat n`:
* `(decidePoly B).val = true ↔ MutationAcyclic B`;
* `(decidePoly B).cost ≤ (n + size(maxAbs B) + 3)^272`.

How the procedure is assembled:
* `decidePoly = decideP unitDecider` recurses over connected components (`decideCompC`).
* On each component it runs `decideUnitC`, the one-vertex extension algorithm (helper, `UnitAlgo*.lean`).
  Its cost is `64(n+2)^9(s+1)`.
* If that rejects, it runs the wild decider `decidePW'`.

The exponent 272 comes from loose bounds in the wild branch. `PROVER-PROMPT-PRACTICAL.md` (v2, after R15)
asks for an `Õ(n⁸L²)` algorithm.

## Spectral gap in Lean (2026-11-29, commits 2124349, 3bb0027)

**Phase A: the gap** (`WildGap.lean`).
* `SpectralData.rho_ge_gap`: `ρ ≥ 1 + 1/231`. The certificate is the pattern-lemma witness, used as a
  `WildPSD` not-positive certificate.
* `wild_gap` and `coxRoot_ge_of_not_psd` are the corresponding statements for wild and non-PSD quivers.

**Phase B: the exponent cap** (`WildGapCert.lean`).
* `least_thr_le_mGap`: the least certificate exponent is at most
  `mGap ≤ 820(n+1)³(size β + 1)`, a polynomial value (`mStar` is exponential).
* `cert_thr_gap`: the certificate-stage threshold holds at `mGap`.

**Effect on cost, once wired in (estimate).**

| Term | Now | With the cap |
|---|---|---|
| certificate search | `Z^25` | `Z^18` |
| root-test term of `PolW'` | `Z^122` | `Z^115` |

The headline `272` stays: `costP ≤ Z^269` is set by the ACCEL-R run.

| Factor of `costP` | Bound |
|---|---|
| iteration (`cIter`) | `Z^201` |
| budget | `Z^59` |
| choices | `Z^6` |

**Next lever for 272.** The ACCEL-R run itself: oracle cost, iteration cost and budget. This is where the
DESCENT-prompt results (linear macro-step bounds) would enter.
