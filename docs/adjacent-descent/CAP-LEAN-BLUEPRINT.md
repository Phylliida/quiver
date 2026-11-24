# Blueprint: a Lean proof of `EntryBoundOK` for CAP's explicit cap

2026-11-24. This is a planning document; no Lean source was edited. The notes behind it are in
`cap-lean-journal.md`. The numeric gate is `cap/lean_cap_gate.py` (run it with `python3 -I`).
The paper proof is `CAP.md`.

## 0. Target and verdict

**Already proved, with standard axioms only.** File `lean/QuiverMutation/UserImpl/`:
* `adj_capped_halts` (AdjModel.lean:751): the capped program always halts.
* `adj_yes_capped` (AdjYes.lean:86): its YES answers are sound.
* `capped_iff_of_entryBound` (AdjNo.lean:174) and `is_mutation_acyclic_adj_capped_iff` (AdjNo.lean:183):
  the cap changes nothing once `EntryBoundOK E n β` holds.

The missing theorem:

```lean
/-- ⌈c(n)⌉, where c(n) = n⁶/2 + 3n⁵/2 + 15n⁴/2 + 15n³/4. -/
def capExp (n : ℕ) : ℕ := (2*n^6 + 6*n^5 + 30*n^4 + 15*n^3 + 3) / 4
/-- CAP's closed-form cap Ē = (n(1+β))^⌈c(n)⌉ (CAP §8). -/
def capE (n β : ℕ) : ℕ := (n * (1 + β)) ^ capExp n

theorem entryBoundOK_capE (n β : ℕ) : EntryBoundOK (capE n β) n β
```

`EntryBoundOK E n β` is `EntryBoundOKAt E n β (sageS n)` (AdjNo.lean:153, 159). It quantifies over all
`n`, so `n = 2` is in scope: the wild Kronecker quivers `b ≥ 3`. CAP's Lemma 9 assumes `n ≥ 3`; this plan
also covers `n = 2`.

**Verdict on the constant.**
* CAP's `E = (n(1+β))^⌈c(n)⌉` survives, with margin. With the chain below (§2):
  `ln E_Lean / (⌈c(n)⌉·ln(nA)) ≤ 0.945` for every `n ≥ 2`, `β ≥ 1`. The worst case is `(n,β) = (2,1)`,
  which is outside the scope anyway. In scope the ratio is `≤ 0.849` for `n = 2` (where `β ≥ 3`),
  `≤ 0.702` for `n ≥ 3`, and it tends to about `0.51` as `n` grows.
* **No change to the Sage diff** (CAP §8) is needed.
* The previous journal feared that only `(5.02n²+2.27n+0.61)ℓ` of slack was available. That slack belongs
  to CAP's own chain. The Lean chain is better at leading order, `n⁶/4` against `n⁶/2`, for two reasons
  (§2):
  * the Lean bound `nuLow` is quadratically better than CAP's `ν_*`;
  * `K_le` replaces CAP's `ξ_*`.

  So the existing lossy adjugate bounds `n!·c^n` are affordable.

**One sharpening is mandatory.** `gstar` (Gstar.lean:133) bounds the weights of the slice quiver by
`wT n β = n + n(1+β)ⁿ`. This bound has no square root, and it uses `β` of `B0` instead of the trace of
`c`. With it, the chain fails for every `n ≥ 2`; the ratio reaches `23.6` at `n = 50` (variant `L0` of the
gate). The fix (M4) is small: a slice quiver `secQ B0 k` has exactly the weights of `B0`.

## 1. Route (T-versions only)

The route uses no `DerivedModel` and no `[D.Extra]` lemma. Every lemma cited below was checked by grep to
carry no `[D.Extra]` argument.

```
InScope + AdjBeaconOK(sageS)
 └ M1 CapSetup: frame L to B0, κ±, η, u; Sage rows a,b (M0.1); weights |B0| ≤ β₀ (M3)
    ├ M0 genericity ∀x, tu x ≠ u            (s² ∉ ℚ(ρ); degree n+1 > n)
    ├ M2 window: L·C i = ε₀·w·k, k ≥ 0, Σk ≤ H₀/h_min      (axis_chamber, reach_inv)
    ├ M5 good u' ∈ (uρ⁻², u], δ ≥ δ_low                  (goods)
    ├ M4 gstar_sec at u': simple heights ≥ min δ 2·√(nuLow n β₀·|ℓ⁺·y⁺|)·√u'
    ├ M6 Π'-coordinates of L e_a ≤ capHt                 (abs_coord_le, K_le, adjVal_lower)
    ├ M7 ≤ n section moves k' → k: Π-coordinates ≤ (1+β₀)ⁿ capHt = capRfr
    ├ M3' |g_v|∞ ≤ A^{n−1}·capRfr·β₀ = capG              (M⁻¹ = U⁻¹MᵀV, SecFrame Gram)
    ├ M8 Liouville in ℚ(ρ, 2^{1/(n+1)}) by a Kronecker matrix: H₀/h_min ≤ capRbar
    └ M9 assembly: entries ≤ capRbar·capG = capEL;  M10 capEL ≤ capE;  M11 final
```

**On WHY-THE-BEACON-WORKS §7 (the chamber of `ψ` is the open simplicial cone `{f(π) > 0, π ∈ Π}`).** §7 is
exactly why M2 and M6 need lower bounds **only on Π** (resp. `Π'`), and never on other positive roots.
* Every positive root is an `ℕ`-combination of Π. So `f ≥ h` on Π gives `Σ k_v ≤ f(β)/h`.
* In Lean this is already built in. `axis_chamber` gives `PosSys = WPos B w = w·(nonnegative real roots)`,
  and `abs_coord_le` (SmallWild.lean:59) is the coordinate bound.
* So no new work is needed. In particular CAP's Lemma `heights` for all of `P` is never needed:
  `gstar`'s simple-root form suffices, and M8 needs Liouville only at the `g_v`.
* It does not shorten any other step.

## 2. The Lean constant chain and the numeric check

Notation: `A = 1+β`, `Θ = nAⁿ`, `ℓ = ln(nA)`, `d = n(n+1)`. New file `UserImpl/Cap/CapConst.lean`:

```lean
noncomputable def capTheta (n β : ℕ) : ℝ := n * (1 + β) ^ n
def capB0 (n β : ℕ) : ℕ := Nat.sqrt (n + n * (1 + β) ^ n)          -- weights of B0 and its slices
noncomputable def capCB (n β : ℕ) : ℝ := 2 * n * (1 + β) ^ n + 1    -- ≥ |ρ'| + entry bound of c, c⁻¹
noncomputable def capX1 (n β : ℕ) : ℝ := n.factorial * capCB n β ^ n -- adjugate entries (norm_adjVal_le)
noncomputable def capXv (n β : ℕ) : ℝ := capX1 n β ^ n               -- |λ₊(e_a)|, |λ₋(e_a)| (adjVal_lower)
noncomputable def capDelta (n β : ℕ) : ℝ :=
  1 / ((capTheta n β + 1) ^ (n - 1) * (4 * (2 * n + 1)))             -- δ-goodness, from rho_sub_one_ge
noncomputable def capHt (n β : ℕ) : ℝ :=                              -- Π'-coordinates (M6)
  (2 ^ ((1:ℝ)/6) * capTheta n β + 1) * Real.sqrt (capXv n β * Kc n β) /
    (min (capDelta n β) 2 * Real.sqrt (nuLow n (capB0 n β)))
noncomputable def capRfr (n β : ℕ) : ℝ := (1 + capB0 n β) ^ n * capHt n β          -- M7
noncomputable def capG (n β : ℕ) : ℝ := (1 + β) ^ (n - 1) * capRfr n β * capB0 n β -- M3'
noncomputable def capRbar (n β : ℕ) : ℝ :=
  3 * capX1 n β ^ 2 * (3 * n * capG n β * capX1 n β ^ 2) ^ (n * (n + 1) - 1)          -- M8
noncomputable def capEL (n β : ℕ) : ℝ := capRbar n β * capG n β
```

Comparison with CAP (leading orders in units of `ℓ`):

| quantity | CAP | Lean chain | source of the difference |
|---|---|---|---|
| `ln(1/ν)` | `ν_*`: `n⁴` | `nuLow n β₀`: `n⁴/2` | `nuLow` raises to the power `n`, not `2(n−1)` (NuBound.lean:25) |
| `ln(1/ξ)` | `ξ_*`: `2n³` | `ln Kc`: `n³` | `K_le` (KBound.lean:49) normalizes at `(k₀,k₁)`; see M6 |
| `ln X₁` | `n² − 2` | `n² + n − 1` | `n!·c^n` (existing) against `(n−1)!(2Θ)^{n−1}` |
| `ln(1/h)` | `n⁴/2 + n³/2` | `n⁴/4 + n³` | |
| `ln R_fr` | `n⁴/2 + n³` | `n⁴/4 + n³` | |
| `ln E` | `n⁶/2 + 1.5n⁵` | `n⁶/4 + 1.25n⁵` | |

**Symbolic Lemma 9′ (`n ≥ 3`, `A ≥ 2`).** These steps are the analogue of CAP's Appendix. They use
`ln n ≤ ℓ − ln 2`, `ln A ≤ ℓ − ln 3`, `ln(1+β₀) ≤ nℓ/2` (CAP Appendix, step 1), `ln 3 ≤ 0.62ℓ` and
`ln 3n ≤ 1.23ℓ`:
```
ln capCB ≤ nℓ,  ln capX1 ≤ (n²+n−1)ℓ,  ln capXv ≤ (n³+n²−n)ℓ,  ln Kc ≤ (n³+n²)ℓ,
ln(1/nuLow n β₀) ≤ (n⁴/2 + 2.5n² − 0.5n)ℓ,  ln(1/capDelta) ≤ (n²−n+2)ℓ,
ln capHt ≤ (n⁴/4 + n³ + 3.25n² − 0.75n + 2)ℓ,  ln capRfr ≤ (n⁴/4 + n³ + 3.75n² − 0.75n + 2)ℓ,
ln capG ≤ (n⁴/4 + n³ + 3.75n² + 0.75n + 1)ℓ,
ln capEL ≤ (n⁶/4 + 1.25n⁵ + 6.75n⁴ + 8.5n³ + 2.98n² + 0.23n)ℓ.
```
* The gap `c(n)ℓ − that` is `(n⁶/4 + 0.25n⁵ + 0.75n⁴ − 4.75n³ − 2.98n² − 0.23n + 0.61)ℓ`.
* This is `> 148ℓ` at `n = 3`, and it is increasing in `n`.
* Use the exact form `ln Kc = n ln n + ln A + n ln(n!·cBound^n)`. The inequality `n ln n + ln A ≤ nℓ`
  needs `n ≥ 1`.

**`n = 2`.** Here `ln(1+β₀) ≤ nℓ/2` fails by `½ln 2`, so treat `n = 2` separately. It is a one-variable
inequality in `A`, and its ratio is decreasing in `A`:

| β | 1 | 2 | 3 | 10 | → ∞ |
|---|---|---|---|---|---|
| ratio | 0.945 | 0.877 | 0.849 | 0.816 | 0.757 |

* **Recommended:** prove it for `β ≥ 1` with exact constants. The margin is 17 nats at `β = 1`.
* **If that is painful:** first prove `InScope β B σ → n = 2 → 3 ≤ β`. In rank 2, mutation only negates
  `b`, and wild means `b² − 2 > 2`. That costs about 80 lines and raises the margin to 72 nats.

**Numeric gate** (`cap/lean_cap_gate.py`, `n = 2..50`, `β = 1..10¹⁰⁰`, log-space):
* Variant `CAP` reproduces CAP's table: `log₁₀E(5,3) = 14048.7`, `(6,2) = 30963.8`, `(3,1) = 777.2`.
* Variant `LR` is the recommended chain above. Worst ratios: 0.945 at `(2,1)`, 0.849 at `(2,3)`, 0.702 at
  `n = 3`, 0.511 at `n = 50`. For example `log₁₀ E_Lean(5,3) = 9777`.
* Variant `LZ` drops the square-root trick of M6. It fails at `(2,1)` (1.065) and passes otherwise. Use it
  only together with the rank-2 lemma above.
* Variant `L0` keeps `gstar`'s `wT` bound. It fails for `n ≥ 2` and grows with `n`.
* Variant `L2` sharpens the adjugate bound to `(n−1)!c^{n−1}`. It is not needed: worst ratio 0.731.

**Allowed extra loss.** Any extra slack an implementer introduces in `ln capG` must stay below about
`(1−ratio)·⌈c(n)⌉ℓ/d`:
* `n = 2`: about 3 nats at `β = 1`, and 12 nats at `β = 3`;
* `n = 3`: about 36ℓ;
* in general: about `n⁴ℓ/4`.

**Recommendation.**
* Keep CAP's `E` and the Sage diff of CAP §8 unchanged.
* Fallback, only if some milestone is forced into a loss above these margins (none is expected): use the
  exponent `2⌈c(n)⌉`. The program-side diff then changes only in its exponent, to
  `2*ceil(n^6/2+3*n^5/2+15*n^4/2+15*n^3/4)`, and `capExp` changes to match.
* A fallback cannot rescue a route that loses at leading order (like `L0`). Such losses must be fixed in
  the proof.

## 3. Milestones

Sizes are new Lean lines, estimated; "risk" means the risk to the schedule. Proposed new files go under
`lean/QuiverMutation/UserImpl/Cap/`. The plan edits no existing file: the sharpened `gstar` goes into a
new file.

### M0. Step 0: genericity at Sage's `s` (`CapGeneric.lean`)

**M0.1 Sage rows are adjugate rows; entries lie in `ℚ(ρ)`.**
```lean
theorem echelon_eq_adj_row {M : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hsimple : M.charpoly.rootMultiplicity ρ = 1) {v : Fin n → ℝ} (hv : Mᵀ *ᵥ v = ρ • v)
    (hech : IsEchelon v) :
    ∃ r k0, adjugate (scalar (Fin n) ρ - M) r k0 ≠ 0 ∧
      (∀ j < k0, adjugate (scalar (Fin n) ρ - M) r j = 0) ∧
      v = (adjugate (scalar (Fin n) ρ - M) r k0)⁻¹ • fun j => adjugate (scalar (Fin n) ρ - M) r j
theorem echelon_mem_adjoin (Mz : Mat n) ... :
    ∀ k, v k ∈ IntermediateField.adjoin ℚ {ρ}     -- for M = toReal Mz
```
* It is applied twice:
  * `vp` with `M = c`;
  * `vm` with `M = c⁻¹ = coxPow _ (-1)` at the same `ρ`. Left eigenvectors of `c` for `ρ⁻¹` are left
    eigenvectors of `c⁻¹` for `ρ`. Then both rows are integer polynomials in `ρ`, which M8 needs.
* Uses:
  * `adjugate_simple_eig` (AdjEigen.lean:79): the rank-one form, so rows are proportional to `ℓ`;
  * `IsEchelon` (Model.lean:296) and `IsEchelon.eq_of_eq_smul` (No.lean:280);
  * `EigenOK` (Model.lean:327) and `eigenOK_lambda` (No.lean:123), giving `lp = sd.ρ` and `lm = sd.ρ⁻¹`;
  * `charpoly_coxInv'` (CoxInv.lean:46): `ρ` is a simple root for `c⁻¹` too;
  * Mathlib `RingHom.map_adjugate`, for `ℚ⟮ρ⟯` membership.
* New: the lemma itself and the choice of a row `r` with `y_r ≠ 0`.
* Size: 150. Risk: low.

**M0.2 Degrees.**
```lean
theorem finrank_adjoin_two_rpow (n : ℕ) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {(2:ℝ) ^ ((1:ℝ)/(n+1))}) = n + 1
theorem finrank_adjoin_root_le {Mz : Mat n} {ρ : ℝ}
    (hρ : (Mz.charpoly.map (algebraMap ℤ ℝ)).IsRoot ρ) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {ρ}) ≤ n
theorem sageS_sq_not_mem (hρ : ...) : sageS n ^ 2 ∉ IntermediateField.adjoin ℚ {ρ}
```
* Uses Mathlib:
  * `IntermediateField.adjoin.finrank` (FieldTheory/IntermediateField/Adjoin/Basic.lean:468);
  * `Polynomial.IsEisensteinAt.irreducible` (RingTheory/Polynomial/Eisenstein/Basic.lean:230) or
    `irreducible_of_eisenstein_criterion` (…/Eisenstein/Criterion.lean:176), with Gauss's lemma to pass
    from ℤ to ℚ. Note that `X_pow_sub_C_irreducible_of_prime_pow`/`_of_odd` (KummerExtension.lean:136/104)
    cover only special `n+1`;
  * `minpoly.dvd`, and `IntermediateField.finrank_le_of_le`-style monotonicity, which gives
    `n+1 ≤ n`, so no divisibility argument is needed.
* New: all of it. Note `sageS n ^ 2 = 2^{1/(n+1)}` (`Real.rpow_natCast_mul`).
* Size: 120. Risk: low–medium (Eisenstein/Gauss plumbing).

**M0.3 Genericity.**
```lean
theorem cap_generic (S : CapSetup B σ ψ) : ∀ x, tu S.sd x ≠ S.u
```
This is stated on the bundle of M1; M1 is built before M0.3 but needs only M0.1.
* Proof: suppose `tu x = u`.
  * `ev_phiU_tclass` (GenSection.lean:604) gives `φ_u(tclass x) = 0`.
  * Put `β := L⁻¹ tclass x`. It is integral: `det_isUnit_of_gram`, CoxConj.lean:38.
  * Then `ψ(β) = 0`, that is `s²·vp(β) + vm'(β) = 0`, with `vp(β), vm'(β) ∈ ℚ⟮ρ⟯` by M0.1.
  * `vp(β) = κp·ellP(tclass x) ≠ 0`, by `pq_ne_zero` (GenPSet.lean:355) and `tclass_isRealRoot`
    (ProjRoots.lean:125).
  * Hence `s² ∈ ℚ⟮ρ⟯`, which contradicts M0.2.
* Uses `DescentT.transport` (DescentT.lean:40), `tu` (StdChamber.lean:88) and `phiU` (Slices.lean:39).
* Size: 120. Risk: low.

**Bonus.** It needs no extra work. `capped_iff_of_entryBound` gives `∃ b, AdjReturns …`, so M11 already
proves that **the uncapped program halts at the best class at the default `s`**; it is "Not covered"
today. If this is wanted before M9, re-run the proof of `theoremB_at_adj` (AdjNo.lean:277) with M0.3 in
place of `exists_generic_s` (DescentT.lean:128): about 80 lines, low risk.

### M1. The setup bundle (`CapSetup.lean`)

```lean
structure CapSetup (B : Mat n) (σ : Equiv.Perm (Fin n)) (ψ : Fin n → ℝ) where
  B0 : Mat n;  sd : SpectralData B0;  L : Mat n
  hB0 : IsSkew B0 ∧ UpperLabelled B0 ∧ IsConnected B0 ∧ IsWild B0
  hL : IsTransport B0 (companionAt B σ) L
  κp κm u η : ℝ;  hu : 0 < u;  hη : η ≠ 0
  hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)
  r k0 r' k1 : Fin n            -- Sage rows (M0.1): vp = a/a_k0, vm' = ±b/b_k1
  hnorm : u = |ellP sd ⬝ᵥ toReal L *ᵥ e k0| / (sageS n ^ 2 * |ellM sd ⬝ᵥ toReal L *ᵥ e k1|)
  ...
theorem capSetup_exists {β} (hin : InScope β B σ) (hψ : AdjBeaconOK (companionAt B σ) (sageS n) ψ) :
    Nonempty (CapSetup B σ ψ)
```
* Uses:
  * `InScope`, `AdjBeaconOK` and `beaconOfR` (AdjNo.lean:145, 76, 68);
  * `isTransport_of_inLambda'` (ProperOrders.lean:146), for `n = m+1`; the case `n = 0` is vacuous;
  * `IsTransport` (AnyClass.lean:25);
  * `spectralData_nonempty` (SpectralExists.lean:108);
  * `eigenOK_lambda` and `eigenOK_theoremB` (No.lean:123, 245), for the sign rule;
  * `DescentT.transport` (DescentT.lean:40), for `κp·κm < 0`;
  * `Bounds.scale` (Bounds.lean:543), if `χ(zp,zm)` is needed;
  * `charpoly_eq_of_conj` (CoxConj.lean:22), or the first conjunct of `theoremB_at_adj`.
* New: the bundle; the formulas `η = s·κp` and `u = −κm/(s²κp)`; and `hnorm`, which follows from
  `vp k0 = 1` and `|vm' k1| = 1`.
* Size: 250. Risk: medium (sign bookkeeping: the flip of `vm` in `beaconOfR`, and the sign `ε₀` of `η`).

### M2. Window and Π-coordinates (CAP Lemmas 1.2 and 2) (`CapCoords.lean`)

```lean
theorem visited_coords (S : CapSetup B σ ψ) {k w} (hPos : PosSys S.B0 (phiU S.sd S.u) = WPos S.B0 w)
    {C} (hC : Visited (companionAt B σ) ψ C) (i : Fin n) :
    ∃ x : Vec n, (∀ v, 0 ≤ x v) ∧ S.L *ᵥ C i = (if 0 < S.η then 1 else -1) • (w *ᵥ x) ∧
      (∑ v, (x v : ℝ)) * hmin S w ≤ max_j |ψ j|
```
Here `hmin S w := min_v |η|·φ_u(w e_v) > 0`.
* Uses:
  * `Visited.reach` (AdjModel.lean:1006) and `Visited.heightInv`/`HeightInv` (AdjModel.lean:1043/1026);
  * `reach_inv` (AdjDescent/Correct.lean:137), which gives `L Γ a ∈ PosSys`. For `η < 0`, apply it to
    `−ψ` via `astep_neg` (AdjNo.lean:205);
  * `axis_chamber` (GenSection.lean:928), for `PosSys = WPos B0 w`, positivity on `w e_a`, `SecFrame`, and
    the section `k`;
  * M0.3, for `hugen`.
* New: the bookkeeping and the sum `Σ x_v φ(w e_v) = φ(L C i)`. This is the simplicial-cone principle
  of §1.
* Size: 150. Risk: low.

### M3. Weights, and the frame matrix bound `capG` (CAP Lemma 3) (`CapCoords.lean`)

**M3.1 Weights.**
```lean
theorem weights_le_sqrt {Q : Mat n} (hskew : IsSkew Q) {T : ℕ}
    (hsum : ∑ i, ∑ j, (if i < j then Q i j ^ 2 else 0) ≤ (T : ℤ)) (i j) : |Q i j| ≤ Nat.sqrt T
theorem cap_weights (S : CapSetup B σ ψ) (hβ : maxAbs B ≤ β) : ∀ i j, |S.B0 i j| ≤ capB0 n β
theorem secE_abs_le {β0 : ℕ} (h : ∀ i j, |B i j| ≤ β0) (k) (a b) : |secE B k a b| ≤ max 1 β0
```
* Uses:
  * `weights_le` (SmallWild.lean:132), as a template;
  * `sum_sq_le_trace` (Trace.lean:89);
  * `trace_eq_of_charpoly_eq` (Bounds.lean:24);
  * the charpoly equality from M1;
  * `cox_abs_le` (Sizes.lean:167) on `relabel σ B`, with `companionAt` (Roots.lean:24);
  * `secQ` and `secE` (GenSection.lean:262, 265).
* Size: 60. Risk: low.

**M3.2 The bound on `g_v`.**
```lean
theorem frame_G_le (S : CapSetup B σ ψ) (hβ : maxAbs B ≤ β) {k w} (hw : SecFrame S.B0 k w)
    {R : ℝ} (hR : ∀ a x, S.L *ᵥ e a = w *ᵥ x → (∑ v, |(x v : ℝ)|) ≤ R) :
    ∀ v g, S.L *ᵥ g = w *ᵥ e v → ∀ i, (|g i| : ℝ) ≤ (1 + β) ^ (n - 1) * R * capB0 n β
```
* Proof: `U = MᵀVM` with `M = w⁻¹L` and `V = secE B0 k` (the Gram matrix in `SecFrame`). Hence
  `M⁻¹ = U⁻¹MᵀV`, and the bound follows as in CAP Lemma 3.
* Uses:
  * `SecFrame` (GenSection.lean:269), third conjunct;
  * `hL.1` (gram);
  * `companionInv_rowsum_le` (Sizes.lean:116);
  * `secE_abs_le` (M3.1).
* Size: 120. Risk: low.

### M4. Sharpened `gstar` (`GstarSec.lean`, new file)

```lean
theorem gstar_sec (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|) :
    ∃ (k : Fin n → ℤ) (w : Mat n), IsSection B k ∧ (∀ x, tu sd x < u ↔ x.1 ≤ k x.2) ∧
      SecFrame B k w ∧ IsW (cartan B) w ∧ PosSys B (phiU sd u) = WPos B w ∧ ∀ v,
      min δ 2 * Real.sqrt (nuLow n β * |ellP sd ⬝ᵥ sd.yp|) ≤
        ev (phiU sd u) (w *ᵥ simple v) / Real.sqrt u
```
* This copies the proof of `gstar` (Gstar.lean:133–206) with one change: replace `hT` (from
  `weights_le`/`wT`) by `|quiverOfGram G i j| ≤ β`. Here `G = Pᵀ U₀ P` is `secE B k` reindexed by `σs`,
  whose off-diagonal entries are `−pos(±B a b)`.
* Also return `k` and `SecFrame` from `axis_chamber`.
* Uses:
  * `axis_chamber` (GenSection.lean:928);
  * `SecFrame.sliceChamber` (GenSection.lean:1065), as in gstar;
  * `TF.heights` (Gstar.lean:29);
  * `nuF_transport` (NuTransport.lean:23);
  * `nu_lower_of` (NuBound.lean:31);
  * `pq_ne_zero` (GenPSet.lean:355);
  * `ellP_yp_ne_zero` (PerronLimit.lean:68).
* Size: 80. Risk: low. This milestone is **mandatory**: without it the gate fails.

### M5. The auxiliary δ-good point (CAP Step 4.1) (`CapWalls.lean`)

```lean
theorem exists_good_aux (S : CapSetup B σ ψ) (hβ : maxAbs B ≤ β) :
    ∃ u' δ, S.u * S.sd.ρ ^ (-2 : ℤ) < u' ∧ u' ≤ S.u ∧ capDelta n β ≤ δ ∧
      (∀ x, δ ≤ |Real.log u' - Real.log (tu S.sd x)|) ∧
      u' = |ellP .. e k0| / (s' ^ 2 * |ellM .. e k1|) ∧ sageS n ≤ s' ∧ s' ≤ sageS n * S.sd.ρ
```
* Take `j ∈ {0..2n}` from `goods` with `ℓ = 2 log ρ` and `b_i = log tu(0,i)`. Then `δ = log ρ/(2(2n+1))`.
* Bound `log ρ` below by `(Θ+1)^{1−n}/2`, using `rho_sub_one_ge` and `log_one_add_ge`.
* Use `ρ ≤ Θ` later, for `s'`.
* Uses:
  * `goods` (Bounds.lean:64);
  * `tu_eq` (GenSection.lean:590);
  * `rho_sub_one_ge` (Sizes.lean:244);
  * `log_one_add_ge` (StdChamber.lean:78);
  * `cox_eigenvalue_le` (Sizes.lean:195).
* Size: 120. Risk: low.

### M6. Coordinates at `u'` (CAP Step 4.3, square-root form)

```lean
theorem coord_aux_le (S : CapSetup B σ ψ) (hβ : maxAbs B ≤ β) (u' δ ...) (k' w' ...) (from M4) :
    ∀ a x, S.L *ᵥ e a = w' *ᵥ x → (∑ v, |(x v : ℝ)|) ≤ capHt n β
```
**Math.** By `abs_coord_le` (sign-coherent coordinates), the coordinate sum is at most
`|φ_{u'}(Le_a)|/(min δ 2·√(ν·|ℓ⁺·y⁺|)·√u')`. Write `K(a,b) := |ellP(Le_a)·ellM(Le_b)|/|ellP·yp|`.
Recall `ellM = yp ᵥ* U₀` (Spectral.lean:136). Transported by `L`, `K(a,b)` is exactly the quantity of
`K_le`, so `K ≤ Kc n β`. Then:
* `|φ_{u'}(Le_a)|/√u' ≤ √u'·|ellM(Le_a)| + |ellP(Le_a)|/√u'`.
* By `hnorm`, after dividing by `√|ellP·yp|`, the square of the second term is `s'²·|vp a|·K(a,k1)`
  and the square of the first is `s'⁻²·|vm a|·K(k0,a)`.
* Hence the coordinate sum is at most `(s'+1/s')·√(capXv·Kc)/(min δ 2·√ν)`.
* Finally `s'+1/s' ≤ 2^{1/6}Θ + 1`, because `s ≤ 2^{1/6}` and `ρ ≤ Θ`.

**Sub-lemma** `sage_entry_le : |vp a| ≤ capXv n β ∧ |vm a| ≤ capXv n β`. Here `|row entry| ≤ capX1`, by
`norm_adjVal_le`. Also `|a_k0|`, `|b_k1| ≥ (n!·capCB^n)^{1−n}`, by `adjVal_lower`, with eigenvalues
`≤ nAⁿ` and the entries of `c⁻¹` at most `nAⁿ`.

Uses:
* `abs_coord_le` (SmallWild.lean:59);
* `K_le` and `Kc` (KBound.lean:49, 45), on `relabel σ B`;
* `ellP` and `ellM` (Spectral.lean:133, 136);
* `norm_adjVal_le`, `adjVal_lower`, `adjPoly` and `adjVal` (AdjBounds.lean:62, 90, 19, 23);
* `cox_eigenvalue_le` (Sizes.lean:195);
* `coxInv_abs_le` (CoxInv.lean:78);
* `charpoly_coxInv'` (CoxInv.lean:46);
* `cox_abs_le` (Sizes.lean:167).

New: the normalization algebra, and transporting `K` through `L`. Size: 300.

Risk: medium. It is the densest bookkeeping. The `sqrt` form is needed only for `n = 2, β ≤ 2`; the
simpler variant `LZ` works otherwise.

### M7. At most `n` wall crossings (CAP Steps 4.4–4.6) (`CapWalls.lean`)

```lean
lemma sections_close (sd) {u u'} (h1 : u' ≤ u) (h2 : u < sd.ρ ^ 2 * u') {k k'}
    (hk : ∀ x, tu sd x < u ↔ x.1 ≤ k x.2) (hk' : ∀ x, tu sd x < u' ↔ x.1 ≤ k' x.2) :
    ∀ i, k' i ≤ k i ∧ k i ≤ k' i + 1                      -- hence secDist k k' ≤ n
lemma secFrame_unique (hskew) {k w₁ w₂} (h₁ : SecFrame B k w₁) (h₂ : SecFrame B k w₂) : w₁ = w₂
lemma coord_move_le (hskew) {β0} (hβ0 : ∀ i j, |B i j| ≤ β0) {w} (hw : IsW (cartan B) w) (i)
    {z x x'} (hx : z = w *ᵥ x) (hx' : z = (w * reflMat (cartan B) (simple i)) *ᵥ x') :
    (∑ v, |(x' v : ℝ)|) ≤ (1 + β0) * ∑ v, |(x v : ℝ)|
theorem coords_after_moves : IsSection B k' → IsSection B k → SecFrame B k' w' → SecFrame B k w →
    (∀ a x, L *ᵥ e a = w' *ᵥ x → ∑|x| ≤ H) →
    ∀ a x, L *ᵥ e a = w *ᵥ x → ∑|x| ≤ (1 + β0) ^ secDist k' k * H
```
* Apply them with `H = capHt` and `secDist ≤ n`, which gives `capRfr`.
* Proof of the last theorem: strong induction on `secDist`, using:
  * `exists_move_toward` (GenSection.lean:417);
  * `SecFrame.move` (GenSection.lean:348), which takes `w` to `w·s_i`;
  * `secDist` (GenSection.lean:401);
  * `refl_simple_mulVec` (GenSection.lean:255), which gives `x'_i = −x_i − Σ_{j≠i} cartan(B)_{ij} x_j`;
  * `secFrame_unique`, to identify the endpoint with M2's `w`.
* Also uses:
  * `tu_succ` (GenSection.lean:600), for `sections_close`;
  * `eq_zero_of_bil_frame_left/right` (GenSection.lean:529/543), for uniqueness.
* This replaces CAP's appeal to Corollary `intermediate`. The orthogonality lemmas of
  `Intermediate.lean` (`bil_cartan_eqU`, …) are `[D.Extra]`, so they cannot be used. Section moves never
  cross two walls at once, so they are not needed.
* Size: 300. Risk: medium (the combinatorics of sections, and the uniqueness of the frame).

### M8. Liouville in `K = ℚ(ρ, 2^{1/(n+1)})` (CAP Step 5) (`CapKron.lean`)

**M8.1 The Kronecker–Liouville lemma (new algebra).**
```lean
theorem kron_liouville (c : Matrix (Fin n) (Fin n) ℤ) (F G : ℤ[X]) (m : ℕ) {ρ t : ℝ}
    (hρ : (c.charpoly.map (algebraMap ℤ ℝ)).IsRoot ρ) (ht : t ^ (m + 1) = 2)
    (h0 : t * eval ρ (F.map (algebraMap ℤ ℝ)) + eval ρ (G.map (algebraMap ℤ ℝ)) ≠ 0) {X : ℝ}
    (hX1 : 1 ≤ X) (hX : ∀ l ω : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ω ^ (m + 1) = 2 →
      ‖ω * eval l (F.map (algebraMap ℤ ℂ)) + eval l (G.map (algebraMap ℤ ℂ))‖ ≤ X) :
    1 ≤ |t * eval ρ (F.map _) + eval ρ (G.map _)| * X ^ (n * (m + 1) - 1)
```
**Proof.**
* Let `N := 1 ⊗ G(c) + C ⊗ F(c)`, an integer matrix of size `(m+1)n`. Here `C` is the 2-weighted cyclic
  shift, so `C^{m+1} = 2·1` by direct computation.
* `g := charpoly N` is monic. `ζ` is an eigenvalue of `N`, with eigenvector `w ⊗ y`, where
  `w_j = t^{−j}` and `c y = ρ y`. So `g(ζ) = 0`.
* Let `z` be a root of `g`, with `N v = z v`. Put `h_z(X) = (z − G(X))^{m+1} − 2F(X)^{m+1}`.
  * `(N − G(A))^{m+1} = 2F(A)^{m+1}` for `A = 1 ⊗ c`, so `h_z(A)·v = 0`.
  * `det(1 ⊗ h_z(c)) = det(h_z(c))^{m+1}` (`Matrix.det_kronecker`), so `h_z(c)` is singular.
  * By spectral mapping, `h_z(ρ') = 0` for some eigenvalue `ρ'`, so `z = ωF(ρ') + G(ρ')` with
    `ω^{m+1} = 2`.
* Conclude with `liouville_of_root`.

Uses:
* `liouville_of_root` (Liouville.lean:75);
* `roots_aeval_subset` (LiouvillePoly.lean:33), whose proof is the template for `ℂ`-polynomials; or
  Mathlib `spectrum.map_polynomial_aeval_of_nonempty` (FieldTheory/IsAlgClosed/Spectrum.lean:118);
* Mathlib `Matrix.kroneckerMap`/`det_kronecker` (LinearAlgebra/Matrix/Kronecker.lean);
* `Matrix.charpoly_monic`.

Size: 350. Risk: **medium-high**. The friction is in the API: product index types, charpoly after
reindexing, and complex eigenvectors.

Fallback: field embeddings. Every root of `minpoly ℚ ζ` is `τ(ζ)` for some `τ : ℚ⟮ρ,s²⟯ →ₐ ℂ`
(`PowerBasis.lift` plus `IsAlgClosed.lift`), then apply `liouville` (Liouville.lean:44). This is similar
in size and gives the same constants.

**M8.2 The ratio `H₀/h_min ≤ capRbar`.**
```lean
theorem ratio_le (S : CapSetup B σ ψ) (hβ : maxAbs B ≤ β) {g : Fin n → Vec n}
    (hg : ∀ v i, (|g v i| : ℝ) ≤ capG n β) (hpos : ∀ v, 0 < ev ψ (g v)) :
    ∀ v, (⨆ j, |ψ j|) ≤ capRbar n β * ev ψ (g v)
```
* Write `ζ(x) = s·a_k0·b_k1·ψ(x) = s²·a(x)·b_k1 ± b(x)·a_k0`, with `F, G ∈ ℤ[X]` built from `adjPoly`.
  Both rows are polynomials in `ρ`, by M0.1.
* Every conjugate is at most `(2^{1/(n+1)}+1)·n·capG·capX1² ≤ 3n·capG·capX1²`. The numerator is at most
  `3·capX1²`.
* Uses:
  * M8.1 with `m = n` and `t = sageS n ^ 2`;
  * `norm_adjVal_le` (AdjBounds.lean:62);
  * `eval_adjPoly` (AdjBounds.lean:35);
  * `cox_eigenvalue_le` (Sizes.lean:195);
  * `charpoly_coxInv'` and `coxInv_abs_le` (CoxInv.lean:46, 78).
* Size: 250. Risk: medium.

### M9. Assembly (`CapMain.lean`)

```lean
theorem entryBoundOK_of_le {n β E : ℕ} (hE : capEL n β ≤ E) : EntryBoundOK E n β
```
* Proof: unfold `EntryBoundOKAt`; get M1; get the user chamber `w` (M2) and the coordinates of `C i`
  (M2).
* `g_v := ε₀ L⁻¹ w e_v`, with `|g_v| ≤ capG` (M3.2, M4–M7).
* `Σx ≤ max|ψ|/h_min ≤ capRbar` (M8.2). So `|C i j| ≤ capRbar·capG = capEL ≤ E`.
* Uses `VisitedBounded` (AdjNo.lean:139) and `EntriesLe` (AdjModel.lean:169).
* Size: 150. Risk: low.

### M10. Closed form (Lemma 9′) (`CapConst.lean`)

```lean
theorem capEL_le (hn : 2 ≤ n) (hβ : 1 ≤ β) : capEL n β ≤ ((n * (1 + β) : ℕ) : ℝ) ^ capExp n
theorem inScope_bounds (h : InScope β B σ) : 2 ≤ n ∧ 1 ≤ β
```
* `capEL_le`, case `n ≥ 3`: the symbolic chain of §2, step by step in `Real.log` form (`Real.log_le_log`,
  `Real.log_mul`, `Real.log_pow`). Prove each line as a separate lemma.
* `capEL_le`, case `n = 2`: explicit, as discussed in §2.
* `inScope_bounds`:
  * `IsWild` (Spectral.lean:85) rules out `n ≤ 1`;
  * connectedness, through `isConnected_of_mutateSeq_eq` (ConnMut.lean:57), gives a nonzero entry, so
    `β ≥ 1`.
* Size: 450. Risk: medium. The mathematics is safe, with margin `≥ 5.5%`; the risk is the time sink of
  real-analysis inequalities with `rpow`, `Nat.sqrt` and factorials.

### M11. Final (`CapMain.lean`)

```lean
theorem entryBoundOK_capE (n β : ℕ) : EntryBoundOK (capE n β) n β
theorem is_mutation_acyclic_adj_capE_iff (hin : InScope β B σ) (b : Bool) :
    is_mutation_acyclic_adj (companionAt B σ) (some (capE n β)) b ↔
      is_mutation_acyclic_adj (companionAt B σ) none b
theorem adj_halts_default_s (hin : InScope β B σ) (hψ : AdjBeaconOK (companionAt B σ) (sageS n) ψ)
    (mmax : ℕ) : ∃ b, AdjReturns (companionAt B σ) ψ mmax b
```
* Uses:
  * M9 and M10. If `InScope` fails, the statement is vacuous; otherwise `inScope_bounds` applies;
  * `capped_iff_of_entryBound` (AdjNo.lean:174);
  * `is_mutation_acyclic_adj_capped_iff` (AdjNo.lean:183).
* Note on the Sage side: the diff uses `A = 1 + max|U_ij|`. For connected `B` with `n ≥ 2` this is
  `1 + maxAbs B`. Take `β := maxAbs B`.
* Size: 50. Risk: low.

## 4. Summary

| # | milestone | size | risk |
|---|---|---|---|
| M0 | genericity at `sageS` (adjugate rows, `[ℚ(s²):ℚ] = n+1`, `tu ≠ u`) | 390 | low–med |
| M1 | setup bundle (frame, κ±, η, u, Sage rows) | 250 | med |
| M2 | window and Π-coordinates | 150 | low |
| M3 | weights `≤ √(n+Θ)`, frame matrix bound `capG` | 180 | low |
| M4 | `gstar_sec` (slice weights equal those of `B0`) — **mandatory** | 80 | low |
| M5 | auxiliary δ-good `u'` | 120 | low |
| M6 | Π'-coordinates (`K_le`, adjugate ratios, `√` form) | 300 | med |
| M7 | `≤ n` section moves (wall crossings) | 300 | med |
| M8 | Liouville in `K` (Kronecker matrix) plus the ratio | 600 | **med–high** |
| M9 | assembly | 150 | low |
| M10 | closed form `capEL ≤ (nA)^⌈c(n)⌉`, `n = 2` separately | 450 | med (time sink) |
| M11 | final theorem and corollaries | 50 | low |
| | **total** | **≈ 3,000** (range 2,500–4,500) | |

* **Riskiest step: M8.1, the Kronecker–Liouville lemma.** It is the only genuinely new algebra (joint
  spectral bound for `1⊗G(c) + C⊗F(c)`), and the Mathlib friction is real. The field-embedding route is
  the fallback.
* **Biggest time sink: M10.**
* **Mandatory: M4.** Without it the constants fail.
* **Suggested order:** M0 (it is independent and yields the default-`s` bonus early), M4, M3.1, M8.1 (to
  retire the main risk early), M1, M2, M5–M7, M8.2, M9, M10, M11.

## 5. What this plan does not use

* `DerivedModel` and `[D.Extra]`: `Bounds.heights`, `Bounds.descentbound`, `Slices.slicechamber`,
  `NuBound.nu_lower`, and the orthogonality lemmas of `Intermediate.lean`. No axiom provides
  `DerivedModel`.
* `StdChamber.std_chamber`/`etaW`, and SmallWild's `wR1`/`wT`. They are lossy at leading order.
* CAP's `ξ_*`, which is replaced by `Kc`, and CAP's `ν_*`, which is replaced by `nuLow n β₀`.
