# Blueprint: decidability via frames modulo Coxeter shift (v4), Lean (2026-11-29)

Source: prover round 26 (`docs/adjacent-descent/PROVER-INSIGHTS.md` R26) with two simplifications:
* our slice theorem supplies the Tits-cone covector, so Krammer is not needed;
* Perron windows replace the Kannan–Lipton orbit algorithm.

The user wants this formalized **before** the write-up.

Compared with `Readable/` (v3), v4 drops the beacon, the start signs, positivity of models and the τ-shift
(`select_exists_*`, `tauShift`). Completeness becomes trivial: the actual seed's c-vector frame is enumerated.

## 1. Definitions (new namespace `QuiverMutation.Frames`, files `Frames/*.lean`)

* `V := companion Q` for an upper-labelled acyclic `Q` (the target), and `U := companionAt B σ`.
* **Frame:** `IsFrame U Q L :⇔ Lᵀ * companion Q * L = U ∧ ∀ k, IsRealRoot (cartan Q) (L *ᵥ e_k)`. The second
  clause is automatic for seed frames, and costs nothing to require.
* **Shift:** `Φ = coxeter Q`. If `L` is a frame, so is `Φ^m L` for every `m : ℤ` (Φ preserves χ and real roots).
* **Orbit certifies:** `OrbitCertifies U Q L :⇔ ∃ m : ℤ, ∃ g = ±1`, such that the rows `r_k = g • Φ^m (L e_k)`
  satisfy the hypotheses of `theoremA_core` for the basis `γ = columns of L⁻¹` (Gram matrix `companion Q`,
  unitriangular and obtuse), with `π = id`. Those hypotheses are: real roots of `cartan Q`, nonzero,
  sign-coherent, and `StOk U (sgn r)`.
  * Check how `theoremA_core` phrases the rows: `colMat(γ∘π) *ᵥ r k = g • (c^m e_k)`, i.e. the rows are the
    γ-coordinates of `c^m e_k`. With `γ = L⁻¹`, these are `L c^m e_k = Φ^m L e_k`.
  * `m` ranges over ℤ: use `coxPow` / zpow, or split into `m ≥ 0` and `m ≤ 0`.

## 2. Target theorems

* **(S) Soundness:** `OrbitCertifies (companionAt B σ) Q L → MutationAcyclic B`. Use `theoremA_core` plus
  `Certificate.Valid.exists_seed`.
* **(C) Completeness:** suppose `B ~ B0`, with `B0` connected, wild and upper labelled. Then there are σ and a
  frame `L` of `(companionAt B σ, B0)` with `OrbitCertifies`, witnessed at `m = 0`, `g = 1`.
  * Use `seedOrder` (`SeedOrder.lean:286`) for the seed `t` with `B^t = relabel π B`: it gives
    `Lᵀ U₀ L = U(B, σ)`, `StOk` for the c-vector signs, and real roots. The relabelling is done inline, as in
    `SelectExists.lean:138`.
  * No `axis_chamber`, `select_exists` or `tauShift`.
* **(F) Frames are finite modulo shift.** For `U` unitriangular and `Q` connected, wild and upper labelled, with
  `charpoly c_U = charpoly Φ` (necessary for any frame):
  * **(F1) A height covector.** Pick `u` generic and take `axis_chamber` (GenSection.lean:928). It gives
    `d := φ_u` and `w` with `0 < d(w e_a)` and `PosSys B φ_u = WPos B w`. Hence, for every `H`, the set
    `{x real root : |d x| ≤ H}` is finite: `x = ± w y` with `y ∈ Δ⁺`, so `Σ y_i ≤ H / min_a d(w e_a)`. Check for an
    existing lemma first: `axis_root` in SimpleCert.lean has this form in slice coordinates.
  * **(F2) Every real root `x` has `ℓ⁺ x ≠ 0` and `ℓ⁻ x ≠ 0`.** If `ℓ⁺ x = 0`, then `d(Φ^m x) → 0` as
    `m → ∞`. By (F1) the orbit is finite, hence periodic, so `d x = 0`, contradicting `d ≠ 0` on roots. Check
    `axis_nonvanishing` first.
  * **(F3) Normalization.** Let λ± be left eigenvectors of `c_U` for ρ^{±1}, and ℓ± those of Φ.
    * From `Φ L = L c_U` (`transport_coxeter`-style), `ℓ⁺ L = a λ₊` and `ℓ⁻ L = b λ₋`.
    * `ab` is a fixed nonzero constant, by invariance of the inverse Euler form (`pen_aut` / Lemma P give
      similar facts).
    * The shift `Φ^m L` has `a ↦ ρ^m a`. So every frame has a shift with `1 ≤ |a| < ρ`, and then
      `|d(L e_k)| ≤ ρ|λ₊ e_k| + u|ab||λ₋ e_k|` (with `d = ℓ⁺ − u ℓ⁻`).
  * **(F) Theorem.** The set of frames with `1 ≤ |a| < ρ` is finite: each column lies in a finite set by (F1).
    Every frame is `Φ^m` of one of them.
* **(W) The window.** For a frame `L`, there is `M` such that the sign pattern of `Φ^m L` (and its
  certification) is the same for all `m ≥ M`, and the same for all `m ≤ −M`. So `OrbitCertifies` reduces to
  finitely many `m`.
  * Use `window_plus` / `window_minus` (Certexists.lean:57/234), with `lam = λ₊` (respectively λ₋). These have
    no zero entries by (F2), since `λ₊ e_k = ℓ⁺(L e_k)/a`.
  * Certification depends on `m` only through the sign pattern: real roots, nonzero, coherence and `StOk` are
    pattern-determined once the rows are real roots, which holds for all `m`.
* **(D) Decision.** Use `FramesYes B := BoxYes B ∨ ∃ σ Q L, (Q in the finite trace-bound list: upper labelled,
  connected, wild, Σ N² ≤ n + tr c_U, equal char. poly) ∧ IsFrame ∧ normalized ∧ OrbitCertifies`.
  * Prove `FramesYes B ↔ MutationAcyclic B` for connected skew `B`. Reuse `BoxYes`, `entries_le_two` and
    `boxYes_of_le_two` from `Readable/`. The PSD/non-PSD split uses `isWild_of_not_psd`.
  * Extend to all `B` via the component split, as `readableYesAll_iff` does.
  * **Halting:** the targets `Q` are finite (trace bound), the normalized frames are finite (F), and each
    orbit test reduces to finitely many `m` (W).

## 3. Dependency hygiene

The final module's closure must contain no `Wide/`, no `UserImpl/Cap/` and no `UserImpl/Term*` (use
`scripts/check_closure.py`). It should also avoid `SelectExists`, `TauShift` and `Comb/` if possible. That last
point is the gain over v3; report the closure and note whether it is met.

## 4. Estimate

About 600–900 lines:
* definitions: 100;
* (S) + (C): 150;
* (F1)–(F3) + (F): 300;
* (W): 150;
* (D): 150.
