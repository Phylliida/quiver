# MCM blueprint: Coxeter spectral radius of an indefinite quiver is at least Lehmer's number

Source: C. T. McMullen, *Coxeter groups, Salem numbers and the Hilbert metric*, Publ. Math. IHÉS 95 (2002)
(`docs/papers/mcmullen-coxeter-salem/cox.pdf`, text in `cox.txt`). Relevant results: Thm 1.1, Thm 1.3 = Thm 5.1
(every Coxeter element has `λ(w) ≥ β(W,S)`), Prop 5.3 (A'Campo: bicoloured elements have `λ = β`), monotonicity
of `β` (§1, §6), Thm 1.5 (38 minimal hyperbolic diagrams, `inf β = λ_Lehmer`, attained by `E₁₀ = Y_{2,3,7}`).

## Target

`B : Mat n` skew-symmetric, `C = cartan B` (`C_ii = 2`, `C_ij = -|b_ij|`), indefinite: `∃ v : ℤⁿ, vᵀCv < 0`.
`Φ = coxeter B = s_0 s_1 ⋯ s_{n-1}` (reflections in `C`, label order). Claim:

> `coxPoly ℝ B` has a real root `r ≥ λ_L`, where `λ_L ≈ 1.17628` is the unique root `> 1` of
> `L(x) = x¹⁰+x⁹−x⁷−x⁶−x⁵−x⁴−x³+x+1`. Hence every spectral radius notion in the library is `≥ λ_L`.

Orientation: `coxeter B` depends only on `|B|` and the label order; it is the Coxeter transformation of the
acyclic orientation `i → j` for `i < j`. For an acyclic `B` the library's Coxeter polynomial is
`coxPoly (relabel σ B)` with `UpperLabelled (relabel σ B)`, so the statement for all skew `B` covers **every
acyclic orientation** of every (multi)graph, bipartite or not; `UpperLabelled` is not needed (apply the
argument to the upper-ization `B⁺`, `B⁺_ij = |b_ij|` (i<j), which has the same `cartan` and `coxeter`).
Connectivity is not needed for the inequality (it is needed for the equality case).

Multiple arrows: McMullen's Coxeter groups have `B(e_s,e_t) = -2cos(π/m) ≥ -2`; quiver entries `-|b_ij| ≤ -3`
are outside that setting. This does not matter: (i) his proof of Thm 5.1 uses only that the adjacency is
nonnegative symmetric ("Indiscrete groups", end of §5), and our version below is for arbitrary nonnegative
integer adjacency; (ii) in the combinatorial step, an edge of weight `≥ 3` is pattern `P3` (`ρ(A) ≥ 3`) and a
weight-2 edge plus a neighbour is pattern `A1t` (`ρ ≥ √5`).

## Proof structure (what is formalized)

Notation: `U = companion B` (unit upper triangular, `U + Uᵀ = C`), `A(t) = tU + Uᵀ` (`WildPSD.Amat`),
`Pos M :⇔ ∃ u > 0, Mu > 0`. `det A(t) = coxPoly(t)` (`eval_coxPoly_eq_det`). The library sweep
(`WildPSD.exists_singular`, `pos_large`) gives: `¬Pos A(t₀)` ⇒ a root `r ≥ t₀`. So everything reduces to

> **(★)** `¬ Pos A(λ_L)`.

### Step 1 (McMullen Thm 5.1, M-matrix form; new, classification-free) — `Orient.lean`
Let `Adj = 2I − C ≥ 0` (adjacency, `Adj_ij = |b_ij|`). **Lemma.** If `t > 0`, `a ≥ 0`, `a√t ≥ t + 1`, and some
`y ≥ 0, y ≠ 0` has `Adj y ≥ a y`, then `¬ Pos A(t)`.
Proof. Suppose `u > 0`, `Mu > 0`, `M = A(t)` (a `Z`-matrix, `M_ii = t+1`). (a) `Mx ≥ 0 ⇒ x ≥ 0`
(`WildPSD.nonneg_of_mulVec_nonneg`), so `M` is invertible with `M⁻¹ ≥ 0`; `z = (M⁻¹)ᵀ𝟙 ≥ 0` has `Mᵀz = 𝟙`,
hence `z > 0`. (b) `P = (t+1)I − M ≥ 0`, `P_ii = 0`, and since `U` is upper triangular, `P_ij P_ji = t·Adj_ij²`.
(c) With `g_i = √(u_i z_i) > 0`, Cauchy–Schwarz row by row:
`√t (Adj g)_i = Σ_j √(P_ij u_j)√(P_ji z_j) ≤ √((Pu)_i (Pᵀz)_i) < (t+1) g_i`.
(d) Pair with `y`: `a√t ⟨y,g⟩ ≤ √t⟨Adj y, g⟩ = √t⟨y, Adj g⟩ < (t+1)⟨y,g⟩`, contradiction.
(McMullen proves `(w+w⁻¹)v ≥ (α²−2)v` for the Perron vector; turning that into a spectral bound needs an
extra argument; the M-matrix/Cauchy–Schwarz route above avoids it and also avoids Perron–Frobenius for the
non-symmetric `tL + Lᵀ` — this is Kingman's `ρ(P) ≥ ρ(√(P∘Pᵀ))` in disguise.)
At `t = λ_L`, `a = α_L := (λ_L+1)/√λ_L ≈ 2.0065936` (`α_L² = λ_L + 2 + λ_L⁻¹`, McMullen's `2+β+β⁻¹ = α²`).

### Step 2 (minimal hyperbolic subgraph with a test vector) — `LPattern.lean`
**Lemma.** If `C` is not PSD, there are `S` and real `y ≥ 0`, `y ≠ 0`, supported on `S`, with
`Σ_{i∈S} y_i C_ij ≤ −(α_L − 2) y_j` for `j ∈ S`; extended by `0` this gives `Adj y ≥ α_L y` globally.
This is the library's pattern lemma (`UGPattern.pattern_lemma`, classification-free: minimal non-PSD set `K`,
structural case analysis down to 17 patterns) with a different witness notion. The library witness (integer,
entries `≤ 231`, column sums `≤ −1`) only yields `Adj y ≥ (2 + 1/231) y`, short of `α_L = 2 + 1/151.66…`,
and is impossible to sharpen on `T(1,2,6) = E₁₀`, whose Perron root *is* `α_L`. Since `MinK.nopat` is used
only in `pat_false`, the structural part (`psd_of_u` … `minK_false`) is copied verbatim into
`McMullen/LPattern.lean` (namespace `QuiverMutation.LPattern`), with
* `MinK A K c`: fields `gcm, npsd, sub`, `hc : c ≤ 1/100`, `nopat : ∀ S ⊆ K, ∀ y, ¬ LWit A S y c`, and
  `noT126` (the statement of `no_T126`, so the `E₁₀` pattern can be discharged differently in the main
  theorem (exact witness) and in the equality case (minimality));
* 16 patterns certified by integer `w ≥ 1` with `100·Σ_a w_a B_ab ≤ −w_b` (`decide`); numerically all have
  `ρ(Adj) − 2 ≥ 0.0153` (T(1,3,4)); `T(1,2,6)`: exact Perron vector, entries polynomials in `α_L`
  (Chebyshev values along the arms), eigen-equation at the centre ⇔ `χ_{E₁₀}(α_L) = 0` ⇔ `L(λ_L) = 0`
  (`s¹⁰χ_{E₁₀}(s + s⁻¹) = L(s²)`).
So the **38-diagram enumeration is not needed**: the pattern lemma's structural argument replaces it (its
17 patterns are exactly the simply-laced minimal hyperbolic diagrams that can occur as *induced* minimal
non-PSD subgraphs, plus the multi-edge cases).

### Step 3 (Lehmer's number) — `Lehmer.lean`
`lehmer : ℝ` := the unique root of `L` in `[1.1762, 1.1763]` (IVT + strict monotonicity there), plus
`L(x) > 0` for `x ≥ 1.1763` and `L(x) < 0` on `(1, 1.1762]` (so `lehmer` is *the* root `> 1`), and
`α_L ≤ 2 + 1/100`.

### Step 4 (headline) — `Main.lean`
`rho_ge_lehmer`: `IsSkew B`, `∃ v, bil (cartan B) v v < 0` ⇒ `∃ r, lehmer ≤ r ∧ (coxPoly ℝ B).IsRoot r`.
Corollaries: complex root of modulus `≥ λ_L`; `SpectralData.rho_ge_lehmer : lehmer ≤ sd.ρ` (improves
`SpectralData.rho_ge_gap`); acyclic version with `relabel σ`.

### Step 5 (equality case, stretch) — `Equality.lean`
Connected, indefinite, and not `E₁₀` ⇒ root `> λ_L`. Proof: strict variant of Step 2 with `c' > α_L − 2`
(16 patterns as before; in a minimal non-PSD `K` containing `T(1,2,6)`, minimality forces `K = T(1,2,6)`
up to extra edges/weights among its vertices — 36 + 9 certificates); then if the whole connected graph is
not `K`, a vertex outside is adjacent to `K` (10 pendant certificates, smallest `T(1,2,7)`, `ρ − 2 ≈ 0.00745`).
Converse (`E₁₀` ⇒ root `λ_L` is the spectral radius): Coxeter polynomial `= L` for every orientation
(tree; via reflection/sink-source invariance in the library, or a direct computation).

## What transfers from the library
* `WildPSD`: `Amat`, `IsZ`, `Pos`, `nonneg_of_mulVec_nonneg`, `pos_large`, `exists_singular`,
  `eval_coxPoly_eq_det`; `WildGap`: `isZ_companion`, `exists_pos_companion`, `companion_add_transpose`,
  `not_psd_of_spectralData`, the `rho_ge_gap` pattern of proof.
* `UGPattern` structural proof (copied; only the witness changes); `UGStrategy.PSDon`, `UGFinite.GCM`.
* Not needed: `PerronFrobenius.lean`, `BipartiteSpec.lean` (A'Campo `T² = Φ + Φ⁻¹ + 2` is only needed for
  the *equality* `λ = β` of bicoloured elements, not for the lower bound), `RingelSpec`.

## Size estimate
`Lehmer.lean` ~150, `Orient.lean` ~200, `LPattern.lean` ~1500 (≈1150 copied verbatim), `T126.lean` ~150,
`Main.lean` ~120; equality case ~500 more.

## Status (2026-12-09): all steps formalized, zero sorry, axioms propext/Classical.choice/Quot.sound
Build: `lake build QuiverMutation.McMullen.CheckAxioms`. Files in `lean/QuiverMutation/McMullen/`:
* `Lehmer.lean` — `lehmerPoly`, `lehmerR`, `lehmerY`, `lehmer`, `lehmerAlpha`; `lehmerPoly_lehmer`, `lehmer_unique`
  (the only root `> 1`), `lehmer_bounds` (`1.1762 < λ_L < 1.1763`), `lehmerAlpha_sq_mul`, `lehmerR_alpha`.
* `Orient.lean` — `not_pos_of_adj` (Step 1, McMullen Thm 5.1 in M-matrix form).
* `LPattern.lean` — generated by `mcm/scripts/make_lpattern.py` from `UGPattern.lean` (Step 2; 16 rational
  certificates with `100·(Bw) ≤ -w`, witnesses in `mcm/scripts/witnesses_100.json`); `pattern_lemma_of`.
* `T126.lean` — exact `E₁₀` Perron vector (`ok_T126_exact`), `pattern_lemma_lehmer`.
* `Main.lean` — `upperize`, `vec_of_lwit`, `root_ge_of_vec`, **`rho_ge_lehmer`**, `rho_ge_lehmer_complex`,
  `SpectralData.rho_ge_lehmer`, `wild_lehmer`, `rho_ge_lehmer_acyclic`.
* `EqCerts.lean` — `IsE10`, `pattern_lemma_or`, `wit_of_dom`, 10 pendant + 45 pair certificates
  (`decide +kernel`; data from `mcm/scripts/eq_certs.py`, all `ρ − 2 ≥ 0.01076 > 1/100`).
* `Equality.lean` — **`rho_gt_lehmer`** (connected, indefinite, not `E₁₀` ⇒ root `≥ 6/5 > λ_L`).
* `E10.lean` — `coxPoly_eval_of_isE10` (every orientation of `E₁₀` has Coxeter polynomial `L`: diagonal
  conjugation by `t^h` + Berkowitz on the reference orientation), **`rho_eq_lehmer_of_isE10`**,
  **`lehmer_attained_iff`**, **`SpectralData.rho_eq_lehmer_iff`** (`ρ = λ_L ⇔ E₁₀`).
