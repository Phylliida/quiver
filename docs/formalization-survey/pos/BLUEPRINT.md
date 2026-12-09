# POS blueprint: positivity for skew-symmetric cluster algebras (agent POS, 2026-12-08)

## 0. Targets (Lean, `lean/QuiverMutation/Positivity/`, standard axioms, unconditional)

* **T1** `Fpoly_nonneg : IsSkew B0 → ∀ ks l m, 0 ≤ (Fpoly B0 ks l).coeff m` (every `F`-polynomial has nonnegative
  coefficients; equivalent to positivity with principal coefficients at the initial seed).
* **T2** principal coefficients, initial seed: every cluster variable is `iS f`, `f : SZ n` with all coefficients `≥ 0`
  (strengthening of `Laurent.laurent_phenomenon_sum`), via `separation_formula` + T1.
* **T3** any seed `ks`: every cluster variable of `B0` is a Laurent polynomial in `x_{·;ks}` with coefficients in
  `ℕ[y^{±1}]` [LS Thm 4.2 / GHKK Cor 0.4, skew case]. From T2 for `R = B_ks` and `FK.transp_clusOf` (FZ IV Thm 3.7
  for the seed `ks`, already in `FK/Separation.lean`) + `clusOf_append_reverse`.
* **T4** coefficient-free, any seed (`cfClusOf`): specialization `y ↦ 1` of T3 (needs a coefficient-free transport,
  small).
* Not planned: FZ IV Conj 5.5 (unique maximal monomial). It does not come out of the theta route; it is a separate
  ~1k-line task (FZ IV Prop 5.3, the `−B0` reciprocity, plus `Fpoly_constantCoeff` for `−B0`).

## 1. Routes compared

| Route | Core content | Topology / geometry | New Lean (est.) | Risk |
|---|---|---|---|---|
| (A) GHKK literal | CSD positivity (App. C: affine perturbation, KS algorithm at joints), broken lines, CPS transitivity (Nakanishi III §7), chambers = clusters | heavy: walls as cones, joints, PL paths, general position | 35–50k | high (geometry) |
| (B) Lee–Schiffler | rank-2 formulas of [L], [LS3] (Dyck paths, compatible pairs), rank-3 orientation analysis, Props 5.3/5.4/5.7 with floor-of-ratio sums | none | 30–50k | very high: 2450-line paper leaning on 4 long theorems of LS3; "similar to" proofs |
| (C) skew-specific | DT/perverse sheaves (Davison), categorification (χ of quiver Grassmannians), surfaces only (MSW) | very heavy / partial | — | rejected |
| **(A') GHKK, curve-free (chosen)** | algebraic CSD positivity (joint walk + change of monoid), theta functions as f-linear walls of an extended CSD, initial-seed induction | none | **20–28k** | medium |

(A') reuses the whole SignCoh layer (`G B S hS`, `zeroPart`, `ThetaD` bijection, `kap f d`, `logG/expG`, `conj_expU`,
`RelData.rho`, `zeroPart_rho`, `rho_As`, C1/C3 cones `As_mem_coneP`, `Ab_mem_coneM`, CT `Wz_eq_PsiK`) and the
cluster side (`FK.transp_clusOf`, `FK.yhat_mutate`, `separation_formula`, `fuKeller_gvec_mutation`).

## 2. Route (A'): mathematics

Notation as in SignCoh (seed coordinates, `PS n = ℚ[[y]]`, `y` = FZ's `ŷ`; weights `m ∈ ℤⁿ`). For `n ∈ ℕⁿ` primitive,
`p_n := ω(·, n)` (`zfun B n`); `ψ_n(g)` = parallel part of `g_0^{p_n}`. "Generic in `n^⊥`": `z : ℤⁿ → ℝ`, `z(n)=0`,
`z(c)=0 ⇒ c ∈ ℚn` for all `c ∈ ℤⁿ`. **Positive** element of `G^∥_n`: `∏_t Ψ[tn]^{c_t/t}`, `c_t ∈ ℕ` (wall function
`∏(1+y^{tn})^{c_t}`; principal normalization). Work modulo degree `> d` throughout (finitely many exponents).

### 2.1 Tools (all algebraic)
* **L (line lemma).** For `z_t = z + t·q` (`t ∈ ℝ`) only finitely many critical `t` (some `a`, `tdeg a ≤ d`, with
  `z_t(a) = 0`, `z(a) ≠ 0`); decompositions are constant (mod `> d`) between critical values; at a critical `t_c`,
  with `W = g_0^{z_{t_c}}`: `g_-^{z_{t_c+ε}} = (W_0^{q})^{-1}…` i.e. the path-ordered product along the segment is the
  ordered product of the `W_0^{±q}` (lex-perturbation: decomposition at `z + εq` = iterated decomposition, `ε` small).
* **CM (change of monoid).** `π : ℤᵏ → ℤⁿ`, `u_a ↦ v_a ∈ ℕⁿ∖0`, `B'' := πᵀ-pullback of ω` (`B''_{ab} = ω(v_a,v_b)`).
  `π_* : G(B'') → G(B)`, `φ ↦ expG_B(π_*(logG φ))`; homomorphism because elements are determined by `U_m = Φ_m(1)`
  and `expG(π_*h)_m ∘ π_* = π_* ∘ expG(h)_{πᵀm}` (Hamiltonian intertwining). Compatible with supports,
  decompositions (`z ↦ z∘π`), `Ψ''[x] ↦ Ψ[πx]`, maps positive to positive.
* **GCSD.** `g(B, Θ) := ThetaD⁻¹(Θ)` for positive data on the coordinate rays (`Θ = Σ_a Σ_t (c_{a,t}/t) Li_{t e_a}`);
  CT for it (`I_k` ideal argument of `Wz_eq_PsiK`); restriction to a coordinate sublattice (projection hom).
* **AB (abelian zero parts).** If `ω` vanishes on `T`, `h ∈ G_T` is the product of its ray parts and each ray part is
  a wall element at a generic point (lex-perturbation).
* **TR (truncation).** Changing `ψ`-data at directions `≠ n` in degree `d` does not change the `n`-walls mod `> d`.
* **SC (scaling, rank 2 nondegenerate).** `G(λB) ≅ G(B)`, `expG_{λB}(h) ↦ expG_B(λh)`; faithful because `Φ` is
  determined by `Φ_0` when `B` is nondegenerate (`U` multiplicative in `m`, unique roots in `1+𝔪`).
* **INT (integrality by peeling).** An ordered product (from L) of positive-rational walls equal to an element acting
  on `ℤ[[y]]x^m` for all `m` has integral exponents (lowest-degree factor first; `n` primitive ⇒ some `⟨n,m⟩=1`).
* **PENT.** `Ψ[e₂]Ψ[e₁] = Ψ[e₁]Ψ[e₁+e₂]Ψ[e₂]` for `B = [[0,1],[-1,0]]` (U-values, explicit), hence its walls.

### 2.2 CSD positivity (GHKK Thm 1.13, algebraic proof)
`Q(d)`: for all skew `B` (any size), positive `Θ`, primitive `n`, generic `z ∈ n^⊥`: `W(z) := g(B,Θ)_0^z` is positive
mod `> d`. **Joint walk:** move `z_t = z + t p_n`. For `t ≫ 0`, `W(z_t) = ψ_n(g)` (iterated decomposition; `∥` of
the `±` parts vanishes). A critical `t_c` is a perpendicular rank-2 joint `L = ker z_{t_c} ∩ ℤⁿ` (genericity), `J :=
g_0^{z_{t_c}} ∈ G_{L∩ℕⁿ}`, `W(z_{t_c+ε}) = J_0^{p} = ψ_n(J)` (incoming), `W(z_{t_c−ε}) = J_0^{−p}` (outgoing).
Incoming walls of `J` are walls of `g` at generic points (positive: direction `n` by descending induction along the
ray, other directions mod `> d−1` by `Q(d−1)`, then TR). By CM + ψ-injectivity `J = π_*(g(B'',Θ''))` with one
generator per incoming direction; `J_0^{−p} = π_*(abelian zero part) = π_*(∏ walls of g(B'',Θ''))` (AB). Walls of
`g''` of `k`-degree `< d` are positive by `Q(d−1)`; the only degree-`d` ones live in `span(u_i,u_j)` with `v_i = e_i`,
`v_j = e_j` basis vectors (rank-2 GCSD, data `ψ_{e_i}, ψ_{e_j}`): base case `R2(d)`.
`R2(d)` ⇐ split each factor (CM: generator per factor `Ψ[te]^{1/t}`, data `Ψ''[tu]^{1/t}`) ⇐ `Q(d−1)` + single-factor
base `SF(t,t',b)`; `SF` ⇐ CM `ι : f₁ ↦ t e₁, f₂ ↦ t' e₂` (form `tt'b`) + SC (`λ = tt'b`, exponents `t'b, tb ∈ ℕ`,
unimodular) + CM splitting to the complete bipartite quiver `K_{t'b,tb}` (entries `0, ±1`), whose degree-1 joints are
PENT; integrality of `SF` walls by INT (the element `Ψ[te₁]^{1/t}Ψ[t'e₂]^{1/t'}` is integral). Induction on `d`:
`Q₁(d)` (entries `0,±1`, standard data) ⇐ `Q(d−1)`+PENT; `SF(d)` ⇐ `Q₁(d)`; `R2(d)` ⇐ `Q(d−1)`+`SF(d)`;
`Q(d)` ⇐ `Q(d−1)`+`R2(d)`.

### 2.3 Theta functions without broken lines (extended seed)
Add a vertex `f`: `B̂ ∈ Mat (n+1)`, `B̂|_{[n]} = B0`, **f-column `= μ`** (`f`-row `= −μ`), `ĝ := csd B̂`. `lift = π_*`
for `ℤⁿ ↪ ℤⁿ⁺¹`; `proj` = quotient by the ideal `f`-degree `≥ 1`. For generic `Q : ℤⁿ → ℝ` (`Q(c) ≠ 0` for `c ≠ 0`):
`P(Q) := lift(g_-^Q) ĝ⁻¹ lift(g_+^Q)`, `proj P(Q) = 1`, `F_Q := −y^{−f} κ₁^{(f-deg)}(P(Q)) ∈ PS n`.
* **Transitivity (trivial identity):** `P(Q') = lift(θ)P(Q)lift(θ)⁻¹`, `θ = g_-^{Q'}(g_-^Q)⁻¹`; with `conj_expU` and
  t-fixing `Φ_0(y^f F) = y^f Φ_{B̂e_f}(F)`: **`F_{Q'} = θ_μ(F_Q)`** (weight-`μ` action).
* **Positivity:** by L along `s ↦ (Q,s)`, `P(Q) = ∏ W_s⁻¹` over the walls on the vertical line; for generic `Q` they
  sit on `(a,1)^⊥` (f-linear) or `(a,k)^⊥`, `k ≥ 2`; `κ₁(W) = c₁ y^{(a,1)}` with `c₁ ∈ ℕ` by §2.2 for `B̂`. Hence
  **`F_Q ∈ ℕ[[y]]`**.
* **Base (source/sink):** f-column `= e_l` ⇒ `ĝ = lift(g)·Ψ[f]` (ψ-check as in C1) ⇒ `F_{Q_+} = 1` (`Q_+ ∈ C⁺`).
  (Orientation to be fixed by a rank-2 check; if reversed use `C⁻`.)

### 2.4 Identification with F-polynomials (initial-seed induction; no chamber theory)
`Claim(L)`: for all skew `B0`, `|ks| = L`, `l`: with `μ = g^{B0}_{l;ks}` and `B̂ = B̂(B0, μ)`: `F^{B̂}_{Q_+} = F^{B0}_{l;ks}`.
* `L = 0`: base of 2.3 (`μ = e_l`, `F = 1`).
* `ks = k :: q`: `B0' = μ_k B0`, `μ' = gMut B0 k μ` (= g-vector w.r.t. seed `[k]`, `fuKeller_gvec_mutation`);
  `B̂(B0',μ') = μ_k B̂(B0,μ)` (column rule = FK rule, checked by cases). Exact wall transport (MIW machinery for `B̂`,
  direction `k ∈ [n]`) maps the vertical line over `Q_+` to the vertical line over `T_kQ_+`: `F^{B̂}_{Q_+} =
  Rel(F^{μ_kB̂}_{T_kQ_+})`. `T_kQ_+` lies in the chamber adjacent to `C⁺_{s'}` across `e_k'^⊥` (choose `Q_+(e_k)` small);
  there `g'_- = Ψ[e'_k]` exactly (C1 + C3: `As ∈ G_{cone⁺}`), so `F^{μ_kB̂}_{T_kQ_+} = Ψ[e'_k]_{μ'}(F^{B0'}_{l;q})` (IH).
* Cluster side: `F^{B0}_{l;k::q} = Rel(Ψ[e'_k]_{μ'}(F^{B0'}_{l;q}))` is FZ IV's initial-seed mutation of `F`-polynomials;
  from `FK.transp_clusOf` (`ks = [k]`), `FK.yhat_mutate`, `separation_formula`, specialization `x ↦ 1`.
Then T1: `Fpoly B0 ks l = F_{Q_+} ∈ ℕ[[y]]`.

## 3. Modules (`lean/QuiverMutation/Positivity/`) and sizes

| Module | Content | Lines |
|---|---|---|
| `Line`, `Lex` | real functionals, critical values mod `> d`, lex-perturbation, iterated decomposition, path products | 1800 |
| `Monoid` | change of monoid `π_*` (PS map, intertwining, hom, supports, decompositions, ψ/ThetaD) | 2200 |
| `GCSD`, `Abel`, `Trunc` | generalized CSD, CT, restriction, abelian zero parts, truncation | 1600 |
| `Pent`, `Scale`, `Integral` | pentagon + walls, scaling iso (rank 2), integrality peeling | 2500 |
| `Joint`, `Pos` | joint walk, rank-2 joints, induction `Q₁/SF/R2/Q` → **CSD positivity** | 2500 |
| `Ext`, `Theta` | `Fin (n+1)` extension, lift/proj, `P(Q)`, `κ₁`, transitivity, positivity of `F_Q`, base | 3000 |
| `Transport`, `FInit` | exact vertical-line transport, adjacent chamber, F-polynomial initial-seed mutation | 3500 |
| `Main` | T1–T4 | 1200 |

Total ≈ 18k (range 16–28k). Order: Line/Monoid → GCSD/Abel/Trunc → Pent/Scale/Integral → Joint/Pos (milestone:
GHKK Thm 1.13) → Ext/Theta (milestone: positivity of `F_Q`) → Transport/FInit → Main.

## 4. Conventions to pin down first
Orientation of the source/sink base (sign of the f-column), SC's `ψ` sign (`zfun B v = B·v`, `zval (zfun B v) a =
om B a v`), `Tang.Fmat`/`zpr` vs FK `gMut`, the weight in t-fixing (`Φ_m(y^b F) = y^b Φ_{m+Bb}F`), and that SC's `y`
is FZ's `ŷ` (so `F_Q` is compared with `Fpoly` evaluated at `y`). Check on `n = 1, 2` by hand before formalizing 2.4.

## 5. Risks
* 2.2 is a reformulation of GHKK App. C (perturbation → lifting to generic position by change of monoid, KS joints →
  joint walk); written proofs go in `pos/CSDPOS.md` before Lean.
* Real-valued functionals and "avoid countably many `t`" (Mathlib `Set.Countable` + density).
* `Fin (n+1)` bookkeeping for the extended seed (Finsupp on `Fin (n+1)`, `Fin.snoc`/`Fin.lastCases`).
* 2.4's cluster-side identity requires care with frozen monomials (`transp` maps `y^h ↦ y^{C h}`).
