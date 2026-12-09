# FZCOUNT blueprint: Fomin–Zelevinsky counting theorems (simply-laced finite type)

Agent FZCOUNT, 2026-12-08. Lean dir `lean/QuiverMutation/FZCount/`, journal `agents/FZCOUNT.md`.
Sources: [FZII] Thm 1.9 (cluster variables ↔ Φ_{≥−1}), [YGA] Props 3.7–3.9 (f-vector recursion, Catalan
numbers), Thm 2.6 (τ-orbits). Statements for skew-symmetric `B⁰ : Mat n` mutation equivalent to an orientation
of `X ∈ {A_n, D_n, E_6, E_7, E_8}`; principal coefficients (`IsClusterVar`, `clusOf`) and coefficient-free
(`IsCFClusterVar`, `cfClusOf`).

## 0. Headline statements

* **(V)** `#{z | IsClusterVar B⁰ z} = #{z | IsCFClusterVar B⁰ z} = |Φ⁺(X)| + n`, with explicit values
  `A_n: n(n+3)/2`, `D_n: n²`, `E_6: 42`, `E_7: 70`, `E_8: 128`; and a bijection cluster variables ≃ Φ_{≥−1}
  (via `g`-vectors / `d`-vectors relative to an acyclic seed, see §2; not FZ's denominator map).
* **(C)** number of seeds up to permutation = number of clusters (sets) = number of coefficient-free clusters
  = `N(X)`: `A_n: C(2n+2,n+1)/(n+2)`, `D_n: (3n−2)/n · C(2n−2,n−1)`, `E_6: 833`, `E_7: 4160`, `E_8: 25080`.

## 1. Global inputs already in the library

* Covering argument (`FiniteType/Covering.lean`, `Finite2bCore.lean`): joint states `(clusOf B⁰ ks, Q-seed)`
  are determined by the `Q`-shadow (`CovHyp.sh_injective`), `Q` acyclic upper labelled, PD Cartan form.
* Speyer–Thomas Thm 1.4 both directions (`speyerThomas'`): C-matrices of `Q` = families satisfying (1)–(3).
* Dual bases (`Comb/DualSign.lean`): `d_a = dvec Q ks a` (right χ₀-dual of the c-vectors), left dual
  `e_a = −Φ d_a`, Gram orders (positives first, χ₀ lower-triangular zero), `dvec_sign` (`d ≤ 0` or `[P_i]`),
  `dvec_isRealRoot`; `Uᵀ d = g` (`FuKeller.lean`).
* Re-rooting by a source round (`Comb/Reroot.lean`): `d(srcRound ++ ks) = τ_D d(ks)`, `d(rev ++ ks) = τ_D⁻¹ d`.
* Inversion sets of `Φ^{±1}` and `s_0⋯s_{i−1} e_i = [I_i]` (`Comb/Weyl.lean`); green potential
  (`FiniteType/Potential.lean`, `greenPot_lt`).

## 2. Star theorem (the global step)

**Thm S.** `Q` skew, upper labelled, PD. If `dvec Q p l = dvec Q p' l'` then `(p,l)` and `(p',l')` are
connected by mutations avoiding the position (`seedOf Q (p ++ w) = (seedOf Q p').perm σ`, `w` avoids `l`,
`σ l = l'`).

Proof for `d = [P_i]` (target `([], i)`):
1. Green walk avoiding `l` (terminates by `greenPot`), `d_l` constant. End seed `N`: `c_j ≤ 0` (`j ≠ l`).
2. `c_l ≥ 0` (else all `c ≤ 0` ⇒ `d_l ≤ 0`, but `[P_i] ≥ 0`). Gram order puts `l` first ⇒ `e_l = c_l`;
   `e_l = −Φ[P_i] = [I_i]`. Hence `c_l = [I_i]` and `χ₀(c_j, [I_i]) = (c_j)_i = 0` for `j ≠ l`.
3. ST(3) at `N` with `c_l` first: `∏_{j≠l} s_{c_j} = s_{[I_i]}Φ = s_0⋯ŝ_i⋯s_{n−1}` (prefix identity).
   Restricting to `Q∖i` (`Qdel i : Mat (n−1)`, upper labelled, PD): the restricted family satisfies ST(1)–(3)
   for `Q∖i`; by ST "if" it is a C-matrix of `Q∖i` at some `ks''`.
4. Restriction commutes with mutation at positions `≠ l` (entrywise matrix mutation). Mutating `N` along the
   lift of `rev ks''` gives `N''` with `c_j = e_{σ j}` (`j ≠ l`); `(c_l)_i = 1`, ST(2) + `(c,c)=2` + PD force
   `c_l = e_i`. So `N''` = initial seed up to `σ`.
General `d`: every realized `d` is `τ_D^m [P_i]`; transport by prefixing `rev(srcRound)^m` / `srcRound^m`
(seeds at `srcRound ++ p` are a function of the seed at `p`, via TS+ and `C` = dual of `D`).

## 3. Realized d-vectors and segments

`D := {dvec Q p l} = {[P_i]} ∪ −Φ⁺` (⊆: `dvec_sign`, `dvec_isRealRoot`; ⊇: for `β ∈ Φ⁺` take the first
`k` with `Φ^{−k}β ≱ 0`; `Φ^{−(k−1)}β = [I_i]`, so `−β = Φ^k[P_i] = τ_D^k[P_i]`, realized at `srcRep k`).
Segments `S_i = {τ_D^k [P_i] : 0 ≤ k < r_i}`, `r_i = 1 + min{k ≥ 1 : Φ^k[P_i] ∈ −[P]}`, partition `D`;
`|D| = Σ r_i = n + |Φ⁺|`.

## 4. Cluster variables (V)

* Upper bound: joint states for `B⁰ ∼ Q`; the `B⁰`-cluster variable of `(ks,l)` depends only on the `Q`-side
  `d`-vector (Thm S + `sh_injective`) ⇒ `#vars ≤ |D|`; cf variables are images (`cf_specialise`).
* Lower bound: `Q_bip` bipartite upper labelled orientation, `w` with `Q_bip w < 0`. For `z = x^g F(ŷ)`
  (principal at `Q_bip`, `F(0)=1`), `z|_{y=1} = Σ f_a x^{g+Q a}` has the unique `w`-minimal monomial `x^g`,
  so cf variables of `Q_bip` determine `g`, hence `d = U^{−T} g`: `#cf(Q_bip) = |D|`.
  Transport `cf(B⁰) ≅ cf(Q_bip)`: substitution `x ↦` cf cluster of `Q_bip` at `ks1` maps cf variables of `B⁰`
  to those of `Q_bip`; injective on `ℤ[x^{±1}]` by the left inverse given by the reverse substitution
  (Laurent phenomenon on both sides; no transcendence degree needed). `#prin(B⁰) ≥ #cf(B⁰)`.

## 5. Clusters (C)

* A `B⁰`-cluster determines its joint state (variables ↔ `d`-vectors ↔ `Q`-side `C` ↔ state). So all four
  cluster counts equal `N(Q) := #{seedOf Q p}/perm`, independent of the orientation.
* `|K_d| = N(Q∖i)` for `d ∈ S_i` (`K_{[P_i]}` ≅ seeds of `Q∖i` by restriction + Thm S; `τ^k` bijection).
* **Recursion** (YGA Prop 3.7 analogue): `n·N(Q) = Σ_d |K_d| = Σ_i r_i N(Q∖i)`; `N(Q₁ ⊔ Q₂) = N(Q₁)N(Q₂)`.
* Types: `A_n` (path): `Φ 1_{[a,b]} = 1_{[a+1,b+1]}`, `r_i = n+1−i`; `D_n` (library orientation): ε-coordinates,
  `Φ` = negacycle `ε_0→⋯→ε_{n−2}→−ε_0`, `ε_{n−1}→−ε_{n−1}`, `r_i = n`; `E_n`: `r_i` by `decide`.
  Catalan identities: `A`: YGA's computation; `D`: `N(D_n) = Σ_i N(D_n∖i)`; `E`: numeric.

## 6. Files (estimates)

| file | content | lines |
|---|---|---|
| `Basic.lean` | seeds mod perm, `C` ↔ `D`, `Seed` from `C`, perm-equivariant shadows | 400 |
| `Restrict.lean` | `Qdel`, restriction of seeds/ST conditions, lifted paths | 900 |
| `Star.lean` | Thm S for `[P_i]` | 600 |
| `Tau.lean` | τ-action, general Thm S, `D`, segments | 700 |
| `Joint.lean` | `B⁰` transfer, upper bound, cluster ↔ state | 600 |
| `CoeffFree.lean` | bipartite `w`-argument, cf transport | 1200 |
| `Recursion.lean`, `Product.lean` | `n N = Σ r_i N(Q∖i)`, products | 1200 |
| `TypeA/D/E.lean`, `Catalan.lean` | orbit data, identities | 2000 |
| `Main.lean`, `CheckAxioms.lean` | headlines | 300 |

Total ≈ 8–9k lines. No `native_decide`; E-type data by `decide` on 6–8-dimensional integer vectors only.

## 7. Status (2026-12-08): DONE, all of §0 formalized

Files `lean/QuiverMutation/FZCount/` (4934 lines, axioms: propext, Classical.choice, Quot.sound; no sorry,
no `native_decide`). Headlines in `Main.lean`: `FZ_clusterVar_count`, `FZ_clusterVar_bij`, `FZ_clusters_count`,
`numClusters_A`, `numClusters_D`. Deviations from the plan:
* `|D| = Σ r_i` and `|Φ⁺|` are obtained from the segment lengths (no separate root enumeration).
* `D_n`: `Φ` computed directly in simple-root coordinates on the shapes `[a,b]`, `S2`, `S3` (ε-coordinates only as
  guidance); `N(D_n) = (3n-2) C_{n-1}`.
* `E_n`: segment lengths certified by explicit `Φ`-orbits checked with `decide` through `U w = -Uᵀ v`
  (data generated by `fzft/gen_e_orbits.py`); deletions `E_n ∖ i` by `NQ_split` + `decide` identifications.
* The cf lower bound uses a bipartite orientation (`Bip.lean`) and the field-free transport `CfTransport.lean`;
  `A_1` handled by the zero-quiver lemma.
