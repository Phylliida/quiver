# Collatz mutation distance ≥ stopping time: blueprint (Phase 0)

Sources: prover log `prover-logs/collatz quiver.txt` lines 3042–3403 (metric extraction, 18-vertex exact
distance) and 3404–3806 (stopping-time lower bound); `docs/collatz/IDEAS.md` batches 6–7; committed Lean.
Journal: `docs/collatz/journal-DIST.md`. Nothing here relies on the prover's two-data-row rigidity: everything runs
on the verified four-row SC2 architecture.

## 0. Headline (proposed)

Family **(a)**: the direct five-generator SC2 quiver of `collatzRels` with letters `repNP 4`, binary targets:

* `src5 := quiverOfSC2 (repNP 4) collatzRels (XTP (repNP 4) collatzRels) : Mat 388`
  (`NSC2 collatzRels = 4·96 + 4 = 388`, `mTP = (2·5 + 2)(7 + 1) = 96`);
* `tgt5 n := quiverOfSC2 (repNP 4) collatzRels (YTP (repNP 4) collatzRels (collatzWordBin n))`
  (entries of O(log n) bits; the unary `collatzWord n` works verbatim too).

```lean
theorem collatz_distance_lower (n : ℕ) (h : ∃ k, collatz^[k] n = 1) (ks : List (Fin 388))
    (π : Equiv.Perm (Fin 388)) (hw : mutateSeq ks src5 = relabel π (tgt5 n)) :
    8 * collatzStop n ≤ ks.length + 4
```

with `collatzStop n := Nat.find h`. The proof chain is
`ks.length ≥ 4 ℓ_refl ≥ 4 |b_n|_H = 4 (2 δ(n) + 1) ≥ 8 (T(n) − 1) + 4`. Intermediate statements
`8 * δ n + 4 ≤ ks.length` and `ℓ ≥ 2 δ(n) + 1` are exported too.

## 1. Metric extraction (audit of the committed SC2 soundness)

**Target statement** (generic in `ρ`, `rels`, `u`; `Tang/MetricSC2.lean`):

```lean
theorem refl_len_of_mutateSeq (u) (ks : List (Fin (NSC2 rels))) (π)
    (h : mutateSeq ks (quiverOfSC2 ρ rels (XTP ρ rels)) = relabel π (quiverOfSC2 ρ rels (YTP ρ rels u))) :
    ∃ l : List (Fin (mTP rels)), (l.map fun i => refl (ρ.vTP rels i)).prod = ρ.LTP rels u ∧
      4 * l.length ≤ ks.length
```

**Audit, step by step** (the ⟹ direction of `refl_iff_mutEquivSC2m`). No step loses the word; lengths never grow.

| Step | Lean | Effect on the word | Length |
|---|---|---|---|
| reindex | `mutEquiv_reindex_iff` | letters mapped by `e` | `=` |
| gcd identification | `gMutEquiv_self_iff`, `rowGcd_of_gmutateSeq_eq` | only about `π` | `=` |
| self-freezing | `unfreeze_self`: `normalize` with `vS`, then frozen letters absent, `filterMap getLeft?` | deletions only | `≤` |
| unscaling | `mutEquivFixG_scale_iff` | same word | `=` |
| strict normal form | `reach_of_shapeGen`: `normalize_strict` | deletions (`bubble` makes `(pre' ++ post).length < n`) | `≤` |
| pair extraction | `decompGen` + `pull_last` (`ks''.length + 1 = ks.length`) | two letters per site letter | `2·|sites| ≤ |word|` |
| base case | `base_pm`, `aut_B0` (`d₀ = ±X`) | only the permutation `σ₀` | — |
| `−L` exclusion | `neg_not_prod_refl` (mod 4) | — | — |
| sites → reflections | `frame_iffG`: `l = (sylStack ks).reverse.map fst`, all syllables full | syllable normal form | `2·|l| ≤ |sites|` |

* `normalize`: strong induction on length; the step replaces `pre ++ k :: post` by the strictly shorter
  `pre' ++ post`. Adding `ks'.length ≤ ks.length` is a two-line change to a copy.
* `decompGen`: strong induction; the last letter and its mate are removed (`pull_last` exact length) and one site
  letter is appended. A copy with the invariant `2 * l.length ≤ ks.length` is mechanical (about 130 lines).
* `frame_iffG`: needs one new lemma, `sylWeight (sylStack ks) ≤ ks.length`, where a syllable `(i,(p,q))` weighs
  `[p] + [q]` (`sylPush` changes the total weight by at most `+1`). Full syllables weigh 2.
* Hence `4 ℓ_refl ≤ d`, the same constant as the prover's, for **every** SC2 family (generic in the normals).
  Lean cost: copies with length conjuncts of `normalize`, `decompGen`, `reach_of_*`, `rowOrbit_pm_*`,
  `unfreeze_self`, `gMutEquiv_self_iff`, `frame_iffG`, plus the weight lemma. **About 500–600 lines, low risk.**
  Committed files stay untouched.

## 2. Group-level lower bound

### 2.1 Reflections → pairs (Tang's `Membership.lean`)

`refl (v_g)` acts on `M₂(ℤ) ≅ ℤ⁴` as `r_g(X) = −g adj(X) g` (`refl_vec2`); `r_h r_g = (h g⁻¹, h⁻¹ g)` acting by
`X ↦ A X B⁻¹` (`Lam_mul`). An identity `∏ r_{g_i} = L_u` forces an even length and the pair
`(A, B) = (W, 1)`, with `W = [x, subst u]` in the free group `F = F(Gen k)`. This uses `det refl = −1`, the faithful
`Γ(4)` letter representation (`LetterRep`), and `−I ∉ Γ(4)` (`faithful_A`, `faithful_B`, `mod 4`).

### 2.2 The discrepancy invariant (generic)

For a factor `(g h⁻¹, g⁻¹ h)` one has `A θ(B)⁻¹ = g (θ(h) h)⁻¹ g⁻¹ · g θ(g)`, and
`A₁A₂ θ(B₁B₂)⁻¹ = A₁ (A₂ θ(B₂)⁻¹) A₁⁻¹ · A₁ θ(B₁)⁻¹`. So for an `ℓ`-reflection word, `A θ(B)⁻¹` is a product of
`ℓ` conjugates of `g θ(g)` or `(θ(g) g)⁻¹` over normals `g`.

**Affine group without analysis.** Let `Aff K` be the maps `z ↦ ε·(z ∘ π) + w` on `ℤ^K` (`ε = ±1`, `π` a
permutation of `K`, `w : K → ℤ` arbitrary, unbounded). Translations by `w` with `∀ k, |w k| ≤ C` are closed under
conjugation by `Aff K`, and their products add the bounds. No sup norms or truncation `D` are needed: we only
evaluate one coordinate.

**Generic lemma.** If `ρ : F →* Aff K` satisfies:
* `ρ ∘ θ = ρ` (every letter acts as an involution);
* `ρ(g)²` is a translation with coordinates bounded by `C` for every normal `g ∈ gListP rels`;

then `∏ r_{g_i} = L_u` with `ℓ` reflections gives `|w(k)| ≤ C ℓ` for the translation `w` of `ρ([x, subst u])`.

### 2.3 The Collatz action (family (a))

`K = collatzTower.P` (generated by `a, b, t, s`); `H = tGen = ⟨b₁, t, s⟩`; `f(k) = |k|_H` on `H`, `0` off `H`.
Letters of `Gen 4`, substitution `a ↦ pad₀ pad₁`, `a_{i+1} ↦ t_i s_i`:

| letter | `ρ` |
|---|---|
| `x` | `N : z ↦ −z` |
| `pad₀`, `pad₁` | `J_a`, `J_a ∘ L_a` |
| `t_i`, `s_i` (`a_{i+1} ∈ {b, t, s}`) | `J_{a_{i+1}}`, `J_{a_{i+1}} ∘ L_{a_{i+1}}` |
| `t_3`, `s_3` (`a_4 = c`) | `N`, `N ∘ τ_f` (`τ_f : z ↦ z + f`) |

* `L_g z = z ∘ (g⁻¹ ·)` is the left regular action of `K`.
* `J_g` is a **coset-reversing involution**: on each orbit `⟨g⟩k₀`, `g^j k₀ ↦ g^{−j} k₀`. Then `J_g L_g J_g = L_g⁻¹`,
  so `ρ(s_i)² = 1`. Membership.lean's `χ` already uses this device (`T_a`).

Checks:
* `ρ ∘ θ = ρ`.
* Arithmetic relators 1–4 act trivially (`L` is an action of `K`).
* The acceptance relators `[c, t], [c, s], [c, b₁]` act as translations by `±(f − L_h f)`, with
  `|f(k) − f(h⁻¹ k)| ≤ 1` (word metric; `H` is closed under `h⁻¹·`).
* For every normal `g ∈ {1} ∪ letters ∪ subst(R) ∪ q·subst(R)`, `ρ(g)²` is `1` or `(conj τ)·τ`, so `C = 2`.
* `ρ([x, subst [c, b_n]]) = τ_{−2(f − L_{b_n} f)}`; its value at `k = 1` is `2 f(b_n⁻¹) = 2 |b_n|_H`.
* Hence **`ℓ_refl ≥ |b_n|_H`**, for the unary and the binary spelling alike (they agree modulo relator 1).

### 2.4 `|b_n|_H ≥ 2 δ(n) + 1` (quantitative Britton)

Let `S_ρ = {j ∈ ℤ : undirected CStep-distance(j, 1) ≤ ρ}`.

**Claim.** If `g₀ x₁ g₁ ⋯ x_m g_m ∈ B` with `x_i ∈ {t^±, s^±}` and all `g_i ∈ TS(S_ρ)`, then the product lies in
`TS(S_{ρ + ⌊m/2⌋})`.

Proof by strong induction on `m`:
* Britton (outer letter `s`, then inner `t`) gives a pinch `x U x⁻¹` with `U` in an associated subgroup `⊆ B`.
* By IH, `U ∈ TS(S_{ρ + m_U/2})`.
* `φ^{±1}(U) ∈ TS(S_{ρ + m_U/2 + 1})`. The affine index maps `j ↦ 2j`, `j ↦ j/2`, `6k+4 ↔ 2k+1` are CStep edges;
  use `θ_mem_TS_iff`.
* Merging gives `m − m_U − 2` letters at radius `ρ + m_U/2 + 1`.

For an `H`-word of length `r` for `b_n`: group the `b₁^±` into `g_i ∈ TS(S₀)`. Then `n ∈ S_{m/2}`, so
`m ≥ 2δ(n)`, and `r ≥ m + 1`. Britton is available as `KLR/GroupTheory/MultipleHNN` (`ReducedWord`,
`eval_not_mem_base`, on Mathlib's `HNNExtension`), or Mathlib's normal words. `collatzTower` is a two-stage tower
of Mathlib HNN extensions (`WordProblem` `tower`). **The main cost and risk.**

### 2.5 Choice of family: **(a), the direct five-generator family (388 vertices)**

* (a): letters map straight to `G_C`'s generators; `ρ` is defined on `F(Gen 4)` by the table above. The metric
  extraction is generic, so (a) costs nothing extra there.
* (b) TwoGen (196): the letters are those of the 2-generator HNN overgroup `Ĝ ⊃ G_C` (`twoGenWord`). One would need
  an affine isometric action of `Ĝ` extending the one of `G_C * ⟨…⟩`, e.g. an induced action through the HNN
  embedding. The coset-reversing trick, the Lipschitz bound and the Britton count would all have to be redone for
  `Ĝ`, with no gain except `N`.
* Recommend (a). (b) can be a later corollary if an action-extension lemma for HNN extensions is ever built.

## 3. Stopping time

* `collatzStop n (h : ∃ k, collatz^[k] n = 1) := Nat.find h` (`T(n)`).
* `δ n := Nat.find (∃ ℓ, path of length ℓ in EqvGen CStep from n to 1)` via an explicit
  `Relation.ReflTransGen`-with-length (`SymmGen CStep` chains).
* `δ(n) ≤ T(n)`: the trajectory is a path (`cstep_collatz`).
* `δ(n) ≥ T(n) − 1`: on `ℤ` the CStep graph is the functional graph `j — C(j)`. The component of 1 lies in
  `ℕ⁺` (`C` preserves signs; `0` is a fixed point; `zero_not_mem_compOne`), and its only cycle is `{1, 4, 2}`.
  A shortest undirected path from `n` must descend the in-tree to the cycle and then reach 1 inside the cycle
  (≤ 1 step), while `T(n)` = tree part + forward cycle part (≤ 2). Proof by induction on path length with
  "the first backward step must be undone". **About 200 lines.**

## 4. Upper bound (feasibility; after the lower bound)

* A constructive derivation is needed: `[c, b_n] = ∏ wᵢ Rᵢ^± wᵢ⁻¹` from the trajectory, with conjugators of length
  O(bits) under the binary spelling.
  - The `2δ + 1` acceptance relators come from `b_n = v⁻¹ b₁ v`.
  - Transporting `b_j` costs arithmetic relators: `t b_j t⁻¹ = b_{2j}` needs `j` uses of relator 1 in unary, or
    O(log j) with the binary spelling and `t a t⁻¹ = a²`.
* This must be compiled through Tang's forward direction. `mem_M_iff_refl` and `isTrivial_iff_refl` are existential
  (closure induction). A length-tracking forward compiler would be about four reflections per relator conjugate,
  plus O(|w_i|) per conjugator letter, giving `d ≤ C · Σ_i (bits(n_i) + 1)²`-type bounds.
* Cost: a free-group identity generator with proof (large), a quantitative `isTrivial → refl word` compiler, and the
  four-mutations-per-reflection count (`mutEquivFixG_MSC_of_pairs` with lengths, easy).
* Estimate **1500–2500 lines**, high effort. Recommend after D1–D5, possibly only as a checked certificate for
  small n.

## 5. Milestones, sizes, risks

| # | File (new) | Content | Lines | Risk |
|---|---|---|---|---|
| D1 | `Tang/MetricSC2.lean` | length-tracking extraction: `refl_len_of_mutateSeq` (`4ℓ ≤ d`) | 500–600 | low |
| D2 | `Collatz/Distance.lean` | `CPath`, `δ`, `S_ρ`, `collatzStop`, `δ ≤ T`, `T − 1 ≤ δ` | 200–300 | low–medium |
| D3 | `Collatz/BrittonCount.lean` | the claim of 2.4, `bLen_ge : 2δ(n) + 1 ≤ |b_n|_H` (word length on `tGen`) | 500–800 | **high** (tower bridging, Britton) |
| D4 | `Tang/Discrepancy.lean`, `Collatz/AffineAction.lean` | 2.1–2.3: pairs, `Aff K`, `J_g`, `ρ`, `C = 2`, `ℓ ≥ |b_n|_H` | 500–700 | medium |
| D5 | `Collatz/DistanceMain.lean` | `src5`, `tgt5`, **`collatz_distance_lower`** (`c = 8`, `c′ = 4`), `#print axioms` | 150 | low |
| (D6) | — | upper bound (section 4) | 1500–2500 | high |

**Main risks.**
1. D3: Britton across the two-letter tower with base elements in `TS(S_ρ)`, and bridging `WordProblem`'s `tower`
   to `ReducedWord`.
   - Fallback: prove `|b_n|_H ≥ δ(n)`, or any linear bound; the headline constants become `4δ`.
   - Second fallback: do the induction on Mathlib's `HNNExtension.NormalWord` directly.
2. D4: the pair formula in our `Lam`/`fRow` coordinates. `refl_vec2` and `Lam_mul` exist; `−I` exclusion is reused
   from the SC2 proof.
3. D1: volume only.

**Constants.** `d ≥ 4ℓ`, `ℓ ≥ |b_n|_H ≥ 2δ(n) + 1`, `δ ≥ T − 1`, hence `d ≥ 8T(n) − 4`. For example
`n = 27` (`T = 111`): `d ≥ 884`, matching the prover's figure for its 134-vertex family. For `n = 1`: `d ≥ 4`.

## Decisions (2026-11-30)
User: go with family (a), the 388-vertex five-generator family; the upper bound comes after the lower bound. User: "most ambitious": after both 388-vertex bounds, transfer them to the 196-vertex family, then attempt the digit-weighted Ω(S) as a stretch.

## 6. Upper bound on the 388-vertex family (Phase 1 addendum, 2026-11-30)

**Statement (target).** For `n` reaching `1` there is a word `ks` with `mutateSeq ks src5 = relabel π (tgt5 n)` and
`ks.length ≤ 8 K · S(n)²`, where `S(n)` is the size of an explicit relator derivation of `[c, W(n) b W(n)⁻¹] = 1`
built from the trajectory (`S(n) = O(Σᵢ (nᵢ + 1)(nᵢ + T(n)))`, so `d = O(T(n)² M(n)⁴)` with `M(n)` the largest
trajectory value). A bound polynomial in `T(n)` and the *bit lengths* is not available for our binary group: the odd
step `s a^{6k} s⁻¹ = a^{2k}` is derived through `(a²)^k`, i.e. in unary (the ternary group of IDEAS batch 3 would
fix this). The bound is honest about this.

**Chain.**
1. *Full moves with lengths* (`Tang/ForwardLen.lean`): a word of `ℓ` reflections with product `L` gives a mutation
   word of length `4ℓ` (`mutEquivFixG_MSC_of_pairs`: `fullWord σ i` has length 4; reindex/scale keep the word).
2. *M-cost* (`Tang/MCost.lean`): `(w, 1)` written with `c` generators `(g, g⁻¹)^{±1}` of `M` gives a reflection
   word of length `2c` with product `Λ(w, 1)` (`Lhat_gen'`, `Lhat_gen_inv`: two reflections per generator).
   Calculus: `(θ(g)g, 1)` costs `|g| + 1` (`(θ g, g)` via letters, then `(g, g⁻¹)`); conjugation by a word `d`
   costs `2|d|` (`(d, θ d)`); products add.
3. *Compile* (Tang's centrality, quantitatively): if `mk u = ∏ⱼ cⱼ rⱼ^{±} cⱼ⁻¹` with size
   `S = Σ (2|cⱼ| + |rⱼ|)`, then `(wOf u, 1)` has M-cost `≤ K S²`. Uses `[x, ∏ yⱼ] = ∏ Pⱼ [x, yⱼ] Pⱼ⁻¹`,
   `C Z C⁻¹ = [C, Z] Z`, `[q, Z] ∈ N` at cost `O(|Z|)` from `θ(Z)Z` and `θ(qZ)qZ`, `[x, n] = (x n x⁻¹) n⁻¹`.
4. *Collatz derivation* (`Collatz/Derivation.lean`): along the trajectory, unary transport
   `b_{2j} = t b_j t⁻¹` (`j` uses of relator 1, one of relator 2), `b_{2k+1} = s b_{6k+4} s⁻¹` (`k` uses of relator 3,
   one of relator 4), the conversion `W(n) → aⁿ` (`O(n)` uses of relator 1), and the acceptance part
   `[c, v⁻¹ b₁ v]` (`2T + 1` uses of relators 5–7). Gives `S(n)` explicitly.
5. *Assembly* (`Collatz/DistanceUpper.lean`): `collatz_distance_upper`.

**Cost / risk.** About 1500–2000 lines. Steps 1–2 low risk; step 3 medium (bookkeeping of free-group identities);
step 4 medium-high (explicit identities with words, best done with a small "derivation" datatype and `simp`-checked
identities per step).

## 7. Transfer to the 196-vertex exported family (2026-11-30)

**Upper bound: done** (`Collatz/DistanceUpper196.lean`, `collatz196_distance_upper`: `≤ 374 400 · S(n)²`). The derivation
of §6 maps letter by letter through `twoGenWord` (`a_j ↦ w_{j+1}(a, t)`, length `≤ 30`).

**Lower bound: done** (`Collatz/AffineTwoGen.lean`, `Collatz/DistanceMain196.lean`; standard axioms, scratch check
`lean/scratch-DIST/Axioms196.lean`). The statement is the same as for 388 vertices:
`collatz196_distance_lower : 8 · collatzStop n ≤ ks.length + 4`. `collatz196_distance` gives both bounds on the exported
type `Fin (NSC2 (twoGenRels collatzRels))`, and `collatz196_distance_fin` gives them on `Fin 196` (`src196`, `tgt196 n`,
with `collatz196_iff`). Only D4 changes (`refl_len_ge_collatz2`). D1 is generic, and D2/D3 are about `K`. The construction:

1. *Space.* `KH2 = HNN(K ∗ F(a, b); y_i ↦ z_i)`, where `y_i = b^{-i} a b^{i}`, `z_i = g_i a^{-i} b a^{i}`, `i ≤ 5`, and
   `g = (1, a, b, t, s, 1)` (`c ↦ 1`). This is `TwoGen.lean`'s construction over `K` instead of the presented group;
   `fA_inj`/`fB_inj` are generic. Coordinates are `ℤ^{KH2}` with left translations (`Lp2`, generic in the group), and
   `ι2 : K ↪ KH2`.
2. *Weight.* `F2 = |·|_H` on `ι2 K` and `0` elsewhere. It is still 1-Lipschitz for the `H`-generators (`F2_lip`).
3. *Cocycle.* `θ2 x = Φ2(ζ_x)(0)(x)`, where `Φ2 : F₆ → Aff` sends `e_i ↦ L_{z_i}` and `e_5 ↦ trP F2 ∘ L_{z_5}`, and
   `x = ζ(ζ_x) · rep(x)` on the free left orbits of `Z = ⟨z_i⟩ ≅ F₆`. Then `θ2 − L_{z_i}θ2 = δ_{i5} F2`
   (`θ2_sub`, a two-line computation with `zw_mul`).
4. *Two generators.* `a ↦ L_α` and `t ↦ trP θ2 ∘ L_τ`. The conjugation formula `conj_aff` and the pure group identity
   `evalW_wW_of` give `w_{j+1}(a, t) ↦ L_{a_j}` (`j < 4`) and `w_5(a, t) ↦ trP F2`. So `twoGenWord r` acts exactly as
   `r` does in D4 (`evalW_two`).
5. *Involutions.* `x ↦ −id`, `pad₀ ↦ J_α`, `pad₁ ↦ J_α L_α`, `t₀ ↦ U2`, `s₀ ↦ U2 · tAct`, where
   `U2 z = −z∘φ_τ + u2` and `u2(τ^n r) = Σ_{i<|n|} (θ2(τ^{i+1} r) − θ2(τ^{−i} r))`. Here `τ` has infinite order, via the
   HNN lift to `ℤ`. Then `U2² = 1` (`u2∘φ_τ = u2`), and `(U2 · tAct)² = 1` follows from the one-step recursion `u2_key`.
6. Relators act as translations bounded by `1`, normals have `ψ(g)²` bounded by `2`, and the target is
   `trP(−2(F2 − F2(ι b_n⁻¹ ·)))` with value `−2|b_n|_H` at `ι b_n`. These are the D4 arguments verbatim.

## 8. Stretch: the digit-weighted lower bound — blueprint and feasibility verdict (2026-11-30)

**Target (prover log, `collatz quiver.txt` ll. 3807–4222).** `d_μ(B_*, B(n)) ≥ 8Δ(n) + 8δ(n) + 4`. Here
`Δ(n) = Θ(𝒮(n))`, with `𝒮(n) = Σ_{i ≤ T(n)} (1 + ⌊log₃ n_i⌋)` the total digit count along the trajectory. The log's
argument has four parts:

1. *Its own group.* The log uses the **ternary** six-generator group `⟨a, p, b, t, s, c⟩` with ten relators, including
   the carry `p a p⁻¹ = a³`, which is **free** in the cost.
2. *Weighted area theorem.* With carry cells free and arithmetic/acceptance cells costing 1,
   `A_joint(u_n) = 2Δ + 2δ + 1` and `A_joint([x, u_n]) = 4Δ + 4δ + 2`. The lower half is a van Kampen band (corridor)
   argument: annulus removal; the band carrying the surviving `b` has width `≥ 2λ(k) + 1`, where `λ(k) = |a^k|` in
   `BS(1,3)`; and the `c`-band.
3. *Invariant.* A bi-invariant metric `d_D(g, h) = min(D, ν(g⁻¹h))`, with `ν` the weighted area itself. Its only
   nontrivial input is the band theorem in part 2.
4. *Encoding.* A new two-generator encoding (reflections `P, Q` with `PQ = S`, and `R_i` acting on coordinate `j` by
   `g_i^{-⌊j/2⌋}`) that makes the letters involutive isometries for `d_D`. The log applies all of this to its
   134-vertex architecture.

### 8.1 Verdict for the committed families (388 and 196 vertices): unattainable, so the statement has to change

The committed presentation `collatzRels` compresses with **`t` itself**: `t⁻¹ a² t = a` is both the carry and the
halving relator, and the binary spelling satisfies `W(2m) = t W(m) t⁻¹` syntactically (`binW`). So a halving step
costs **one** cell (`t⁻¹ b t = b`), not `2λ(k) + 1`.

*Explicit witness.* `binW (2^k) = t^k a t^{-k}`. Hence `collatzWordBin (2^k) = [c, B]` with
`B = t^k a t^{-k} b t^k a⁻¹ t^{-k}`. Rewriting each of the two occurrences of `B` to `t^k b₁ t^{-k}` takes `k` uses of
`t⁻¹ b t b⁻¹`. Moving `c` past `t^{±k}` takes `2k` uses of `[c, t]`, and one use of `[c, b₁]` finishes. So
`u_{2^k}` is a product of **`4k + 1` conjugates of relators**, while `𝒮(2^k) = Θ(k²)`.

*Ceiling of our method.* Take any invariant of the D4 type: letters are involutive affine isometries, and every
relator acts as a translation bounded by `c₀`. This covers `AffineAction` and `AffineTwoGen`. For such a ψ,
`ψ(subst u)` is a translation of norm `≤ c₀ · (number of relator conjugates)`. Conjugation by isometries preserves the
norm (`CP`), so `ψ([x, subst u])` has norm `≤ 2 c₀ · area(u)`. With the D4 constants, `refl_len_discrepancy` can never
certify more than `ℓ ≥ area(u)`, hence `d ≥ 4 area(u) + O(1)`.

For `n = 2^k` this ceiling is `16k + O(1)`. The committed bound `8T − 4 = 8k − 4` is already within a factor of 2 of
it. **So `d ≥ c·𝒮(n)` cannot be proved for the 388/196 families by any invariant of this kind.** Whether it is true is
open. The true distance can exceed the area, because reflection words also pay for conjugators. The committed upper
bound is exponential in `k` for `2^k`, so it neither confirms nor refutes the claim.

*What is natural for these families instead.* The odd step `2m + 1 ↦ 6m + 4` goes through `s`, whose associated
subgroup `⟨a², a b a⁻¹⟩` is free and contains no compression letter. So the `s`-band carries `(a²)^m`: the step costs
`≈ 2m + 1` cells, **unary** in the value. The expected area is therefore
`≈ 2δ + 1 + Σ_{even steps} O(1) + Σ_{odd steps} (2m_i + 1)`, which is value-weighted rather than digit-weighted. This
matches the unary odd step of the committed upper bound.

A value-weighted lower bound `d ≥ c · Σ_{odd i} n_i` would need a new invariant. If `c` acts by a pure translation,
`[trP F, X]` has translation part `F − L_X F` for every affine `X`, so the arithmetic cocycles cancel. Hence `c` must
act with a nontrivial linear part (for example on `ℤ^{K × ℤ}`), and a cocycle `θ_s` must be Lipschitz along
`⟨a², b₁⟩` while `F` jumps by `≈ m` across `s`-edges. I do not have a proof that such a cocycle exists: the abelian
(relation-module) area could be smaller than the area. **Research-level; I would not start it without a paper proof.**

### 8.2 Verdict for the log's ternary route: out of reach as a near-term formalization

It needs three new pieces of infrastructure.

1. **A ternary Collatz group.** A new tower datum with base `BS(1,3)`-type carry `p`, the correspondence
   `IsTrivial ↔ convergence` (the analogue of `Group/Presentation/Binary` plus the AC map), and the ternary spelling
   `W₃`. The generic tower machinery should carry it. Estimate 1000–1500 lines, medium risk.
2. **A new quiver family.** Generic SC2 gives `NSC2 = 4 mTP + 4` vertices with `mTP = 14 · 11`, i.e. 620 vertices
   (`24·10 + 28 = 268` in the two-generator form), plus a size theorem and an `iff`. About 150 lines, low risk. This is
   *not* the log's 134-vertex architecture, which the repo does not have.
3. **The weighted-area lower bound `A_joint(u_n) ≥ 2Δ + 2δ + 1`.** This is the crux, and the repo has **no**
   machinery for it. There are no van Kampen diagrams or corridors. D3's `TC`/graded-pinch calculus bounds
   *subgroup length* via Britton, not *area*. The log's transfer invariant `ν` is the area itself, so it gives no
   bypass. An algebraic route would be the LP dual: cocycles or quasi-norms certifying the band widths. That runs into
   the same open "abelian area vs. area" question as in 8.1. Formalizing van Kampen diagrams and band surgery
   (annulus removal, corridor peeling) in Lean is a multi-month project in its own right.

Also needed: the exact `λ(k)` formula, or just `λ(k) ≥ 2⌊log₃ k⌋ + 1` (easy, about 200 lines), and the metric
version of the discrepancy lemma with the `P, Q, R_i` encoding (about 400 lines, low–medium risk).

**Overall: out of reach.** Item 3 has no known formalizable proof, and items 1–2 are only worth building once 3 is
settled. I recommend **not attempting** the digit-weighted stretch.

### 8.3 Achievable alternatives (pick any; none started)

* **(A) Ceiling theorem, low risk, about 250 lines.** Formalize 8.1: an explicit `4k + 1`-term relator expression for
  `collatzWordBin (2^k)`, and the lemma that every D4-type invariant certifies at most `ℓ ≥ area`. This turns "the
  stretch is unattainable by our method" into a theorem.
* **(B) Binary-aware upper bound, low–medium risk, about 400 lines.** A derivation that keeps the binary spelling on
  even steps (`W(2m) = t W(m) t⁻¹`, one `t⁻¹bt = b` cell plus conjugators of length `O(log n)`). For powers of two it
  gives `d(2^k) ≤ c · k⁴` on 388/196, against the current bound, which is exponential in `k`. Together with the
  committed lower bound: `8k − 4 ≤ d(2^k) ≤ c·k⁴`.
* **(C) Value-weighted odd-step lower bound, research, high risk.** See 8.1. It needs a paper proof of the cocycle
  first.
* **(D) Ternary route, multi-month.** See 8.2.
