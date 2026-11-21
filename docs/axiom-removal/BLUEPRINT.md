# Removing both remaining axioms: scoping blueprint

Targets: `axiom clusterModel_exists` (`lean/QuiverMutation/ClusterCat.lean`) and `axiom
fuKeller_gvec_mutation` (`lean/QuiverMutation/Axioms/FuKeller.lean`). Binding constraint (user
decision): reach zero axioms. No strengthening of an axiom, no axiom trading, and no unproven
hypotheses in reported theorems.

**Status (2026-11-20): done.** Route U0 is complete (milestones M-A1–M-A8, journals
`M-A1-journal.md` … `M-A8-journal.md`; summaries in `lean/PROGRESS.md`). Both axioms are gone and the
library uses no axioms beyond Lean's standard ones. Deviation from §5 (M-A8), by user decision: the
object layer and the two axiom files were not deleted but moved with `git mv` to `lean/old/`, outside
the lakefile glob, together with `lean/old/ObjectLevel.lean` (the 21 declarations of surviving files
whose statements mention a cluster model). `Derived.lean` / `DerivedModel` stays: internal lemmas
stated for an arbitrary model still use it. Gate G4 (optional Phase II) remains open.

This is a planning document. When it was written, no project file was edited. Files in this directory:
* `journal.md`: the work log;
* `check_dual.py`: numerical sanity checks, which support statements but never justify them (§7);
* `fields.lean` / `fields.out`: a meta-script and its output, listing the axioms, the model fields
  and the cluster-layer lemmas in the proof term of every reported theorem (§1);
* `probe.lean`: the key new statements of §5 in Lean, with `sorry`. It elaborates against the
  current library in 6 s. To rerun, copy it to the scratchpad and run
  `lake env lean` from `lean/`.

Sources: papers on hand in `docs/papers/`. Statements I checked in a source are cited with their
number. Statements I did not check are marked **(recalled)**. Arguments marked **(new)** are mine:
I checked them on paper and numerically, and I know of no source for them.

---

## 0. Verdict

1. **No cluster category is needed, and neither is Phase II.** Every reported theorem that uses
   `clusterModel_exists` has a purely combinatorial statement. Its proof uses the cluster category
   only as a dictionary for three kinds of facts about the dual basis `d_a` of the `c`-vectors. All
   three can be stated and proved in terms of seeds, with no objects:
   * **(F1) Lemma D, sign form.** At an acyclic root, every `d_a` is either `≤ 0` or a projective
     class `projClass i`. At a source `k`, `d_a = projClass k` forces `c_a = e_k`, so row `k` of
     `G` is sign-coherent.
   * **(F2) Re-rooting by a source round** acts on `d`-vectors as the class-level `τ_C^{±1}`: by
     `Φ^{±1}`, except at the projective classes. Write `Θ` for the class-level `τ_C^{-1}`.
   * **(F3) The trichotomy** "transjective / regular" on classes. It is tautological, given
     `tclass_nonneg'`, `tclass_inj` and `pF_tclass_pos`, which are proved.
2. **(F1) has a short elementary proof from Speyer–Thomas (new, §3.1).** Order the `c`-vectors as
   ST's order does: positives first, with a unitriangular Euler Gram matrix (`seedGram`, proved).
   Then the right `χ₀`-dual of a negative `c`-vector, and the left `χ₀`-dual of a positive one, are
   Neumann series with nonnegative coefficients. A Weyl-group fact handles the rest: `Φ⁻¹` makes
   exactly the injective classes negative. All the inputs are already formalized without axioms:
   `speyerThomas'`, `seedGram`, `dualBasis_spec`, `dvec_isRealRoot`, `companion_mul_coxeter` and
   Kac's sign lemma. `check_dual.py` found zero failures in more than 4 000 dual vectors (§7).
3. **(F2) follows from (F1) and the left-end formula at a source.** `LeftEnd.leftEnd` is already
   proved. Its hypotheses at the acyclic roots `r_j` of a partial source round are exactly ST plus
   (F1). `PrefixRoot.lean` already runs this induction, with hypotheses taken from the cluster model.
   It needs porting to classes.
4. **`fuKeller_gvec_mutation` then becomes unused.** Its only consumer is Lemma D in object form
   (`FKChain.backFrom_neg_round` → `ClusterIndex.lemmaD_of_index`). Once the consumers work with
   classes, no reported theorem needs it, and it can be deleted. Phase I (M1–M6) remains as the
   conditional theorem `SCBoth B⁰ → (FK statement)`.
5. **Recommendation: route U0** (§2–§5). It has three parts:
   * prove (F1) and (F2);
   * port the about 230 model-touching lines of the consumers (and the lemmas around them) to
     classes;
   * delete the object layer and both axioms.

   **Estimate: 3–6k new lines (best guess about 4.5k), 9–11 one-agent milestones.** About 3k lines
   of object-level code are deleted. Research risk is low: the only new mathematics is §3.1, and
   gate G1 tests it in Lean after about 1k lines.
6. **The alternatives are strictly more expensive and buy nothing for the axiom count** (§4):
   * U1 (GHKK Phase II plus the rewrite) = U0 plus 14–28k lines. GHKK does not supply (F1).
   * U2 (a concrete cluster category) costs 25–45k lines.
   * U3 (a module-theoretic model of cluster-tilting objects) costs 12–22k lines.

   Phase II remains available as an **optional** upgrade that makes the FK statement
   unconditional. That is gate G4, after zero axioms.

---

## 1. What the two axioms feed (computed from the proof terms)

`fields.lean` walks the proof term of each reported theorem (restricted to `QuiverMutation.*`
constants). It reports the axioms, the fields of `DerivedModel` / `ClusterModel` / `IndexData` that
occur, and the cluster-layer lemmas referenced directly from outside the cluster layer. Output:
`fields.out`. The cluster layer is `ClusterCat`, `ClusterMut`, `ClusterIndex`, `ClusterRound`,
`ClusterStab`, `Derived`, `Transjective`, `FuKeller`, `Axioms/FuKeller`, `FKChain` and
`FieldRedundancy`.

| Reported theorem | Axioms (besides the standard three) | Fields used |
|---|---|---|
| `tauShift`, `theoremB'`, `select_exists'`, `perronNO'`, `select_exists_minus'`, `perronNO_minus'`, `chain` | `fuKeller_gvec_mutation`, `clusterModel_exists` | all 34: the 7 data fields of `DerivedModel` (`Obj`, `cls`, `sh`, `tau`, `hom`, `P`, `IsMod`), its 16 property fields below, the 4 `ClusterModel` fields (`complement`, `tauC_fd`, `tauC_ext`, `idx`) and the 7 `IndexData` fields |
| `select_pass'`, `select_unique'`, `select_pass_minus'`, `select_unique_minus'` | same | 33 (all except `tauC_fd`) |

Also on the path: `signstable` (`SignStable.lean`), `TF.signstable` and `theoremB`
(`TheoremBT2.lean`), and `Discharged.lean`. All of them reach the axioms only through
`tauShift_of_cluster` or the `select_*` lemmas.

`DerivedModel` fields used: `cls_sh`, `cls_tau`, `cls_P`, `sh_tau`, `hom_sh`, `serre`, `mod_unique`,
`hom_mod_vanish`, `euler`, `P_mod`, `cls_mod_nonneg`, `mod_rigid_inj`, `T_mod`, `T_shmod`,
`T_cls_inj`, `T_ne_sh`. `IndexData`: `ind`, `ind_self`, `quiv`, `quiv_proj`, `quiv_mut`, `ind_mut`,
`ind_proj`.

**How the consumers use the model.** The model-touching code is concentrated: about 73 lines in
`ChainCore.lean` and about 20 each in `SelectPass`, `SelectMinus` and `SelectExists`, plus the
whole of `ClusterStab`, `ClusterRound`, `PerronCT` and the model part of `PrefixRoot`. It uses the
model in exactly three ways:

* **(U-a) Lemma D plus the classification of summands.** `lemmaD` turns `d_a` into
  `-cls (ctOf ks a)`. Then:
  * `fd_cases` splits the summand into a transjective lift `cT y` or a regular module;
  * `cls_inj` and `cls_mod_nonneg` turn these into class facts;
  * `perron_regular_ct` / `pF_cls_neg_ct` give the signs of `p` and `q`.

  Users: `select_pass` (`SelectPass.lean` l. 420–447), `select_pass_minus`, `deep_ratio`,
  `pF_liftP`, `PerronCT.lean`.
* **(U-b) τ-dynamics under re-rooting.**
  * `ctOf_srcRound` / `ctOf_srcRep_append`: a source round acts as `τ_C` on cluster-tilting
    objects. This uses `complement` to define mutation, `tauC_*` to commute `τ_C` with mutation,
    `cls_inj` and Lemma D.
  * `iter_ctOf_reroot`, `tauC_iter_cT`, `tauC_iter_regular`.

  Users: `stable_dvec` → `tauShift_of_cluster`, `stable_C_plus` → `select_exists`, `deep_ratio`,
  `shift_ctOf`.
* **(U-c) Lemma D at the roots `r_j` of a partial source round.** `PrefixRoot.lemmaD_prefix`
  combines the left-end formula with lifts `liftP` to the fundamental domain of `Σ_j`. Users:
  `sign_at_prefix`, `prefix_sign`, `chain_sub`, `chain_sup`.

**Field by field: what replaces it in U0.**

| Field(s) | Role in the current proofs | U0 replacement |
|---|---|---|
| `complement` | defines `mutCT`, `ctOf` (objects attached to paths); `mutCT_tauC`, `foldl_append_reverse` | none needed. Seeds are paths, and `seedOf B⁰ (l ++ l.reverse ++ ks) = seedOf B⁰ ks` |
| `tauC_fd`, `tauC_ext` | `τ_C` preserves cluster-tilting objects (`isCT_tauC`, `ctOf_srcRound`, `extC_cT`) | (F2): `d(srcRound ++ ks) = Θ⁻¹ d(ks)` and `d(srcRound.reverse ++ ks) = Θ d(ks)`, column by column |
| `idx.*` (with the FK axiom) | Lemma D: `d_a = -[ctOf ks a]` | (F1), sign form only. Nothing identifies objects |
| `mod_rigid_inj` (`cls_inj`) | identifies objects by their classes (`ctOf_srcRound`, `perron_regular_ct`, `ctOf_srcPrefix`) | not needed: the proofs work with classes |
| `serre`, `hom_mod_vanish`, `euler`, `hom_sh`, `mod_unique`, `P_mod` | rigidity of `kQ`, `kQ[1]`, `roundCT` (`isCT_P`, `isCT_roundCT`, `hom_P_P`); `sh ≠ mod` | not needed |
| `cls_sh`, `cls_tau`, `cls_P` | classes of `P_i[1]`, `τ^m P_i` | the definitions `projClass`, `tclass` |
| `cls_mod_nonneg` | sign of module summands | (F1) |
| `T_mod`, `T_shmod`, `T_cls_inj`, `T_ne_sh` | transjective lifts in the fundamental domain (`cT`, `fd_cases`, `cT_injective`) | class-level `tcls` (§3.3), with `tclass_nonneg'` (`TheoremBpT.lean`), `tclass_inj`, `pF_tclass_pos` |

The FK axiom enters only in `FKChain.hasGVecAt_backFrom` → `backFrom_neg_round` →
`ClusterIndex.lemmaD_of_index` (grep: no other use). So it is used only to identify objects with
seeds, and U0 never does that.

---

## 2. The key question: is a category needed? No.

Answers to the candidate replacements listed in the brief:

* **Lemma D via `Gᵀ = C⁻¹`.** `dualBasis B⁰ ks = U₀^{-T} gmat B⁰ ks` is a definition (`GMat.lean`
  l. 117), and `dualBasis_spec` (`Dᵀ U₀ C = 1`) is already proved from NZ at the acyclic root. What
  Lemma D adds is only that each `d_a` is minus the class of a rigid object of `mod H ∨ H[1]`. The
  consumers use only the **sign** consequence: `d_a ≤ 0`, or `d_a = projClass i` (the object is
  `P_i[1]`). That is (F1), proved in §3.1 without objects.
* **`complement` via exchange in the seed pattern.** Yes: mutation of seeds-as-paths is
  involutive. "Uniqueness of complements" was only needed to make `ctOf` well defined on objects.
* **`cls_inj` / `mod_rigid_inj` via "g-vectors determine cluster variables".** Not needed. In
  object form it would require FZ IV Conj 7.10: different cluster monomials have different
  `g`-vectors. For skew-symmetric `B` this is [DWZ II, Thm 1.7] (on hand, `th:fg-conjectures`); in
  general it follows from GHKK **(recalled)**. The class-level proofs never identify two objects,
  so this is moot.
* **`tauC_*` and source rounds as the Coxeter transformation on `g`-vectors.** Yes, this is (F2).
  In `g`-coordinates, `g(srcRound ++ ks) = U₀ᵀ Θ⁻¹ (U₀^{-T} g(ks))`. The proof is the left-end
  formula at the sources `0, …, n−1` in turn. Its sign hypotheses are (F1) at the acyclic roots
  `r_j`.
* **The derived-category fields via ST representation theory.** Not needed at all. They serve only
  the object layer.

So the categorical machinery reduces to (F1)–(F3). They involve only `seedOf`, `gmat`, `dvec`,
`projClass`, `tclass`, `coxeter` and `coxPow`, all of which are existing combinatorial definitions.

---

## 3. The mathematics of U0

Notation (Lean conventions):
* `B⁰` is skew-symmetric and upper labelled (`b_ab ≥ 0` for `a < b`, meaning `b_ab` arrows
  `a → b`).
* `U = companion B⁰`, so `χ₀(x, y) = xᵀUy`; `A = cartan B⁰ = U + Uᵀ`.
* `Φ = coxeter B⁰ = s_0 s_1 ⋯ s_{n−1}`, and `UΦ = −Uᵀ` (`companion_mul_coxeter`).
* `projClass i = U^{-T} e_i ≥ 0` and `injClass i := U⁻¹ e_i ≥ 0` (new definition).
* `C = (seedOf B⁰ ks).C` with columns `c_a`. `D = dualBasis B⁰ ks` with columns `d_a`, so
  `χ₀(d_a, c_b) = δ_ab`.

### 3.1 (F1) Lemma D, sign form (new)

**Theorem F1.** For every `ks` and `a`:
* (α) if `c_a ≤ 0` then `d_a ≤ 0`;
* (β) if `c_a ≥ 0` then `e_a := −Φ d_a ≥ 0`, and `e_a` is the left `χ₀`-dual vector,
  `χ₀(c_b, e_a) = δ_ab`;
* (∗) `d_a ≤ 0`, or `d_a = projClass i` for some `i`;
* (∗∗) if `k` is a source (`b_ik ≤ 0` for all `i`) and `d_a = projClass k`, then `c_a = e_k`;
* consequently, row `k` of `gmat B⁰ ks` is sign-coherent at every source `k`. It equals `e_aᵀ` if
  some `d_a = projClass k`, and is `≤ 0` otherwise.

**Proof.**

*Setup.* Take the order `τ` of `seedGram` (`SeedOrder.lean` l. 77). It has two properties:
* `χ₀(c_{τb}, c_{τa}) = 0` for `a < b`;
* no negative vector precedes a positive one, so the positives form an initial segment `P` and the
  negatives a final segment `N`.

Let `G = (χ₀(c_{τa}, c_{τb}))_{a,b}`. The `c`-vectors are real roots (`speyerThomas'`, "only if"),
so `χ₀(c, c) = ½ cᵀAc = 1`, and `G` is upper unitriangular. For `a < b` with `c_{τa}`, `c_{τb}` of
the same sign:
`G_ab = bil A (c_{τa}, c_{τb}) − χ₀(c_{τb}, c_{τa}) = bil A (c_{τa}, c_{τb}) ≤ 0`,
by condition (2) of `speyerThomas'`.

*The dual bases.* Let `C_τ` be the matrix with columns `c_{τ1}, …, c_{τn}`, so `C_τᵀ U C_τ = G`.
Then `D_τ = C_τ G^{-T}` (it satisfies `D_τᵀ U C_τ = G⁻¹G = 1`, and the solution is unique). The
left dual is `E_τ = C_τ G⁻¹`, since `C_τᵀ U E_τ = 1`. Also `E = −ΦD`, because
`cᵀU(−Φd) = cᵀUᵀd = dᵀUc` by `UΦ = −Uᵀ`, so `−Φd_a` is left dual to the `c_b` exactly when `d_a`
is right dual.

*(α).* `Gᵀ` is block lower triangular for the split `P | N`, so the `N`-block of `G^{-T}` is
`(G_Nᵀ)⁻¹`. Write `G_N = 1 − M` with `M` strictly upper triangular and `M ≥ 0`, by the same-sign
inequality. Then `(G_Nᵀ)⁻¹ = Σ_k (Mᵀ)^k ≥ 0`. For `a ∈ N`,
`d_{τa} = Σ_{b ∈ N} c_{τb} ((G_Nᵀ)⁻¹)_{ba}`, a sum of (`≤ 0`) × (`≥ 0`) terms, so `d_{τa} ≤ 0`.

*(β).* Symmetrically, the `P`-block of `G⁻¹` is `G_P⁻¹ = Σ_k M_P^k ≥ 0`. For `a ∈ P`,
`e_{τa} = Σ_{b ∈ P} c_{τb} (G_P⁻¹)_{ba} ≥ 0`.

*(γ), Weyl-group lemma.* Let `β ≥ 0` be a real root. Then `Φ⁻¹β ≤ 0` iff `β = injClass i` for some
`i`. Proof:
* `Φ⁻¹ = s_{n−1} ⋯ s_0`, a product of distinct simple reflections.
* Each `s_i` maps the positive real roots other than `α_i` to positive real roots. It changes only
  coordinate `i`, and real roots are sign-definite (`Kac.lean`).
* Hence, if `s_{i_1} ⋯ s_{i_r} β < 0` then `β = s_{i_r} ⋯ s_{i_{j+1}} α_{i_j}` for some `j`.
* For `Φ⁻¹` these vectors are `s_0 ⋯ s_{m−1} α_m`, and they equal `injClass m`. Induction: going
  down from `m`, the step `s_k` sets coordinate `k` to `Σ_{k<l≤m} b_kl v_l = v_k`, where
  `Uv = e_m`.
* Conversely, `Φ⁻¹ injClass m = −U^{-T}U U⁻¹ e_m = −projClass m ≤ 0`.

*(∗).* By sign-coherence `c_a ≤ 0` or `c_a ≥ 0`.
* If `c_a ≤ 0`, use (α).
* If `c_a ≥ 0`, then `d_a = −Φ⁻¹e_a` with `e_a ≥ 0` a real root (`dvec_isRealRoot`, closed under
  `Φ` and negation).
  * If `Φ⁻¹e_a ≥ 0`, then `d_a ≤ 0`.
  * Otherwise `Φ⁻¹e_a ≤ 0` (Kac), so `e_a = injClass i` by (γ), and
    `d_a = −Φ⁻¹ injClass i = projClass i`.

*(∗∗).* `d_a = projClass k ≥ 0` forces `c_a ≥ 0` (by (α) and sign-coherence), so `a ∈ P`. At a
source, column `k` of `U` is `e_k`, so `injClass k = e_k` and `e_a = −Φ projClass k = e_k`. By
(β), `e_k = c_a + Σ_{b before a, b ∈ P} λ_b c_b` with `λ_b ≥ 0` and `c_b ≥ 0`. Hence
`0 ≤ c_a ≤ e_k`, and since `c_a ≠ 0`, `c_a = e_k`.

*Row `k` of `G = Uᵀ D` at a source `k`.*
* Since column `k` of `U` is `e_k`, `g_b(k) = d_b(k)`.
* If `d_b ≤ 0`, this is `≤ 0`.
* If `d_b = projClass j`, this is `(U⁻¹)_{jk} = δ_jk`.
* If some `d_a = projClass k`, then `c_a = e_k`, and `GᵀC = 1` gives `g_b(k) = g_b · c_a = δ_ab`.
* Otherwise the whole row is `≤ 0`. ∎

Remarks.
* Interpretation: (∗) says that the only rigid objects of `mod H ∨ H[1]` with nonnegative `−`class
  are the `P_i[1]`. (β) is "`Φ[T_a] = [τT_a] ≥ 0` for green summands".
* In exceptional-sequence terms, `D_τ = C_τ G^{-T}` is the dual exceptional sequence; this is
  DualRoots' `reflSeq` formula. The sign argument via Neumann series is mine. ST's own route to
  objects is their Thm 9.1 (`link`, §"Link to the cluster category" of `main.tex`, number inferred
  from the section count) together with [BRT2, Thm 6.9], which formalizing would cost 12–22k lines
  (§4, U3).

### 3.2 (F2) Re-rooting by a source round (left-end formula; port of `PrefixRoot`)

Let `R_j = mutateSeq (srcPrefix n j) B⁰`. This is `B⁰` with the arrows between `{0..j−1}` and the
rest reversed. It is upper labelled in the rotated order `j, …, n−1, 0, …, j−1` (`upper_rot`), and
`j` is a source of it (`source_rot`). Both lemmas are model-free and live in `PrefixRoot.lean`
l. 31–137.

`LeftEnd.leftEnd` (already proved; signature checked in `probe.lean`) has these hypotheses at the
root `R_j`, vertex `j`:
* `hG`: `Gᵀ C = 1`. This is `gmat_transpose_mul_cmat` after relabelling.
* `hrow`: row `j` of `G` is sign-coherent. This is (F1) at the relabelled `R_j`.
* `hsc`, `hsc1`: sign-coherence at `R_j` and `R_{j+1}`. This is ST after relabelling
  (`cvec_signCoherent_of_relabel`).
* `hexch`: `B_t = Cᵀ R_j C`. This is `exchange_of_relabel`.

So `C^{R_{j+1}}_{ks} = E(ε_j) C^{R_j}_{j::ks}` with `ε_j` known. Moreover (F1) at `R_j` gives
`ε_j = +1` exactly when the seed contains the initial cluster variable `x_{j;t₀}`. In classes, for
the seed `srcRound ++ ks`, this happens iff `−projClass j` is a column of `d(ks)` (check S9).

**Theorem F2.** Let `B⁰` be connected and wild (as in all consumers). Then:
* (TS+) `dvec B⁰ (srcRound n ++ ks) a = tauD B⁰ (dvec B⁰ ks a)`, where `tauD v = Φv` unless
  `v = −projClass i`, and `tauD(−projClass i) = projClass i`;
* (TS) `dvec B⁰ (srcRound.reverse ++ ks) a = tauInvD B⁰ (dvec B⁰ ks a)`, where `tauInvD v = Φ⁻¹v`
  unless `v = projClass i`, and `tauInvD(projClass i) = −projClass i`.

Proof plan.
* Induction on `j ≤ n` of the class-level statement of `lemmaD_prefix`:
  `(Dlift_j ks)ᵀ U ((seedOf B⁰ (srcPrefix n j)).C · (seedOf R_j ks).C) = 1`. Here column `a` of
  `Dlift_j ks` is `liftD j (dvec B⁰ (srcPrefix n j ++ ks) a)`, and `liftD j v = injClass b` if
  `v = projClass b` with `b < j` (the class of `−[τP_b]`), and `v` otherwise. This replaces
  `liftP` on objects. Each step is `leftEnd` with the hypotheses above.
* At `j = n`, `(seedOf B⁰ srcRound).C` has dual basis `−companionInv` (`dvec_srcRound`, model-free
  in `ClusterRound.lean`). So the dual of the product is `Φ · d(ks)`, since
  `U^{-T}Γ_n^{-T}Uᵀ = −U⁻¹Uᵀ = Φ`.
* Undoing `liftD n` gives (TS+). This uses (∗), and the fact that `injClass b` is never a
  `d`-vector: it is `≥ 0` and not a `projClass`, because `pF` separates preinjective from
  preprojective classes.
* (TS) is (TS+) applied to `srcRound.reverse ++ ks`, using `seedOf (l ++ l.reverse ++ ks) =
  seedOf ks` and `tauInvD ∘ tauD = id` on `d`-vectors. That identity fails only at
  `Φ⁻¹ projClass j = tclass (−1) j ≥ 0`, which (∗) excludes (`tclass_nonneg'`, `tclass_inj`).

Fallback for (TS+), should the port prove awkward: a direct induction on `ks` showing that
`tauD` commutes with the `d`-mutation rule `D' = D (1 + rowE ε k B)ᵀ`. The cases where the sign
`ε` differs between the two seeds are those where `c_k(ks) = ±projClass i` (the inversion set of
`Φ`, by the mirror of (γ)). This is a finite case analysis using (∗). It is about the same size;
the port is preferred because `PrefixRoot` is a working template.

### 3.3 (F3) Class-level dynamics and the trichotomy

* `tcls y := −tclass y.1 y.2` if `y.1 ≤ 0`, and `tclass (y.1 − 1) y.2` otherwise. This is minus
  the class of `cT y`.
* *Trichotomy (really a dichotomy plus uniqueness).* Every `d`-vector is of exactly one of two
  kinds:
  * "transjective": `d = tcls y` for a unique `y` (note `projClass i = tcls (1, i)`);
  * "regular": `−d` is a nonnegative real root that is not `±tclass`.

  Exhaustiveness is (∗) together with `dvec_isRealRoot`. Uniqueness of `y` is `tclass_inj`, and
  the sign split between `y.1 ≤ 0` and `y.1 ≥ 1` is `tclass_nonneg'`. This replaces `fd_cases`,
  `cT_injective` and `cT_ne_regular`.
* *Dynamics.* `tauInvD (tcls y) = tcls (y.1 − 1, y.2)`, `tauD (tcls y) = tcls (y.1 + 1, y.2)`, and
  `tauInvD = Φ⁻¹` on regular `d`-vectors, keeping them regular. Regularity is preserved because
  the image is again a `d`-vector (by (TS)), hence covered by (∗), and the `tclass` orbits are
  closed under `Φ`. This replaces `tauC_cT`, `tauC_iter_cT` and `tauC_iter_regular`.
* *Stabilization.* Along a `tauInvD`-orbit, the boundary `projClass` is hit at most once: after
  `projClass i ↦ −projClass i`, the orbit is `−Φ^{−m} projClass i ≤ 0`. So `Φ^m d((srcRep m).reverse
  ++ ks)` is eventually constant. Symmetrically, `tauD` hits `−projClass` at most once
  (`pF_tclass_pos`). The linear algebra from `d` to `C` exists model-free as
  `SelectExists.stable_C_of_dvec` (l. 28), and in `ClusterStab.stable_C`, which can be copied.
* *Signs of `p`, `q`.*
  * On transjective `d`, the signs come from `pF_tclass_pos` and `qF`.
  * On regular `d`, they come from `AxisFacts.perron`, which is already class-level.

  This replaces `perron_regular_ct` and `pF_cls_neg_ct`.

### 3.4 What the writeup gains

* Lemma `tau-shift`, Theorem `select` and Theorem `chain` (writeup `acyclicity.tex`,
  §`sec:select`, §`sec:tauproof`) become theorems "from Speyer–Thomas", with no cluster category
  and no Fu–Keller.
* Lemma `dual` should be restated in sign form, with the §3.1 proof (half a page). The object form
  becomes an unformalized remark.
* The proof of tau-shift becomes (TS) plus stabilization.
* Writeup Remark after Lemma `dual` (the `A₂` sign check): it remains correct.

---

## 4. Route comparison

Sizes are new Lean lines on top of the current repository.

| Route | Removes `clusterModel_exists` | Removes FK axiom | New lines | Risk | Status |
|---|---|---|---|---|---|
| **U0** class-level rewrite (§3) | yes (deleted) | yes (unused, deleted; conditional theorem kept) | **3–6k** | low (§3.1 is new but short; G1 tests it early) | **recommended** |
| U1 GHKK Phase II + rewrite | yes (via U0) | yes (unconditional theorem) | U0 + 14–28k | high (Stage B) | dominated; Phase II optional afterwards (G4) |
| U2 concrete cluster category of `kQ` | yes (fields become theorems) | yes (via [DK, §2.4] sign-coherence) | 25–45k (triangulated); 15–30k (fundamental-domain variant, unproven feasibility) | very high | rejected |
| U3 module-theoretic cluster-tilting objects (Hubery / ST `link` / τ-tilting) | yes | no (at most acyclic-root facts) | 12–22k + U0's ports | high | rejected unless object-level Lemma D is wanted |

### U0: details in §3 and §5

* **Literature used:** [ST, Thm 1.4] (formalized as `speyerThomas'`); [NZ, Prop 1.4], the left-end
  formula (formalized at sources as `LeftEnd.leftEnd`; [NZ] on hand, `pr:C-mutation-left-end`);
  Kac's sign lemma (formalized, `Kac.lean`).
* **New mathematics:** §3.1 (α), (β), (∗∗), and the identification in (γ). These are elementary.
  Numerically: zero failures (§7).
* **Already in the project:**
  * ST;
  * `seedGram`, `seedOrder`;
  * `dualBasis_spec`, `dvec_isRealRoot`;
  * `leftEnd`;
  * the relabelling lemmas, `PrefixFrame` (`prefix_gram`, `moveInv_prefix`);
  * `srcPrefix_inv`, `dvec_srcRound`, `mutateSeq_srcRound` (model-free, in `ClusterRound.lean`);
  * `stable_C_of_dvec`;
  * `tclass_nonneg'`, `tclass_inj`, `pF_tclass_pos`, `AxisFacts`.
* **Missing:** (γ) and the Neumann sign lemmas (M-A1, M-A2); the class-level port of
  `lemmaD_prefix` (M-A3); the consumer ports (M-A4–M-A7); deletion (M-A8).

### U1: GHKK sign-coherence + rewrite

* Phase II as in `docs/fk-formalization/PHASE2-BLUEPRINT.md` (Stage A ≈ 1.6–2.6k, Stage B ≈
  12–25k): `rootSC_of_isSkew` via [Nak-II, Thms 3.3, 3.4] and [Nak-III], theorem numbers as checked
  there. GHKK's own numbers ([GHKK, Thms 1.12, 1.17, 1.21, 1.24, 1.28], sign-coherence
  Cor 5.5, theta functions §7) are **recalled** or second-hand via Nakanishi.
* **What GHKK supplies for the rewrite:**
  * `SCBoth` at every root, hence all NZ dualities;
  * the change-of-root formula (`FK.gvec_transition`, Phase I M4), hence the FK statement;
  * row sign-coherence of `G` at every root. This would replace (∗∗) and could replace the
    left-end port by `gvec_transition` along the round.
* **What GHKK does not supply: (∗).** (∗) is acyclic-specific: it is stated relative to the Euler
  form `U₀`. So U1 still needs M-A1–M-A2.
* "`g`-vectors determine cluster monomials" (GHKK **(recalled)**; [DWZ II, Thm 1.7] for
  skew-symmetric) would be needed only for object identifications, which the rewrite avoids.
* **Net:** U1 = U0 + Phase II, and the Phase II part does not change any axiom list.

### U2: a concrete cluster category

* **Triangulated version:** as `PHASE2-BLUEPRINT.md` §3 route A. It needs:
  * Keller's orbit-category theorem (Doc. Math. 2005, **recalled**; dg methods);
  * [BMRRT] (on hand): Props 1.3, 1.5, 1.7 and Thms 3.3, 5.1 (numbers checked in `AXIOMS.md`);
  * [Palu, Lemma 2.1], [DK, §2.2, §2.4, §3 Theorem] (on hand; unnumbered in the source), [BIRS]
    **(recalled)**;
  * preprojective theory for wild `Q` ([Ringel, LNM 1099, 2.4], **recalled**);
  * [CB92, §3 Consequence (3)] (on hand).

  Estimate 25–45k, research-level risk in the construction.
* **"Fundamental-domain" variant:** no triangulated structure. Objects are `mod H ∨ H[1]`, with
  `Hom_C = Hom_D ⊕ Hom_D(−, F−)` ([BMRRT, Props 1.5, 1.7]). It still needs:
  * `D^b` Hom numbers for all objects, with Serre duality: an AR translate on representations,
    which ST does not have;
  * the index via approximations;
  * DK's index theorem without triangles. I know no source for that.

  Estimate 15–30k; feasibility unproven.
* **Payoff:** every field of the axiom becomes a theorem, and [DK, §2.4] would also give
  sign-coherence at all roots of acyclic classes (the old "Option Z" argument, but proved).
  Unnecessary for the reported theorems.

### U3: module-theoretic cluster-tilting objects

* **(U3a) Hubery's cluster complex plus ST's `link`.** Cluster-tilting objects of `C_Q` are
  support-tilting pairs `(T, σ)`. "Exactly two completions" and connectivity are
  [Hubery, Thm 19] (on hand, checked: "the poset 𝒯 is an abstract simplicial polytope, called the
  cluster complex of Λ"), proved module-theoretically: universal extensions, Bongartz complements,
  perpendicular categories (needing the AR formula), and the rank-2 classification. Seeds map to
  them by [ST, Thm 9.1 `link`] via `μ_rev` and [BRT2, Thm 6.9] (= [ST, Thm 4.11]). This gives
  `complement` and object-level Lemma D as theorems. Cost: the ST blueprint's fallback F1–F5,
  12–22k (`docs/st-formalization/BLUEPRINT.md`, fallback F1–F5 and the size table of its §6).
* **(U3b) τ-tilting over `kQ`.** [AIR], [Fu, Thm 3.1] (numbers **recalled**, as in
  `PHASE2-BLUEPRINT.md`). Only facts at the acyclic root. It would need U2 or cluster-tilted
  algebras for anything else.
* **Payoff:** object-level statements of the writeup become formal. No effect on axioms beyond U0.

---

## 5. Milestones (route U0)

Conventions:
* New directory `lean/QuiverMutation/Comb/`, namespace `QuiverMutation`.
* Phase I acceptance rules apply: no `sorry`, `axiom` or `native_decide`.
* The import closure of every new file must avoid `ClusterCat`, `ClusterIndex`, `ClusterMut`,
  `ClusterRound`, `ClusterStab`, `PerronCT`, `PrefixRoot`, `FKChain` and `Axioms.FuKeller`.
* Each milestone appends to `lean/PROGRESS.md` and writes `docs/axiom-removal/M-A<k>-journal.md`.
* Existing files are edited only where a milestone says so, and from M-A4 on only with the user's
  go (G2).

**M-A1 `Comb/Weyl.lean`: the inversion set of `Φ⁻¹` (250–450 lines; no dependencies).**
```lean
def injClass (B : Mat n) (i : Fin n) : Vec n := companionInv B *ᵥ simple i
lemma reflMat_simple_nonneg {β} (hβ : IsRealRoot (cartan B) β) (h0 : Nonneg β) (hne : β ≠ simple i) :
    Nonneg (reflMat (cartan B) (simple i) *ᵥ β)
lemma eq_inv_of_word_neg (w : List (Fin n)) {β} (hβ : IsRealRoot (cartan B) β) (h0 : Nonneg β)
    (hneg : Nonpos ((w.map fun i => reflMat (cartan B) (simple i)).prod *ᵥ β)) (hβ0 : β ≠ 0) :
    ∃ j < w.length, β = ((w.drop (j+1)).reverse.map fun i => reflMat (cartan B) (simple i)).prod *ᵥ simple (w.get j)
lemma prefix_refl_simple (hskew) (hup) (m : Fin n) : (s_0 ⋯ s_{m-1}) *ᵥ simple m = injClass B m
lemma coxeter_mulVec_projClass (hskew) (hup) : coxeter B *ᵥ projClass B i = -injClass B i
theorem coxeter_inv_nonpos_iff (hskew) (hup) {β} (hβ : IsRealRoot (cartan B) β) (h0 : Nonneg β) :
    Nonpos (coxPow (companion_isUnitri B) (-1) *ᵥ β) ↔ ∃ i, β = injClass B i
```
Pre-check: S4. Reuse `Kac.lean` (`r_mulVec`, `prod_*`, `realRoot_nonneg_or_nonpos`).

**M-A2 `Comb/DualSign.lean`: Theorem F1 (400–700 lines; needs M-A1, ST, `SeedOrder`, `DualRoots`).**
```lean
lemma unitri_block_inv_nonneg ...   -- Σ Mᵏ ≥ 0 on a final (resp. initial) segment of a permuted unitriangular matrix
theorem dvec_eq_cmat_gram : ...     -- D_τ = C_τ G^{-T}, E_τ = C_τ G⁻¹ (in permuted form)
theorem leftDual_neg_coxeter (hskew) (hup) (ks) (a b) :
    bil (companion B0) ((seedOf B0 ks).cvec b) (-(coxeter B0 *ᵥ dvec B0 ks a)) = if a = b then 1 else 0
theorem dvec_nonpos_of_cvec_nonpos ...                                  -- (α)
theorem neg_coxeter_dvec_nonneg ...                                     -- (β)
theorem dvec_sign (hskew) (hup) (ks) (a) :
    Nonpos (dvec B0 ks a) ∨ ∃ i, dvec B0 ks a = projClass B0 i          -- (∗)
theorem cvec_eq_simple_of_dvec_eq_projClass (hk : ∀ i, B0 i k ≤ 0)
    (h : dvec B0 ks a = projClass B0 k) : (seedOf B0 ks).cvec a = simple k   -- (∗∗)
theorem gmat_row_signCoherent_source (hk : ∀ i, B0 i k ≤ 0) (ks) :
    (∀ b, 0 ≤ gmat B0 ks k b) ∨ (∀ b, gmat B0 ks k b ≤ 0)
theorem gmat_row_pos_iff_source (hk) (ks) :
    (∃ b, 0 < gmat B0 ks k b) ↔ ∃ a, dvec B0 ks a = projClass B0 k
```
Pre-check: S1–S3, S5, S5′, S6, S8. **Gate G1 follows.**

**M-A3 `Comb/Reroot.lean`: Theorem F2 (700–1300 lines; may split into a/b; needs M-A2, `LeftEnd`,
`PrefixFrame`).**
* (a) Move or re-prove the model-free pieces into `Comb/`:
  * `seedOf_relabel`, `relabel_*`, `upper_rot`, `source_rot`, `cvec_signCoherent_of_relabel`,
    `exchange_of_relabel` (`PrefixRoot.lean` l. 31–137);
  * `srcPrefix_inv`, `mutateSeq_srcRound`, `dvec_srcRound` (`ClusterRound.lean` l. 28–160).

  Moving means copying under new names, because the old files are deleted only in M-A8. Then
  state (F1) at the roots `R_j` in `B⁰` coordinates: row `j` of `gmat R_j (j :: ks)` is
  sign-coherent, and nonnegative iff `−projClass B⁰ j` is a `d`-vector of the seed (check S9).
* (b) The class-level `lemmaD_prefix` by induction on `j`, then (TS+) and (TS):
```lean
def liftD (B0 : Mat n) (j : ℕ) (v : Vec n) : Vec n := ...
theorem dual_at_prefix (hskew) (hup) (hconn) (hwild) :
    ∀ j ≤ n, ∀ ks, (colMat fun a => liftD B0 j (dvec B0 (srcPrefix n j ++ ks) a))ᵀ * companion B0 *
      ((seedOf B0 (srcPrefix n j)).C * (seedOf (mutateSeq (srcPrefix n j) B0) ks).C) = 1
theorem dvec_srcRound_append ... : dvec B0 (srcRound n ++ ks) a = tauD B0 (dvec B0 ks a)              -- (TS+)
theorem dvec_revRound_append ... : dvec B0 ((srcRound n).reverse ++ ks) a = tauInvD B0 (dvec B0 ks a) -- (TS)
```
Pre-check: S7, S7′, S9. **Gate G2 follows.**

**M-A4 `Comb/TauShift.lean` + rewire (300–500 lines; needs M-A3).**
* `tcls`, the trichotomy, `tauInvD`/`tauD` on `tcls` and on regular classes, and the stabilization
  `stable_dvec'` (§3.3).
* `tauShift` with the **same statement**. Its proof no longer calls `clusterModel_exists`; copy the
  linear algebra of `stable_C` / `tauShift_of_cluster`.
* Rewire `SignStable.signstable`, `TheoremBT2` and `Discharged.theoremB'` to the new proof.
* Acceptance: `#print axioms tauShift`, `theoremB'` and `signstable` show only the standard
  axioms. This is the first payoff.

**M-A5 Select, the `λ₊` side (400–800 lines; needs M-A4).**
* Class-level versions of:
  * `PerronCT.perron_regular_ct` / `pF_cls_neg_ct`: signs of `p`, `q` on the trichotomy;
  * `SelectExists.stable_C_plus` / `signstable_plus` / `select_exists` / `select_exists_lambda` /
    `perronNO`;
  * `SelectPass.select_pass` (replace l. 420–447) / `select_unique`.
* Statements of the primed theorems unchanged. Acceptance: `select_pass'`, `select_unique'`,
  `select_exists'`, `perronNO'` axiom-free.

**M-A6 Select, the `λ₋` side (300–600 lines; needs M-A5).** `SelectMinus.lean`
(`select_pass_minus`, `select_exists_minus`, `select_unique_minus`, `perronNO_minus`), same
pattern. Acceptance: `select_*_minus'`, `perronNO_minus'` axiom-free.

**M-A7 Chain (500–1000 lines; may split; needs M-A3, M-A6).** Class-level statements of the
`ChainCore` lemmas:
* `deep_ratio`: replace `ctOf … = D.cT y` by `d = tcls y`, and `D.uT sd y` by a class function;
* `pF_liftP` (in terms of `liftD`), `sign_at_prefix` (from `dual_at_prefix`), `prefix_sign`;
* `chain_sub`, `shift_ctOf` (from (TS+)), `chain_sup`, `chain_minus`.

`ChainFull.chain` keeps its statement. Acceptance: `chain` axiom-free.

**M-A8 Removal and documentation (200–500 new lines; deletes about 3k).**
* Delete:
  * `axiom clusterModel_exists` and the object layer: `ClusterCat`, `ClusterMut`, `ClusterIndex`,
    `ClusterRound` (model part), `ClusterStab`, `PerronCT`, `PrefixRoot` (model part),
    `FKChain`;
  * `axiom fuKeller_gvec_mutation`. Keep `FK/Main.lean`'s conditional theorem as the record of
    Phase I; this replaces Phase I M7 "the swap".
* `Derived.lean` / `DerivedModel`: keep only if internal (unreported) lemmas still use it;
  otherwise delete. Check `Tests/Axioms.lean`.
* Update:
  * `lean/AXIOMS.md` (no axioms left);
  * `lean/README.md`;
  * `lean/Tests/Axioms.lean`: every line must show the standard axioms only, plus a test that
    `grep -rn "^axiom" lean/QuiverMutation` is empty;
  * `QuiverMutation.lean` imports;
  * the writeup (Lemma `dual` in sign form with §3.1's proof, §`sec:tauproof` via (TS), and the
    status table at writeup l. 139).
* Full `lake build`. **Gate G4 follows.**

Totals:

| Milestone | Lines | Depends on |
|---|---|---|
| M-A1 | 250–450 | — |
| M-A2 | 400–700 | M-A1 |
| M-A3 | 700–1300 | M-A2 |
| M-A4 | 300–500 | M-A3 |
| M-A5 | 400–800 | M-A4 |
| M-A6 | 300–600 | M-A5 |
| M-A7 | 500–1000 | M-A3, M-A6 |
| M-A8 | 200–500 (+ deletions) | all |
| **Total** | **3.05–5.85k (best guess about 4.5k); 9–11 sessions** | |

Dependency graph:
```
M-A1 ─▶ M-A2 ─▶ M-A3 ─▶ M-A4 ─▶ M-A5 ─▶ M-A6 ─▶ M-A7 ─▶ M-A8
```
Two agents can overlap within the two-agent limit:
* M-A1 with the M-A3(a) relabelling moves;
* M-A5 with M-A7's `deep_ratio` refactoring, once M-A3 is done.

Coordination with Phase I: M6 (in progress in `FK/Separation.lean`, `FK/Main.lean`) is
independent of U0. U0 needs nothing from it, and M-A8 keeps its conditional theorem.

---

## 6. Gates

* **G0 (before M-A1).** The user confirms two things:
  * U0 as the route;
  * deleting `fuKeller_gvec_mutation` once it is unused counts as removal. The FK statement then
    survives only as Phase I's conditional theorem. Otherwise add Phase II (G4) to the plan.
* **G1 (after M-A2).** Theorem F1 is proved axiom-free.
  * Stop and re-decide if M-A1 + M-A2 exceed 2.3k lines (twice the upper estimate), or if a step of
    §3.1 fails in Lean.
  * The only foreseeable trouble is the permuted-block Neumann lemma; that is engineering, not
    mathematics.
  * Fallback if §3.1 were wrong: U3a (12–22k). There is no indication of this: zero numerical
    failures, and a proof checked on paper.
* **G2 (after M-A3).** (TS+) and (TS) are proved. Before any existing file is edited (M-A4 on),
  the user approves the plan to rewire and finally delete `ClusterCat` and related files. If M-A3
  exceeds 2.6k lines, try the fallback of §3.2 (direct induction) before continuing.
* **G3 (after M-A5).** Measure the port. If M-A4 + M-A5 together exceed 2.6k lines, consider
  introducing a thin class-level interface (a `structure` of the facts in §3.3) to cut duplication
  in M-A6 and M-A7.
* **G4 (after M-A8).** Zero axioms. Decide whether to run Phase II (`PHASE2-BLUEPRINT.md`, 14–28k)
  to make the FK statement unconditional. It is optional: no reported theorem needs it.

---

## 7. Numerical checks (support only)

`check_dual.py` mirrors the Lean definitions. Run it as
`python3 -I check_dual.py <seed> <cases> <maxlen> [ranks]`. It uses `pos`, `mutate`, `Seed.mutate`,
`seedOf`, `sgnCol`, `rowE`, `gmat`, `companion`, `cartan`, `reflMat`, `coxeter`, `projClass` and
`dualBasis`. Random upper-labelled `B⁰` have rank 3–6 and weights 0–3. Random paths have no
immediate repetitions and length up to 16.

| Seed | Cases | Max length | Ranks | Result |
|---|---|---|---|---|
| 1 | 300 | 8 | 3–5 | 0 failures |
| 2 | 300 | 12 | 3–5 | 0 failures |
| 3 | 200 | 16 | 3–5 | 0 failures |
| 4 | 250 | 12 | 3–5 | 0 failures, S9 included |
| 5 | 60 | 14 | 6 | 0 failures (S6 skipped at rank 6) |

In total there were 4 391 dual vectors (S1). Of these, 1 513 were projective-type and 1 743 were
duals of red `c`-vectors (S2). The source case (S5) was checked 526 times.

Checks:
* S0 `DᵀUC = 1` (mirror sanity);
* S1 (∗);
* S2 (α);
* S3 (β), with `E = −ΦD` asserted to be the left dual;
* S4 (γ) on the vectors `e_a`;
* S5 (∗∗);
* S5′ compatibility: `d_a = projClass k ⇒ d_b(k) = 0` for negative-type `d_b`;
* S6 existence of an ST order with positives first, unitriangular Gram, and same-sign entries
  `≤ 0`;
* S7 (TS);
* S7′ (TS+);
* S8 row sign-coherence of `gmat` at sources;
* S9 the left-end sign at `r_j` is `+1` iff `−projClass j ∈ d(ks)`.

---

## 8. Sources: what was checked and what was recalled

* **Checked in sources on hand:**
  * [ST] `main.tex`: Thm `link` in §"Link to the cluster category" (the 9th section, so 9.1 by the
    section count; the PDF was not checked), Thm `connected` = [Hub, Thm 19], Thm `bijection` =
    [BRT2, Thm 6.9]. ST say explicitly that `link` "could be used to redevelop the theory of cluster
    categories".
  * [Hub] `main.tex`, Thm 19 (statement quoted in §4).
  * [NZ] `main.tex`: Thm 1.2 (`th:main`), Prop 1.4 (`pr:C-mutation-left-end`), (eq:Bt-thru-B-and-C).
    For skew-symmetric `B`, (1.12) does not relate the `B` and `−B` patterns at the same root, so
    (TS) is not an NZ identity.
  * [IT] `rep23comp.tex`: Lemma `hulem` (Happel–Unger complements in `rep Q`) and the `C_Q`
    complement lemma citing [BMRRT].
  * `AXIOMS.md`: the field sources of `clusterModel_exists` ([BMRRT], [CB92], [DK], [Palu], [FK]).
  * [DWZ II, Thm 1.7], from the papers `README.md`.
* **Recalled (not checked):**
  * Keller's orbit-category theorem;
  * [BIRS] numbering;
  * [Ringel, LNM 1099, 2.4];
  * [AIR] and [Fu] numbers (second-hand in `PHASE2-BLUEPRINT.md`);
  * GHKK theorem numbers;
  * the Weyl-group inversion-set lemma in its textbook form (Kac's book, Lemma 3.7; Humphreys §5.6).
    The proof sketched in §3.1 is self-contained.
* **New (no source known to me):** the sign argument of §3.1 ((α), (β), (∗∗)) and the observation
  that U0 needs neither the cluster category nor Phase II. Checked on paper and numerically. Gate G1
  is its formal check.
