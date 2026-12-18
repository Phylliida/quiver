# Lean route to the leaf reduction (avoidable-vertex step)

Agent LEAF, 2026-12-18. Assessment only (no Lean written). Library: `lean/QuiverMutation/` (Lean 4.30.0-rc2,
standard axioms, no hypotheses in final theorems). Names below were checked by grep. Line counts are estimates.

## 0. Recommendation

Use the **class-level leaf-row route** (§2): about **1.1k–1.9k new lines**, with no new categorical
infrastructure. It never needs a path that avoids `v`, so it bypasses CK06 Cor 3 and Cao–Li entirely. It also
replaces the whole `Seven/` + `Plane/FreeGame` route of the current Section 7; retire those to `lean/old/`
only after the coordinator agrees.

Rejected alternatives:
- **Cluster categories** (BMRRT + CK06 Thm 4/Cor 3, or IY reduction + BMRRT Prop 3.5). Mathlib has derived
  categories (Riou), but no orbit categories, cluster characters or AR theory in triangulated categories.
  Enomoto's library (Lean 4.35; path algebras, reflection functors, AR theory for modules) would need porting
  down to 4.30. Estimate: more than 30k lines.
- **Cao–Li Thm 6.2** on the `g`-vector / sign-coherence layers. Their proof needs the enough-`g`-pairs
  property (scattering-diagram pullbacks, GHKK Lemma 2.10) and uniqueness of cluster monomials by
  `g`-vectors. `Positivity/` covers GHKK Thm 1.13 in the skew case, but not this. Estimate: 5k–10k lines.
- **Formalizing the categorical proof of Lemma 7.2 literally.** Same cost as the first alternative.

## 1. The mathematics of the class-level route

Notation (existing):
- `seedOf B⁰ ks : Seed n` (`Seeds.lean`): `B` = top block, `C` = bottom block. `Seed.mutate` updates the rows
  of `C` by the frozen-row rule.
- `dvec B⁰ ks a` (`Comb/DualSign.lean`): the right `χ₀`-dual basis of the `c`-vectors, `χ₀(d_a, c_b) = δ_ab`
  (`bil_dvec_cvec`).
- `projClass B⁰ i = [P_i] = U^{-T} e_i`; `tclass B⁰ m i = Φ^m [P_i]`; `tcls` (`Comb/TauShift.lean`).

Steps:
1. **Leaf-row lemma.** For `B⁰ : Mat n`, a vertex `i` and a path `ks`, let `B̂⁰` be `B⁰` with a new last vertex
   `w` and `b̂_{wi} = 3`. Then `mutateSeq (ks.map castSucc) B̂⁰` is `mutateSeq ks B⁰` with last row
   `3 • (row i of (seedOf B⁰ ks).C)`, and last column minus that row.

   Proof: induction on `ks`. The `w`-row obeys the same rule as a `C`-row (`Seed.mutate`), and the rule is
   positively homogeneous.
2. **Row criterion.** If `dvec B⁰ ks v = ± projClass B⁰ i`, then row `i` of `C` is `±e_v^T`. Indeed
   `χ₀(U^{-T}e_i, c_b) = e_i^T U^{-1} U c_b = (c_b)_i`, so `(c_b)_i = ±δ_{vb}` by `bil_dvec_cvec`.
3. **Re-rooting.**
   - `mutateSeq_srcRound'` (`Comb/RerootA.lean`): a full source round returns `B⁰`, so
     `mutateSeq (srcRep m ++ ks) B⁰ = mutateSeq ks B⁰`.
   - `dvec_srcRound_append` and `dvec_revRound_append` (`Comb/Reroot.lean`) shift `d`-vectors by the
     class-level `τ_C^{±1}` (`tauD`, `tauInvD`).
   - `tauD_tcls` and `iterate_tauInvD_tcls` (`Comb/TauShift.lean`) move `tcls (m, i)` to `tcls (1, i) =
     projClass i` or `tcls (0, i) = −projClass i`.

   So a transjective `d_v` can be made `±[P_i]` without changing `B`. Caveat: check which of these lemmas
   carry the `TclassSep` hypothesis. In Dynkin type `TclassSep` is **false** (`A_1`: `Φ[P] = −[P]`), so
   Dynkin needs hypothesis-free versions of the `tcls` computations.
4. **A transjective `d`-vector exists** (Dynkin or affine `B⁰`, connected).
   - *Dynkin:* every `d_a` is `±tclass m i`.
     - `d_a` is a real root (`dvec_isRealRoot`).
     - Real roots are finite in number (`FiniteType/Potential.lean: rootSet_finite`), so `Φ` has finite
       order on them.
     - `Φ x = x` forces `x ∈ rad = 0`. So for a positive root `x`, the sum of `Φ^k x` over one period is `0`,
       and some `Φ^k x` is negative.
     - Take the last positive root before the sign change. It lies in the inversion set of `Φ`, which is
       `{[P_i]}` by the `Comb/Weyl.lean` inversion-set lemmas.
   - *Affine:*
     - `δ > 0` spans the radical (`AffClass/Affine.lean: radical_eq`, `affine_of_psd`).
     - The defect `∂'(x) = χ₀(x, δ)` is `Φ`-invariant, and `∂'([P_i]) = δ_i > 0`. So `∂' > 0` on all
       transjective classes, which gives **`TclassSep`** cheaply. Then the trichotomy
       `dvec_tcls_or_regClass` applies.
     - `d_1..d_n` form a basis (dual to the unimodular `C`), so `∂'(d_a) ≠ 0` for some `a`.
     - New lemma: a regular class has `∂' = 0`. Proof: `Φ^N ≡ I (mod ℤδ)`, because `Φ` permutes the finite
       set of roots modulo `δ` (CB §7 Lemma 1). Then a `Φ`-orbit of nonpositive roots with `∂' ≠ 0` drifts by
       `±δ` multiples and changes sign.
5. **Type input.**
   - `Paper/Order/Pencil.lean: text_4_congr` gives `S` congruent to `G_E`, so `S` psd implies `cartan B⁰` psd.
   - `exists_seed_of_mutationAcyclic` (`BMR/Restrict.lean`) puts `B` as a seed of an upper-labelled acyclic
     `B⁰`.
   - Connected and psd means Dynkin (`FiniteType.PosDef`) or affine (`affine_of_psd`).
6. **Assembly.**
   - (⇐) is `BMR.buanMarshReiten` (proved, `BMR/Main.lean`), applied to the full subquiver on the old vertices.
   - (⇒): steps 5 → 4 → 3 → 2 → 1. The quiver `B̂⁰` is acyclic (leaf on an acyclic quiver) and
     `mutateSeq` takes it to `B̂_v` up to the leaf sign. Flip the sign with one mutation at `w`, and relabel
     with `relabel`.

## 2. Milestones and estimates

| # | Milestone | Reuses | New lines |
|---|---|---|---|
| M1 | `leaf_mutateSeq`: leaf row = `3 •` row `i` of `C` (induction over `ks`, `Fin.castSucc` bookkeeping, skew column) | `Seeds.lean` (`Seed.mutate`, `foldl_seed_B`), `FiniteType/Connect.lean` (`dropLast`), `FiniteType/Leaf.lean` (`leafQ` pattern) | 150–250 |
| M2 | `row_eq_of_dvec_eq_projClass`: `d_v = ±[P_i] → C i b = ±δ_{vb}` | `Comb/DualSign.lean` (`bil_dvec_cvec`), `Comb/Weyl.lean` (`projClass`) | 40–80 |
| M3 | Re-rooting: from `d_v = ±tclass m i` (or `tcls y`) to a path `ks'` with the same `mutateSeq ks' B⁰ = B` and `d_v(ks') = ±[P_i]`; hypothesis-free (Dynkin) variants of the `tcls` shift lemmas | `Comb/RerootA.lean`, `Comb/Reroot.lean`, `Comb/TauShift.lean` | 120–250 |
| M4a | Dynkin: every `d_a` is `±tclass m i` (finite order of `Φ` on roots, no fixed vectors, inversion set) | `FiniteType/Potential.lean` (`rootSet_finite`), `Comb/Weyl.lean`, `dvec_isRealRoot`, `dvec_sign` | 200–350 |
| M4b | Affine: `TclassSep` via defect; `Φ^N ≡ I mod δ`; regular classes have `∂' = 0`; some `d_a` is `tcls y` | `AffClass/Affine.lean` (`radical_eq`), `Comb/TauShift.lean` (`dvec_tcls_or_regClass`), C unimodular (search; else ~50 lines) | 400–700 |
| M5 | Type input: paper's `S` psd and mutation-acyclic → `B⁰` Dynkin or affine | `Paper/Order/Pencil.lean` (`text_4_congr`), `BMR/Restrict.lean`, `AffClass`, `FiniteType` | 80–150 |
| M6 | Headline `leaf_reduction` plus `#print axioms` | `BMR/Main.lean` | 80–120 |
| | **Total** | | **1.1k–1.9k** |

Headline statement (faithful, unconditional):

```
theorem leaf_reduction {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (paperS B) x x) :
    MutationAcyclic B ↔ ∃ v : Fin n, MutationAcyclic (leaf B v 3)
```

Here `paperS` is the `S` of `Paper/Order/Pencil.lean`. Add the refinement "if `paperS B` is positive definite,
`v = 0` works". `leaf B v c` is the `(n+1)`-vertex matrix with last row `c • e_v`.

Downstream: Alg 8.1's step 2 in Lean becomes "∃ v, steps 3–6 accept `leaf B v 3`". Its correctness is
`leaf_reduction` plus the indefinite-case correctness of steps 3–6 (`Paper/…`; not assessed here).

## 3. Risks

- **M4b (affine periodicity)** is the only genuinely new mathematics in Lean. A fallback avoids periodicity:
  use the explicit affine families (`AffClass/Family.lean`) and prove `∂' = 0` on regular classes per family.
  That is probably longer.
- **M3 in Dynkin type**: the existing `tcls` lemmas may assume `TclassSep`. Re-prove the few needed shift
  identities without it, or handle Dynkin directly: there every `d_a` is `±Φ^m[P_i]`, and `m` source rounds
  map it to `±[P_i]` because `tauD` agrees with `Φ` off `−[P_i]`.
- Index conventions (`castSucc` leaf as last vertex versus the paper's `w` first) are bookkeeping only.
