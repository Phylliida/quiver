# Route A: wide subcategories and the obtuse shadow (WP3 of `TERMINATION-LEAN-BLUEPRINT.md`)

2026-11-29. Goal: prove **Statement S** (the obtuse shadow) in Lean, on top of the representation theory in
`lean/QuiverMutation/ST/`, standard axioms only. Statement S is the soundness input for the J and path-shadow
rules.

## 0. What is needed, and the reduction to modules

**Statement S** (root level).
* **Hypotheses.** A run of the adjacent program ends obtuse with positive heights (a YES run at the best class).
  `C` is a visited family, and `S ⊆ C` is a subset in state order.
* **Conclusion.** There are:
  * target-positive roots `σ_1, …, σ_k` forming a basis of `ℤS`;
  * in some order, `χ(σ_a, σ_b) = δ_ab − N_ab` with `N ≥ 0` integral and strictly upper triangular;
  * `S = Cσ` with `C ≥ 0` integral, and `ψ(σ_a) > 0`.

**S0 (lift to modules).**
* **Statement.** In such a run, every visited family, in state order, is the sequence of classes of an
  **exceptional sequence of modules** over `kQ_Σ`, where `Q_Σ` is the final acyclic (slice) quiver.
  * Target-positive means positive in `Q_Σ`-coordinates: the final family is the simple system.
  * The initial family is the c-vectors of the initial seed relative to `Q_Σ`, so by `speyerThomas'` (only if)
    it consists of classes of a noncrossing family.
  * Each step of the run is a Hurwitz move followed by sign normalization. It lifts to a braid move on objects
    (`braidAct`, with classes following `hurwitz` exactly by `cls_braidWord`), followed by `reshift`. Positive
    classes force shift `0`.
* **Caution.** These families are exceptional sequences, but **not Hom-orthogonal** in general. Noncrossing
  (`Hom = 0` between members) holds only at seeds, and the run's intermediate states are not seeds; at seeds,
  same-sign members are obtuse. So `S` is not its own shadow, and the wide simples are genuinely needed.
* **Lean.** Transport to `Q_Σ` (`IsTransport`, slice-chamber frames), `speyerThomas'`, `braidAct`,
  `cls_braidWord`, `reshift`. Estimate: 200–400 lines.

**S2 (from Theorem W to Statement S).**
* **Statement.** Apply Theorem W (§1) to the module sequence `X` lifting `S`, and put `σ_a = [Y_a]` for the wide
  simples `Y_a`.
* **Proof.**
  * In the order of (W2), `χ(σ_a,σ_b) = dim Hom − dim Ext¹ = δ_ab − dim Ext¹(Y_a,Y_b)`, with `Ext¹(Y_b,Y_a) = 0`
    for `b > a`. So `E = I − N` with `N ≥ 0` (Euler formula `euler`).
  * Modules have positive classes, so `ψ(σ_a) > 0`.
  * (W3) gives `C ≥ 0`, and (W4) gives a basis.
* **Fallback for `C ≥ 0` (root level).** Given (W1)–(W2), the `σ` are obtuse, and each `[X_i]` lies in the root
  system of the reflection group they generate (braid moves preserve it). Kac sign-coherence
  (`realRoot_nonneg_or_nonpos` for the Cartan matrix of the acyclic quiver with Euler matrix `I − N`) plus
  positivity then gives `C ≥ 0`.
* **Estimate:** about 150 lines.

## 1. Theorem W (the core)

* **Theorem W.**
  * **Setting.** `Q` is acyclic (`B0` skew, upper labelled), `k` is any field, and `X = (X_1, …, X_k)` is an
    exceptional sequence of `kQ`-modules (`IsExcSeq`, shift 0). Let `C(X)` be the smallest full subcategory
    containing `X` and closed under kernels, cokernels and extensions.
  * **Conclusion.** There are modules `Y_1, …, Y_k ∈ C(X)` with:
    * **(W1)** `End(Y_a) = k`, `Ext¹(Y_a,Y_a) = 0`, and `Hom(Y_a,Y_b) = 0` for `a ≠ b`;
    * **(W2)** in a suitable order `Ext¹(Y_b, Y_a) = 0` for `b > a`, so `(Y_a)` is an exceptional sequence;
    * **(W3)** every object of `C(X)`, in particular each `X_i`, has a finite filtration with factors among the
      `Y_a`;
    * **(W4)** `{[Y_a]}` is a `ℤ`-basis of `ℤ{[X_1], …, [X_k]}`.
* **Scope.** The equivalence `C(X) ≅ mod H` is not needed for WP3, but the proof below essentially builds it.
* **References** (to verify): Crawley-Boevey, *Exceptional sequences of representations of quivers* (1993);
  Ringel, *The braid group action on the set of exceptional sequences of a hereditary Artin algebra* (1994);
  Geigle–Lenzing, *Perpendicular categories with applications to representations and sheaves* (1991);
  Schofield, *Semi-invariants of quivers* (1991); Ingalls–Thomas (2009); Hubery, notes on exceptional sequences.

### Why the naive constructions fail (recorded so they are not retried)
* **Hom-orthogonalization by a total-dimension-decreasing braid descent.**
  * For an exceptional pair `(E, F)` with `h = dim Hom(E,F) > 0`, Riedtmann–Schofield (`univMapIn_mono_or_epi`,
    `univMapOut_mono_or_epi`) gives:
    * `E^h ↪ F`, and then `L_EF = F/E^h` is smaller; or
    * `E ↠ F^h`, and then `R_FE` is smaller.
  * In the remaining case (`E^h ↠ F` and `E ↪ F^h`, for example Kronecker preprojectives `(P_n, P_{n+1})`), both
    mutations are shifted modules, and total dimension need not drop.
* **"Pairwise Hom-orthogonal exceptional modules ⇒ wide simples."** False. The quasi-simples `E_1, E_2` of a
  rank-2 tube are Hom-orthogonal and exceptional, but `Ext¹` goes both ways.
* So finiteness, the basis property and `Ext`-acyclicity of the simples need the perpendicular-category structure.
* **Simples need not grow monotonically under induction.** For `A₂`, `W(P_1) = add P_1`, but in `W(P_1, S_1)` the
  module `P_1` is no longer simple.

## 2. Proof plan (classical, by perpendicular categories)

Notation: for modules `Z`, put `Z^⊥ = {M : Hom(Z,M) = 0 = Ext¹(Z,M)}` and
`⊥Z = {M : Hom(M,Z) = 0 = Ext¹(M,Z)}`.

### Step A. Perpendicular categories are wide (easy; LES; ~150 lines)
* **Statement.** `Z^⊥` and `⊥Z` are closed under kernels, cokernels and extensions.
* **Proof.**
  * `Hom` is left exact (`homPost` on `kerSES` and `imSES`). `Ext¹` is right exact (`extPost_surjective`;
    hereditary).
  * Extensions follow from the 6-term sequences (`LES.lean`).

### Step B. Length-category facts for any wide `W` (~300 lines)
* **Statement.** Call a nonzero `M ∈ W` with no proper nonzero subobject in `W` a **`W`-simple**.
  * Every object of `W` has a finite filtration with `W`-simple factors (induction on `dim`; a quotient by a
    `W`-subobject stays in `W`).
  * Schur's lemma holds: a nonzero map between `W`-simples is an isomorphism (its kernel and image lie in `W`).
    So distinct `W`-simples are Hom-orthogonal, and each `End` is a division algebra.
* **Lean.** `kerRep`, `imRep`, `cokerRep`, `imSESLeft/Right`.

### Step C. The reflection into `E^⊥` (Geigle–Lenzing; ~400–600 lines)
* **Setting.** `E` is exceptional with `End E = k`.
* **Construction.** For a module `M`:
  * the universal extension `0 → M → M′ → E^e → 0`, with `e = dim Ext¹(E,M)` (`univExtR`; its connecting map is
    bijective since `End E = k`), gives `Ext¹(E,M′) = 0`;
  * then `ℓ(M) := coker(E^h → M′)` via the universal map (`univMapIn`, mono or epi by Riedtmann–Schofield).
* **Conclusion.** `ℓ(M) ∈ E^⊥`, and `M → ℓ(M)` is universal for maps into `E^⊥`, so `ℓ` is left adjoint to the
  inclusion.
* **Consequence.** `T := ℓ(⊕_i P_i)` is a **projective generator** of `E^⊥`: `Hom(T, −) = Hom(⊕P_i, −)` is exact
  on `E^⊥`.

### Step D. One-step structure theorem (the main risk; ~1500–3000 lines)
* **Statement.** For `E` exceptional in `Rep(Q)` with `n` vertices, there is an acyclic quiver `Q_E` with `n − 1`
  vertices and an exact, fully faithful functor `F : Rep(Q_E) → Rep(Q)` with essential image `E^⊥`. On classes it
  is linear, injective, with image `[E]^{⊥χ} = {x : χ([E], x) = 0}`, and it preserves `χ`.
* **Why this formulation.** The induction (Step E) then runs inside `Rep(Q_E)`, which is again a `Rep k B0` with
  `B0 := Q_E`, so all of `ST/` applies again. No abstract category theory is needed.
* **Construction.**
  * Decompose `T` into indecomposables. Up to isomorphism there are `n − 1` of them, `T_1, …, T_{n−1}`, each with
    `End = k` and `Ext¹ = 0`. The count comes from the rank of `[E]^{⊥χ}` together with Krull–Schmidt for
    summands of `T`.
  * Order them so that `Hom(T_b, T_a) = 0` for `b > a`.
  * `Q_E` has `dim (rad/rad²)(T_a, T_b)` arrows from `a` to `b`, where `rad` is the space of non-isomorphisms.
  * `F` sends a representation `V` of `Q_E` to the module built from `⊕ T_a ⊗ V_a`, using the arrow maps.
* **Alternative.** Prove (W1)–(W4) for `E^⊥` directly from the projective generator `T`, without building `Q_E`:
  * simples correspond to indecomposable projectives (tops);
  * `Ext`-acyclicity of the simples follows from the triangular `Hom` order on the `T_a`, with `homExt_acyclic`
    available for the `T_a`;
  * but the induction then needs Steps A–D for an abstract hereditary length category with a projective generator.
* **Recommendation.** Build `Q_E` concretely. It costs more up front, but makes the induction free.
* **Risks.**
  * Krull–Schmidt and the summand count.
  * Showing `rad/rad²` gives a hereditary path algebra with `End(T)^op ≅ kQ_E`. This needs that `E^⊥` is
    hereditary (Step A, since `Ext²` vanishes in `Rep(Q)`) and that `End(T)` is basic with split tops
    (`End T_a = k`).

### Step E. Sequences, by induction (~300–500 lines)
* **Completion.** Move `S` to the front of the full state while keeping `S` itself fixed. The braid move
  `(Z, X_j) ↦ (X_j, R_{X_j}Z)` changes only the non-`S` member. This gives a complete exceptional sequence
  `(X_1, …, X_k, Z_{k+1}, …, Z_n)`. No general completion theorem is needed: the visited family is already
  complete.
* **Claim.** `C(X) = (Z_{k+1}, …, Z_n)^⊥`.
* **Proof.** Induction on `n − k`.
  * Write `(Z)^⊥ = (Z′)^⊥ ∩ Z_n^⊥`, computed inside `Z_n^⊥ ≅ Rep(Q_{Z_n})` via Step D.
  * **Base case `n = k`.** A complete exceptional sequence generates everything: by Hurwitz/braid transitivity
    (`exists_isExcSeq_of_reflProd`), it is braid-related to the simples up to shift, and braid moves stay inside
    `C(X)`, since mutations are kernels, cokernels and extensions of members.
  * Then the simples of `C(X)` are the images under the composed functors of the simples of the final
    `Rep(Q′)`, which has `k` vertices. These satisfy (W1)–(W4): (W2) from acyclicity of `Q′`, (W3) from Step B
    in `Rep(Q′)`, and (W4) from injectivity of the class maps and the base case.

## 3. Totals, order, risks
* **Total for Route A:** about 3000–5000 lines.
  * Steps A + B: ~450, low risk.
  * Step C: ~500.
  * Step D: 1500–3000, the main risk.
  * Step E: ~400.
  * S0 + S2: ~500.
* **Order:** A → B → C → D (with an early check of the `T_a` count and the `Q_E` construction on examples) → E →
  S0 → S2.
* **What WP4–WP8 depend on:** only Statement S, so they can proceed in parallel with stubs.
* **Possible shortcut, at root level, not needed by Route A.** If `c_X = s_{[X_1]}⋯s_{[X_k]}` is a Coxeter element
  of the reflection subgroup generated by the `X_i`, with Dyer's canonical simple system, then Hurwitz
  transitivity on its reflection factorizations (Igusa–Schiffler; Baumeister–Dyer–Stump–Wegener; Hubery–Krause)
  braids `X` within itself to the canonical simple roots. Those are obtuse and positive, which is Statement S
  directly. This would replace Steps C–E, but proving the Coxeter-element property is itself the wide-subcategory
  theorem at root level (HK). Keep it as an option, not the plan.

## Status (2026-11-29, checkpoint 1)
* **Steps A–C are in Lean** (`lean/QuiverMutation/Wide/`, about 1,100 lines).
* **Sanity check of the Step D claims** (`docs/lean-ug/route_a_sanity.py`): 52 cases pass.
* **Step D route changed (approved) to the simple-system route.** Wide subcategories of the fixed `Rep(Q)`
  satisfying:
  * (H1) a projective generator (`IsWProjGen.refl`);
  * (H2) a saturated class lattice.

  The steps are Fitting's lemma, projective covers, and the simple system:
  * finitely many simples, whose classes form a basis;
  * `End = k` by divisibility plus saturation;
  * `Ext` acyclic via dimensions of projective covers.

  The base case uses `Generate`, and Theorem W follows via `rmut_block`. This avoids building `Q_E` and a functor.
  Estimate: about 1,650 more lines.
