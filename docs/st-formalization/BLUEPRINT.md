# Blueprint: formalizing Speyer–Thomas, Theorem 1.4

Goal: replace the axiom `speyerThomas` (`lean/QuiverMutation/Axioms/Literature.lean`, l. 40) by
`theorem speyerThomas'` with the same statement, proved from Mathlib alone (`#print axioms` showing
only `propext`, `Classical.choice`, `Quot.sound`). Source: D. Speyer, H. Thomas, *Acyclic cluster
algebras revisited*, arXiv:1203.0277, `docs/papers/speyer-thomas-1203.0277/main.tex` ([ST] below;
numbering checked against the arXiv PDF). Journal of this planning session:
`blueprint-journal.md`.

**Summary.**
* The "only if" half (c-vectors satisfy (1)–(3)) needs only the representation theory of one fixed
  acyclic quiver: no cluster category, no perpendicular categories, no braid-group transitivity, no
  Kac/Schofield. It is an induction along the mutation sequence (§2.4). Part I (M1–M7), about
  8–12k lines.
* The "if" half needs (a) Igusa–Schiffler (Hurwitz transitivity plus lifting braid moves to
  exceptional sequences, M8–M9), and (b) the fact that every noncrossing exceptional sequence can be
  reached from `(S_1, …, S_n)` by noncrossing mutations ([ST, Cor 6.2]). [ST] prove (b) using
  Hubery's theorem on the cluster complex and the `μ_rev` bijection of Buan–Reiten–Thomas. That route
  is by far the most expensive part (fallback F1–F5, 12–22k lines).
* There is a candidate shortcut for (b): a **descent lemma**. It says that every noncrossing family
  whose classes are not all `±e_i` has a noncrossing mutation that strictly decreases the total size
  of the classes. It held in all of about 124,000 seed checks of the strict form (plus about 84,000
  for a lexicographic variant; Appendix B), but I have no proof. Milestone M11 is a research spike
  on it, done on paper. If it succeeds, the whole formalization is about 13–20k lines; if not,
  about 25–40k.
* Next session: **M1** (representations, Hom/Ext¹, Euler form). The M11 spike should come early.
* Already settled in this session, in scratch files compiled against the repo: the core definitions
  typecheck (§4.2). The lemma "unitriangular Euler Gram matrix ⇒ the product of reflections is the
  Coxeter element", which replaces braid tracking and Crawley-Boevey/Ringel transitivity, is
  **proved**: about 100 lines that import only axiom-free modules, with the standard axioms only
  (Appendix A).

---


> **Status update (2026-11-19, coordinator).** M1 done (`ST/Prelim.lean`, `ST/Rep.lean`; see
> `PROGRESS.md`). **M11 done: the descent lemma is proved on paper** (`descent.md`, reviewed by the
> coordinator: Lemmas 0, 2–6 and Theorem 1 checked against the `ncMut`/`passSet` definitions in §2(B)
> and the class rule §2(C)). Consequences: M12 splits into **M12a `ST/Chain.lean`** (chain lemma,
> depends only on `Prelim`) and **M12b `ST/Descent.lean`**; **F1–F5 and P 4.13 are off the main
> route**; M10's `NCConnected` gets the hypothesis "all classes are real roots"; M2–M6 should export
> the small interface items listed in `descent.md` §5. Estimated total: 13–20k lines.

## 1. Target statement and conventions

```lean
axiom speyerThomas {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) :
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) ↔
    ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0))
```

Conventions, checked against [ST] and the repo:
* `UpperLabelled B0`: `b⁰_ij ≥ 0` for `i < j`, i.e. `b⁰_ij` arrows `i → j`. This is [ST, §2.1]:
  `dim Ext¹(S_i, S_j) = b⁰_ij` for `i < j`, and `Ext¹(S_i, S_j) = 0` for `i ≥ j`. [ST, §8] says
  "Assume `b_ij ≥ 0` for `i ≥ j`", which contradicts §2.1; we follow §2.1, as the axiom does
  (writeup Remark 2.4).
* `companion B0 = U` (1 on the diagonal, `-b_ab` above it) is the Euler form of the quiver:
  `χ(x, y) = xᵀ U y = Σ x_i y_i − Σ_{a: i→j} x_i y_j`. Then `cartan B0 = U + Uᵀ` is [ST]'s symmetric
  form (`cartan_eq_companion_add`), and `B0 = Uᵀ − U` (`skew_eq_companion`, `SeedOrder.lean`), so
  `ω(x, y) := xᵀ B0 y = χ(y, x) − χ(x, y)`.
* [ST, §5] write `E([X],[Y]) = Σ(−1)^r dim Ext^r(Y, X)` (arguments reversed). We never use `E`;
  everything is stated with `χ = bil (companion B0)`.
* The base exceptional sequence is `(S_1, …, S_n)` (`Ext^•(S_j, S_i) = 0` for `j > i`), and
  `coxeter B0 = s_1 ⋯ s_n = reflProd (cartan B0) simple`.
* Seed mutation (`Seed.mutate`) is [ST, §3] for the extended matrix; `cvec_mutate_ne`
  (`SeedOrder.lean`): `c'_j = c_j + [ε b_kj]₊ c_k`, where `ε = ±1` is the sign of `c_k`.
* [ST] allow skew-symmetrizable `B⁰` (valued quivers over finite fields). We only need the
  skew-symmetric case, so `S = rep(Q)` for an ordinary acyclic quiver over **any** field ([ST, §2.1]:
  "if `B` is skew-symmetric … our ground field can be arbitrary").

---

## 2. The proof, precisely

### 2.1 How [ST] prove Theorem 1.4 (§8, `\label{characterize}`)

* **Only if.** By [ST, Thm 1.1] ("only if" direction, which is Thm 7.2(1)), the c-vectors of a seed
  `v ∈ 𝕋_n` are the classes `[V_1], …, [V_n]` of a *noncrossing exceptional sequence* `V`: every
  `V_i ∈ S ∪ S[−1]`, `V` is exceptional, and `Hom(V_i, V_j) = 0 = Ext^{−1}(V_i, V_j)` for `i ≠ j`.
  Then:
  * (3): "the exceptional sequence gives rise to a Coxeter factorization". [ST, §8] justify this
    by "this property can be shown to be preserved by mutations, and the braid group action on
    exceptional sequences is well known to be transitive", i.e. Crawley-Boevey [CB92] and
    Ringel [Ri94] transitivity together with [ST, Lemma 4.3].
  * (2): for `V_i, V_j` of the same sign, noncrossing plus hereditary gives
    `(v_i, v_j) = −dim Ext¹ ≤ 0`.
  * (1): implicit in [ST]. Classes of exceptional objects are real roots (transitivity again, or
    Kac/Schofield; cf. Hubery–Krause Prop 4.3).
* **If.** Igusa–Schiffler [IS, Thm 4.1] turns the Coxeter factorization `t_1 ⋯ t_n = c` into an
  exceptional sequence `(E_i)` with `t_i = t_{[E_i]}`. Shift each `E_i` so that `[E_i] = v_i` and
  `E_i ∈ S ∪ S[−1]`. Then (2) together with [ST, Lemma 4.1] shows the sequence is noncrossing, and
  Thm 1.1 ("if" direction) gives a vertex of `𝕋_n`.

**Theorem 1.1** (`repdesc`) is Theorem 7.2(1), which restates **Theorem 7.1**: "there is a covering
map `π : 𝕋_n → G` such that the c-vectors at `v` are `C(π(v))` and `b^v_ij = ω(β_i, β_j)`" (the
`d_i^{-1}` factor is irrelevant here). [ST] say this is "part of the main result of [RS3]". In the
arXiv source of Reading–Speyer, *Combinatorial frameworks for cluster algebras* (1111.2652) these
are **Theorems 3.25 and 3.26**, proved through **Lemma 3.27** (`B` mutates correctly) and
**Lemma 3.28** (`(B; C)` mutates correctly), together with **Prop 2.13** (the reflection condition
plus Euler conditions (E0)–(E2) give the transition condition) and **Prop 2.11**
(`ω = E − Eᵀ`, `K = E + Eᵀ`). The covering map is surjective because `G` is connected. Hence:
* "only if" in Thm 1.1 uses only the local Lemmas 3.27/3.28 applied along a path;
* "if" in Thm 1.1 uses surjectivity, i.e. **`G` connected** ([ST, Cor 6.2]).

**Theorem 6.4** ((G, C) is a complete reflection framework; RS3 Thm 2.15 quotes its corollary,
[ST, Thm 6.5]). `G` has
as vertices the commutation classes of noncrossing sequences, its edges are the noncrossing
mutations, and the labels are `C(v, e) = [M]`. Its ingredients:
* n-regularity: **Lemma 4.18** (existence of a noncrossing mutation at each term) and **Prop 4.13**
  (uniqueness up to commutation);
* Euler conditions: **Lemma 6.1**;
* connectivity: **Cor 6.2**;
* reflection condition: **Lemma 6.3**;
* the root condition is not argued explicitly in [ST].

### 2.2 Dependency table ([ST] numbering = arXiv PDF, verified)

| [ST] | statement | uses |
|---|---|---|
| L 4.1 | `(E,F)` exceptional ⇒ at most one `Ext^j(E,F) ≠ 0` | [BRT2, Lemma 1.2] (proof via a rank-2 perpendicular category and the classification of rank-2 exceptional modules) |
| L 4.3 | `[Y] = t_{[X_{i+1}]}[X_i]`, `[Z] = t_{[X_i]}[X_{i+1}]` | additivity on triangles, L 4.1 |
| P 4.4 | Hom-Ext quiver of an exceptional sequence is acyclic | [BRT1, Thm 1.4] (uses BRT1 L 1.1 = L 4.1, L 1.3, Happel–Ringel) |
| L 4.5, 4.6 | `End` and `Ext^j` preserved by braiding | "equivalence of triangulated subcategories" (sketch); a proof via LES: [BRT2, Lemma 3.3(e)] |
| L 4.7 | vanishing passes to `C′` | LES of the triangle `B → C′ → C` |
| L 4.8 | `μ_rev μ_i = μ_{n−i} μ_rev` | braid relations ([BRT2, Lemma 3.3(d)], via rank-3 perpendicular categories) |
| L 4.9 | cluster complex ≅ Hubery's completed tilting complex | tilting theory (Bongartz completion; endomorphism quiver of a tilting module acyclic) |
| T 4.10 | (1) each `(n−1)`-face in exactly two facets; (2) facets connected | [Hub, Thm 19] (arXiv 0812.1475; theorem counter verified) |
| T 4.11 | `μ_rev`: noncrossing ↔ cluster exceptional sequences | [BRT2, Thm 6.9] (arXiv numbering; silting / Hom≤0-configurations, §§2–6) |
| L 4.12 | `μ_rev^{±1}` respects commutation classes | proof of [BRT2, Thm 5.2] |
| P 4.13 | uniqueness of noncrossing mutation | T 4.10, T 4.11, L 4.12 |
| L 4.18 | existence of noncrossing mutation (`CanMutate`) | P 4.4, L 4.1, 4.6, 4.7, hereditary |
| L 6.1 | Euler conditions (E1)–(E3) | definitions, hereditary |
| C 6.2 | `G` connected | proof of P 4.13 (`G` ⊂ dual graph of cluster complex), L 4.18, T 4.10 |
| L 6.3 | reflection condition | L 4.3, J-sets of L 4.18 |
| T 6.4/6.5 | complete reflection framework | the above |
| T 7.1 | covering `𝕋_n → G` with c-vectors and `B` | [RS3, Thms 3.25, 3.26] |
| T 7.2 | representation-theoretic form of 7.1 | T 7.1 |
| T 1.1 | c-vector families = classes of noncrossing sequences | T 7.2 |
| T 1.4 | combinatorial characterization | T 1.1, [IS, Thm 4.1], L 4.1 |
| T A.2, A.4 | `D^b` of a hereditary category: objects are sums of shifted modules; triangles from short exact sequences | [Hap, I.5.2] (not on hand) |

External results and where they enter:
* **[IS] Igusa–Schiffler** (0901.2590): Thm 4.1 (`thm 41`, simply laced, `K` algebraically closed):
  an exceptional sequence with given dimension vectors exists iff the product of reflections is
  `C^{-1}`. Its "(2)⇒(1)" direction, the only one [ST] use, is **Thm 1.4** (`thm 2`: Hurwitz
  transitivity for *any* Coxeter group, by a lexicographic word-length descent, §§1.3–1.4) plus
  lifting braid moves to exceptional sequences. Its "(1)⇒(2)" direction uses Crawley-Boevey/Ringel
  transitivity (IS Thm 2.3, `thm CB`).
* **Exceptional sequences**: [CB92] Crawley-Boevey, *Exceptional sequences of representations of
  quivers* (scanned PDF on hand): Lemmas 1–5 on perpendicular categories (Lemma 5: `C(E) ≃ rep Q(E)`,
  by Schofield), Lemma 6 (`R_Y X`, `L_X Y` exist and are unique), Lemma 8, Lemma 9 (braid action),
  transitivity theorem. [Ri94] Ringel (Contemp. Math. 171) is the same for hereditary artin algebras
  (not available online). [BRT2, Prop 1.1] collects these facts. Hubery–Krause [HK, §4] give a
  modern account (`L_X(Y)` via universal extensions and mono/epi canonical maps; Prop 4.6: the
  bijection exceptional sequences ↔ real exceptional sequences ↔ noncrossing reflection sequences).
* **Hereditary/module facts**: Happel–Ringel ([HR82, Lemma 4.1]; [Hub, Cor 5]): `Ext¹(T, M) = 0` ⇒ a
  nonzero `M → T` between indecomposables is mono or epi. Riedtmann–Schofield ([Hub, Prop 4, Cor 6]):
  minimal approximations are mono or epi. Kerner ([Hub, Prop 7]): rigid modules are determined by
  their dimension vectors. Bongartz completion and Happel–Unger complements ([Hub, §3]).
  Perpendicular categories (Geigle–Lenzing; [Hub, Thms 15, 16]; [CB92, Lemma 5]).
* **Kac / Schofield** (dimension vectors of exceptional modules are real Schur roots): implicit in
  [ST]'s root condition; [HK, Prop 4.3] proves it via Schofield's lemma ([CB92, Lemma 7]).
* **Cluster categories, Caldero–Keller, BMRTCK, Fu–Keller, Palu, Dehy–Keller: not used** for
  Thm 1.4. [ST] mention them only in §9 (Thm 9.1, the link to the cluster category). The "cluster
  complex" in Prop 4.13 / Cor 6.2 is Hubery's completed tilting complex (support-tilting modules),
  defined inside `mod H`.
* **Nakanishi–Zelevinsky**: only consequences (Cor 1.3). The matrix identity `B^t = C_tᵀ B⁰ C_t`
  given sign-coherence is the algebra in `NZ.lean` (= RS3 Lemma 3.27).

### 2.3 What each direction needs

| ingredient | only if | if |
|---|---|---|
| rep(Q), Hom/Ext¹, Euler form, LES | ✔ | ✔ |
| Happel–Ringel mono/epi, L 4.1 | ✔ | ✔ |
| mutations `L_X Y`, `R_Y X` of exceptional pairs, L 4.3, 4.6, 4.7 | ✔ | ✔ |
| Hom-Ext quiver acyclicity (P 4.4) | ✔ | ✔ (via L 4.18) |
| L 4.18 (noncrossing mutation exists), L 6.1, 6.3 | ✔ | ✔ |
| RS3 local Lemmas 3.27/3.28 (or the repo's `NZ.lean` algebra) | ✔ | ✔ |
| exceptional sequence ⇒ Coxeter factorization | ✔ ([ST]: via CB/Ringel transitivity; **here: Gram lemma**) | — |
| real-root condition | ✔ ([ST]: implicit; **here: tracked along the induction**) | — |
| Hurwitz transitivity [IS, Thm 1.4] + braid lifting | — | ✔ |
| uniqueness of noncrossing mutation (P 4.13) | — | ✔ (here: elementary; see 2.5(e)) |
| connectivity of `G` (C 6.2): Hubery Thm 19 + BRT2 Thm 6.9 + L 4.8/4.9/4.12 | — | ✔ (**crux**) |

### 2.4 The proof we formalize, step by step

Fix `B0` (skew, upper labelled) and a field `k`. Let `S = rep_k(Q)` and let *shifted objects* be
pairs `(M, s) = M[s]`, with `Ext^r(M[a], N[b]) := Ext^{r−a+b}_S(M, N)`, which is `Hom` for exponent
0, `Ext¹` for exponent 1 and 0 otherwise. The class is `[M[s]] = (−1)^s dim M`. An object is
*exceptional* when `End = k` and `Ext¹ = 0` (Crawley-Boevey's definition).

**(A) Mutation of exceptional pairs.** Let `(A, B)` be exceptional (`Ext^•(B, A) = 0`). By L 4.1 at
most one degree `κ` has `Ext^κ(A, B) ≠ 0`. Then:
* `L_A B` is the cone of `A[−κ] ⊗ Ext^κ(A, B) → B`, so `(L_A B, A)` is exceptional and
  `[L_A B] = t_{[A]}[B]`.
* `R_B A` is the cocone of `A → B[κ] ⊗ Ext^κ(A, B)^∨`, so `(B, R_B A)` is exceptional and
  `[R_B A] = t_{[B]}[A]`.

Concretely there are four module cases:
* universal extensions `0 → B → U → A^e → 0` and `0 → B^e → U → A → 0`;
* the canonical maps `A^h → B` and `A → B^h`, which are mono or epi (Riedtmann–Schofield); then
  `L_A B` / `R_B A` is the cokernel (shifted) or the kernel.

In every case `End = k` and the vanishing statements follow by dimension chasing in 6-term exact
sequences. This is [ST, §4.1 and Lemma 4.3], [CB92, Lemma 6], [HK, §4].

**(B) Noncrossing mutation as a function.** Let `V : Fin n → SRep` be noncrossing and fix `i`.
* If `V_i ∈ S`: let `J_2 = {j : Ext¹(V_i, V_j) ≠ 0}`. Put `V'_j = L_{V_i} V_j` for `j ∈ J_2`,
  `V'_i = V_i[−1]`, and `V'_j = V_j` otherwise.
* If `V_i ∈ S[−1]`: let `J'_2 = {j : Ext¹(V_j, V_i) ≠ 0}`. Put `V'_j = R_{V_i} V_j` for `j ∈ J'_2`,
  `V'_i = V_i[1]`, and `V'_j = V_j` otherwise.

Call this `ncMut V i`. **Lemma 4.18** says `ncMut V i` is noncrossing. Proof as in [ST]:
1. Choose an exceptional order with `J_1 < i < J_2 < J_3`. It exists by a topological sort: the
   forced order, augmented by `J_2^- < J_3`, is acyclic by P 4.4. Positives can always precede
   negatives (noncrossing kills all `Ext^•` from `S[−1]` to `S`).
2. Move `V_i` right past everything up to the last `J_2` element. Elements outside `J_2` have no
   `Ext` with `V_i` (commutation moves); `J_2` elements become `L_{V_i} V_j`.
3. Shift `V_i`.
4. Check noncrossing case by case using L 4.6, L 4.7 and L 4.1.

**(C) Classes mutate like c-vectors (L 6.3 + RS3 Prop 2.13, computed directly).** Let `c_a = [V_a]`
and `ε = sign(c_i)`. Then `[ε · c_iᵀ B0 c_j]₊ > 0` iff `j ∈ J_2` (resp. `J'_2`). Indeed:
* `j ∈ J_2`, `V_i` before `V_j`: `ω(c_i, c_j) = −χ(V_i, V_j) = dim Ext¹ = −(c_i, c_j)`.
* `j ∈ J_1` or `j ∈ J_3`: `ω(c_i, c_j) < 0`.
* no `Ext` between them: `ω(c_i, c_j) = 0`.

Hence `[(ncMut V i)_j] = c_j + [ε ω(c_i, c_j)]₊ c_i`. This is the c-vector mutation rule once
`B = Cᵀ B0 C` (`NZ.lean` algebra, needing sign-coherence, which is automatic: classes of shifted
modules are sign-coherent).

**(D) Only if (= Thm 7.1 along a path).** By induction on `ks`, every seed has a noncrossing `V` with
`cvec a = [V_a]` and real-root classes:
* base: `V = (S_1, …, S_n)`;
* step: `ncMut`, using (C).

Then:
* (1) is part of the invariant.
* (2): same sign ⇒ `(v_a, v_b) = χ(V_a, V_b) + χ(V_b, V_a) = −dim Ext¹ ≤ 0`.
* (3): order `V` exceptionally with positives first. Its Euler Gram matrix `(χ([V_a], [V_b]))` is
  upper unitriangular. The **Gram lemma** (Appendix A, proved) gives
  `reflProd (cartan B0) (v ∘ τ) = coxeter B0`.

**(E) If.**
1. **Hurwitz** [IS, Thm 1.4] in the repo's matrix Weyl group: some braid word `w` takes
   `(e_1, …, e_n)` to `±(v_{τ0}, …, v_{τ(n−1)})`.
2. **Lift** `w` to exceptional sequences of modules starting from `(S_1, …, S_n)`
   (`σ_i ↦ L`, `σ_i^{-1} ↦ R`, [CB92, Lemma 9]; classes follow `±` the Hurwitz action).
3. **Shift** by the signs of `v` and check noncrossing ([ST, §8] proof).
4. **Reach** it: show that every noncrossing family can be transformed by `ncMut` steps into a
   *signed-simple* family (all classes `±e_i`, no arrow from a negative to a positive vertex).
   Signed-simple families are reached from the base seed by mutating sinks, which is explicit.
   `ncMut` preserves "is the c-vector family of a seed" in both directions, because the class-level
   mutation `cmut` is an involution and equals seed mutation by (C).

Step 4 is [ST, Cor 6.2], the crux.

### 2.5 Observations that shorten [ST]'s route (all justified above or in Appendix A)

* (a) **L 4.1 without perpendicular categories.** Let `(E, F)` be an exceptional pair with
  `f : E → F` nonzero. By Happel–Ringel, `f` is mono or epi.
  * If mono with cokernel `C`: right exactness of `Ext¹(−, F)` gives `Ext¹(F,F) ↠ Ext¹(E,F)`, so
    `Ext¹(E, F) = 0`.
  * If epi: `Ext¹(E,E) ↠ Ext¹(E,F)`, so `Ext¹(E,F) = 0`.

  Happel–Ringel itself needs only `End(M) = k` (a local ring): Hubery's Prop 4 proof with the
  retraction argument. No Krull–Schmidt is needed anywhere.
* (b) **No framework abstraction.** RS3's covering-map theorem is used only through its local
  Lemmas 3.27/3.28. These are the algebra already in `NZ.lean` (`mutate_eq_transpose_mul_mul`,
  `mutate_C_eq_mul`, `pos_identity`) plus the sign computation (C).
* (c) **Condition (3) by linear algebra.** For any complete exceptional sequence (in the `D^b`
  sense) with classes `v`, let `W = Vᵀ U V` (unitriangular). Then
  `Vᵀ U (s_{v_1} ⋯ s_{v_n} − Φ) V = W c_G + Wᵀ = 0`, and `det V = ±1`. So no braid tracking and no
  [CB92]/[Ri94] transitivity are needed in "only if". Proved: Appendix A.
* (d) **Real roots tracked by the induction** (`IsRealRoot` is closed under the Weyl group: the
  repo's `IsW.isRealRoot`, `IsRealRoot.reflMat_isW`, `IsRealRoot.neg`). No Kac/Schofield.
* (e) **Uniqueness (P 4.13) is elementary.** In any noncrossing mutation at `V_i ∈ S`, `V_i` must
  pass every `J_2` element (otherwise `Hom(V_i[−1], V_j) = Ext¹(V_i, V_j) ≠ 0` remains) and no `J_3`
  element: passing `V_k = M[−1]` would create `E[−1]` with `Hom(E[−1], V_i[−1]) = Hom(E, V_i) ≠ 0`,
  `E` the universal extension. Passing other elements is a commutation. So the resulting *set* is
  forced, and two exceptional orderings of one set are commutation equivalent (linear extensions of
  a poset). [ST] prove P 4.13 through BRT2 + Hubery. With `ncMut` defined as a function, uniqueness
  is needed only to compare with the fallback's cluster-side edges.
* (f) The only-if half uses neither Hubery, BRT2, `μ_rev`, braid relations nor perpendicular
  categories.
* (g) **Ruled out**: a BMRRT-style connectivity proof (`τ`-shift a support-tilting module until a
  summand is `P_i[1]`, then restrict to the full subquiver `Q∖i`). Wild hereditary algebras with
  ≥ 3 simples have *regular* tilting modules (Baer), so `τ`-shifting need not reach a `P_i[1]`.
  BMRRT's own proof (their Prop 3.5) relies on Happel–Unger for hereditary categories without
  projectives, which is heavier still.

---

## 3. Mathlib inventory (repo pin: Mathlib `2f9133ab`, 2026-04-21; Lean v4.30.0-rc2)

Paths are relative to `lean/.lake/packages/mathlib/`.

| topic | available | missing |
|---|---|---|
| quivers | `Mathlib/Combinatorics/Quiver/*` (quivers, paths, arborescences, subquivers) | **representations of quivers, path algebras** (no `PathAlgebra`, no quiver reps anywhere) |
| linear algebra | `Module.finrank` (`LinearAlgebra/Dimension/Finrank.lean`), rank–nullity `LinearMap.finrank_range_add_finrank_ker` (`LinearAlgebra/FiniteDimensional/Lemmas.lean`), quotients (`LinearAlgebra/Quotient/*`), `Function.Exact` (`Algebra/Exact.lean`), **snake lemma for modules** (`Algebra/Module/SnakeLemma.lean`: `SnakeLemma.δ`, `exact_δ_left/right`), `Module.finBasis` | — |
| abelian categories | `CategoryTheory/Abelian/*` (Basic, Exact, ShortExact, Projective/*, Injective/*, Ext.lean, LeftDerived, RightDerived, SerreClass/*, Subcategory); `ModuleCat` is abelian (`Algebra/Category/ModuleCat/Abelian.lean`) | — |
| Ext and long exact sequences | `Algebra/Homology/DerivedCategory/Ext/{Basic,ExactSequences,Linear,ExtClass,EnoughProjectives,EnoughInjectives,Map}.lean` (`Abelian.Ext`, `covariantSequence_exact`, `contravariantSequence_exact`); `Algebra/Category/ModuleCat/Ext/{HasExt,Finite,DimensionShifting}.lean` | Ext of quiver reps (no category of reps exists) |
| derived categories | `Algebra/Homology/DerivedCategory/{Basic,ShortExact,SingleTriangle,TStructure,HomologySequence,...}.lean` | description of `D^b` of a hereditary category (Happel I.5.2) |
| triangulated / orbit categories | `CategoryTheory/Triangulated/{Basic,Pretriangulated,Triangulated,Functor,HomologicalFunctor,Subcategory,Orthogonal,TStructure/*}.lean`; `CategoryTheory/Localization/*`, `CategoryTheory/Quotient.lean` | **orbit categories, cluster categories, Serre functors, Calabi–Yau** |
| hereditary algebras | projective dimension: `CategoryTheory/Abelian/Projective/Dimension.lean`, `Algebra/Category/ModuleCat/ProjectiveDimension.lean` | hereditary algebras, perpendicular categories, tilting theory |
| Auslander–Reiten theory | — | **everything** (τ, AR sequences, AR formula, APR tilts, reflection functors) |
| Krull–Schmidt, indecomposables | `CategoryTheory/Preadditive/Mat.lean` only warns `Mat_ C` need not be Krull–Schmidt; Jordan–Hölder `Order/JordanHolder.lean`; `Module.length` `RingTheory/Length.lean` | **Krull–Schmidt, indecomposable modules, local endomorphism rings** (not needed by our route) |
| finite-dimensional algebras | Wedderburn–Artin `RingTheory/SimpleModule/WedderburnArtin.lean`, Morita basics `RingTheory/Morita/{Basic,Matrix}.lean`, Hopkins–Levitzki | basic algebras, Gabriel's theorem, path-algebra presentations |
| Coxeter groups / roots | `GroupTheory/Coxeter/{Basic,Length,Inversion,Matrix}.lean` (abstract presentations; no exchange condition); finite root systems `LinearAlgebra/RootSystem/*` | Kac–Moody real roots (the repo has its own: `Roots.lean`, `Reflections.lean`, `Weyl.lean`, `Kac.lean`) |
| braid groups | — (only braided monoidal categories) | braid groups (use words `List (Bool × ℕ)`) |

**Reusable in the repo (axiom-free).** `Basic`, `Seeds`, `Roots`, `Reflections`, `Coxeter`
(`IsUnitri`, `mul_reflProd_simple`, `companion_mul_coxeter`, `cartan_eq_companion_add`),
`Kac` (`Kac.realRoot_sign`). **Import trap:** `Weyl.lean` and `NZ.lean` import
`Axioms/Literature.lean`, and `TheoremA.lean` (hence `IgusaSchiffler.lean`, `SeedOrder.lean`) imports
`Certificate.lean`, which uses `speyerThomas`. The axiom will eventually be replaced in or above
`Literature.lean`, so **the ST development must not import any of these**. Copy the needed lemmas
(`colMat`, `colMat_mulVec_simple`, `bil_mulVec_mulVec`, `reflMat_mul_transport`,
`list_prod_mul_comm`, `reflProd_mul_colMat` from `TheoremA`/`IgusaSchiffler`; the `IsW` API,
`reflMat_neg`, `reflMat_mulVec_conj`, `IsRealRoot.reflMat_isW`, `IsW.isRealRoot` from `Weyl`
(`IsRealRoot.neg`, `bil_comm` are in the importable `Reflections`); and NZ's `rowE`, `pos_identity`,
`mutate_eq_transpose_mul_mul`, `mutate_C_eq_mul`) into `QuiverMutation/ST/Prelim.lean` under the
namespace `QuiverMutation.ST`. Appendix A shows this works: it imports only `QuiverMutation.Coxeter`
and `QuiverMutation.Kac`.

---

## 4. Architecture

### 4.1 Choices and costs

1. **Field.** A general field `[Field k]` throughout; the final theorem instantiates `k := ℚ`. Our
   route never needs algebraic closure: exceptional objects are *defined* with `End = k` and all of
   them arise from simples by mutations, which preserve `End = k`. Cost: none.
2. **Concrete representations, not path-algebra modules.** A representation is a family of
   finite-dimensional `k`-spaces `V : Fin n → Type` with `(B0 i j).toNat` linear maps `i → j`.
   * `Hom(X, Y) := ker δ` and `Ext¹(X, Y) := coker δ` for Ringel's map
     `δ(f)_a = Y_a f_i − f_j X_a` (the standard projective resolution).
   * This makes rep(Q) hereditary *by definition*, and the Euler formula is rank–nullity.
   * The 6-term sequences of a short exact sequence come from Mathlib's module snake lemma applied to
     the short exact sequence of `δ`-complexes (`Hom_k(X_i, −)` is exact over a field).

   Costs and alternatives:
   * Building path algebras and `ModuleCat` would cost thousands of lines before reaching
     `Ext¹ = coker δ`.
   * Using Mathlib's abstract `Abelian.Ext` would require constructing the abelian category of
     reps and comparing Ext's. That is too expensive.
3. **No derived category.** Only shifted objects `M[s]` and "triangles" = rotations of short exact
   sequences are needed: ST's Appendix (Thm A.4, Remark A.5) says all maps used are mono or epi. We
   formalize `SRep = (Rep, ℤ)`, `ext A B r`, `cls`, and an inductive `IsTri` (`ses`, `rot`), and
   prove once that every triangle gives *dimension* exactness. That is three inequalities "each term
   ≤ the sum of its neighbours" for `ext W ·` and `ext · W`, plus additivity of classes. Everything
   downstream (L 4.3, 4.6, 4.7, 4.18) is dimension chasing on triangles. Cost: about 1–2k lines
   instead of 10k+ for a triangulated `D^b(rep Q)`.
4. **Exceptional := `homDim X X = 1 ∧ extDim1 X X = 0`.** This avoids "indecomposable rigid ⇒
   `End` skew field" and Krull–Schmidt. Happel–Ringel and Riedtmann–Schofield need only that
   `End` is local, which `End = k` gives.
5. **Noncrossing families as functions `Fin n → SRep`** with an *existential* exceptional order (a
   permutation). `ncMut` is a function, so Prop 4.13 is not needed on the main route.
6. **Bypassing the cluster category: yes.** Nothing in Thm 1.4 needs it (§2.2). The "if" half needs
   the cluster *complex* only on the fallback route (F1–F5), where it is Hubery's support-tilting
   complex inside `mod H`.
7. **File layout.** Use a new directory `lean/QuiverMutation/ST/` (picked up automatically by
   `globs := #[.andSubmodules `QuiverMutation]`) with namespace `QuiverMutation.ST`. Files:
   `Prelim`, `Rep`, `LES`, `Ext1`, `Mutation`, `Noncrossing`, `CanMutate`, `OnlyIf`, `Hurwitz`,
   `Braid`, `Reach`, `Descent` (or `Fallback/*`), `Main`. `ST/Main.lean` proves
   `QuiverMutation.speyerThomas'`.

   The final swap (deleting the axiom, making `Literature.lean` import `ST/Main.lean` and defining
   `speyerThomas := speyerThomas'`, or renaming) edits existing files and needs the user's go-ahead.
   It must keep the import graph acyclic, which point 3 of §3 guarantees.
8. **Optional early payoff.** After M7, the user may split the axiom: a theorem
   `speyerThomas_onlyIf` plus a temporary axiom for the "if" half. Sign-coherence, `NZ.lean`,
   `seedGram`, `seedOrder` and the completeness results then use only the smaller axiom. This edits
   existing files, so it needs the user's approval.

### 4.2 Core definitions (typechecked in a scratch file against the repo, 2026-11-19)

```lean
namespace QuiverMutation.ST
variable {n : ℕ} (k : Type) [Field k]

structure Rep (B0 : Mat n) where
  V : Fin n → Type
  [acg : ∀ i, AddCommGroup (V i)]
  [mod : ∀ i, Module k (V i)]
  [fd : ∀ i, FiniteDimensional k (V i)]
  arr : ∀ i j : Fin n, Fin (B0 i j).toNat → V i →ₗ[k] V j
attribute [instance] Rep.acg Rep.mod Rep.fd
variable {k} {B0 : Mat n}

noncomputable def Rep.dimv (X : Rep k B0) : Vec n := fun i => (Module.finrank k (X.V i) : ℤ)

def delta (X Y : Rep k B0) :
    ((i : Fin n) → X.V i →ₗ[k] Y.V i) →ₗ[k]
      ((p : (i : Fin n) × (j : Fin n) × Fin (B0 i j).toNat) → X.V p.1 →ₗ[k] Y.V p.2.1) where
  toFun f p := Y.arr p.1 p.2.1 p.2.2 ∘ₗ f p.1 - f p.2.1 ∘ₗ X.arr p.1 p.2.1 p.2.2
  map_add' f g := by ext p x; simp; abel
  map_smul' c f := by ext p x; simp [smul_sub]

abbrev HomSp (X Y : Rep k B0) := LinearMap.ker (delta X Y)
abbrev ExtSp (X Y : Rep k B0) := _ ⧸ LinearMap.range (delta X Y)
noncomputable def homDim (X Y : Rep k B0) : ℕ := Module.finrank k (HomSp X Y)
noncomputable def extDim1 (X Y : Rep k B0) : ℕ := Module.finrank k (ExtSp X Y)

def IsExc (X : Rep k B0) : Prop := homDim X X = 1 ∧ extDim1 X X = 0

def simpleRep (i : Fin n) : Rep k B0 where
  V j := Fin (if j = i then 1 else 0) → k
  arr _ _ _ := 0

def Rep.pow (X : Rep k B0) (p : ℕ) : Rep k B0 where
  V j := Fin p → X.V j
  arr i j a := LinearMap.pi fun c => X.arr i j a ∘ₗ LinearMap.proj c

structure SES (A B C : Rep k B0) where
  f : HomSp A B
  g : HomSp B C
  inj : ∀ i, Function.Injective ((f : (i : Fin n) → A.V i →ₗ[k] B.V i) i)
  surj : ∀ i, Function.Surjective ((g : (i : Fin n) → B.V i →ₗ[k] C.V i) i)
  exact : ∀ i, Function.Exact ((f : (i : Fin n) → A.V i →ₗ[k] B.V i) i)
    ((g : (i : Fin n) → B.V i →ₗ[k] C.V i) i)

structure SRep (k : Type) [Field k] (B0 : Mat n) where
  X : Rep k B0
  s : ℤ

/-- `dim Ext^r(X[a], Y[b]) = dim Ext^{r-a+b}(X, Y)`. -/
noncomputable def SRep.ext (A B : SRep k B0) (r : ℤ) : ℕ :=
  if r - A.s + B.s = 0 then homDim A.X B.X
  else if r - A.s + B.s = 1 then extDim1 A.X B.X else 0

noncomputable def SRep.cls (A : SRep k B0) : Vec n := ((-1 : ℤ) ^ A.s.natAbs) • A.X.dimv

/-- Rotations of short exact sequences (`X → Y → Z → X[1]`). -/
inductive IsTri : SRep k B0 → SRep k B0 → SRep k B0 → Prop
  | ses {A B C : Rep k B0} (E : SES A B C) (s : ℤ) : IsTri ⟨A, s⟩ ⟨B, s⟩ ⟨C, s⟩
  | rot {X Y Z : SRep k B0} : IsTri X Y Z → IsTri Y Z ⟨X.X, X.s + 1⟩

def IsExcSeq {m : ℕ} (E : Fin m → SRep k B0) : Prop :=
  (∀ a, IsExc (E a).X) ∧ ∀ a b, a < b → homDim (E b).X (E a).X = 0 ∧ extDim1 (E b).X (E a).X = 0

def IsNoncrossing (V : Fin n → SRep k B0) : Prop :=
  (∀ a, (V a).s = 0 ∨ (V a).s = -1) ∧
  (∃ τ : Equiv.Perm (Fin n), IsExcSeq (V ∘ τ)) ∧
  ∀ a b, a ≠ b → (V a).ext (V b) 0 = 0 ∧ (V a).ext (V b) (-1) = 0
end QuiverMutation.ST
```

(Implementers may add fields or helpers. The definitions above are a known-good starting point;
`delta`'s two proof obligations closed as written.)

---

## 5. Milestones

Every milestone must satisfy:
* `cd lean && PATH=~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin:$PATH lake build QuiverMutation.ST.<File>` is
  clean (no errors; no new warnings beyond the repo's usual linter noise);
* no `sorry`;
* `#print axioms` on the milestone's main theorems shows only `propext`, `Classical.choice` and
  `Quot.sound` (add them to a `Tests/STAxioms.lean`, or check by `lake env lean`);
* the module does **not** import `Axioms.Literature`, directly or transitively. Check by grep: every
  `import` in `ST/*.lean` is Mathlib, `QuiverMutation.ST.*`, or one of
  `QuiverMutation.{Basic,Seeds,Roots,Reflections,Coxeter,Kac}`, whose closure is axiom-free.

Each milestone also updates `docs/st-formalization/PROGRESS.md` (create it in M1) with what was done
and any statement changes. Statements below are targets: auxiliary hypotheses may be added if they
are discharged by the final theorem's context, and the final M13 statement is fixed exactly.

### Part I — the "only if" half

**M1. Representations, Hom, Ext¹, Euler form** (`ST/Prelim.lean`, `ST/Rep.lean`; ~0.9–1.4k lines;
[CB lectures §1], [ST §2.1]).
* `Prelim`: copies of the axiom-free lemmas listed in §3, plus Appendix A
  (`reflProd_eq_coxeter_of_gram`, `det_of_isUnitri`, `eq_zero_of_det_mul`).
* `Rep`: the §4.2 definitions; morphisms as elements of `HomSp`, composition (bilinear), identity;
  `Rep.pow`; finite-dimensionality of `HomSp`/`ExtSp`.
* Main theorems:
  ```lean
  theorem euler (hup : UpperLabelled B0) (X Y : Rep k B0) :
      (homDim X Y : ℤ) - extDim1 X Y = bil (companion B0) X.dimv Y.dimv
  theorem dimv_simpleRep (i : Fin n) : (simpleRep (k := k) (B0 := B0) i).dimv = simple i
  theorem homDim_simple (i j : Fin n) : homDim (simpleRep (k := k) (B0 := B0) i) (simpleRep j) = if i = j then 1 else 0
  theorem extDim1_simple (hskew : IsSkew B0) (hup : UpperLabelled B0) (i j : Fin n) :
      extDim1 (simpleRep (k := k) (B0 := B0) i) (simpleRep j) = (B0 i j).toNat
  theorem isExc_simpleRep (hskew) (hup) (i : Fin n) : IsExc (simpleRep (k := k) (B0 := B0) i)
  theorem homDim_pow_left / homDim_pow_right / extDim1_pow_left / extDim1_pow_right  -- `X^p`: multiply by `p`
  ```
* Hint: `euler` is rank–nullity for `delta`. The domain has dimension `Σ_i x_i y_i` and the
  codomain `Σ_{i<j} b_ij x_i y_j`.

**M2. Short exact sequences, long exact sequences, triangles** (`ST/LES.lean`; ~1.2–1.8k lines;
[ST, Appendix A.4]).
* Kernels, cokernels and images as `Rep`s (vertexwise `ker`/quotient), and the induced `SES`.
* The two 6-term exact sequences (covariant `Hom(X, −)`, contravariant `Hom(−, X)`) for an `SES`,
  with explicit maps. Hint: apply `Mathlib/Algebra/Module/SnakeLemma.lean` to the `δ`-complexes.
* The connecting map is "pull back the extension class" (needed in M3). Functoriality of `Ext¹` in
  both variables.
* Main theorems:
  ```lean
  theorem IsTri.ext_left {X Y Z : SRep k B0} (h : IsTri X Y Z) (W : SRep k B0) (r : ℤ) :
      W.ext Y r ≤ W.ext X r + W.ext Z r ∧ W.ext X r ≤ W.ext Z (r - 1) + W.ext Y r ∧
      W.ext Z r ≤ W.ext Y r + W.ext X (r + 1)
  theorem IsTri.ext_right {X Y Z : SRep k B0} (h : IsTri X Y Z) (W : SRep k B0) (r : ℤ) :
      Y.ext W r ≤ X.ext W r + Z.ext W r ∧ X.ext W r ≤ Y.ext W r + Z.ext W (r + 1) ∧
      Z.ext W r ≤ X.ext W (r - 1) + Y.ext W r
  theorem IsTri.cls {X Y Z : SRep k B0} (h : IsTri X Y Z) : Y.cls = X.cls + Z.cls
  theorem SES.dimv (E : SES A B C) : B.dimv = A.dimv + C.dimv
  theorem extDim1_surj_of_ses ...  -- Ext¹ right exact (hereditary), in map form, for M3
  ```
  (Check the index shifts of `ext_left`/`ext_right` against the rotation convention before
  proving; the shape "each term ≤ the sum of its two neighbours in the LES" is what is needed.)

**M3. Extensions, Happel–Ringel, Lemma 4.1, Hom-Ext acyclicity** (`ST/Ext1.lean`; ~1.4–2.0k lines;
[Hub, Prop 4, Cor 5, Cor 6]; [ST, L 4.1]; [BRT1, L 1.3, Thm 1.4]).
* Extension from a cocycle (`E_i = Y_i × X_i`, `E_a = [[Y_a, φ_a], [0, X_a]]`); it splits iff the
  class is 0; pushout and pullback of extensions.
* Universal extensions `0 → Y → U → X^e → 0` (with `e = extDim1 X Y`, connecting map an iso) and
  `0 → Y^e → U → X → 0`.
* Universal (evaluation) maps `X^h → Y` and `X → Y^h` (`h = homDim`).
* Main theorems:
  ```lean
  /-- Happel–Ringel ([HR82, L 4.1]; [Hub, Cor 5]); needs only `End = k`. -/
  theorem mono_or_epi {X Y : Rep k B0} (hX : homDim X X = 1) (hY : homDim Y Y = 1)
      (hYX : extDim1 Y X = 0) (f : HomSp X Y) (hf : f ≠ 0) :
      (∀ i, Function.Injective ((f : (i : Fin n) → X.V i →ₗ[k] Y.V i) i)) ∨
      (∀ i, Function.Surjective ((f : (i : Fin n) → X.V i →ₗ[k] Y.V i) i))
  /-- Riedtmann–Schofield ([Hub, Prop 4, Cor 6] and dual): the universal maps are mono or epi. -/
  theorem univMapIn_mono_or_epi {X Y : Rep k B0} (hX : IsExc X) (hY : IsExc Y)
      (hYX : homDim Y X = 0 ∧ extDim1 Y X = 0) :
      (∀ i, Function.Injective ((univMapIn X Y) i)) ∨ (∀ i, Function.Surjective ((univMapIn X Y) i))
  theorem univMapOut_mono_or_epi ...   -- `X → Y^h`, same hypotheses
  /-- [ST, Lemma 4.1] = [BRT2, Lemma 1.2] (module form). -/
  theorem hom_eq_zero_or_ext_eq_zero {E F : Rep k B0} (hE : IsExc E) (hF : IsExc F)
      (h : homDim F E = 0 ∧ extDim1 F E = 0) : homDim E F = 0 ∨ extDim1 E F = 0
  def homExtArrow {m : ℕ} (E : Fin m → Rep k B0) (a b : Fin m) : Prop :=
    a ≠ b ∧ (homDim (E a) (E b) ≠ 0 ∨ extDim1 (E b) (E a) ≠ 0)
  /-- [ST, Prop 4.4] = [BRT1, Thm 1.4]. -/
  theorem homExt_acyclic {m : ℕ} {E : Fin m → Rep k B0}
      (hE : (∀ a, IsExc (E a)) ∧ ∀ a b, a < b → homDim (E b) (E a) = 0 ∧ extDim1 (E b) (E a) = 0) :
      ∀ a, ¬ Relation.TransGen (homExtArrow E) a a
  ```

**M4. Mutation of exceptional pairs in shifted form** (`ST/Mutation.lean`; ~1.5–2.2k lines; [ST, §4.1,
L 4.3, 4.6, 4.7]; [CB92, L 6, 8]; [HK, §4]; [BRT2, L 3.3]).
* Definitions `lmutD A B` (= `L_A B`: `A` moves right, `B` changes) and `rmutD A B` (= `R_B A`: `B`
  moves left, `A` changes) for shifted objects. Use the four module constructions of §2.4(A), with
  the shift chosen so that the class formula holds. Also triangles: `IsTri (A[−κ]^h) B (lmutD A B)`
  (and the analogue for `rmutD`), as rotations of the defining short exact sequences.
* Main theorems (hypothesis `hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0`):
  ```lean
  theorem lmutD_spec (hskew) (hup) (hp) :
      IsExc (lmutD A B).X ∧ (∀ r, A.ext (lmutD A B) r = 0) ∧
      (lmutD A B).cls = reflMat (cartan B0) A.cls *ᵥ B.cls
  theorem rmutD_spec (hskew) (hup) (hp) :
      IsExc (rmutD A B).X ∧ (∀ r, (rmutD A B).ext B r = 0) ∧
      (rmutD A B).cls = reflMat (cartan B0) B.cls *ᵥ A.cls
  /-- [ST, L 4.6] (form used in L 4.18): passing `X` over `A` then `B`. -/
  theorem ext_lmutD_lmutD (h : IsExcSeq ![X, A, B]) (r : ℤ) :
      (lmutD X A).ext (lmutD X B) r = A.ext B r
  /-- [ST, L 4.7], both halves, for `lmutD` and `rmutD`. -/
  theorem ext_lmutD_left_eq_zero ... ; theorem ext_lmutD_right_eq_zero ...
  /-- Mutating an adjacent pair in an exceptional sequence gives an exceptional sequence. -/
  theorem IsExcSeq.lmut_adj ... ; theorem IsExcSeq.rmut_adj ...
  ```
* Proof sketch: dimension chases on `IsTri` (M2) using `hom_eq_zero_or_ext_eq_zero` and
  `mono_or_epi` (M3). Example, mono case `0 → A^h → M → C → 0` (`C = coker` of the universal map):
  * `Hom(A, −)` gives `Hom(A, C) = 0` and `Ext¹(A, C) ≅ Ext¹(A, M) = 0` (L 4.1).
  * `Hom(−, C)` and `Hom(M, −)` give `End(C) ≅ Hom(M, C) ≅ End(M) = k`, using `Hom(M, A) = 0` and
    `Ext¹(M, A) = 0`.
  * `Ext¹(C, C) ↪ Ext¹(M, C) = 0`, the last because `Ext¹(M, M) ↠ Ext¹(M, C)`.

  The universal-extension and epi cases are the same kind of computation.

**M5. Exceptional sequences, noncrossing families, the conditions** (`ST/Noncrossing.lean`;
~0.7–1.1k lines; [ST, §1.1, §8 "only if"]).
* Shift lemmas (`IsExc`, `IsExcSeq` and `ext` differences are shift-invariant). `cls` is
  sign-coherent and nonzero for exceptional objects.
* Linear extensions: a topological sort of an acyclic relation on `Fin m` gives a permutation (use
  `Mathlib/Order/Extension/Linear.lean` or a direct construction). Stable partition "positives
  first" preserves `IsExcSeq` for noncrossing families.
* Main theorems:
  ```lean
  def baseNC : Fin n → SRep k B0 := fun i => ⟨simpleRep i, 0⟩
  theorem isNoncrossing_baseNC (hskew) (hup) : IsNoncrossing (baseNC (k := k) (B0 := B0))
  theorem IsNoncrossing.gram_unitri (hskew) (hup) {V} (hV : IsNoncrossing V) :
      ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ ((V (τ a)).s = -1 ∧ (V (τ b)).s = 0)) ∧
        IsUnitri ((colMat fun a => (V (τ a)).cls)ᵀ * companion B0 * colMat fun a => (V (τ a)).cls)
  theorem IsNoncrossing.conditions (hskew) (hup) {V} (hV : IsNoncrossing V)
      (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) :
      let v := fun a => (V a).cls
      (∀ a, IsRealRoot (cartan B0) (v a)) ∧
      (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
      (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0)
  ```
  (3) is `reflProd_eq_coxeter_of_gram` (Appendix A) applied to `gram_unitri`.

**M6. Noncrossing mutation (`CanMutate`)** (`ST/CanMutate.lean`; ~2.0–3.0k lines; [ST, L 4.18, L 6.1,
L 6.3]; [RS3, Prop 2.13] in computed form).
* Definitions:
  ```lean
  /-- `J_2` for `V i ∈ S` (resp. `J'_2` for `V i ∈ S[-1]`): the terms the mutated term passes. -/
  noncomputable def passSet (V : Fin n → SRep k B0) (i : Fin n) : Finset (Fin n)
  noncomputable def ncMut (V : Fin n → SRep k B0) (i : Fin n) : Fin n → SRep k B0 :=
    fun j => if j = i then ⟨(V i).X, if (V i).s = 0 then -1 else 0⟩
             else if j ∈ passSet V i then
               (if (V i).s = 0 then lmutD (V i) (V j) else rmutD (V j) (V i))
             else V j
  /-- Class-level mutation: the c-vector mutation rule with `B = Cᵀ B⁰ C`. -/
  def cmut (B0 : Mat n) (i : Fin n) (c : Fin n → Vec n) : Fin n → Vec n := fun j =>
    if j = i then -c i
    else c j + pos ((if Nonneg (c i) then 1 else -1) * (c i ⬝ᵥ (B0 *ᵥ c j))) • c i
  ```
* Main theorems:
  ```lean
  theorem IsNoncrossing.ncMut (hskew) (hup) {V} (hV : IsNoncrossing V) (i : Fin n) :
      IsNoncrossing (ncMut V i)
  theorem IsNoncrossing.cls_ncMut (hskew) (hup) {V} (hV : IsNoncrossing V) (i : Fin n) :
      (fun j => (ncMut V i j).cls) = cmut B0 i (fun j => (V j).cls)
  ```
* Proof structure:
  1. Ordering lemma (`J_1 < i < J_2 < J_3` via `homExt_acyclic` and a topological sort).
  2. Iterated `lmut_adj` / commutations.
  3. Shift.
  4. Case analysis for noncrossing (L 4.6, 4.7, 4.1).
  5. The `ω`-sign computation of §2.4(C).

  Do case 3b (`V i ∈ S[−1]`) directly by mirroring 3a; a duality functor would cost more.
  **Warning:** [ST]'s proof of L 4.18 is terse (§6, risk 2).

**M7. The "only if" half** (`ST/OnlyIf.lean`; ~0.5–0.9k lines; [ST, Thm 7.1/7.2(1), §8]; [RS3,
L 3.27, 3.28]).
  ```lean
  theorem cvec_mutate_eq_cmut {t : Seed n} (hB : t.B = t.Cᵀ * B0 * t.C)
      (hsign : ∀ a, Nonneg (t.cvec a) ∨ Nonpos (t.cvec a)) (i : Fin n) :
      (t.mutate i).cvec = cmut B0 i t.cvec
  theorem exists_noncrossing_of_seed (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
      ∃ V : Fin n → SRep k B0, IsNoncrossing V ∧ (∀ a, IsRealRoot (cartan B0) (V a).cls) ∧
        (seedOf B0 ks).B = (seedOf B0 ks).Cᵀ * B0 * (seedOf B0 ks).C ∧
        ∀ a, (seedOf B0 ks).cvec a = (V a).cls
  theorem speyerThomas_onlyIf {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
      (v : Fin n → Vec n)
      (h : ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) :
      (∀ a, IsRealRoot (cartan B0) (v a)) ∧
      (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
      (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0)
  ```
  (`k := ℚ` inside the proof.) Also state axiom-free `cvec_signCoherent'` and
  `exchange_eq_cT_mul_mul_c'`.

### Part II — the "if" half

**M8. Hurwitz transitivity** (`ST/Hurwitz.lean`; ~1.5–2.5k lines; [IS, §1, Thm 1.4]; alternative
[BDSW 2014]).
* Hurwitz action on families of vectors:
  * `σ_i` (`g = (true, i)`): `(…, s_{β_i} β_{i+1}, β_i, …)`;
  * `σ_i⁻¹` (`g = (false, i)`): `(…, β_{i+1}, s_{β_{i+1}} β_i, …)`;
  * identity if `i + 1 ≥ m`.

  Products of reflections are invariant (`reflMat (s_a b) = s_a (reflMat b) s_a`; copy
  `reflMat_mulVec_conj`).
* Word-level Coxeter theory in the matrix group, enough for IS's proof:
  * simple reflections permute the positive real roots other than `±e_i` (from `Kac.realRoot_sign`);
  * the exchange property for words (the first sign change);
  * a product of distinct simple reflections is not `1`;
  * the "projective roots" `p_i = s_1 ⋯ s_{i−1} e_i` contain every positive root sent negative by
    `c⁻¹`;
  * IS's lexicographic descent on word lengths (use lengths of *chosen words*, not group length).
  ```lean
  def hurwitz (S : Mat n) {m : ℕ} (g : Bool × ℕ) (β : Fin m → Vec n) : Fin m → Vec n
  def hurwitzWord (S : Mat n) {m : ℕ} (w : List (Bool × ℕ)) (β : Fin m → Vec n) : Fin m → Vec n :=
    w.foldl (fun β g => hurwitz S g β) β
  theorem reflProd_hurwitzWord (S) (hS : IsCartanLike S) (w) (β : Fin n → Vec n)
      (hβ : ∀ a, bil S (β a) (β a) = 2) : reflProd S (hurwitzWord S w β) = reflProd S β
  theorem hurwitz_transitive (hskew : IsSkew B0) (hup : UpperLabelled B0) (r : Fin n → Vec n)
      (hr : ∀ a, IsRealRoot (cartan B0) (r a)) (hprod : reflProd (cartan B0) r = coxeter B0) :
      ∃ w : List (Bool × ℕ), ∀ a,
        hurwitzWord (cartan B0) w simple a = r a ∨ hurwitzWord (cartan B0) w simple a = -r a
  ```
* Mind IS's convention (`t_m ⋯ t_1 = C`, `C⁻¹` in §1.3) versus `reflProd` (left to right). This is
  pure combinatorics and independent of M1–M7, so it can be done in parallel.

**M9. Braid lifting and [ST, §8]** (`ST/Braid.lean`; ~0.9–1.4k lines; [CB92, L 9]; [IS, Thm 4.1
(2)⇒(1)]; [HK, Prop 4.6]; [ST, §8 "if"]).
  ```lean
  noncomputable def braidAct {m : ℕ} (g : Bool × ℕ) (E : Fin m → SRep k B0) : Fin m → SRep k B0
    -- σ_i ↦ (…, lmutD (E i) (E (i+1)), E i, …),  σ_i⁻¹ ↦ (…, E (i+1), rmutD (E i) (E (i+1)), …)
  theorem IsExcSeq.braidAct (hskew) (hup) {E : Fin m → SRep k B0} (hE : IsExcSeq E) (g) :
      IsExcSeq (braidAct g E)
  theorem cls_braidWord (hskew) (hup) (hE : IsExcSeq E) (w : List (Bool × ℕ)) (a) :
      ((w.foldl (fun E g => braidAct g E) E) a).cls = hurwitzWord (cartan B0) w (fun b => (E b).cls) a
  theorem exists_noncrossing_of_conditions (hskew : IsSkew B0) (hup : UpperLabelled B0)
      (v : Fin n → Vec n) (h1 : ∀ a, IsRealRoot (cartan B0) (v a))
      (h2 : ∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0)
      (h3 : ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0) :
      ∃ V : Fin n → SRep k B0, IsNoncrossing V ∧ ∀ a, (V a).cls = v a
  ```
  (Shifted mutations make `cls_braidWord` exact, with no `±`. Then reshift each term to `s ∈ {0, −1}`
  by the sign of `v`. Noncrossing follows from `h2` and `hom_eq_zero_or_ext_eq_zero`, as in [ST, §8].)

**M10. Reachability calculus** (`ST/Reach.lean`; ~0.6–1.0k lines).
  ```lean
  def Reachable (B0 : Mat n) (c : Fin n → Vec n) : Prop :=
    ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = c a
  theorem cmut_cmut (B0) (hskew : IsSkew B0) (i) (c) (hsc : Nonneg (c i) ∨ Nonpos (c i))
      (hne : c i ≠ 0) : cmut B0 i (cmut B0 i c) = c
  theorem reachable_cmut_iff (hskew) (hup) {V : Fin n → SRep ℚ B0} (hV : IsNoncrossing V) (i) :
      Reachable B0 (fun a => (ncMut V i a).cls) ↔ Reachable B0 (fun a => (V a).cls)
  def IsSignedSimple (V : Fin n → SRep k B0) : Prop :=
    ∀ a, ∃ j, (V a).cls = simple j ∨ (V a).cls = -simple j
  theorem reachable_of_signedSimple (hskew) (hup) {V} (hV : IsNoncrossing V) (hs : IsSignedSimple V) :
      Reachable B0 (fun a => (V a).cls)          -- mutate the negative vertices, sinks first
  def NCConnected (B0 : Mat n) : Prop :=
    ∀ V : Fin n → SRep ℚ B0, IsNoncrossing V →
      ∃ is : List (Fin n), IsSignedSimple (is.foldl ncMut V)
  theorem speyerThomas_if_of_connected (hskew : IsSkew B0) (hup : UpperLabelled B0)
      (hc : NCConnected B0) (v : Fin n → Vec n)
      (h : (∀ a, IsRealRoot (cartan B0) (v a)) ∧
        (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
        (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
          reflProd (cartan B0) (v ∘ τ) = coxeter B0)) :
      ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a
  ```
* `reachable_cmut_iff` uses the M7 invariant: the c-vector family of a reachable seed is the class
  family of *some* noncrossing family, and `cls_ncMut` holds for that one. Since `cmut` depends only
  on classes, no uniqueness of objects is needed.
* For signed-simple families: noncrossing ⇔ no arrow from a negative vertex to a positive one.
  Mutating at a current sink with positive `c`-vector `e_j` just negates it (`[b_jl]₊ = 0`).

**M11. Research spike — descent lemma (paper, no Lean)** (deliverable:
`docs/st-formalization/descent.md` with a proof or a counterexample).
* Claim: if `V` is noncrossing and not signed-simple, then
  `∃ i, size (ncMut V i) < size V`, where `size V = Σ_a Σ_j |(V a).cls j|`.
* Status: no failures in about 124,000 seed checks of the strict form (ranks 3–7, weights ≤ 6,
  random paths up to depth 60, and exhaustive BFS to depth 7 on 12 quivers; Appendix B). By [ST, Thm 1.4], noncrossing families
  are exactly c-vector families, so the claim is **true iff it holds for all seeds**. Numerics are
  evidence, not proof.
* Observations for the attempt:
  1. Usually exactly one neighbour descends; the exchange graph looks tree-like away from the base.
     Averaging arguments therefore fail: `Σ_i Δ_i ≥ 0` in about 97% of seeds.
  2. The descending index is sometimes only green, sometimes only red. No rule of the form
     "last / first negative / last positive term of the exceptional order" works.
  3. `size V = Σ_a |⟨λ, c_a⟩|` with `λ = (1, …, 1)`, which is the `ℓ¹`-norm of the coordinates of `λ`
     in the g-vector basis (`Gᵀ C = I`). It is symmetric under `λ ↦ −λ`, so the targets are the
     coordinate orthants (signed-simple seeds).
  4. Per-mutation changes:
     * at a positive `V_i`: `J_2^+` terms grow by `e·dim V_i`; `J_2^-` terms change by
       `−h·dim V_i` (mono case) or `h·dim V_i − 2·dim M` (epi case);
     * at a negative `V_i = N[−1]`: positive terms with `Hom(X, N) ≠ 0` change by
       `|dim X − h dim N| − dim X`; earlier negative terms with `Ext¹(M, N) ≠ 0` grow by
       `e·dim N`.

  Possible routes: a torsion-class / brick-labelling argument; Hubery's `μ(M)` normalization; an
  IS-style lexicographic descent.
* If it fails, document the counterexample and go to F1.

**M12. Descent formalized** (only if M11 succeeds; `ST/Descent.lean`; size depends on the proof,
guess 1–2.5k lines).
  ```lean
  noncomputable def size (V : Fin n → SRep k B0) : ℤ := ∑ a, ∑ j, |(V a).cls j|
  theorem ncMut_descent (hskew) (hup) {V : Fin n → SRep k B0} (hV : IsNoncrossing V)
      (hns : ¬ IsSignedSimple V) : ∃ i, size (ncMut V i) < size V
  theorem ncConnected (hskew : IsSkew B0) (hup : UpperLabelled B0) : NCConnected B0
  ```

**F1–F5. Fallback: [ST]'s connectivity route** (only if M11 fails; ~12–22k lines, 6–12 sessions).
* **F1. Wide and perpendicular subcategories inside rep(Q)** ([CB92, L 1–5]; [Hub, §4, Thms 15,
  16]; [GL]). Recommended model: predicates `W : Rep k B0 → Prop` closed under kernels, cokernels
  and extensions, so `Hom`/`Ext¹` are the ambient ones. Define the rank, relative simples, and
  relative projectives/injectives. Prove that the perpendicular category of an exceptional
  (sequence) is wide of rank `n − r` with a projective generator. Hubery's Thm 16 uses the AR
  formula, so an AR translate `τ = D Ext¹(−, Λ)` for reps (via the Nakayama/Coxeter functor) is
  needed. This is the single largest new theory.
* **F2. Support-tilting complex and exact complements** ([Hub, §3: Bongartz completion, Prop 9,
  Lemma 10, Thm 11, Cor 12, Prop 13, Cor 14; §5: Lemma 20, Thm 21 (co-face)]; [ST, L 4.9]).
  Target: [Hub, Thm 19] AP4, i.e. every almost complete face lies in exactly two facets.
* **F3. Flag connectivity** ([Hub, §5]: the rank-1/rank-2 classification, where Kac's argument via
  APR tilts shows exceptional modules are preprojective/preinjective; Thm 22, Cor 23, Prop 24, and
  the `λ(T)` descent). Target: the facet graph of the support-tilting complex is connected.
* **F4. `μ_rev` and [BRT2, Thm 6.9]** (forward direction for `m = 1`, shifted by `[1]` to [ST]'s
  `S ∪ S[−1]`): silting exceptional sequences and Hom≤0-configurations ([BRT2, §§2, 4, 6:
  Lemmas 2.1, 2.3, 4.1–4.4, Thm 4.6, Lemmas 6.1–6.6, Prop 6.8]), braid relations
  ([BRT2, L 3.3(d)], via rank-3 perpendicular categories, hence F1), [ST, L 4.8, L 4.12].
* **F5. [ST, P 4.13, C 6.2]**: `μ_rev` maps the `ncMut` graph injectively into the facet graph,
  edges to edges. Both graphs are `n`-regular (M6; F2), so the image is a union of components, and
  F3 makes it everything. Conclude `ncConnected`.

**M13. Final theorem** (`ST/Main.lean`; ~150–300 lines).
  ```lean
  namespace QuiverMutation
  theorem speyerThomas' {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
      (v : Fin n → Vec n) :
      (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) ↔
      ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
       (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
       (∃ τ : Equiv.Perm (Fin n),
          (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
          reflProd (cartan B0) (v ∘ τ) = coxeter B0)) :=
    ⟨ST.speyerThomas_onlyIf B0 hskew hup v,
     ST.speyerThomas_if_of_connected hskew hup (ST.ncConnected hskew hup) v⟩
  end QuiverMutation
  ```
* Acceptance:
  * `#print axioms QuiverMutation.speyerThomas'` shows the three standard axioms only;
  * `ST/Main.lean` does not import `Axioms.Literature`;
  * a test that `speyerThomas'` and `speyerThomas` have definitionally equal types:
    `example : type_of% speyerThomas' = type_of% speyerThomas := rfl` in a test file that imports
    both.
* Then, with the user's approval: replace the axiom (e.g. `Literature.lean` imports `ST.Main`, and
  `speyerThomas` becomes `theorem speyerThomas … := speyerThomas' …`), and update `AXIOMS.md`.

Dependency order: M1 → M2 → M3 → M4 → M5 → M6 → M7; M8 is independent (after M1's `Prelim`) and can
interleave; M9 needs M4, M5, M8; M10 needs M7, M9; M11 is independent (paper); M12 needs M6, M10,
M11; F1–F5 need M3–M6; M13 needs M7, M10, and M12 or F5.

**Next session: M1.** Schedule the M11 paper spike early (for example second): its outcome decides
whether the project is about 15k or about 30k lines. A purely mathematical session can run it.

---

## 6. Risks and size

**Size.**

| block | lines |
|---|---|
| Part I (M1–M7) | 8–12k |
| M8–M10 | 3–5k |
| M11 | paper only |
| M12 | 1–2.5k |
| M13 | 0.2k |
| **descent route total** | **≈ 13–20k** (≈ 11–15 sessions) |
| fallback F1–F5 instead of M12 | +12–22k |
| **fallback total** | **≈ 25–40k** (≈ 18–27 sessions) |

For scale, the repo today has about 43k lines of Lean.

**Top risks.**
1. **Connectivity ([ST, Cor 6.2]).** The descent lemma may be false or have no proof within reach.
   The fallback is genuinely large: Hubery's Thm 19 needs perpendicular categories as module
   categories of smaller hereditary algebras, Bongartz complements, the AR formula, APR tilts and the
   rank-2 classification. BRT2 Thm 6.9 needs silting theory and braid relations, whose proof again
   goes through rank-3 perpendicular categories. Mitigations: run M11 early (it is independent of the
   Lean work), and deliver the "only if" half as a standalone payoff (§4.1(8)).
2. **[ST]'s Lemma 4.18 and its supporting lemmas are sketchy.**
   * "The case `V_i ∈ S[−1]` is similar".
   * In the ordering argument, "`A_1 ∈ J_2^-`" should read `A_m ∈ J_2^-`.
   * The passing of `V_i` over elements with no `Ext` is left implicit.
   * "`V'_j` admits morphisms from `V_j` and to `V_i`, so lies in `S ∪ S[−1]`" presupposes `V'_j`
     indecomposable.
   * Lemmas 4.5/4.6 are justified by a one-line appeal to an equivalence of triangulated
     subcategories (Bondal, Gorodentsev–Kuleshov).

   We replace these by explicit dimension chases (M4, M6). Expect the M6 case analysis (3a and 3b
   cases × positive/negative partner × mono/epi) to be the bulkiest proof of Part I. Budget two
   sessions if needed (M6a ordering + iterated passing; M6b noncrossing + classes).
3. **Engineering of the concrete model.**
   * Representations whose fields are types; `finrank` bookkeeping across quotients and subspaces.
   * Choosing bases for universal maps and extensions (noncomputable).
   * The connecting map of the LES identified with pullback of extension classes (M2/M3 interface).
   * IS's Hurwitz proof is intricate (orbit-minimality, Lemma 1.5); its word-level adaptation in the
     matrix group is untested.

   Mitigation: keep all downstream use dimension-only (`IsTri.ext_*`), so the delicate map-level
   facts are confined to M2–M3 (`mono_or_epi`, univ-map lemmas).

**Other places where published proofs lean on further literature or are imprecise.**
* [ST, Thm 6.4]: the root condition is not argued; we track roots.
* [ST, §8 only if]: relies on [CB92]/[Ri94] transitivity; we replace it by the Gram lemma.
* [ST, Thm 7.1]: "part of the main result of [RS3]" is RS3 Thms 3.25/3.26 (arXiv numbering).
* [IS, Thm 4.1]: stated for algebraically closed `K`, simply laced, and "`dim E_i = β_i`" for real
  roots (should be up to sign). We use only Thm 1.4 plus lifting, valid over any field.
* [BRT2, L 1.2] and [BRT1, L 1.1]: proved via rank-2 perpendicular categories; we use the
  Happel–Ringel proof (§2.5(a)).
* [Hub, Thm 19] states "abstract simplicial polytope"; [ST, Thm 4.10](1),(2) paraphrase AP4 and flag
  connectivity.
* [ST, App. A.2] cites [Hap, I.5.2] (not on hand). Our model avoids complexes entirely.

**Possible further simplifications.**
* (i) If M11 succeeds, all of Hubery/BRT2 disappears.
* (ii) Case 3b of `ncMut` might be derived from 3a by the duality `D(−)[1]` on reps of `Q^op`. Only
  worth it if the 3a proof is very long.
* (iii) M8 could follow Baumeister–Dyer–Stump–Wegener instead of IS if IS's orbit argument proves
  awkward.
* (iv) The Hurwitz action plus the Gram lemma give the converse of `igusaSchiffler_nondeg` for
  free, which may simplify parts of `SeedOrder.lean` later (not needed here).

---

## Appendix A. Gram lemma (proved; imports only axiom-free modules)

Compiled 2026-11-19 with `lake env lean` against the repo. `#print axioms` gives
`[propext, Classical.choice, Quot.sound]`. Paste into `ST/Prelim.lean` (M1).

```lean
import QuiverMutation.Coxeter
import QuiverMutation.Kac

namespace QuiverMutation.ST
open Matrix
variable {n : ℕ}

def colMat (w : Fin n → Vec n) : Mat n := Matrix.of fun i a => w a i

lemma colMat_mulVec_simple (w : Fin n → Vec n) (a : Fin n) : colMat w *ᵥ simple a = w a := by
  ext i; simp [colMat, simple, mulVec, dotProduct, Pi.single_apply]

lemma bil_mulVec_mulVec (S P : Mat n) (x y : Vec n) :
    bil S (P *ᵥ x) (P *ᵥ y) = bil (Pᵀ * S * P) x y := by
  simp only [bil]
  conv_rhs => rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma reflMat_mul_transport (S P : Mat n) (x : Vec n) :
    reflMat S (P *ᵥ x) * P = P * reflMat (Pᵀ * S * P) x := by
  ext i j
  have e1 : (reflMat S (P *ᵥ x) * P) *ᵥ simple j = P *ᵥ simple j - bil S (P *ᵥ x) (P *ᵥ simple j) • (P *ᵥ x) := by
    rw [← mulVec_mulVec, reflMat_mulVec]
  have e2 : (P * reflMat (Pᵀ * S * P) x) *ᵥ simple j = P *ᵥ simple j - bil (Pᵀ * S * P) x (simple j) • (P *ᵥ x) := by
    rw [← mulVec_mulVec, reflMat_mulVec, mulVec_sub, mulVec_smul]
  have hcol : ∀ M : Mat n, (M *ᵥ simple j) i = M i j := fun M => by
    simp [mulVec, dotProduct, simple, Pi.single_apply]
  rw [← hcol (reflMat S (P *ᵥ x) * P), ← hcol (P * reflMat (Pᵀ * S * P) x), e1, e2,
    bil_mulVec_mulVec]

lemma list_prod_mul_comm {P : Mat n} {f g : Fin n → Mat n} (h : ∀ a, f a * P = P * g a)
    (l : List (Fin n)) : (l.map f).prod * P = P * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma reflProd_mul_colMat (S : Mat n) (v : Fin n → Vec n) :
    reflProd S v * colMat v = colMat v * reflProd ((colMat v)ᵀ * S * colMat v) simple := by
  unfold reflProd
  apply list_prod_mul_comm
  intro a
  have := reflMat_mul_transport S (colMat v) (simple a)
  rwa [colMat_mulVec_simple] at this

lemma det_of_isUnitri {W : Mat n} (hW : IsUnitri W) : W.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j (h : j < i) => hW.lower i j h)]
  simp [hW.diag]

lemma eq_zero_of_det_mul {A Y : Mat n} (hA : A.det ≠ 0) (h : A * Y = 0) : Y = 0 := by
  have h2 : (A.det • (1 : Mat n)) * Y = 0 := by
    rw [← Matrix.adjugate_mul, Matrix.mul_assoc, h, Matrix.mul_zero]
  rw [Matrix.smul_mul, Matrix.one_mul] at h2
  exact (smul_eq_zero.mp h2).resolve_left hA

/-- **Gram ⇒ Coxeter factorization.** If the Euler Gram matrix `(χ₀(v_a, v_b))_{a,b}` is upper
unitriangular, then `s_{v_1} ⋯ s_{v_n} = s_1 ⋯ s_n`. -/
theorem reflProd_eq_coxeter_of_gram {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) (hW : IsUnitri ((colMat v)ᵀ * companion B0 * colMat v)) :
    reflProd (cartan B0) v = coxeter B0 := by
  set U := companion B0
  set V := colMat v
  set W := Vᵀ * U * V with hWdef
  have hS : cartan B0 = U + Uᵀ := cartan_eq_companion_add hskew hup
  have hG : Vᵀ * cartan B0 * V = W + Wᵀ := by
    rw [hS, hWdef, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hWc : W * reflProd (W + Wᵀ) simple = -Wᵀ := mul_reflProd_simple hW
  have hRV : reflProd (cartan B0) v * V = V * reflProd (Vᵀ * cartan B0 * V) simple :=
    reflProd_mul_colMat _ v
  have hUc : U * coxeter B0 = -Uᵀ := companion_mul_coxeter hskew hup
  have key : Vᵀ * U * (reflProd (cartan B0) v - coxeter B0) * V = 0 := by
    have h1 : Vᵀ * U * reflProd (cartan B0) v * V = -Wᵀ := by
      rw [Matrix.mul_assoc, hRV, hG, ← Matrix.mul_assoc, hWc]
    have h2 : Vᵀ * U * coxeter B0 * V = -Wᵀ := by
      rw [Matrix.mul_assoc Vᵀ, hUc, hWdef, transpose_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2, sub_self]
  have hdetW : W.det = 1 := det_of_isUnitri hW
  have hdetU : U.det = 1 := det_of_isUnitri (companion_isUnitri B0)
  have hdetV : V.det ≠ 0 := by
    intro h0; rw [hWdef, det_mul, det_mul, h0, mul_zero] at hdetW; exact zero_ne_one hdetW
  have hA : (Vᵀ * U).det ≠ 0 := by rw [det_mul, det_transpose, hdetU, mul_one]; exact hdetV
  have hY : (reflProd (cartan B0) v - coxeter B0) * V = 0 :=
    eq_zero_of_det_mul hA (by rw [← Matrix.mul_assoc]; exact key)
  have hY' : Vᵀ * (reflProd (cartan B0) v - coxeter B0)ᵀ = 0 := by
    rw [← transpose_mul, hY, transpose_zero]
  have := eq_zero_of_det_mul (by rwa [det_transpose]) hY'
  rw [transpose_eq_zero, sub_eq_zero] at this
  exact this

end QuiverMutation.ST
```

## Appendix B. Descent-lemma numerics (for M11)

Seed-level check (`python3 -I`, pure Python). By [ST], the noncrossing families are exactly the
c-vector families of seeds, and `size` is the sum of `|C_ij|`.

```python
import random
def pos(x): return max(x, 0)
def mutate(B, C, k):
    n = len(B)
    B2 = [[(-B[i][j] if (i == k or j == k) else B[i][j] + pos(B[i][k])*pos(B[k][j]) - pos(-B[i][k])*pos(-B[k][j])) for j in range(n)] for i in range(n)]
    C2 = [[(-C[i][j] if j == k else C[i][j] + pos(C[i][k])*pos(B[k][j]) - pos(-C[i][k])*pos(-B[k][j])) for j in range(n)] for i in range(n)]
    return B2, C2
def size(C): return sum(abs(x) for r in C for x in r)
random.seed(21); bad = tot = 0
for trial in range(4000):
    n = random.randint(3, 7)
    B = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            b = random.choice([0, 0, 1, 1, 2, 3, 5]); B[i][j] = b; B[j][i] = -b
    C = [[int(i == j) for j in range(n)] for i in range(n)]
    last = None
    for step in range(random.randint(1, 40)):
        k = random.choice([x for x in range(n) if x != last]); last = k
        B, C = mutate(B, C, k)
        if size(C) > 3000: break
        if size(C) == n: continue            # signed permutation = signed-simple family
        tot += 1
        if min(size(mutate(B, C, j)[1]) for j in range(n)) >= size(C): bad += 1
print(tot, bad)   # observed: 29261 0
```

Runs so far, all with 0 failures:

| run | seeds |
|---|---|
| seeds 1–5, rank 3–5, weights ≤ 3, depth ≤ 12, lexicographic (size, #negative columns) variant | ≈ 84k seed checks (with repetition) |
| seed 7, rank ≤ 6, weights ≤ 4, depth ≤ 25 | 19,838 |
| seed 8, rank ≤ 4, weights ≤ 5, depth ≤ 40 | 21,917 |
| seed 21, rank ≤ 7, weights ≤ 5, depth ≤ 40 | 29,261 |
| seed 22, rank 3, weights 1–6, depth ≤ 60 | 21,338 |
| BFS depth 7 on 12 random quivers, rank 3–5 | 32,077 seeds, exhaustive |

The signed-permutation cases were also checked with the lexicographic measure (size, number of
negative columns), with no failures.
