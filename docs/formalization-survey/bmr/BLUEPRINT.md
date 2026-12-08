# BMR blueprint: full subquivers of mutation-acyclic quivers are mutation-acyclic

Agent BMR, 2026-12-07. Journal: `docs/formalization-survey/agents/BMR.md`. Lean target directory:
`lean/QuiverMutation/BMR/`. Source: `docs/papers/bmr-math0412077/` (arXiv LaTeX `main.tex`, `paper.pdf`, and
the published version `cmh-published.pdf`).

## 0. The theorem and its source

**Theorem (Buan–Marsh–Reiten).** *Let Q be a quiver that can be obtained by repeated mutation from an acyclic
quiver. Then every full subquiver of Q has the same property.*

* A. B. Buan, R. J. Marsh, I. Reiten, *Cluster mutation via quiver representations*, Comment. Math. Helv. 83
  (2008), 143–177. This is **Corollary 5.3** of the published version. The paper says it is "a direct
  consequence of Theorem 2.13 and Corollary 5.2" and credits A. Seven for the observation.
  * Theorem 2.13: if Γ is cluster-tilted, so is Γ/ΓeΓ for an idempotent e.
  * Corollary 5.2: Q is mutation equivalent to an acyclic quiver Q₀ iff Q is the quiver of a cluster-tilted
    algebra of type Q₀.
* The arXiv version (math/0412077v2) has Theorem 2.13 and Theorem 5.1. It does not state the corollary
  separately.
* The proof in [BMR] uses cluster categories (Iyama–Yoshino-type reduction, Verdier localization, Happel's
  equivalences). None of this exists in our library.

**Lean statement** (all objects from `Basic.lean`):

```lean
theorem buanMarshReiten {n m : ℕ} (B : Mat n) (hskew : IsSkew B) (hB : MutationAcyclic B)
    (e : Fin m ↪ Fin n) : MutationAcyclic (B.submatrix e e)
```

`B.submatrix e e` is the full subquiver on the vertex set `range e`, relabelled by `Fin m`.

## 1. Route: relative descent on noncrossing families

### 1.1 The idea

* Fix an acyclic B₀ and a seed t of its cluster pattern. Let I be a vertex set.
* Mutating t at vertices of I mutates the restriction t.B|_I at the same vertices (§3). So it suffices to show
  that some sequence of mutations **at vertices of I** reaches a seed t′ with t′.B|_I acyclic.
* By Speyer–Thomas (ST, already in Lean) the c-vectors of t are the classes of a *noncrossing family* V of
  exceptional modules and shifted modules. Mutation of seeds is noncrossing mutation `ncMut` of families.
* The library proves ST's "if" direction with a **descent lemma** (`ST/Descent.lean`). If V is not
  signed-simple, mutating at a suitable term (a *descent index*) makes every class weakly smaller and one
  strictly smaller.
* **Observation.** The descent argument localizes to I. Pick the descent index among the terms of I that
  occur in a *Hom-pair with another term of I*, minimizing total dimension there. Mutating at it makes every
  class *of a term in I* weakly smaller and one strictly smaller.
  * The terms outside I may grow, but we never look at them.
  * So mutations at vertices of I reach a seed t′ with **no Hom-pair inside I**.
* **End state.** At such a t′, all Hom-spaces between distinct I-terms vanish. Then the Nakanishi–Zelevinsky
  formula `B = Cᵀ B₀ C` gives t′.B|_I explicitly, with entries `±dim Ext¹`. The order "negative terms by
  exceptional position, then positive terms by exceptional position" makes it upper labelled. So t′.B|_I is
  acyclic.

### 1.2 Why not the wide-subcategory route

The route suggested in the task was this. Restrict to I. Express the c-vectors `c_k` (k ∈ I) in the basis of
simple objects `Y_b` of a wide subcategory W ≃ rep Q′. Apply ST's "if" for Q′ to get a seed of Q′ with those
c-vectors. Then read t.B|_I off by NZ for Q′.

* Conditions (2) and (3) of ST for Q′ are fine:
  * (2) because the forms restrict;
  * (3) because any exceptional basis of a lattice with a unimodular Euler form has the same Coxeter product
    `−χ⁻¹χᵀ` (`coxeter_conj_of_gram`).
* **The obstacle is condition (1).** One must show that the coordinates of `c_k` in the basis `[Y_b]` are real
  roots of Q′, i.e. lie in `W(Q′)·{e_b}`.
  * This needs either Dyer's theorem for arbitrary reflection subgroups (the library has only `W′ = W`,
    `Axioms/Dyer.lean`), or the equivalence `Z^⊥ ≃ rep Q′`. The library deliberately avoided the latter
    (`Wide/` uses the simple-system route; there is no functor `rep Q′ → rep Q`).
  * Either would cost thousands of lines.
* The relative descent needs neither. It uses only results already in `ST/` and `NZ`.

## 2. Notation and library facts used

* `B₀ : Mat n` skew and upper labelled (`b⁰_ij ≥ 0` for `i < j`). The base field is `k = ℚ`.
* `χ(x,y) = bil (companion B₀) x y`, and `euler`: `homDim X Y − extDim1 X Y = χ(dim X, dim Y)`.
* A family `V : Fin n → SRep ℚ B₀` (shifted representations `(X, s)`), with class `[V a] = (−1)^s dim X`.
* `IsNoncrossing V` (`ST/Rep.lean`) means:
  * every shift is `0` (*positive term*) or `−1` (*negative term*);
  * some order τ makes `V ∘ τ` an exceptional sequence: `IsExcSeq`, i.e. each term is exceptional, and
    `hom(X_{τq}, X_{τp}) = ext(X_{τq}, X_{τp}) = 0` for positions `p < q`;
  * for distinct terms (unwinding `SRep.ext`, descent.md §2):
    * (NC1) `hom(X, X′) = 0` for two positive terms;
    * (NC2) `hom(N, N′) = 0` for two negative terms;
    * (NC3) `hom(N, X) = ext(N, X) = 0` for N negative and X positive.
* **Hom-pair** `IsHomPair V a b`: `V a = (X, 0)`, `V b = (N, −1)`, `hom(X, N) ≠ 0` (`ST/Descent.lean`).

Facts (all proved in the library, standard axioms only):

| | statement | Lean |
|---|---|---|
| F1 | every seed `seedOf B₀ ks` has a noncrossing family V over ℚ with real-root classes, `cvec a = [V a]`, and `B = Cᵀ B₀ C` | `ST.exists_noncrossing_of_seed` |
| F2 | these properties pass from `(t, V)` to `(t.mutate i, ncMut V i)` | `ST.IsNoncrossing.seed_mutate` |
| F3 | `bil B₀ [A] [B] = (−1)^{s_A+s_B} ((hom(Y,X) − ext(Y,X)) − (hom(X,Y) − ext(X,Y)))` for `A = (X, s_A)`, `B = (Y, s_B)` | `ST.bil_skew_cls` |
| F4 | `(Cᵀ B₀ C)_ab = c_a ⬝ᵥ (B₀ *ᵥ c_b)` | `ST.transpose_mul_mul_apply_eq_dotProduct` |
| F5 | `ncMut` table: `ncMut V c c` has the other shift (class `−[V c]`); terms off `passSet V c ∪ {c}` are unchanged; for `j ∈ passSet V c` the new class is `[V j] + h [V c]` with `h = dim (V c).ext (V j) 1 ≠ 0` (positive c) or the symmetric form (negative c) | `ncMut_self`, `ncMut_of_not_mem`, `IsNoncrossing.cls_ncMut_self`, `cls_ncMut_of_ne_pos/neg` |
| F6 | `passSet` table: same-sign membership iff a certain Ext¹ ≠ 0; opposite-sign membership iff the corresponding Hom-pair | `mem_passSet_pos_pos`, `mem_passSet_pos_neg`, `mem_passSet_neg_neg`, `mem_passSet_neg_pos` |
| F7 | Happel–Ringel: a nonzero map between exceptional modules with `ext(B, A) = 0` is vertexwise mono or epi | `mono_or_epi` |
| F8 | right exactness of Ext¹: `ext(X, Y) ≤ ext(N, Y)` for `X ↪ N`, and `ext(M, N) ≤ ext(M, X)` for `X ↠ N` | `extDim1_le_of_injective`, `extDim1_le_of_surjective` |
| F9 | distinct terms have distinct dimension vectors; `[V j] + h[V c] ≠ ±[V j]` for `h ≠ 0` | `IsNoncrossing.dimv_ne`, `add_smul_ne_self`, `add_smul_ne_neg` |
| F10 | the "no local minimum" lemma for real roots (descent.md Lemma 4) | `no_local_min` |
| F11 | `lmutD` / `rmutD` produce exceptional modules with the stated vanishing | `lmutD_mod`, `rmutD_mod`, `pair_of_ext_ne_zero` |
| F12 | sorting by an injective key | `exists_perm_lt_iff_of_injective` |

## 3. Step 1: reductions

**Lemma 1.1 (restriction commutes with mutation inside I).** Let `e : Fin m ↪ Fin n` and `M : Mat n`.
* For `a : Fin m`: `(mutate (e a) M).submatrix e e = mutate a (M.submatrix e e)`.
* For `ls : List (Fin m)`: `(mutateSeq (ls.map e) M).submatrix e e = mutateSeq ls (M.submatrix e e)`.

*Proof.* Entrywise. For `i, j : Fin m`, injectivity gives `e i = e a ↔ i = a`, so both sides take the same
branch of `mutate`, and the correction term involves only the entries at `(e i, e a)` and `(e a, e j)`. The
list version follows by induction on `ls`, generalizing M. ∎

**Lemma 1.2 (normal form).** If `IsSkew B` and `MutationAcyclic B`, then there are
* an upper labelled skew `B₀`,
* a permutation σ, and
* a list `ks`

such that `relabel σ B = (seedOf B₀ ks).B`.

*Proof.*
* By definition there are `ks₀` and σ with `B₀ := relabel σ (mutateSeq ks₀ B)` upper labelled. `B₀` is skew
  because mutation (`mutateSeq_isSkew`) and relabelling preserve skewness.
* Let `ks₁ = ks₀.map σ.symm`, so that `ks₀ = ks₁.map σ`. By `relabel_mutateSeq`,
  `B₀ = mutateSeq ks₁ (relabel σ B)`.
* By `mutateSeq_reverse`, `relabel σ B = mutateSeq ks₁.reverse B₀ = (seedOf B₀ ks₁.reverse).B`
  (`seedOf_B`). ∎

**Lemma 1.3.** `B.submatrix e e = (relabel σ B).submatrix f f` for the embedding `f = e.trans σ.symm`. This holds
because `(relabel σ B) (σ⁻¹ e i) (σ⁻¹ e j) = B (e i) (e j)`. ∎

So the theorem follows from:

**Theorem 1.4 (seed form).** Let `B₀` be skew and upper labelled, `ks` a list, and `f : Fin m ↪ Fin n`. Then
there is `ls : List (Fin m)` with `IsAcyclic (mutateSeq ls ((seedOf B₀ ks).B.submatrix f f))`.

By Lemma 1.1 and `seedOf_append`, Theorem 1.4 is equivalent to finding `ls` such that, for
`t′ = seedOf B₀ (ks ++ ls.map f)`, the restriction `t′.B.submatrix f f` is acyclic. Write `I = range f ⊆ Fin n`.

## 4. Step 2: relative descent

Throughout, V is noncrossing with real-root classes (as supplied by F1/F2), and `I ⊆ Fin n` (a `Finset`, or a
predicate given by `range f`).

**Definitions.**
* `H_I(V) = { c ∈ I : ∃ d ∈ I, IsHomPair V c d ∨ IsHomPair V d c }`: the terms of I occurring in a Hom-pair
  inside I.
* A **relative descent index** is a `c ∈ H_I(V)` with `totDim (V c).X ≤ totDim (V d).X` for all `d ∈ H_I(V)`.
  It exists whenever `H_I(V) ≠ ∅` (`Finset.exists_min_image`).
* `size_I(V) = Σ_{a∈I} Σ_i |[V a]_i| ∈ ℕ`.

Two closure facts are used repeatedly:
* (a) if `IsHomPair V c d` with `c, d ∈ I`, then both `c, d ∈ H_I(V)`;
* (b) a positive `c ∈ H_I` is the left end of a Hom-pair `(c, b)` with `b ∈ I`, and a negative `c ∈ H_I` is the
  right end of a Hom-pair `(a, c)` with `a ∈ I`. Signs rule out the other orientation.

**Lemma R2 (relative Lemma 2).** Let c be a relative descent index and `j ∈ passSet V c`, j arbitrary (not
necessarily in I). Then `(V j).s ≠ (V c).s`.

*Proof.* This is descent.md Lemma 2, with the partner taken inside I.

Case `V c = (X, 0)`. Suppose `V j = (Y, 0)`. By F6, `ext(X, Y) ≠ 0`.
* By (b) there is a Hom-pair `(c, b)` with `b ∈ I`, `V b = (N, −1)`. Choose `0 ≠ φ : X → N`.
* F7 applies, since `ext(N, X) = 0` by (NC3).
* If φ is mono: by F8, `ext(X, Y) ≤ ext(N, Y)`. But `ext(N, Y) = 0` by (NC3), since N is negative and Y
  positive. Contradiction.
* If φ is epi: `dim N ≤ dim X`, and `dim N ≠ dim X` by F9, so `totDim N < totDim X`. But `b ∈ H_I` by (a),
  contradicting minimality of c.

Case `V c = (N, −1)`, `V j = (M, −1)`, so `ext(M, N) ≠ 0`.
* By (b) there is a Hom-pair `(a, c)` with `a ∈ I`. Choose `0 ≠ ψ : X → N`.
* If ψ is mono: `totDim X < totDim N` with `a ∈ H_I`. Contradiction.
* If ψ is epi: by F8, `ext(M, N) ≤ ext(M, X) = 0` by (NC3). Contradiction. ∎

**Lemma R5 (relative Lemma 5).** Let c be a relative descent index and `j ∈ passSet V c ∩ I` with the opposite
sign. Then `|[ncMut V c j]_i| ≤ |[V j]_i|` for every coordinate i.

*Proof.* This is descent.md Lemma 5 verbatim (`natAbs_cls_ncMut_le_pos/neg`). The only use of minimality is at
step 1: "an epi `X ↠ N` (resp. a mono `X ↪ N`) would make the partner a smaller element of H". Here the partner
is j, and `j ∈ H_I` by (a), because `c, j ∈ I` and `(c, j)` (resp. `(j, c)`) is a Hom-pair (F6). Every other
step uses only global facts: F5, F7, F10, F11, `euler`, real-root classes. ∎

**Theorem R1 (relative descent).** If `H_I(V) ≠ ∅` and c is a relative descent index, then:
1. `|[ncMut V c j]_i| ≤ |[V j]_i|` for all `j ∈ I` and all i;
2. there is `j ∈ I ∩ passSet V c`, and for every such j, `Σ_i |[ncMut V c j]_i| < Σ_i |[V j]_i|`.

Hence `size_I(ncMut V c) < size_I(V)`, and `c ∈ I`.

*Proof.*
1. Take `j ∈ I`.
   * If `j = c`, the class is negated (F5).
   * If `j ∉ passSet V c ∪ {c}`, it is unchanged (F5).
   * Otherwise j has the opposite sign by R2, and R5 applies.
2. Existence: c has a Hom-pair partner `d ∈ I` by (b), and `d ∈ passSet V c` by F6.
   * Strictness: the new class is `[V j] + h[V c]` with `h ≠ 0` (F5). This is `≠ ±[V j]` by F9.
   * Both classes are sign-coherent. Then `sum_natAbs_lt` (from 1) gives the strict inequality.
3. Summing over I gives `size_I(ncMut V c) < size_I(V)`. ∎

**Corollary R6 (reaching the end state).** Let t be a seed realized by V, meaning:
* V is noncrossing with real-root classes;
* `t.B = t.Cᵀ B₀ t.C`;
* `t.cvec = cls ∘ V`;
* `t.B` is skew.

Then there are `ls : List (Fin m)` and a family V′ realizing `t′ := (ls.map f).foldl Seed.mutate t` with
`H_I(V′) = ∅`.

*Proof.* Strong induction on `size_I(V)`.
* If `H_I(V) = ∅`, take `ls = []`.
* Otherwise take a relative descent index `c = f a`. By F2, `ncMut V c` realizes `t.mutate c`. Skewness is
  `mutate_isSkew`.
* By R1, `size_I` drops. Apply the induction hypothesis and prepend `a`. ∎

## 5. Step 3: the end state is acyclic

**Proposition A.** Let `t` be realized by V (as in R6) and `I = range f`, with `H_I(V) = ∅`. Then
`IsAcyclic (t.B.submatrix f f)`.

*Proof.* Let τ be an exceptional order of V (from `IsNoncrossing`). Write `X_a = (V a).X`,
`ε_a = (−1)^{s_a}`, and `p(a) = τ⁻¹(a)` (the position of a).

1. **All Homs inside I vanish.** For distinct `a, b ∈ I`, `hom(X_a, X_b) = 0`:
   * same sign: (NC1)/(NC2);
   * a negative, b positive: (NC3);
   * a positive, b negative: otherwise `(a, b)` would be a Hom-pair inside I, contradicting `H_I = ∅`.
2. **Entries.** By F4 and F3, for distinct `a, b ∈ I`:
   `t.B a b = ε_a ε_b ((hom(X_b,X_a) − ext(X_b,X_a)) − (hom(X_a,X_b) − ext(X_a,X_b)))
            = ε_a ε_b (ext(X_a, X_b) − ext(X_b, X_a))`.
3. **Key.** Define `ρ(a) = (if s_a = 0 then n else 0) + p(a) ∈ ℕ` for `a ∈ I`.
   * ρ is injective, because `p(a) < n`.
   * Claim: `ρ(a) < ρ(b)` implies `t.B a b ≥ 0`. Since `p(a) < n`, `ρ(a) < ρ(b)` gives one of two cases:
   * a negative, b positive. Then `ε_a ε_b = −1`, and `ext(X_a, X_b) = ext(N, X) = 0` by (NC3). So
     `t.B a b = ext(X_b, X_a) ≥ 0`.
   * Same sign and `p(a) < p(b)`. Then `ε_a ε_b = 1`, and the exceptional order gives
     `ext(X_b, X_a) = 0`. So `t.B a b = ext(X_a, X_b) ≥ 0`.
4. **Sort.** Sort `Fin m` by the injective key `ρ ∘ f` (F12): there is π with `ρ(f(π a)) < ρ(f(π b)) ↔ a < b`.
   Then `relabel π (t.B.submatrix f f)` is upper labelled. ∎

(Diagonal entries are never needed: `UpperLabelled` only constrains `a < b`.)

## 6. Step 4: assembly

1. By Lemma 1.2: `relabel σ B = (seedOf B₀ ks).B` with `B₀` skew and upper labelled.
2. By Lemma 1.3: `B.submatrix e e = (seedOf B₀ ks).B.submatrix f f`.
3. F1 gives V realizing `t = seedOf B₀ ks`. R6 gives `ls` and V′ realizing
   `t′ = seedOf B₀ (ks ++ ls.map f)` with `H_I(V′) = ∅`. Here `seedOf_append` is the
   `List.foldl_append` identity.
4. Proposition A: `t′.B.submatrix f f` is acyclic.
5. Lemma 1.1: `t′.B.submatrix f f = mutateSeq ls (t.B.submatrix f f)`.
6. Hence `MutationAcyclic (B.submatrix e e)` with witness `ls`, directly by the definition. ∎

**Dependencies.**
* Used: Speyer–Thomas "only if" (F1, F2: the noncrossing family of a seed, M7), the NZ formula, the
  Happel–Ringel lemma, right exactness of Ext¹, the mutation specifications of `lmutD` / `rmutD`, and the chain
  lemma.
* Not used: ST's "if" direction, Hurwitz transitivity, wide subcategories, Dyer, Kac's theorem, or cluster
  categories.

## 7. Lean plan

| file | content | estimate |
|---|---|---|
| `BMR/Restrict.lean` | Lemma 1.1 (`submatrix_mutate`, `submatrix_mutateSeq_map`), relabel/skew lemmas, Lemma 1.2 (`exists_seed_of_mutationAcyclic`), Lemma 1.3 | 120 |
| `BMR/RelDescent.lean` | `homPairSetIn`, `IsRelDescentIndex`, `sizeIn`, Lemmas R2, R5 (adapted copies of `ST/Descent.lean`), Theorem R1, Corollary R6 | 400 |
| `BMR/EndState.lean` | Proposition A | 150 |
| `BMR/Main.lean` | Theorem 1.4 (`bmr_seed`) and `buanMarshReiten` | 60 |
| `BMR/CheckAxioms.lean` | `#print axioms` | 10 |

* Total about 750 lines.
* `ST/Descent.lean` states Lemmas 2 and 5 for the global descent index (`IsDescentIndex`). Its proofs touch the
  minimality hypothesis only in the two places noted above, so the relative versions are near-verbatim copies
  with I-membership threaded through.
* No upstream edits are needed.

**Lean statements (planned).**

```lean
-- RelDescent
def homPairSetIn (V : Fin n → SRep k B0) (I : Finset (Fin n)) : Finset (Fin n)
def IsRelDescentIndex (V) (I) (c : Fin n) : Prop :=
  c ∈ homPairSetIn V I ∧ ∀ d ∈ homPairSetIn V I, (V c).X.totDim ≤ (V d).X.totDim
noncomputable def sizeIn (V) (I) : ℕ := ∑ a ∈ I, ∑ i, ((V a).cls i).natAbs
theorem IsNoncrossing.sizeIn_ncMut_lt (hskew) (hup) (hV : IsNoncrossing V) (hroot) (hc : IsRelDescentIndex V I c) :
    sizeIn (ST.ncMut V c) I < sizeIn V I
-- EndState
theorem isAcyclic_submatrix_of_no_homPair (hskew) (hup) {t : Seed n} {V} (hV : IsNoncrossing V)
    (hB : t.B = t.Cᵀ * B0 * t.C) (hc : ∀ a, t.cvec a = (V a).cls) (f : Fin m ↪ Fin n)
    (hno : ∀ a b, ¬ IsHomPair V (f a) (f b)) : IsAcyclic (t.B.submatrix f f)
-- Main
theorem bmr_seed (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (f : Fin m ↪ Fin n) :
    ∃ ls : List (Fin m), IsAcyclic (mutateSeq ls ((seedOf B0 ks).B.submatrix f f))
theorem buanMarshReiten (B : Mat n) (hskew : IsSkew B) (hB : MutationAcyclic B) (e : Fin m ↪ Fin n) :
    MutationAcyclic (B.submatrix e e)
```

## 8. Remarks

* **Explicit witness.** The proof gives an explicit, terminating procedure: repeatedly mutate at a minimal
  term of `H_I`. The number of steps is at most `size_I(V)`, the total absolute sum of the c-vectors indexed by
  I. A by-product, also in Lean: the mutation sequence for the subquiver uses only the vertices of I, starting
  from the given restriction.
* **Sanity check (evidence only, not part of the proof).** `bmr/scripts/reldescent_check.py` runs the relative
  descent on random seeds (ranks 3–7, random I, Hom/Ext reconstructed from classes as in
  `docs/st-formalization/m11/nc.py`). It checks that `size_I` strictly drops, every I-class weakly shrinks, and
  the end state is upper labelled in the order of Proposition A. 2630 cases, 0 failures.
* **Novelty.** [FWZ, Ch. 4–5, Example "mutation-acyclic"] asks for an elementary proof of BMR. This proof is
  not elementary, since it uses exceptional sequences and the Happel–Ringel lemma. But it avoids cluster
  categories and reduces BMR to Speyer–Thomas's noncrossing model plus a localized form of the descent lemma
  (descent.md, M11).

## 9. Status (2026-12-07): formalized

The proof above is in Lean, standard axioms only (`lake build QuiverMutation.BMR.CheckAxioms`).

| blueprint | Lean | file |
|---|---|---|
| Lemma 1.1 | `submatrix_mutate`, `submatrix_mutateSeq_map` | `BMR/Restrict.lean` |
| Lemma 1.2 | `exists_seed_of_mutationAcyclic` | `BMR/Restrict.lean` |
| Lemma 1.3 | `submatrix_relabel` | `BMR/Restrict.lean` |
| §4 definitions | `homPairSetIn`, `IsRelDescentIndex`, `sizeIn` | `BMR/RelDescent.lean` |
| Lemma R2 | `rel_s_ne_of_mem_passSet` | `BMR/RelDescent.lean` |
| Lemma R5 | `rel_natAbs_cls_ncMut_le_pos`, `rel_natAbs_cls_ncMut_le_neg` | `BMR/RelDescent.lean` |
| Theorem R1 | `rel_descent_strong`, `sizeIn_ncMut_lt` | `BMR/RelDescent.lean` |
| Corollary R6 | `exists_mutations_noHomPair` | `BMR/Main.lean` |
| Proposition A | `isAcyclic_submatrix_of_no_homPair` | `BMR/EndState.lean` |
| Theorem 1.4 | `bmr_seed` | `BMR/Main.lean` |
| **BMR, Cor 5.3** | **`buanMarshReiten`** (and the contrapositive `not_mutationAcyclic_of_submatrix`) | `BMR/Main.lean` |
