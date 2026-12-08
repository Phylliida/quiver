# GAB plan: BGP reflection functors and Gabriel's theorem (parts 1–2)

Sources.
* [BGP] I. N. Bernstein, I. M. Gelfand, V. A. Ponomarev, *Coxeter functors and Gabriel's theorem*,
  Uspekhi Mat. Nauk 28 (1973) no. 2, 19–33; Russian Math. Surveys 28 (1973) no. 2, 17–32.
  §1 (reflection functors `F_k^±`, Thm 1.1), §2 (Thm 2.? = Gabriel's theorem via Coxeter functors).
* [Gab] P. Gabriel, *Unzerlegbare Darstellungen I*, Manuscripta Math. 6 (1972), 71–103.
* [CB] W. Crawley-Boevey, *Lectures on representations of quivers* (1992), §§4–5
  (`docs/papers/crawley-boevey-quiver-lectures/qmain.txt`): Dynkin/Euclidean classification.

## 0. Conventions (reuse `ST/Rep.lean`)
* A finite quiver on `Fin n` is an arrow-count matrix `B0 : Mat n` (`(B0 i j).toNat` arrows `i → j`).
  `ST.Rep k B0` works for **any** `B0` (loops, 2-cycles, multiple arrows); `Hom = ker δ`, `Ext¹ = coker δ`
  (Ringel's map) are correct for any quiver.
* Underlying multigraph: `ucount B0 i j = (B0 i j).toNat + (B0 j i).toNat`.
  `IsDynkinGraph B0`: some valid `X_m` (`FiniteType.DynkinFamily`, `A_m (m≥1)`, `D_m (m≥4)`, `E_6,7,8`) and a
  relabelling `σ` with `ucount B0 (σ i) (σ j) = |X.quiver n i j|` for all `i, j` (so: no loops, simple edges).
* `UConnected B0`: the underlying graph is connected.
* Tits form `titsQ B0 x = Σ xᵢ² − Σ_{i,j} (B0 i j)₊ xᵢ xⱼ`; positive roots `{x ≥ 0 : q(x) = 1}`.
* Indecomposable (`IsIndec`): `V ≠ 0` and `V ≅ X ⊕ Y ⇒ X = 0 ∨ Y = 0`; proved equivalent to "`End V` has only
  the idempotents `0, 1`" (`isIndec_iff_idem`), via `imRep e ⊕ kerRep e` (`ST/SubRep.lean`).
* `FiniteType k B0`: finitely many isoclasses of indecomposables (`∃ N (L : Fin N → Rep k B0), ∀ V indec,
  ∃ i, V ≅ L i`).
* `Rep.recast`: transport along `(B i j).toNat = (B' i j).toNat` (preserves dims, iso, indecomposability).

## 1. Reflection functors (`Gabriel/Reflection.lean`) [BGP §1]
* Relation `IsSinkRefl k B R`: `k` has no outgoing arrows in `B`, no incoming arrows in `R`,
  arrows `k → j` in `R` = arrows `j → k` in `B`, all other arrow counts equal. (For skew `B`: `R` = `B` with
  row/column `k` negated = `mutate k B`.)
* `Sp V : Rep k R` (`S_k^+`): `V'_j = V_j` (`j ≠ k`), `V'_k = ker(h : ⊕_{a : i → k} V_i → V_k)`.
  `Sm W : Rep k B` (`S_k^-`): `W'_k = coker(h' : W_k → ⊕_{a : k → j} W_j)`.
  Uniform vertex types without dependent `if` on types: `V'_j` is a submodule of `V_j × E` (resp. quotient of
  `W_j × F`) cut out by a condition mentioning `j = k` only propositionally.
* Functoriality on morphisms (`HomSp`), `id`/`comp` laws; adjunction `Hom(Sm W, V) ≃ₗ Hom(W, Sp V)`.
* `h_V` surjective ⇒ `Sm (Sp V) ≅ V`; `h'_W` injective ⇒ `Sp (Sm W) ≅ W`; `h'_{Sp V}` always injective,
  `h_{Sm W}` always surjective.
* dimension vectors: `dim Sp V = s_k(dim V)` if `h_V` onto; `dim Sm W = s_k(dim W)` if `h'_W` injective.
* indecomposables: `V` indec, `V ≇ S(k)` ⇒ `h_V` onto, `Sp V` indec; dually for `Sm`; `Sp S(k) = 0`.

## 2. Coxeter combinatorics (`Gabriel/Coxeter.lean`)
* Admissible periodic sink sequence for skew acyclic `B` (from a topological order `σ`):
  `Q t` = `B` with rows/cols of the vertices reflected so far negated; `ks t = σ(n−1−(t mod n))`;
  `IsSinkRefl (ks t) (Q t) (Q (t+1))`, `Q 0 = B`, period `n`.
* Dims evolve by `r (cartan B) (ks t)`; Euler-form isometry `⟨s_k x, s_k y⟩_R = ⟨x, y⟩_B`.
* PD lemma: `cartan B` positive definite ⇒ for `x ≥ 0`, `x ≠ 0` some partial product sends `x` out of `ℕⁿ`
  (finite orbit by `CKFin.finite_of_posDefOn`, `c`-fixed vectors vanish).
* Roots of a PD form are positive or negative.

## 3. Gabriel, Dynkin direction (`Gabriel/Dynkin.lean`)
Forward process `V, Sp V, Sp Sp V, …` along the sequence. Every indecomposable is eventually the simple at the
current sink (PD lemma), so `dim V` is a positive root and `V` is determined by `dim V` (induction on the kill
time, using `Sm Sp ≅ id`). Every positive root: run the vector process to the first exit, it is `e_k` there;
build back with `Sm`. Finite type: finitely many positive roots (`finite_of_posDefOn`).

## 4. Infinite type (`Gabriel/Infinite.lean`)
* Extension by zero from a full subquiver `B0.submatrix f f` (`f` injective): preserves indecomposability and
  dimension vectors (on the image).
* Jordan family: one designated arrow acts by the nilpotent shift `J` on `kᴺ`, all other arrows by `1`; if the
  non-designated arrows connect the quiver, `Vᴺ` is indecomposable (`im e ⊕ ker e` would split `ker J`, which
  is 1-dimensional). Covers loops, double edges, all cycles (any orientation), over any field.
* Defect argument [BGP / Dlab–Ringel]: skew acyclic `E` with sincere radical vector `δ > 0`
  (`cartan E · δ = 0`). Defect `∂_t(x) = ⟨δ, x⟩_{Q t}` is invariant along the process; the simple at a sink has
  defect `−δ_k < 0`, the simple at a source `+δ_k > 0`. Start with the simple at a source: never killed, so all
  `Sp`-iterates are indecomposable; their dims at times `≡ 0 (mod n)` are pairwise distinct (backward
  kill-time of the dimension-vector process). Over any field.

## 5. Graph classification (`Gabriel/Classify.lean`)
Connected `B0`, not Dynkin ⇒ (a) loop, or (b) ≥ 2 edges between two vertices, or (c) a chordless cycle
(`FiniteType.chordless_of_not_isAcyclic`), or (d) a tree containing an induced `D̃_m` (`m ≥ 4`), `Ẽ_6`, `Ẽ_7`,
`Ẽ_8` (given as an injective `f` and a positive radical vector). (d) by leaf induction
(`FiniteType.exists_relabel_connected_restrict`, `chordless_of_two_nbrs`): `X_{m} + leaf at u` is a Dynkin
diagram `X'_{m+1}` (explicit relabelling) or contains a Euclidean subtree (explicit embedding).

## 6. Main theorems (`Gabriel/Main.lean`)
* `gabriel`: `0 < n`, `UConnected B0` ⇒ (`FiniteType k B0 ↔ IsDynkinGraph B0`), any field `k`.
* `gabriel_roots`: `IsDynkinGraph B0` ⇒ `dim` is a bijection from isoclasses of indecomposables onto the positive
  roots of the Tits form (three statements: into, injective up to iso, onto), any field, any orientation.
* BGP: `Sp/Sm` adjunction, inverse equivalences off `S(k)`, `dim ∘ Sp = s_k ∘ dim`.

## Order of work
Basic → Reflection → Coxeter → Dynkin (Gabriel ⇐ and roots) → Infinite → Classify → Main → part 3 blueprint.
