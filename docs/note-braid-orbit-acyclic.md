# Braid orbits of unipotent companions of acyclic quivers

Status: **proof sketch, written 2026-11-11, not checked by anyone else.** Every step uses standard
representation theory (references at the end), and the statement survived a numerical test
(section 6), but it should be read as "claimed, with a detailed argument", not as an established theorem.

## 1. Statement

Conventions (as in Fomin–Neville, *Cyclically ordered quivers*, arXiv 2406.03604, section on the braid group).

* An acyclic quiver `Q` on vertices `1..n` is numbered so that arrows go from smaller to larger numbers;
  `b_ij >= 0` is the number of arrows `i -> j` (`i < j`). Its unipotent companion is the upper
  unitriangular matrix `U_Q` with `(U_Q)_ij = -b_ij` for `i < j`. (This is the companion of the
  "standard" cyclic ordering of `Q`, which is totally proper by Neville, arXiv 2409.17832.)
* `B_n^± = B_n ⋉ {±1}^n` acts on upper unitriangular integer matrices: think of `U` as the Gram matrix
  `(e_i, e_j)` of a basis of `Z^n` for the (non-symmetric) bilinear form `(x, y) = x^T U y`; then
  `σ_k` replaces the basis by `(.., e_{k+1} - u_{k,k+1} e_k, e_k, ..)` and `ρ_i` replaces `e_i` by `-e_i`
  (FN Definitions `def:Bn-action`, `def:signed-braid-group`).

**Theorem A.** Let `Q`, `Q'` be acyclic quivers on `n` vertices. If `U_{Q'}` lies in the `B_n^±`-orbit of
`U_Q`, then `Q'` is obtained from `Q` by a sequence of reflections at sinks and sources (after relabelling
vertices). In particular `Q` and `Q'` are mutation equivalent.

The converse (reflections stay in the orbit) is a special case of FN Theorem `th:braid-vs-COQ-mut`.

**Corollary 1 (mutation-acyclic quivers).** Let `Q_1`, `Q_2` be mutation-acyclic quivers, each with its
(unique) totally proper cyclic ordering. If the two COQs lie in the same `B_n^±`-orbit, then `Q_1` and `Q_2`
are mutation equivalent. So *within the class of mutation-acyclic quivers the `B_n^±`-orbit of the
unipotent companion is a complete mutation invariant*, and a `B_n^±`-orbit contains at most one mutation
class of mutation-acyclic quivers. This answers FN Problem `problem:braid-orbit-totally-proper` in the
negative for mutation-acyclic quivers (the problem stays open for totally proper quivers that are not
mutation-acyclic, and for an orbit containing one class of each kind).

*Proof of Corollary 1 from Theorem A.* Let `Q_i` be mutation equivalent to the acyclic quiver `A_i`.
The totally proper COQ on `Q_i` is carried by (proper) mutations to a totally proper COQ on `A_i`
(all mutations of a totally proper COQ are proper), which by uniqueness (FN `th:totally-proper-unique`)
is the standard one up to wiggles (Neville 2409.17832). Proper mutations and wiggles stay inside one
`B_n^±`-orbit (FN `th:braid-vs-COQ-mut`). Hence `U_{A_1}` and `U_{A_2}` are in one orbit, Theorem A makes
`A_1`, `A_2` reflection equivalent, and `Q_1 ~ A_1 ~ A_2 ~ Q_2`. ∎

**Corollary 2 (orbit is strictly finer than the congruence class, already for acyclic quivers).**
The acyclic quivers `Q_a = (b_12,b_13,b_14,b_23,b_24,b_34) = (0,0,3,5,0,5)` and `Q_b = (0,0,3,5,1,3)` have
integrally congruent unipotent companions (`g^T U_a g = U_b` for the explicit `g` in section 7), but
different underlying weighted graphs, so they are not reflection equivalent; by Theorem A, `U_b` is not in
`B_4^±·U_a`. (An independent elementary proof of this particular non-membership is in section 5.)
The rank-4 census (weights ≤ 5) contains 96 pairs of reflection classes with congruent companions; by
Theorem A none of them shares a braid orbit.

## 2. Dictionary

Let `k` be an algebraically closed field, `H = kQ`, `D = D^b(mod H)`, `χ(X,Y) = Σ (-1)^i dim Hom(X, Y[i])`
the Euler form on `K_0(D) = Z^n`, and `Hom^•(X,Y) = ⊕_i Hom(X,Y[i])`. Use the convention in which
`Ext^1(S_i,S_j)` has dimension `b_ij`. Then `(S_1,..,S_n)` is a full exceptional sequence and its Gram
matrix `χ(S_i,S_j)` is `U_Q`.

**Step 1.** *Every matrix in `B_n^±·U_Q` is the Gram matrix `(χ(F_i,F_j))` of a full exceptional sequence
`F = (F_1,..,F_n)` in `D`.* Indeed, if `(.., E, E', ..)` is exceptional then so are
`(.., L_E E', E, ..)` and `(.., E', R_{E'} E, ..)` (left/right mutations; Bondal, Gorodentsev–Rudakov),
`[L_E E'] = ±([E'] - χ(E,E')[E])` in `K_0`, and the shift `[1]` changes the sign of a class. These are
exactly `σ_k^{±1}` and `ρ_i` on Gram matrices. (By Crawley-Boevey and Ringel the braid group acts
transitively on full exceptional sequences up to shifts, so the orbit is *exactly* the set of such Gram
matrices; this is not needed.)

So Theorem A is equivalent to:

> **Theorem A′.** Let `F` be a full exceptional sequence in `D^b(kQ)` with `χ(F_i,F_j) <= 0` for all
> `i < j`, and let `Q'` be the quiver with `-χ(F_i,F_j)` arrows `i -> j`. Then `Q'` is obtained from `Q`
> by reflections.

Call an exceptional sequence with `χ(F_i,F_j) <= 0` for `i<j` *obtuse*.

## 3. Lemmas

**Lemma 1 (one degree).** If `(X,Y)` is an exceptional pair in `D` then `Hom^•(X,Y)` is concentrated in
one degree.

*Proof.* An object with `End^• = k` is indecomposable, hence `X = M[a]`, `Y = N[b]` with `M`, `N`
exceptional modules, `Hom(N,M) = 0 = Ext^1(N,M)`. We must show that `Hom(M,N)` and `Ext^1(M,N)` are not
both nonzero. Let `0 ≠ f: M -> N`. By the Happel–Ringel lemma (`Ext^1(N,M) = 0`, both indecomposable)
`f` is mono or epi. If `f` is mono, apply `Hom(-,N)` to `0 -> M -> N -> coker -> 0`: since `H` is
hereditary, `Ext^1(N,N) -> Ext^1(M,N)` is onto, so `Ext^1(M,N) = 0`. If `f` is epi, apply `Hom(M,-)` to
`0 -> ker -> M -> N -> 0`: `Ext^1(M,M) -> Ext^1(M,N)` is onto, so `Ext^1(M,N) = 0`. ∎

Consequently, for an obtuse sequence and `i<j`: `Hom^•(F_i,F_j)` is zero if `χ(F_i,F_j) = 0`, and
otherwise lives in a single degree `d_ij`, of dimension `b'_ij = -χ(F_i,F_j)`, and **`d_ij` is odd**.

**Lemma 2 (parity kills all higher structure).** Let `T` be an algebraic triangulated category
(e.g. a thick subcategory of `D`, or `perf` of a dg algebra) generated by an exceptional sequence
`(F_1,..,F_m)` such that every `Hom^•(F_i,F_j)`, `i<j`, is concentrated in odd degrees. Then `T` is
determined up to triangle equivalence (matching the `F_i`) by the graded vector spaces `Hom^•(F_i,F_j)`.

*Proof.* `T` is equivalent to the category of twisted complexes (perfect modules) over the minimal,
strictly unital `A_∞`-category `𝒜` with objects `F_i` and morphism spaces `Hom^•(F_i,F_j)`
(Bondal–Kapranov; Keller's reconstruction theorem; Kadeishvili's minimal models). `𝒜` is directed, so
besides identities its operations are maps
`m_r : Hom^•(F_{i_{r-1}},F_{i_r}) ⊗ … ⊗ Hom^•(F_{i_0},F_{i_1}) -> Hom^•(F_{i_0},F_{i_r})`, `i_0 < … < i_r`,
of degree `2 - r`, `r >= 2`. The source is concentrated in degrees `≡ r (mod 2)`, so the image lies in
even degrees, where the target vanishes. Hence all `m_r` (`r >= 2`, non-identity arguments) are zero and
`𝒜` is the "trivial" directed `A_∞`-category on those graded spaces. ∎

**Lemma 3 (the degrees are a coboundary).** Let `F = (F_1,..,F_m)` be an obtuse exceptional sequence in
`D` (not necessarily full), `Γ` the graph on `1..m` with an edge `ij` when `χ(F_i,F_j) ≠ 0`, `Q_F` the
quiver (`b'_ij` arrows `i -> j`), and `d_ij` as above. For a closed walk `γ` in `Γ` put
`w(γ) = Σ ±(d_e - 1)`, with `+` for edges traversed along the arrow and `-` against. Then `w(γ) = 0` for
all `γ`. Equivalently there are even integers `φ(i)` with `d_ij = 1 + φ(j) - φ(i)`, and the shifted
sequence `(F_i[φ(i)])` has the same Gram matrix and all `d_ij = 1`.

*Proof.* (i) *Reflections.* Let `v` be a source of `Q_F`. Then `F_v` is orthogonal (in both directions)
to all `F_i`, `i < v`, so it can be moved to the front. Put `F' = (L_{F_v}F_i (i ≠ v), F_v)`. As `L_{F_v}`
is an equivalence `^⊥F_v -> F_v^⊥`, `Hom^•(L F_i, L F_j) = Hom^•(F_i,F_j)`; and
`Hom^•(L_{F_v}F_j, F_v) = Hom^•(F_v,F_j)^*`, concentrated in degree `-d_vj`. So `F'` is again obtuse,
`Q_{F'}` is the reflection of `Q_F` at `v`, `d'_ij = d_ij` away from `v` and `d'_jv = -d_vj`. A cycle
through `v` with neighbours `j, l` contributes `-(d_vj - 1) + (d_vl - 1)` before and
`(-d_vj - 1) - (-d_vl - 1)` after: the same. So `w` is unchanged by reflections at sources, and (inverse
move) at sinks.

(ii) *Reduction.* Induced (chordless) cycles generate the cycle space of `Γ`, so if `w ≠ 0` there is an
induced cycle `Z` with `w(Z) ≠ 0`. The subsequence `F_Z` is obtuse and `Q_{F_Z}` is an acyclic orientation
of the cycle `Z`. Flipping a source or a sink of an oriented cycle swaps two adjacent arrows of opposite
sense, and every such swap arises this way; so by (i) we may assume that `Q_{F_Z}` has a unique source
`s` and a unique sink `t`, joined by two directed paths `X` and `Y`.

(iii) *Contradiction.* Let `Λ` be the graded path algebra of `Q_{F_Z}` with the arrows `v -> w` placed in
degree `1 - d_vw` (even), regarded as a dg algebra with zero differential. It is finite dimensional, its
simple modules `S_v` form a full exceptional sequence in `perf(Λ)`, and `Hom^•(S_v,S_w)` is the dual of
the span of arrows `v -> w`, placed in degree `d_vw`. By Lemma 2 applied to `thick(F_Z) ⊂ D` and to
`perf(Λ)`, there is a triangle equivalence `perf(Λ) ≅ thick(F_Z)` taking `S_v` to `F_v`. In `perf(Λ)` the
objects `P_v = e_vΛ` satisfy `Hom^•(P_x,P_y) = e_yΛe_x`, the span of the paths between the two vertices
graded by total degree. Thus `P_s`, `P_t` are exceptional, they form an exceptional pair (there are no
paths from `t` to `s`), and their `Hom^•` is spanned by the paths along `X`, all of degree
`Σ_{e∈X}(1 - d_e)`, and those along `Y`, of degree `Σ_{e∈Y}(1 - d_e)`. The difference of these two
degrees is `±w(Z) ≠ 0`. Transporting to `D` we get an exceptional pair in `D^b(kQ)` whose `Hom^•` lives
in two degrees, contradicting Lemma 1. ∎

*Remark (what Lemma 3 says about modules).* Write `F_i = M_i[k_i]`. For `i<j` adjacent, either
`Hom(M_i,M_j) ≠ 0` ("Hom-edge"; then `k_i - k_j` is odd) or `Ext^1(M_i,M_j) ≠ 0` ("Ext-edge"; `k_i - k_j`
even), and `d_ij - 1 = (k_i - k_j) - [ij is a Hom-edge]`. So Lemma 3 says: *around every cycle of `Γ` the
number of Hom-edges traversed forwards equals the number traversed backwards.* For a triangle `i<j<l`
this excludes exactly the configuration `Hom(M_i,M_j) ≠ 0 ≠ Hom(M_j,M_l)`, `Ext^1(M_i,M_l) ≠ 0`, which
can also be excluded by hand (`M_i ↪ M_j ↠ M_l` is forced, and then `Ext^1(M_i,M_l) = 0`).

## 4. Proof of Theorem A′

Let `F` be a full obtuse exceptional sequence in `D = D^b(kQ)` and `Q'` its quiver. By Lemma 3 we may
shift the `F_i` by even amounts so that every nonzero `Hom^•(F_i,F_j)` (`i<j`) sits in degree 1 and has
dimension `b'_ij`. The simple modules of `kQ'` form a full exceptional sequence of `D^b(kQ')` with exactly
the same graded Hom spaces. By Lemma 2, `D^b(kQ) ≅ D^b(kQ')` as triangulated categories. By Happel's
theorem (path algebras of acyclic quivers are derived equivalent if and only if the quivers are related
by a sequence of reflections; one sees it from the transjective component `ZQ` of the Auslander–Reiten
quiver, whose sections are the reflections of `Q`), `Q'` is obtained from `Q` by reflections. ∎

When `Q'` is a tree, Lemma 3 is vacuous and the proof is just Lemmas 1, 2 and Happel.

## 5. Two independent cross-checks

**(a) The reflection group is an orbit invariant.** For a basis `(e_i)` with Gram matrix `U` let
`W(U) ⊂ GL_n(Z)` be generated by the reflections `s_i(x) = x - (x,e_i)_sym e_i`, where
`(,)_sym = (,) + (,)^T`. Braid moves and sign changes do not change `W(U)` (they replace generators by
conjugates within the group). For `U = U_Q`, `Q` acyclic, `W(U)` is the Tits representation of the Coxeter
group with `m_ij = 2, 3, ∞` for `b_ij = 0, 1, >= 2`, which is faithful. For `Q_a = (0,0,3,5,0,5)` the
group is a right-angled Coxeter group (all `m_ij ∈ {2, ∞}`), whose finite subgroups are 2-groups, while `Q_b = (0,0,3,5,1,3)`
has an edge of weight 1, hence an element of order 3. So `W(U_a) ≇ W(U_b)` and `U_b ∉ B_4^±·U_a`,
without any derived categories. (This argument does not separate the "opposite-type" pairs.)

**(b) Lorentzian case via hyperbolic reflection groups (sketch).** Suppose the symmetrised form of `U_Q`
has signature `(n-1,1)`. If `(β_i)` is an obtuse basis in the orbit, the `s_{β_i}` generate the same group
`W` and (Hurwitz moves preserve conjugacy classes) the same set of reflections. `W` preserves a lattice,
so it acts discretely on hyperbolic space `H^{n-1}`; both `{x : (x,α_i) > 0}` and `{x : (x,β_i) > 0}` meet
the timelike cone (Perron–Frobenius) and are chambers of the same locally finite mirror arrangement.
`W` is transitive on chambers, so `{±β_i} = w{α_i}` for some `w ∈ W` (up to a global sign). Since the
product of the reflections is the same Coxeter element `c`, two orderings of the simple reflections give
conjugate Coxeter elements, and by Eriksson–Eriksson (conjugacy of Coxeter elements ⇔ source/sink
equivalence of the orientations) the two quivers are reflection equivalent. This reproves Theorem A in
the Lorentzian case with no homological algebra.

## 6. Numerical sanity test

`src/e18a_orbit_acyc.py` floods the `B_4^±`-orbit of `U_Q` (all matrices with entries ≤ 300 in absolute
value reachable through such matrices; `src/braidflood.cpp`), extracts every orbit element that is
sign-equivalent to a matrix with non-positive entries above the diagonal, and compares the corresponding
quiver with `Q` up to reflections. For 16 seeds (Dynkin, affine and wild; trees and non-trees; including
both members of congruent-but-inequivalent pairs) every such element was a reflection of the seed:
0 violations. This is a consistency check of Theorem A, not evidence beyond the cap.

## 7. Data for Corollary 2

```
U_a = [1,0,0,-3; 0,1,-5,0; 0,0,1,-5; 0,0,0,1]      (quiver (0,0,3,5,0,5): a path with weights 5,5,3)
U_b = [1,0,0,-3; 0,1,-5,-1; 0,0,1,-3; 0,0,0,1]     (quiver (0,0,3,5,1,3): a triangle 5,3,1 with a pendant edge 3)
g   = [19,-12,54,-15; -12,9,-36,10; -6,4,-17,5; 15,-10,45,-11],   g^T U_a g = U_b,  det g = ±1.
```

## 8. What is not proved here

* Whether a `B_n^±`-orbit can contain a totally proper COQ that is *not* mutation-acyclic together with
  an acyclic one, or two different non-mutation-acyclic totally proper classes. FN's Example
  `eg:proper-COQs-congr-but-mut-inequiv` shows that "proper" alone is not enough: there a proper (not
  totally proper) COQ shares an orbit with an acyclic quiver without being mutation equivalent to it.
* Decidability of membership in a `B_n^±`-orbit in general.

## References

* S. Fomin, S. Neville, *Cyclically ordered quivers*, https://arxiv.org/abs/2406.03604
* S. Neville, *Mutation-acyclic quivers are totally proper*, https://arxiv.org/abs/2409.17832
* A. Bondal, *Representations of associative algebras and coherent sheaves* (1989); A. Gorodentsev,
  A. Rudakov, *Exceptional vector bundles on projective spaces* (1987) — mutations of exceptional sequences.
* W. Crawley-Boevey, *Exceptional sequences of representations of quivers* (1993); C. M. Ringel,
  *The braid group action on the set of exceptional sequences of a hereditary Artin algebra* (1994).
* D. Happel, C. M. Ringel, *Tilted algebras* (1982) — the mono/epi lemma.
* D. Happel, *Triangulated categories in the representation theory of finite-dimensional algebras* (1988),
  and *On the derived category of a finite-dimensional algebra* (1987) — derived equivalence ⇔ reflections.
* A. Bondal, M. Kapranov, *Enhanced triangulated categories* (1990); B. Keller, *Deriving DG categories*
  (1994) and *Introduction to A-infinity algebras and modules* (2001) — reconstruction from the
  `A_∞`-algebra of a generator.
* H. Eriksson, K. Eriksson, *Conjugacy of Coxeter elements* (2009).
* P. Caldero, B. Keller, *From triangulated categories to cluster algebras II* (2006) — acyclic quivers
  are mutation equivalent iff reflection equivalent.
