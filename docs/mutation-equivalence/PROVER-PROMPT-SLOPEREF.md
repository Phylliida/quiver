# Prover prompt: slope references are unique up to rotation

This prompt is self-contained. **[proved]** marks a statement with a complete proof, which you may use.
**[known]** marks a published theorem, which you may cite.

## 0. The goal

Prove the following theorem, in the setting of §1.

> **Theorem.** Let `Q` be a connected wild acyclic quiver on `n` vertices.
> (a) Any two slope references in the mutation class of `Q` are related by a relabelling and a finite sequence of
> rotations. Consequently the class contains at most `n` slope references up to relabelling.
> (b) Given `Q` (integer entries of bit size `≤ s`), a slope reference in its class, and all its rotations, can
> be computed in time polynomial in `n` and `s`.

**Only a complete proof is wanted.**
* The answer must prove (a) and (b) for **every** connected wild acyclic `Q`, with every step justified.
* The following are **not wanted**, and an answer consisting of them will not be used:
  * proofs for special classes (trees, small rank, bipartite orientations, and the like);
  * proofs of (a) without (b), or of (b) without (a);
  * descriptions of where an argument stops.
* If a case remains open, keep working on it until it is closed, and then write up the complete proof.

## 1. Setting and definitions

* **Quivers.** A quiver is an integer skew-symmetric matrix `B`. It is upper labelled if `b_ij ≥ 0` for all
  `i < j`, i.e. arrows go from smaller to larger labels. Mutation `μ_k` is the usual matrix mutation. A
  relabelling is `B ↦ (b_{π(i)π(j)})` for a permutation `π`.
* **Companion and Coxeter transformation.** The companion of an upper labelled `B` is the upper unitriangular
  `U` with `U_ij = −b_ij` for `i < j`, and the Coxeter transformation is `Φ = −U⁻¹Uᵀ`.
* **Wild spectrum [proved].** For connected wild acyclic `B`, `Φ` has a simple real eigenvalue `ρ > 1` that
  strictly dominates all other eigenvalues in modulus. There are positive vectors with `Φy⁺ = ρy⁺` and
  `Φy⁻ = ρ⁻¹y⁻`. Moreover `ρ ≥ 1 + 1/231`.
* **Slopes.** The slope of vertex `a` (of its indecomposable projective `P_a`) is `u(P_a) = ρ⁻²·y⁻_a/y⁺_a > 0`.
  It is well defined up to a common positive factor, which does not affect anything below.
* **Slope reference.** An upper labelled quiver `R` in the mutation class of `Q` is a slope reference if, after
  listing its vertices by increasing slope, `u(P_1) ≤ u(P_2) ≤ ⋯ ≤ u(P_n) < ρ²·u(P_1)`. Equivalently, all
  slopes lie in one half-open window `[c, ρ²c)`.
* **Rotation.** In a slope reference, the vertex `1` of minimal slope is a source. Its rotation is the source
  mutation `μ_1`, followed by relabelling so that the result is again listed by increasing slope.

## 2. What is proved or known

* **[proved] Sorting gives an upper labelling.** For connected wild acyclic `B`, listing the vertices by
  increasing slope is an upper labelling (arrow inequality: an arrow `a → b` has `u(P_a) < u(P_b)`).
* **[proved] Source step.** If `B` is upper labelled and sorted by slope, the source mutation at vertex `1`
  replaces `P_1` by `τP_1`. Its slope is multiplied by `ρ²`, and the other slopes are unchanged (in the common
  normalization transported along the mutation). In particular a rotation of a slope reference is a slope
  reference, and `n` successive rotations return a relabelling of the original quiver.
* **[proved] Existence.** From any connected wild acyclic `Q`, at most `n²` source steps at a vertex of minimal
  slope reach a slope reference. The potential `Π_a u(P_n)/u(P_a)` is `< ρ^{2n(n−1)}` initially, and drops by a
  factor `ρ²` per step while the window condition fails.
* **[proved] Transport of slopes.** Let `B₁` be acyclic and derived equivalent to `B`, by an integral frame `P`
  with `PᵀU_B P = U_{B₁}`, that sends the projectives of `B₁` to transjective classes `[τ^{k_a}P_{b_a}]` of `B`.
  Then `u₁(P′_a) = c·ρ^{2k_a}·u(P_{b_a})` for one constant `c > 0`.
* **[proved] Monotonicity (Theorem M).** On the transjective component `𝒯` of `D^b(mod kQ)`, with `u = p/q` the
  ratio of the two Perron functionals: if `X ≇ Y` and `Hom(X,Y) ≠ 0`, then `u(X) > u(Y)`. Along each τ-orbit,
  `u(τ^{−m}P_i) = ρ^{−2m}u(P_i)`.
* **[known] Caldero–Keller** (Ann. Sci. ÉNS 39 (2006), Thm 4). Two acyclic quivers in the same mutation class are
  related by a sequence of sink/source reflections and a relabelling.
* **[known] Reflections and slices.** A sink/source reflection of an acyclic quiver corresponds to replacing one
  object of a slice (a section of `𝒯` containing exactly one object from each τ-orbit) by its τ- or
  τ⁻¹-translate. The quiver of the new slice is the reflected quiver.
* **[proved] Exact sign tests.** Every comparison `u(P_a) ≤ u(P_b)` or `u(P_a) < ρ²u(P_b)` is the sign of an
  integer polynomial in `ρ` of polynomial size. It can be decided in time polynomial in `n` and `s`, by
  bisection on the characteristic polynomial and a Liouville threshold.

## 3. Barriers

1. **Several windows per period.** As the window start `c` varies over one period `[c₀, ρ²c₀)`, the set of
   objects whose slope lies in `[c, ρ²c)` (one per τ-orbit) changes exactly when `c` crosses one of the `n`
   slope residues modulo `ρ²`. You must show that every such set is a slice whose quiver is a slope reference,
   and that consecutive ones differ by a rotation.
2. **Every slope reference arises this way.** A slope reference in the class corresponds to a slice of `𝒯`, via
   Caldero–Keller and the reflection–slice correspondence. You must show that the slopes of that slice, in the
   transported normalization, lie in one window, so that it is one of the window cuts of Barrier 1. The constant
   `c` in the transport of slopes must be handled.
3. **Ties.** Slopes in one window may be equal (`u(P_a) = u(P_b)`). Show that this does not create extra
   references beyond relabelling. For example, show that tied vertices are not joined, so the order between
   them is irrelevant.
4. **Polynomial time.** The `n²` source steps and the sorting each need exact comparisons in `ℚ(ρ)`. The bit
   sizes of the intermediate quivers must be bounded; source steps change entries by sign only.
