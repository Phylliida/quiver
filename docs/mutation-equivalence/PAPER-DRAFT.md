# Mutation equivalence of mutation-acyclic quivers is equivalent to graph isomorphism (draft, 2026-11-29)

## Main theorem
**Theorem.** The following problem is polynomial-time equivalent to graph isomorphism (GI).
* **Input:** skew-symmetric integer matrices `B, B'` of size `n`, such that `B` is mutation-acyclic.
* **Question:** are `B` and `B'` mutation equivalent (mutations followed by a relabelling)?

In particular it can be decided in quasi-polynomial time `exp((log N)^{O(1)})` (Babai), where `N` is the input
size. It is GI-hard already for acyclic, connected, wild inputs.

**Corollary (restricted relabellings).** If the relabelling is restricted to a group given by generators,
membership-type versions reduce to group-theoretic problems in the same framework (to check whether worth
stating).

## Ingredients
1. **Polynomial certificates** (`decidePoly`, Lean `mutationAcyclic_in_P`).
   * Mutation-acyclicity is decidable in polynomial time.
   * For a YES input the algorithm can output an acyclic quiver in the class: the Speyer–Thomas certificate's
     quiver `Q_Γ` (wild components), or the endpoint of an explicit mutation sequence (finite/affine
     components).
   * To do: state the certificate-returning version.
2. **Components.** Mutation equivalence respects the decomposition into connected components (connectivity is
   a class invariant). Two quivers are equivalent iff their components can be matched bijectively into
   equivalent pairs. Given an equivalence oracle on components, this is bipartite matching.
3. **Invariant.** Sink/source reflections only change signs of entries, so the underlying weighted graph
   `|B|` is constant on a reflection class.
4. **Caldero–Keller** (Ann. Sci. ÉNS 2006). Acyclic quivers in one mutation class are related by sink/source
   reflections and a relabelling.
5. **Slope references** (`SLOPEREF-PROOF.md`).
   * For connected wild acyclic `Q`, the slope references in its class are the at most `n` rotations of one
     another, up to relabelling.
   * One of them can be computed in polynomial time.

## Upper bound (reduction to GI)
* **Steps 1–2.** Run `decidePoly` on `B'`. If NO, answer NO, since mutation-acyclicity is a class invariant.
  Otherwise compute acyclic quivers `Q`, `Q'` for `B`, `B'` and split into components.
* **Wild components** `C ⊂ Q`, `C' ⊂ Q'`.
  * Compute a slope reference `R` of `C` and all rotations `R'₁,…,R'_k` (`k ≤ n`) of a slope reference of
    `C'`.
  * By ingredients 4 and 5: `C ~ C'` iff `R ≅ R'_i` for some `i`, as weighted digraphs (isomorphism = a
    relabelling).
  * Weighted DAG isomorphism reduces to GI in polynomial time (standard gadgets for edge weights and
    directions).
* **Finite/affine components.**
  * The underlying graph is a tree (Dynkin, or affine other than `Ã_n`) or a cycle (`Ã_{n}`).
  * On a tree all orientations form one reflection class, so `C ~ C'` iff the weighted trees are isomorphic
    (tree isomorphism, linear time).
  * On a cycle the reflection class is determined by the pair `{#clockwise, #anticlockwise}` arrows (flip
    classes on a cycle; the relabelling may reverse the cycle). So `C ~ C'` iff the cycle lengths and these
    pairs agree.
* **Matching.** Build the bipartite graph of equivalent component pairs, using at most `n²` oracle calls, and
  find a perfect matching.

## Lower bound (GI-hardness)
* GI restricted to connected graphs of minimum degree `≥ 3` is GI-complete.
* **Construction.** For such a `G = (V, E)`, let `Q_G` be the quiver on `V ⊔ E` with three arrows `v → e`
  whenever `v ∈ e`.
  * It is acyclic (bipartite orientation), connected, and wild (it contains a triple arrow).
  * Its size is polynomial in `|G|`.
* **Claim.** `Q_G ~ Q_H` iff `G ≅ H`.
  * (⇐) An isomorphism of graphs induces a relabelling `Q_G → Q_H`.
  * (⇒) By Caldero–Keller, `Q_H` is a relabelling of a reflection of `Q_G`. Reflections preserve the underlying
    weighted graph (ingredient 3), so the subdivision graphs `S(G)` and `S(H)` are isomorphic.
  * In `S(G)` the vertex nodes have degree `≥ 3` and the edge nodes degree 2. So an isomorphism maps vertex
    nodes to vertex nodes and induces `G ≅ H`.
* Caldero–Keller is used only in (⇒). A CK-free alternative: Lean's `relSeed` gives reflection proximity for
  certified quivers. Check whether it applies directly to acyclic inputs.

## Canonical forms in companion language (2026-11-29)
Source for the braid-group facts: Neville–Thomas, *A skew-symmetrizable extension of the theory of cyclically
ordered quivers* (`spth.tex`, unpublished, shared with permission; ask Scott before citing). Notes are in
`docs/spth-notes.md`.

**Setting.**
* A linearly ordered quiver `(B, ≺)` has the companion `U_{(B,≺)}`: upper unitriangular in the order `≺`, with
  `U_ij = −b_ij` for `i ≺ j`.
* It is the Gram matrix of the exceptional sequence `(e_1,…,e_n)` for the form `⟨e_i,e_j⟩ = U_ij`.
* The signed braid group acts on such sequences, and so on companions:
  * `σ_i` swaps entries `i, i+1` and reflects the moved one;
  * `ρ_i` negates entry `i`.
* NT, Thm "proper mutation braid group": if `(+)_{i_k}` holds with partner `i_j`, then
  `U_{μ⁺_{i_k}(B)} = ρ_j σ_{j−1}⋯σ_k U_B`. NT, Prop "wiggles": a wiggle acts as `σ_k`, by conjugation with a
  transposition.

**Lemma (rotation = τ).**
* **Hypotheses.** `R` is connected, acyclic and upper labelled, and vertex `1` is a source.
* **Conclusion.** `(+)_1` holds with partner `n`. The proper mutation `μ⁺_1` is the source reflection with the new
  order `2 ≺ ⋯ ≺ n ≺ 1`, and
  $$U_{(\mu_1R,\;2\prec\cdots\prec n\prec 1)} = \tau(U_R),\qquad \tau := \rho_n\sigma_{n-1}\cdots\sigma_1 .$$
* **Direct check.** Braiding `e_1` past `e_2,…,e_n` gives `(s_{e_1}e_2, …, s_{e_1}e_n, e_1)`, and `ρ_n` turns the
  last entry into `−e_1`. These are the c-vectors after the source mutation, `c_k = e_k + b_{1k}e_1` and
  `c_1 = −e_1`, in the new order.
* **Reading.** `τ` is a cyclic shift followed by one sign (NT, Prop "cyclic shifts").

**Theorem (canonical companions).**
* **Hypotheses.** `B` is skew-symmetric, connected, wild and mutation-acyclic. `𝒮(B)` is the set of slope
  references in its class, each listed by increasing slope. That listing is an upper labelling, so `U_R` is
  defined.
* **Conclusion.**
  1. Up to relabelling, `{U_R : R ∈ 𝒮(B)}` is a single orbit of `⟨τ⟩` acting modulo wiggles, with at most `n`
     members. Wiggles account for ties in slope: tied vertices carry no arrows between them, and their
     simultaneous rotation is a product of `τ` with wiggles.
  2. One member is computable in polynomial time (`SLOPEREF-PROOF.md`, Step 4).
  3. For `B, B′` both of this kind: `B ~ B′` iff a slope reference of `B′` is isomorphic, as a weighted digraph, to
     a member of the orbit. That is at most `n` isomorphism tests.
  4. The slope order is a linear extension of the acyclic `R`, hence totally linearly proper (NT, main theorem;
     [Ne] in the skew-symmetric case). Rotations are proper mutations. So the orbit lies in the proper mutation
     class of `(B, ≺_B)`, where `≺_B` is the totally proper order of `B` (unique up to wiggles and cyclic
     shifts, [FN, Thm 2.16]).
* **Proof.** Conclusion 1 follows from `SLOPEREF-PROOF.md` (Steps 2–3: the slope references are the window cuts,
  and consecutive cuts differ by rotations at the minimal-slope source) together with the Lemma. Conclusions 2–4
  are as cited.

**Lean status.**
* `tau_companion` (`BraidCompanion.lean`) is the Lemma.
* `slopeRef_refl_rotations` (`SlopeRefRot.lean`) is conclusion 1 of the Theorem within a reflection class.
* Both use standard axioms only.
* The step from the reflection class to the mutation class is Caldero–Keller, **now formalized** (2026-12-07): `CK.calderoKeller`; the canonical-companion theorem over the mutation class is `CK.canonical_companions`, `CK.slopeRefs_in_class`, `CK.mutEquiv_iff_rotation`; the GI lower bound is `CK.mutEquiv_quiverOfGraph_iff`; Corollary 1 of the braid note is `CK.cor1`, `CK.braidOrbit_iff_mutEquiv`. Upper bound in Lean (2026-12-07): `GIUp.mutEquiv_reduces_to_iso` (oracle = weighted-quiver isomorphism; cost (n+s+3)^274, ≤ n³ oracle calls; canonical form = unique-source reflection representative instead of slope references). **Main theorem in Lean (2026-12-07): `GIUp.meq_polyEquiv_GI`** — both directions in the library's cost model: upper bound with a GI oracle (≤ n² calls, binary-degree edge gadgets), lower bound GI → mutation equivalence (`join4` to minimum degree ≥ 3, then `quiverOfGraph` + Caldero–Keller), standard axioms only.

**Remark (relation to NT).**
* NT write (l.993) that no algorithm or canonical representative is known for the signed braid orbit of a
  companion. For connected wild mutation-acyclic quivers, the theorem gives canonical representatives of the
  *proper mutation class*: the `τ`-orbit of slope-reference companions.
* Fixing labels needs a canonical labelling of a weighted digraph. That is quasi-polynomial (Babai's canonical
  forms), and our lower bound shows it is GI-hard.
* **Open.** This does not decide equality of braid orbits, which contain companions of all complete exceptional
  sequences. Whether the braid orbit of an acyclic companion determines the mutation class is plan item 2.2
  (`docs/skew-symmetrizable/PLAN.md`).
* **Finite/affine components.** Trees: all orientations, canonical up to isomorphism. `Ã_n`: the class is fixed
  by `{p, q}`; take the orientation with the `p` clockwise arrows consecutive.

## Points to check
1. **Weighted DAG isomorphism to GI.** Cite the standard reduction, with gadgets for arrow multiplicity and
   direction.
2. **Finite/affine flip classes.**
   * Trees: all orientations are reflection equivalent (standard: Bernstein–Gelfand–Ponomarev).
   * `Ã_n`: classes are given by `{p, q}` (standard: the number of arrows in each direction).
   * Cite both.
3. **Certificate output.** Make `decidePoly` return the acyclic quiver, and state its polynomial size bound.
   Entries are bounded via `smallSeed` (`|q_ij| ≤ n + n(1+M)^n`, i.e. polynomial bit size).
4. **The slope-reference citations** (`SLOPEREF-PROOF.md`, points 2–3).
5. **NT citation.** The canonical-forms section cites the unpublished Neville–Thomas paper. Ask Scott before
   citing, and check its theorem numbers in the final version.
6. **Is the problem in GI even without the promise that `B` is mutation-acyclic?** No: the general problem is
   not known to be decidable. Our statement keeps the promise, and checking it is part of the algorithm
   (`decidePoly` on `B`).

## Possible extras
* **Lean.** A Lean statement of the upper bound, relative to an abstract isomorphism oracle, is plausible on top
  of `decidePoly`, `relSeed` and `slopeRef_within`.
* **Structure-preserving isomorphisms.** Is there a version of the problem where the relabelling must preserve
  a given structure?

## References to verify (from memory)
* **Caldero–Keller**, *From triangulated categories to cluster algebras II*, Ann. Sci. ÉNS 39 (2006), Thm 4.
* **Bernstein–Gelfand–Ponomarev**, *Coxeter functors and Gabriel's theorem* (1973): reflection functors; all
  orientations of a tree are reflection equivalent.
* **Auslander–Platzeck–Reiten** (1979): APR tilting. **Happel**, *Triangulated categories in the
  representation theory of finite-dimensional algebras* (1988): slices in `ℤQ`, and derived equivalences moving
  slices.
* **Assem–Simson–Skowroński**, *Elements of the Representation Theory of Associative Algebras*, vol. 1, ch. VIII
  (sections in translation quivers).
* **Booth–Colbourn**, *Problems polynomially equivalent to graph isomorphism* (1979): directed and multigraph
  variants.
* **Babai**, *Graph isomorphism in quasipolynomial time* (2016).

## Note on the single-parameter question (2026-11-29)
Slope references do not directly give the walls of the input's descent. They live in the class's acyclic seeds,
which are only found after a successful descent. The barrier of `PROVER-PROMPT-SINGLE.md` (the transport `L`, and
so the heights of `|κ₋/κ₊|`, is unknown) remains. A rational `s` makes the field degree `n`, but its margin
needs the same heights.
