# Paper plan: deciding mutation equivalence when one quiver is mutation-acyclic (2026-11-29)

## Target theorem
Given skew-symmetric `B, B'` (n vertices, entries of bit size `≤ s`), with `B` mutation-acyclic, decide whether
`B` and `B'` are mutation equivalent (`MutEquiv`: mutations followed by a relabelling).
* **Labelled version** (no relabelling): aim for polynomial time.
* **Unlabelled version:** aim for a polynomial-time reduction to isomorphism of two acyclic quivers, i.e. weighted
  digraphs. That gives quasi-polynomial time by Babai, and it is at least as hard as tree-free graph isomorphism
  in the worst case (hardness to check).

## What we already have
* **Exponential decidability without Caldero–Keller (Lean):** `decideME_iff` (RelCert.lean), Theorem D.
* **Reflection proximity (Lean):** `relSeed` and `slopeRef_within`. For acyclic `Q` and `B` in its class, a
  certified acyclic quiver of `B` is within `n²` sink/source reflections plus a relabelling of `Q`. Every
  connected wild acyclic quiver is within `n²` reflections of a **slope reference**: an acyclic quiver whose
  Perron ratios satisfy `y_b < ρ²·y_a` for all `a, b`.
* **Polynomial certificates:** `decidePoly`. Its wild branch returns an acyclic `Q_Γ` (the Speyer–Thomas
  certificate's quiver); its finite/affine branch returns an explicit mutation sequence to an acyclic quiver.
  To do: expose the certificate, not just the Boolean.
* **Flip classes** (writeup, flip potential): the orientations in the sink/source class of `O₀` are the `O_k` for
  `k : V → ℤ` with `k(x) − k(y) ∈ {0,1}` on arrows, found by breadth-first search.

## Proof route
1. **Certificates.** Run `decidePoly` on `B` and `B'`. If `B'` is not mutation-acyclic, answer NO
   (mutation-acyclicity is a class invariant). Otherwise extract acyclic quivers `Q` (from `B`) and `Q'` (from
   `B'`). Split into components, and match components between `B` and `B'`; components must correspond under
   any equivalence.
2. **Wild components: canonical slope references.**
   * Move `Q` to a slope reference `R` by `≤ n²` source steps (`slopeRef_within`; make it a computable
     procedure).
   * **To prove:** the slope references of a reflection class form a small, enumerable set (conjecturally
     the `≤ n` cyclic "rotations" of one window), computable from any one of them in polynomial time.
   * Then `B ~ B'` iff `R'` is a relabelling of one of `R₁,…,R_k` (unlabelled), or equal to one (labelled).
3. **Finite/affine components.** The reflection class of a Dynkin or affine acyclic quiver is determined by the
   underlying graph plus the flip class (Pretzel: circulation on cycles; only `Ã_n` has cycles).
   * Labelled: compare graphs and circulations. Polynomial.
   * Unlabelled: isomorphism of small structures. Dynkin and affine diagrams are classified, but we can stay
     classification-free via canonical flip-class representatives.
4. **Complexity.**
   * Labelled: polynomial.
   * Unlabelled: polynomially many isomorphism tests of weighted acyclic quivers. That is quasi-polynomial
     (Babai), or one canonical-form computation per side.

## Points to verify before writing
* **Labels in Caldero–Keller.** Does reflection equivalence hold without relabelling when the mutation
  equivalence has none? Is the relabelling in `ReflWithin` forced? (Relevant only to the labelled version.)
* **Slope references.** Uniqueness up to rotation, and the enumeration bound (step 2). This is the main new
  mathematics. **Drafted in `SLOPEREF-PROOF.md`** (window cuts are slices by Theorem M; every slope reference is
  a window cut via Caldero–Keller, the reflection–slice correspondence and the transport constant). Remaining:
  citations for the section characterization and the reflection–slice correspondence.
* **Isomorphism.** Is the unlabelled problem GI-hard (reduction from graph isomorphism via suitable acyclic
  quivers)? And is it GI-complete, i.e. does canonical form plus enumeration give a GI reduction?
* **Components.** Matching under relabelling is a bipartite matching of isomorphic components. Polynomial
  given the isomorphism oracle.

## Possible extras
* **Lean.** The labelled version could be formalized on top of `decidePoly`, `relSeed` and the slope-reference
  results.
* **Connection.** The `n^O(log n)` graph isomorphism projects (`~/math/GraphIsomorphismLog2`, `~/math/gi-practical`).
