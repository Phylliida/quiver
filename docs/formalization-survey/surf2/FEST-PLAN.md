# Plan: the Felikson–Shapiro–Tumarkin classification of mutation-finite quivers in Lean (SURF2, Part 4)

Sources: [FeST] Felikson–Shapiro–Tumarkin, *Skew-symmetric cluster algebras of finite mutation type*, JEMS 14 (2012),
arXiv 0811.1703 (`docs/papers/fst-mutfinite-0811.1703/src/quivers41.tex`); [FST] Fomin–Shapiro–Thurston, Acta Math
201 (2008), §13 (block decompositions). Library state: `Surfaces/` + `Surfaces2/` (dart model; B(T) of ideal and
tagged triangulations; flips = mutations; flip-connectivity mod MCG for all surfaces; Prop 4.10, 12.3, 7.10, Lemma
9.7; mutation-finiteness of B(T), Cor 12.2).

## 0. Target statements
* **[FeST, Main Theorem = Thm 6.1 + FST Thm 13.3]** A connected skew-symmetric `B` of size `n ≥ 3` with finite
  mutation class is (i) `B(T)` for a (tagged) triangulation `T` of a bordered surface, or (ii) mutation equivalent to
  one of `E6, E7, E8, Ẽ6, Ẽ7, Ẽ8, E6^(1,1), E7^(1,1), E8^(1,1), X6, X7`.
* Converse (already in the library for (i)): `B(T)` is mutation-finite (`mutationClass_finite`); for (ii): finite
  mutation classes of the 11 exceptional quivers (finite certified enumeration, see M7.5).
* **[FeST, Thm 2.6 = `less3`]** `n ≥ 3`: mutation-finite ⇔ every quiver in the class has all `|b_ij| ≤ 2`.
  (⇒ via the rank-2 Markov-type growth `(a,b,c)` with an entry ≥ 3; ⇐ is the definition of finiteness for bounded
  entries.) Prerequisite for everything below; check `FNPair/`, `Markov*`, `Bounds.lean` for existing pieces.

## 1. Block calculus (FST §13 Def 13.1, FeST Def 4.1) — milestone M7.1 (~800 lines)
* `Block` = the six block types I, II, IIIa, IIIb, IV, V (as small `Mat k` with outlet sets) plus the single vertex.
* `BlockDecomp B`: a family of blocks, an injective-on-dead-ends map of block vertices to `Fin n`, outlets glued
  along a partial matching (never two outlets of one block), and `B = Σ (block matrices pushed forward)`
  (opposite arrows cancel, equal arrows add to weight 2); disconnected case: orthogonal union.
* Lemmas: decomposability is invariant under relabelling; a full subquiver of a decomposable quiver need NOT be
  decomposable in general, but deleting a dead end or an outlet of a block yields a decomposable quiver (used in
  §5 "razval" lemmas) — prove the precise deletion lemmas [FeST, Lemma 5.3 ff.].

## 2. Block-decomposable ⇒ surface quiver (FST Thm 13.3, "⇐" direction of the dictionary) — M7.2 (~1500 lines)
* **Plan (first formalization target).** From a block decomposition build a dart gluing: each block type is the
  adjacency quiver of a small triangulated "puzzle piece" (the correspondence block type ↔ piece is [FST, §13,
  proof of Thm 13.3]; re-derive it from the LaTeX source before coding: pieces are an ordinary triangle and the
  pieces containing self-folded triangles). Outlets = the sides of the piece that are glued to other pieces. Gluing two
  outlets = gluing the two boundary sides (dart `α`). Result: a `Gluing D` with `B(G) = B` (block sum = dart sum
  of `Gluing.Bmat`, since `Bmat` is a sum over triangles of local contributions and `π` only acts inside puzzle
  pieces). Connectedness from the connected quiver. Lean: `Gluing` on `Σ pieces, darts of piece`, `α` from the
  matching; the identity `Bmat = block sum` by splitting `Finset.sum` over pieces (cf. `Flip.sum_split`).
* Dictionary direction "surface ⇒ decomposable": every `B(T)` is block-decomposable (each triangle / self-folded
  pair is a block). Needs the puzzle-piece decomposition of an ideal triangulation (FST Rem 4.2): group each
  self-folded triangle with its outer triangle. ~600 lines.
* Tagged version: by Lemma 9.3 tagged `B(T) = B(T°)`, so nothing new.

## 3. Minimal non-decomposable quivers have ≤ 7 vertices (FeST Thm 5.2) — M7.3 (largest; ~10k lines)
* FeST §5: long case analysis on block decompositions of `S \ u` for minimal non-decomposable `S`, `|S| ≥ 8`,
  using Lemmas 5.3–5.10 (structure of leaves, "razval" Lemmas 5.4/5.5 producing a decomposition of `S` from
  decompositions of two proper subquivers). Formalization strategy: state each lemma over `BlockDecomp`, keep
  the combinatorics on finite types (`Fin k` neighbourhoods of a vertex have ≤ 2·deg vertices); many subcases
  are finite and can be discharged by `decide` on small explicit quivers (no `native_decide`).
* Risk: the paper's figures carry part of the argument; each case must be re-derived.

## 4. Small mutation-finite quivers (FeST Thm 5.11, §6) — M7.4 (certified computation, ~3k lines + data)
* Enumerate all mutation-finite classes of order ≤ 7 by the paper's inductive procedure: attach a vertex with
  edge weights ≤ 2 to one representative per class. Certificates: (a) finiteness: an explicit finite set of
  matrices closed under all mutations (checked by `decide` per matrix; use `Tang.gmutate`, compact encoding as in
  `COQ3/EllCert.lean`); (b) infiniteness: a mutation sequence reaching an entry ≥ 3 (then `less3`).
* Non-decomposability of `X6`, `E6` ([DO, Prop 4, 6]): finite search over block decompositions of a 6-vertex quiver
  (decidable: bounded number of blocks), by `decide`.
* Then Cor 5.12 (`contmin`): every mutation-finite non-decomposable quiver contains a subquiver mutation-equivalent
  to `X6` or `E6`.

## 5. Extension and termination (FeST Lemma 6.4, §6) — M7.5 (~2k lines + data)
* Lemma 6.4: a proper subquiver can be replaced by any mutation-equivalent one inside a mutation-equivalent quiver
  (mutate only at the subquiver's vertices; the full subquiver mutates as the submatrix — `Tang.gmutate_submatrix`).
* Orders 7–10 by attaching vertices to `X6, E6`-containing classes (certificates as in §4); order 11: no
  mutation-finite extension of `E8^(1,1)` (finite check) ⇒ no non-decomposable mutation-finite quiver of order ≥ 11.
* Conclude Thm 6.1, then the Main Theorem with §2.

## 6. Order of work / what is formalizable now
1. `less3` (if not already present) and the `BlockDecomp` definitions (M7.1).
2. M7.2 "block-decomposable ⇒ B(T)" via puzzle pieces — complete piece, uses only `Surfaces/`.
3. M7.4/M7.5 certified enumerations (independent of §3; large but mechanical).
4. M7.3 last (bulk of the paper).
Status (2026-12-08, SURF2): plan only; Parts 1–3 of SURF2 (all surfaces flip-connected, tagged Lemma 9.7 /
Prop 7.10, FN Prop 16.10) used the available time (see journal `agents/SURF2.md`).
