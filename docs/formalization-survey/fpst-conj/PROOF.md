# The FPST Main Conjecture: what is proved (agent FPCONJ, 2026-12-07)

**Sources.** [FPST] S. Fomin, P. Pylyavskyy, E. Shustin, D. Thurston, *Morsifications and mutations*,
J. London Math. Soc. 105 (2022), arXiv:1711.10598 (numbering of `docs/papers/fpst-morsifications-1711.10598/fpst14.tex`).
[C] R. Casals, *Monodromy of plane curve singularities and quiver mutation*, arXiv:2608.12484.
[Ma] H. Matsumoto, *Générateurs et relations des groupes de Weyl généralisés*, C. R. Acad. Sci. Paris 258 (1964);
J. Tits, *Le problème des mots dans les groupes de Coxeter*, Symposia Math. 1 (1969).
Previous notes: `../fpst/DECIDABILITY-NOTE.md` (agent FPC), `../fpst/EULER-NOTE.md` (agent FPA).
Scripts: `scripts/` (this folder). Lean: `lean/QuiverMutation/FPSTConj/`.

**Rule.** Only proved statements are stated as results. Literature theorems used are published (or, for [C],
the arXiv proof; flagged where used). Nothing is stated relative to a conjecture; where the Main Conjecture remains
open this is said explicitly (§6).

**Main Conjecture** [FPST, Conj. 5.5]. For real morsifications of real isolated plane curve singularities:
same complex topological type ⟺ the quivers (FPST Def. 4.2) are mutation equivalent (quivers up to simultaneous
reversal of all arrows, FPST Def. 4.1).

## 0. Summary of results

1. **Scannable divides as words; their quivers in closed form (Lean).** A scannable divide [FPST, Def. 11.1] is
   encoded by its event word (left caps, crossings, right caps). Its A'Campo–Gusein-Zade diagram and quiver have an
   explicit closed form (Prop. 1.1; Lean `FPSTConj.scanQuiver`, `scanAG`, `scanAG_quiver`).
2. **FPC's Lemmas A and D for all `n` (Lean).** The quivers of the `A_n` and `D_n` divides of [FPST, Prop. 18.7]
   are exactly the matrices `pathAlt n` / `dq m c` / `dtails n` used in `FPSTData` (Lean `Chain.quiver_eq`,
   `DDiv.*`).
3. **A correction to [FPST, Rem. 12.3].** For FPST's plabic fence `Φ(D)` (every node ↦ `σ_l τ_l`) the quivers
   `Q(Φ(D))` and `Q(D)` are in general *not* equal (only mutation equivalent, as guaranteed by [FPST, Prop. 6.12]).
   They are equal for the fence `Φ₁(D)` in which a node at level `l` becomes `σ_l τ_l` for odd `l` and `τ_l σ_l`
   for even `l` (Prop. 2.2; Lean `ScanDivide.quiver_qequiv_phi1`). (The results of FPST that use Rem. 12.3 only
   need mutation equivalence.) Combined with FPST Lemma 12.6 (Lean `qequiv_bww`): for every valid scannable divide
   `D`, `Q(D)` is mutation equivalent to the fence (Casals) quiver of its braid word `β(D)` (Lean
   `ScanDivide.quiver_qequiv_beta`).
4. **(⇒) for the quasi-homogeneous singularities `x^a + y^b`, all `a, b ≥ 2`, on the Lissajous and wiring divides
   (paper; certificates; Lean for the two Lissajous colourings, all `a, b`: `FPSTConj.liss_qequiv`).** `Q(Lissajous(a,b;0)) ~ Q(Lissajous(a,b;1))` for all `a, b` and
   `Q(Wiring(a,b;c)) ~ Q(Lissajous(a,b;c+1))` whenever `b | a` (Thm 3.1). In particular all the pairs left open in
   `../fpst/DATA.md` §4 — `(5,5), (6,4), (6,6), (8,4), (9,3), (10,4), (12,3)` — are settled for these divides, with
   explicit mutation sequences checked step by step (`scripts/pipeline.py certs`, §3.4).
5. **What is open.** (⇒) for arbitrary morsifications needs that every morsification divide is triangle-move
   equivalent to a scannable one and that the braids are positive-isotopic ([FPST, Conj. 14.10, Conj. 13.2];
   [FPST, Problem 14.8]); (⇐) beyond [C]; see §6.

## 1. Scannable divides as event words

A scannable divide `D` with `k` strands [FPST, Def. 11.1] is drawn in a rectangle so that all vertical tangencies
are U-turns at `x = a₁` (from the right) or `x = a₂` (from the left). Scanning left to right we meet: the left caps
(strands `l, l+1` joined; pairwise non-adjacent levels), the nodes (strands `l, l+1` cross), the right caps. The
**event word** `ev 0, …, ev (N-1)` records each event by its level and kind. (Isotopy within the class of drawings
with `k` strands only commutes events at levels differing by `≥ 2`.)

**Proposition 1.1 (AΓ-diagram of a scannable divide).** The nodes of `D` are the node events. The (bounded) regions
of `D` are exactly the open intervals between two consecutive events at the same level `l` (they lie between strands
`l` and `l+1`); write a region as `(prv e, e)` by its right end event `e`. A region at level `l` is `⊕` iff `l` is
even (checkerboard colouring, up to the global swap). The edges of `AΓ(D)` [FPST, Def. 3.1] are:
(i) a node `x` at level `l` and each of the two level-`l` regions ending resp. starting at `x`, and each of the
level-`(l±1)` regions whose interval contains `x` (one corner each);
(ii) a level-`l` region and a level-`(l+1)` region whose intervals overlap (one shared `1`-cell).
Consequently `Q(D)` (orientation `● → ⊕ → ⊖ → ●`, [FPST, Def. 4.2]) is `scanQuiver ev N` (Lean, `Scan.lean`).

*Proof.* Between two consecutive events at levels in `{l−1, l, l+1}` the strands `l` and `l+1` are horizontal
segments, so the complement of `D` in the strip `a₁ < x < a₂` between strands `l` and `l+1` is cut exactly at the
level-`l` events (a node at level `l` pinches the strip; a cap closes it); an event at level `l ± 1` only moves strand
`l` or `l+1` through a node, which becomes a corner of the region. A component before the first (after the last)
event at level `l` continues beyond `x = a₁` (`x = a₂`) to the boundary of the disk, because no cap at level `l`
closes it; components below strand `1` and above strand `k` meet the boundary. Distinct intervals are distinct
regions (a bounded interval is closed off inside the strip). Two regions share a `1`-cell iff they lie on the two
sides of a piece of strand `l+1`, i.e. iff they are at levels `l` and `l+1` and their intervals overlap; the overlap
contains no event at level `l` or `l+1`, so it is a single `1`-cell. The corners of a level-`l` region are its two end
nodes (if they are nodes) and the nodes on its upper and lower boundary strands inside its interval, i.e. the level
`l ± 1` nodes in the interval. Regions at adjacent levels are adjacent, regions at the same level meet only at
opposite quadrants of a node, so the colouring by the parity of the level is the checkerboard colouring. ∎

The closed form was also checked against an exact computation of `Q(D)` from polylines (planar arrangement, faces,
corners; `../fpst/scripts/divides.py`) on 717 random valid scannable divides with `k ≤ 6` strands
(`scripts/scan.py`).

**Families.** `chain K EL ER` (2 strands, `K` crossings, caps iff `EL`/`ER`) are the `A_n` divides of
[FPST, Prop. 18.7] (`n = 2K + EL + ER − 1`); `dDiv K EL ER j` (3 strands: the chain crossed by a line between its
`j`-th and `(j+1)`-st crossings) are the `D_n` divides; `Lissajous(a,b;c)` has `b` strands, left caps `P_c`, columns
`P_{c+1}, P_{c+2}, …, P_{c+a−1}`, right caps `P_{c+a}`, where `P_q` = the levels in `[1, b−1]` of parity `q`
(derived from [FPST, Def. 16.1]: black squares of the `(b−1)×(a−1)` checkerboard become crossings at level
`row + 1`; white squares in the first/last column keep their outer vertical side, a cap); `Wiring(a,b;c)` has `b`
strands, no caps, columns `P_{c+1}, …, P_{c+a}` ([FPST, Def. 16.3]).

**Lemma A (Lean `FPSTConj.Chain.quiver_eq`).** `Q(chain K EL ER)` is `pathAlt n` (if `EL`) or `−pathAlt n`, after
the relabelling along the path. **Lemma D (Lean `FPSTConj.DDiv`).** If the line cuts a region (`EL ∨ j ≥ 1` and
`ER ∨ j < K`), `Q(dDiv K EL ER j) = dq m c` exactly (`m = 2K + EL + ER`, `c = EL + 2j − 1`); the tails cases give
`∓dtails n`. (Proofs: §4.)

## 2. Plabic fences and the corrected Remark 12.3

FPST double plabic fences [FPST, Def. 12.1]: a word in `σ_l` (connector with black bottom) and `τ_l` (black top).
Its quiver [FPST, Def. 6.8] has the internal faces as vertices. **Closed form (Lemma 2.1).** Internal faces are the
intervals between consecutive same-level letters, recorded by the right letter `e` (left letter `prv e`). For faces
`e, f`: if `prv f = e` (consecutive, same level) there is one arrow across the connector `e`, `e → f` iff `e` is a `σ`;
if `lvl f = lvl e + 1` and the intervals overlap, exactly one horizontal edge of strand `lvl f` separates them, from
`u = max(prv e, prv f)` to `v = min(e, f)`; its end at `u` (resp. `v`) is white iff it is the top of a `σ` or the bottom
of a `τ`; white–black gives `e → f`, black–white `f → e`; no other pairs of internal faces share an edge, and no
2-cycles occur. (*Proof:* the vertices on strand `s` are the ends of the connectors at levels `s−1, s`; two internal
faces at levels `s−1`, `s` share exactly the edges of strand `s` inside the overlap of their intervals, and the overlap
contains no connector at level `s−1` or `s`, hence exactly one edge. Orientation: black endpoint on the right of the
arrow. ∎) Lean: `FPSTConj.fq`, `fenceQuiver` (`Fence.lean`). Checked against Casals' Def. 4.6 for `σ`-words (500/500)
and against `Q(D)` (`scripts/fence2.py`).

**Proposition 2.2 (corrected [FPST, Rem. 12.3]).** Let `D` be a scannable divide and let `Φ₁(D)` be the fence word
obtained by replacing every cap at level `l` by `σ_l` and every node at level `l` by `σ_l τ_l` if `l` is odd and by
`τ_l σ_l` if `l` is even. Then `Q(Φ₁(D)) = Q(D)` exactly (with the colouring of Prop. 1.1), under the bijection
node `x` ↦ the face between the two letters of `x`, region `(prv e, e)` ↦ the face ending at the first letter of `e`.
For FPST's `Φ(D)` (all nodes `σ_l τ_l`), `Q(Φ(D)) = μ_S(Q(D))` where `S` is the set of node faces at even levels
(pairwise non-adjacent, so the mutations commute): replacing `τ_l σ_l` by `σ_l τ_l` is a square move.

*Proof.* Faces: the node face of `x` (between its two letters), and for every event `e` with `prv e` defined the face
from the last letter of `prv e` to the first letter of `e`; this is the region `(prv e, e)`. Entries: (a) node face
`x` (level `l`) and the region face ending at `x` (left neighbour, shared connector = first letter of `x`) and the region
face starting at `x` (shared connector = second letter of `x`): with the parity rule the first letter is `σ` iff `l`
odd, so the arrow is `region → node` iff `l` is odd, i.e. iff the region is `⊖` — as `⊖ → ● → ⊕` in [FPST, Def. 4.2];
the second letter is `τ` iff `l` odd: arrow `node ← region` iff `l` odd ✓. (b) node face `x` and a level-`(l+1)`
region face containing `x`: the separating edge runs on strand `l+1` between the tops of the two letters of `x`;
`(σ,τ)` (odd `l`) gives white–black, `x → region`; the region is at even level `l+1`, `⊕` ✓; even `l` reversed ✓;
level `l−1` analogous with the bottoms. (c) a level-`l` and a level-`(l+1)` region face with overlapping intervals:
the separating edge has ends `u, v` which are letters of events at levels `l`, `l+1`; going through the four cases
(`u` from level `l` or `l+1`, `v` from level `l` or `l+1`) with the parity rule, the arrow is `⊕ → ⊖` in each case;
non-overlapping pairs and node–node pairs share no edge. Verified exhaustively on random words (1000/1000,
`scripts/fence2.py`, `test_phi_par_fail`). For `Φ(D)`: a square move at a node face exchanges `σ_l τ_l ↔ τ_l σ_l`
and is the mutation at that face (Lemma 2.3(c)). For FPST's own example (the divide of Fig. 27 with fence word
`σ₂σ₁τ₁σ₂τ₂σ₁τ₁σ₂`, Fig. 28; events `L = [2]`, nodes `1, 2, 1`, `R = [2]`) `Q(Φ(D))` and `Q(D)` are not isomorphic, even
up to reversal (and in 123 of 300 random scannable divides they are not). ∎

**Lemma 2.3 (moves; FPST Lemma 12.6, Prop. 12.7, Prop. 13.11 proofs).** With faces keyed by right letters:
(a) exchanging adjacent letters at levels differing by `≥ 2`, or at adjacent levels with different types, relabels the
quiver by the transposition of the two keys (isotopy / flip move);
(b) changing the type of the first or of the last letter of the word does not change the quiver;
(c) exchanging adjacent `σ_l τ_l ↔ τ_l σ_l` is the mutation at the face between them (square move);
(d) `σ_i σ_{i+1} σ_i ↔ σ_{i+1} σ_i σ_{i+1}` (and the `τ` version) at positions `p, p+1, p+2` is the mutation at the face
ending at `p+2`, followed by the transposition of the keys `p, p+1` (FPST Prop. 12.7: flips and one square move);
(e) adding a strand `k+1` and one letter `σ_k` anywhere (positive Markov move) does not change the quiver.
These are standard [FPST §§6, 12, 13]; with the closed form they are direct checks (all verified exhaustively on
random words, `scripts/fence2.py test_moves`: 0 failures in 4000 trials per move). Lean: (a) `fq_tsw`,
(b) `fq_last`, `fq_first`, (c) `fq_square` (entrywise identities for the closed form `fq`); as mutation
equivalences of fence quivers of words: `qequiv_swap_diff`, `qequiv_swap_far`, `qequiv_setLast/First`; derived:
`qequiv_push`, **`qequiv_bww`** (FPST Lemma 12.6), **`qequiv_cyclic`** (cyclic shifts, FPST Prop. 13.11),
`qequiv_moveFront`, `qequiv_revBlock(s)`, `qequiv_rotate`, `qequiv_delete`/`qequiv_emb` (isolated letters).
Prop. 2.2 in Lean: `phi_qequiv` (doubled word) and **`ScanDivide.quiver_qequiv_phi1`**; with Lemma 12.6:
**`ScanDivide.quiver_qequiv_beta`**: for every valid scannable divide `D`, `Q(D)` is mutation equivalent to the
fence quiver of the `σ`-word `β(D) = left·bulk·right·klub`. (d) braid move and (e) Markov move: not formalized.

## 3. (⇒) for quasi-homogeneous singularities

### 3.1 Statement

**Theorem 3.1.** Let `a, b ≥ 2`.
(i) `Q(Lissajous(a,b;0))` and `Q(Lissajous(a,b;1))` are mutation equivalent.
(ii) If `b | a`, then `Q(Wiring(a,b;c))` and `Q(Lissajous(a,b;c+1))` are mutation equivalent (`c ∈ {0,1}`).
Hence all quivers of these divides of `x^a + y^b` (a single real form when `a` or `b` is odd, two real forms when both
are even; [FPST, §16]) are mutation equivalent.

### 3.2 Braids of the families

`β(D) = left(D) · bulk(D) · right(D) · klub(D)` [FPST, Def. 11.3]. Write `A(p, n) = P_p P_{p+1} ⋯ P_{p+n−1}` (`n`
alternating blocks; each block is a product of commuting generators).

**Lemma 3.2.** Up to commutations of generators `σ_i σ_j = σ_j σ_i` (`|i−j| ≥ 2`):
`β(Lissajous(a,b;c)) = A(c, 2a) = (P_c P_{c+1})^a` and `β(Wiring(a,b;c)) = A(c+1, a) · A(c+a, a)`.
*Proof.* Lissajous: left `= P_c`, bulk `= P_{c+1} ⋯ P_{c+a−1}`, right `= P_{c+a}`, klub `= P_{c+a−1} ⋯ P_{c+1}`; the
parities `c, c+1, …, c+a, c+a−1, …, c+1` alternate along the whole word (and cyclically). Wiring: bulk
`= P_{c+1} ⋯ P_{c+a}`, klub = its reverse. (Checked for `a ≤ 8, b ≤ 6`: `scripts/qh_braids.py`.) ∎

**Lemma 3.3 (`K(b)`).** `A(0, b) = A(1, b)` in the positive braid monoid `B_b^+` (= `Δ`, the half twist).
*Proof.* In `S_b`, a block `P_q` swaps the positions `(l, l+1)`, `l ≡ q`. Follow the strand starting at position `i`:
at step `t` it moves up iff `x + t ≡ p` (mod 2), and this parity is preserved by a move, so it moves monotonically up
(if `i ≡ p`) or down until it reaches position `b` (resp. `1`), pauses one step (its partner position is missing), then
moves the other way. After `b` steps it is at `b − (i−1)` in the first case and `1 + (b−i)` in the second: both
`b + 1 − i`. So the word `A(p,b)` represents the longest element `w₀`; it has `b(b−1)/2 = ℓ(w₀)` letters, hence is a
reduced word. By Matsumoto's theorem [Ma] two reduced words of the same element are related by braid relations
(commutations and `σ_iσ_{i+1}σ_i = σ_{i+1}σ_iσ_{i+1}`), which hold in `B_b^+`. ∎ (Explicit sequences of
`C(b,3)` braid moves for `b ≤ 6` are produced by `scripts/qh_braids.py`.)

### 3.3 Proof of Theorem 3.1

All Lissajous and wiring divides are scannable [FPST, §16]. By [FPST, Cor. 13.12] (published; proof via
Lemma 12.6, Props. 12.7, 13.11 and 6.12), scannable divides with positive-isotopic braids have mutation equivalent
quivers. Positive isotopy [FPST, Def. 13.1] allows braid relations and cyclic shifts.
(i) `(P_0 P_1)^a` and `(P_1 P_0)^a` differ by cyclic shifts (move the letters of the first block `P_0` to the end one
at a time). (ii) `β(W(a,b;c)) = A(c+1, a) · A(c+a, a)`. Write `a = mb`. The second factor is
`A(c+a, b) · A(c+a+b, b) ⋯ A(c+a+(m−1)b, b)`. Applying Lemma 3.3 to each of these `m` factors replaces
`A(q, b)` by `A(q+1, b)`, so the second factor becomes `A(c+a+1, a)`, and
`β(W) = A(c+1, a) · A(c+a+1, a) = A(c+1, 2a) = β(Lissajous(a,b;c+1))` in `B_b^+` (the parities now alternate across
the junction because `c+a` and `c+a+1` differ by one). ∎

(For (i) with `a` or `b` odd this is also Lemma M (mirror symmetry, FPC); for `a, b` both even (i) relates the two
real forms, e.g. `(4,4)`: two intervals + a circle vs two circles.)

### 3.3' Lean

Part (i) of Theorem 3.1 is a Lean theorem for all `a, b`: `FPSTConj.liss_qequiv a b : QEquiv (liss a b 0).quiver
(liss a b 1).quiver` (standard axioms), where `liss a b c` is the event word of the Lissajous divide (§1; checked
against the polyline construction of FPST Def. 16.1 in `../fpst/scripts/generators.py` for `a ≤ 7, b ≤ 6`: 76/76).
The proof is FPST's: `Q(D) ~ Q(Φ₁(D))` (Prop. 2.2), τ-pushing (Lemma 12.6), commutations within the blocks
`P_q`, cyclic shifts (Prop. 13.11) — all formalized from the closed form of the fence quiver, without using
FPST's results. Part (ii) (wiring) additionally needs the braid move (Lemma 2.3(d)) and `K(b)`; not formalized.

### 3.4 Explicit certificates

`scripts/pipeline.py certs` executes the moves of Lemma 2.3 on the fence words, starting from `Φ₁(D)`
(Prop. 2.2): τ-pushing to `β(D)` (FPST Lemma 12.6), commutations, cyclic shifts (FPST Prop. 13.11) and the braid
moves of Lemma 3.3, and checks after every single step that the quiver of the new word equals the predicted
(mutated, relabelled) matrix. Results (number of mutations in the composed sequence, all steps verified):

| pair | mutations |
|---|---|
| Liss(5,5;0) ~ Liss(5,5;1) | 104 |
| Liss(6,4;0) ~ Liss(6,4;1) | 120 |
| Liss(6,6;0) ~ Liss(6,6;1) | 200 |
| Liss(8,4;0) ~ Liss(8,4;1) | 231 |
| Liss(9,3;0) ~ Liss(9,3;1) | 200 |
| Liss(10,4;0) ~ Liss(10,4;1) | 378 |
| Liss(12,3;0) ~ Liss(12,3;1) | 374 |
| Wiring(5,5;0) ~ Liss(5,5;1) | 46 |
| Wiring(5,5;1) ~ Liss(5,5;0) | 48 |
| Wiring(6,6;0) ~ Liss(6,6;1) | 86 |
| Wiring(6,6;1) ~ Liss(6,6;0) | 86 |
| Wiring(8,4;0) ~ Liss(8,4;1) | 82 |
| Wiring(8,4;1) ~ Liss(8,4;0) | 84 |
| Wiring(9,3;0) ~ Liss(9,3;1) | 71 |
| Wiring(9,3;1) ~ Liss(9,3;0) | 72 |
| Wiring(12,3;0) ~ Liss(12,3;1) | 131 |
| Wiring(12,3;1) ~ Liss(12,3;0) | 130 |
| Wiring(4,4;0) ~ Liss(4,4;1) | 18 |
| Wiring(4,4;1) ~ Liss(4,4;0) | 18 |
| Wiring(6,3;0) ~ Liss(6,3;1) | 30 |
| Wiring(6,3;1) ~ Liss(6,3;0) | 29 |
| Wiring(6,2;0) ~ Liss(6,2;1) | 10 |
| Wiring(6,2;1) ~ Liss(6,2;0) | 12 |


## 4. Proofs of Lemmas A and D (Lean)

`Chain.quiver_eq`: all events at level 1, `prv e = e − 1`; node `x` is a corner of the regions ending at `x` and
`x+1`; all regions are `⊖`; labelling by half-positions (node `x ↦ 2x − EL`, region `e ↦ 2e − 1 − EL`).
`DDiv`: the events are at levels `2` (before the line) and `1` (after); closed forms `lvl_eq`, `prv_eq`, `NR_iff`,
`RR_iff`; labelling `posD` (`p, q ↦ 0, 1`, main path); then entrywise comparison with `dl`.

## 5. Lean status (see the agent journal for details)

| file | content | status |
|---|---|---|
| `AG.lean` | `AGDiagram`, `AGDiagram.quiver` (FPST Def. 4.2), `QEquiv`, `QEquivPM` | built |
| `Scan.lean` | event words, `prv`, `scanQuiver`, `scanAG`, `scanAG_quiver` (Prop. 1.1), `ScanDivide` | built |
| `LemmaA.lean` | `chain`, `Chain.quiver_eq` (Lemma A, all `K`), `chain_isSimpleDivideQuiver` | built |
| `LemmaD.lean` | `dDiv`; `DDiv.quiver_eq` (= `dq m c` exactly), `quiver_eq_tailsL` (= `−dtails`), `quiver_eq_tailsR` (= `dtails`) | built |
| `LemmaE.lean` | the 7 `E`-type matrices as quivers of explicit scannable divides (`decide`) | built |
| `Simple.lean` | `dDiv_isSimpleDivideQuiver`, tails versions (link to `FPSTData.IsSimpleDivideQuiver`) | built |
| `SwapPrv.lean` | `prv` under adjacent transpositions | built |
| `Fence.lean` | `fq` (Lemma 2.1), `fqLoc`, order invariance, `fq_tsw` (Lemma 2.3(a): far commutation / flip) | built |
| `Square.lean` | `fq_last`, `fq_first` (Lemma 2.3(b)), `fq_square` (Lemma 2.3(c): square move = mutation) | built |
| `Words.lean` | moves as `QEquiv` on fence words; `qequiv_push`, `qequiv_bww` (FPST Lemma 12.6), `qequiv_cyclic` | built |
| `Delete.lean`, `Embed.lean` | deleting isolated letters; `qequiv_congr` | built |
| `Phi.lean` | `phi_qequiv` (Prop. 2.2, doubled word), `Shape` | built |
| `PhiList.lean` | `ScanDivide.shape`, `quiver_qequiv_phi1`, `beta`, `quiver_qequiv_beta` | built |
| `Lissajous.lean` | `liss` (FPST Def. 16.1 as scan word), `liss_valid`, `liss_beta_qequiv`, `alt_rotate`, **`liss_qequiv`** | built |

## 6. What remains open (precisely)

* **(⇒) in general.** For two morsifications of the same singularity one needs a sequence of mutation-preserving
  moves between their divides. Published tools: triangle moves preserve the mutation class [FPST, Prop. 14.4];
  scannable divides with positive-isotopic braids have mutation equivalent quivers [FPST, Cor. 13.12]. Missing
  (open): that every algebraic divide is triangle-move equivalent to a scannable one [FPST, Conj. 14.10], and that
  link-equivalent scannable algebraic divides have positive-isotopic braids [FPST, Conj. 13.2] (by Orevkov–Shevchishin
  and Wrinkle this is the gap between positive and arbitrary isotopy of closed positive braids in the solid torus,
  [FPST, Rem. 13.9]). Both are statements in low-dimensional topology about *all* real morsifications; no
  classification of real morsifications is known [FPST, Problem 14.8]. Not proved here.
* **(⇐).** Proved (published or preprint) inputs: [FPST, Thm 4.4] (the quiver of an *algebraic* divide determines
  the topological type, via Leviant–Shustin) — this is not a mutation invariant statement; [C, Main Theorem]
  (arXiv preprint; used by FPC as well): for malleable divides the mutation class determines the integral monodromy
  module `coker E(t)`, in particular `Δ = det E(t)`; since `Δ` determines the topological type of an
  *irreducible* singularity, (⇐) holds for pairs of malleable divides of irreducible singularities. Combined with
  Thm 3.1 and Lemma B of `../fpst/DECIDABILITY-NOTE.md` (`Δ_{a,b}` determines `{a,b}`), the Main Conjecture holds on
  the class `𝒬_QH` of quivers of Lissajous divides (all `a, b`) and wiring divides (`b | a`): `Q(D) ~ Q(D')` up to
  reversal iff `{a,b} = {a',b'}` (⇐ via [C], reducible or not, because only `det E(t)` is used).
  Open: reducible singularities with equal integral monodromy modules (e.g. Casals' pair `D_12`/`Z_12` has equal
  `coker E(t) ⊗ Q`; `[C, §7]` separates the 74 types with `μ ≤ 16` only with an extra HOMFLY coefficient, which is not
  a known mutation invariant); non-malleable divides (none known; [FPST, Conj. 14.10] says none exist).
  *A remark on making [C]'s invariant combinatorial.* `E(−1)` for Casals' canonical grading is the symmetrised Seifert
  form, i.e. the intersection form of the stabilisation `f(x,y) + z²` on vanishing cycles, a quasi-Cartan companion
  of `B` in Seven's sense (signs `(−1)^{d(a)}`; every face 3-cycle has odd degree). If every quiver mutation
  equivalent to a divide quiver had an admissible quasi-Cartan companion unique up to simultaneous sign changes and
  compatible with mutation, then `det` and the Smith form of that companion (`|Δ(−1)|` and `H_1` of the double branched
  cover) would be *ungraded* combinatorial NO-certificates. Seven proved existence/uniqueness/compatibility only for
  mutation-acyclic quivers (library: `UnitAdmissible`, `UnitUnique`); divide quivers of non-simple singularities are in
  general not mutation-acyclic (`X_9`, `J_10`, `../fpst/DATA.md` §2). Not proved.

## 7. Decidability

* On `𝒬_QH` (Lissajous divides of all `x^a+y^b`, wiring divides with `b | a`) mutation equivalence up to reversal is
  decidable: for `Q` of size `n` the candidates `(a, b)` with `(a−1)(b−1) = n` are finitely many; `Q` is isomorphic to
  one of the explicit quivers `Q(Lissajous(a,b;c))`, `Q(Wiring(a,b;c))` (finite isomorphism test), which determines
  `{a, b}`; then `Q ~ Q'` iff the `{a,b}` agree (Thm 3.1 for ⇒, [C] + Lemma B for ⇐). On the simple singularities the
  same holds with a fully formalized proof (`FPSTData.fpst_simple_decide`, FPC).
* For general morsification quivers decidability is open; it would follow from the Main Conjecture together with an
  algorithm recognising the topological type from the quiver, and it is not implied by anything proved here. In
  general mutation equivalence is undecidable (Tang, `lean/QuiverMutation/Tang/Main.lean`).

---
**Coordinator update (FPCONJ2, 2026-12-08).** Now in Lean (`lean/QuiverMutation/FPSTConj2/`, standard axioms):
the braid move (FPST Prop 12.7, `BrW.fq_braid`, `qequiv_braid`), braid-equivalence ⇒ mutation equivalence
(`qequiv_of_braidEq`), the positive Markov move (`qequiv_deleteU`), FPST Cor 13.12 for scannable divides
(`scannable_posIso`), the K(b) identity by an explicit chain of braid moves — no Matsumoto needed (`alt_braidEq`),
wiring divides (`wiring`, encoding checked 140/140 and 176/176 against the polyline construction),
`wiring_qequiv` (wiring(a,b;c) ~ Lissajous(a,b;c+1) for b ∣ a), `qh_qequiv` (all Lissajous and, for b ∣ a, all wiring
divides of x^a+y^b are pairwise mutation equivalent) and `qh_seven`. Hence §0 item 4 (ii), Lemma 2.3 (d)(e), Lemma 3.3
(Matsumoto replaced by the Lean chain) and Cor 13.12 are formalized. Not formalized: Lemma M (not needed), the τ version
of the braid move, transposed Lissajous(b,a), non-scannable figure divides of (6,4), (8,4).
