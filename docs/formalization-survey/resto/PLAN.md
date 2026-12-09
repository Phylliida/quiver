# RESTO — restoring groups: definition, claims, assessment, formalization plan

Agent RESTO, 2026-12-08. Source of the claims: `docs/wiki/RESTORING-GROUPS.md` (all tagged [paper]); prover
arguments in `prover-logs/improved-gadget-3.txt` (line numbers below), summarized in
`docs/kernel-descent/FLAT-DECIDABILITY.md` and `PROVER-PROMPT-DECIDE.md` (F9–F12, D6).
Numerics: `restoring_bfs.py`, `run_checks.py` (this folder; sanity checks only).

## 0. Setting

`P` is an `n × n` skew-symmetric integer matrix, all entries even, with an integer vector `v > 0`, `Pv = 0`,
and strict budgets `S_k(P,v) = Σ_j [P_kj]₊ v_j > 2 v_k` for every `k` (`KDesc.IsStrictSource P v`).
`K = ker P ⊆ ℤⁿ` (a saturated sublattice), `r = rank_ℤ K = n − rank P` (the corank).
Kernel transport along a word `w`: `T_w : ℤⁿ → ℤⁿ` (linear for a fixed starting matrix; `Tang.St.run`).
A word `w ∈ [n]*` is **restoring** if `μ_w(P) = P` (labelled, no relabelling).

## 1. The definition

**Frozen extensions.** `Ext(P) = Σ_{m ∈ ℕ} {E ∈ ℤ^{(n+m)×(n+m)} : E skew, E restricted to the first n indices = P}`
(the frozen–frozen block is part of `E`). An active word `w` acts by `E ↦ μ_w(E)` (mutations at active indices
only, `gmutateSeq (w.map Sum.inl)`); if `w` is restoring this maps `Ext(P)` to itself, bijectively (inverse: the
reversed word, since each `μ_k` is an involution on all matrices).

**Definition (restoring group).** `𝒢(P) ≤ Perm(Ext(P))` is the set of permutations `E ↦ μ_w(E)` induced by
restoring words `w`. It is a subgroup (concatenation, reversal, empty word).

Equivalently: restoring words modulo "acts identically on every frozen extension". This is verbatim the prover's
definition (log 3792: "the group of transformations induced by all mutation words restoring the labelled
principal matrix P, identifying words when they act identically on every frozen extension") and the wiki's ("A
restoring word returns the labelled principal matrix to itself; it acts on frozen extensions").

**Why not define it as a subgroup of GL_r(ℤ)?** The image `{R_w|_K}` of kernel transport is the object the
wiki's first theorem *maps to*: "the group embeds in GL_r(ℤ)" presupposes a group defined independently of the
kernel. Defining `𝒢(P)` as the image would make kernel determination (the content: equal kernel transport ⇒
equal action on all frozen rows *and* the frozen–frozen block) vacuous, and would not match the later claims
that are about actions on extensions (fiber-product obstruction, invisible kernels). With the extension
definition, theorem (1) below says exactly that `𝒢(P)` and the kernel image are isomorphic, so all group-theoretic
statements can then be transported either way.

**Lean shape (planned, `Restoring/Defs.lean`).**
```
def Ext (P : Mat n) := Σ m : ℕ, {E : XMat n m // GIsSkew E ∧ actBlock E = P}
def Restores (P : Mat n) (w : List (Fin n)) : Prop := mutateSeq w P = P
def actPerm (hw : Restores P w) : Equiv.Perm (Ext P)        -- E ↦ gmutateSeq (w.map Sum.inl) E
def restoringGroup (P : Mat n) : Subgroup (Equiv.Perm (Ext P))
def kerLat (P : Mat n) : Submodule ℤ (Fin n → ℤ) := LinearMap.ker P.mulVecLin
def kernelRep (P) : restoringGroup P →* (kerLat P ≃ₗ[ℤ] kerLat P)   -- via a chosen word; well defined
```
`kernelRep` is well defined by **charge conservation** (`Tang.run_mulVec`): for a frozen row `q` and `u ∈ K`,
`q·u` is invariant; if two words act equally on `Ext(P)`, take the extension with one frozen row that the
word maps to `e_j` (exists: apply the reversed word first) to read off coordinate `j` of both transports.

## 2. The wiki's structure theorems: prover sketch, assessment, dependencies

Notation: X = the set of lifted states `(B,u)` reachable from `x₀ = (P,v)`; `𝒢(P)` acts on X by
`h·(μ_w P, T_w v) = (μ_w P, T_w R_h v)`.

### T1 Kernel determination (log 3756–3798; F9) — CORRECT, proof complete on paper, Lean: Phase 2 (1)
*Claim.* Two restoring words with `R_{w₁}v = R_{w₂}v` act identically on every frozen extension; hence
`𝒢(P) ↪ GL(K) ≅ GL_r(ℤ)`.
*Sketch.* `w₁w₂⁻¹` restores `P` and fixes `v`. On any extension `E`, the state `(E, (v,0))` satisfies Tang's
invariant with the strict budgets (frozen coordinates 0). `normalize_strict` gives a strictly increasing word with
the same endpoint; its endpoint vector equals the start, so it is empty (each strict step raises the coordinate
sum). Hence `μ_{w₁w₂⁻¹}(E) = E`.
*Assessment.* Correct. All ingredients are formalized (`Tang.normalize_strict`, `KDesc.extV`, `run_extV`,
`good_extV`). Stronger form, also true: `R_h v = v ⇒ h = 1` (agreement on the single vector `v` suffices).
*Free action.* Corollary: `𝒢(P)` acts freely on X (well defined and free by T1 applied at the base point).

### T2 Cube complex, torsion-free (log 5620–5676; F10 last bullet) — PLAUSIBLE, sketch checked, Lean: hard
*Sketch.* Cubes = sets of pairwise commuting mutations at a lifted state. Simply connected: a loop at `x₀` fixes
`v`, so strict normalization contracts it by squares and backtracks. Letter-count parities are invariant, so
cubes intersect correctly and links are simplicial; pairwise commuting ⇒ jointly commuting, so links are flag;
Gromov ⇒ CAT(0). The action is free on cells: if `h` maps a cube to itself, it maps the corner `y` to `y·μ_T`
with the same matrix, which forces the rows `T` to vanish; zero rows are impossible because every reachable
vector is positive and a zero row is a decrease. A finite group acting on a complete CAT(0) space fixes a point
(Bruhat–Tits), which lies in an invariant cube: contradiction.
*Assessment.* I re-derived every step; the argument is correct modulo the standard CAT(0) facts it cites
(Gromov's link condition, the Bruhat–Tits fixed point theorem), which are published theorems. Additional facts
proved on the way: no reachable state has a flat step (`Tang.NoFlat.step` along strict paths), graph distance from
`x₀` = length of any strictly increasing word.
*Lean.* Needs either CAT(0) geometry or a combinatorial substitute (median-graph or right-angled-Coxeter
normal forms plus "involutions are conjugate into cliques"). Several thousand lines; not scheduled before T5/T6.

### T3 Coxeter embedding (log 7790–7873) — PLAUSIBLE
Refined label of a step = (index `i`, row `i` up to sign); generators commute iff the recorded rows certify
`B_ij = 0`. Restoring words map to the right-angled Coxeter group `W`; well defined and injective by T1 plus the
Tits normal-form theorem for RACGs (published). Correct as a sketch. Not scheduled.

### T4 Abelian coupling (log 7887–8060) — ILL-POSED AS STATED IN THE WIKI
The prover's Theorem 2 assumes `𝒢(P)` **finitely generated** and uses parabolic closures in graph products
(Antolín–Minasyan) to get `G = {(g_j) ∈ ∏ G_j : Σ Δ_j(g_j) = 0}` with homomorphisms `Δ_j` into an abelian
group. The wiki row omits the finite-generation hypothesis and does not define `Δ_j`; with these restored it is a
paper-level claim built on T3. Not scheduled.

### T5 Corank 2 ⇒ trivial or ℤ (log 3823–3891 + 5676; F10) — CORRECT modulo torsion-freeness
*Prover sketch.* By normalization `R_h v ≥ v` for all `h`. The closed cone `C` spanned by the orbit `𝒢(P)v` is
pointed and invariant. If `C` is a ray, `R_h v = v` for all `h`, so `𝒢(P) = 1` by T1. Otherwise `C` has two
boundary rays; the subgroup `G⁺` fixing both has index ≤ 2, is diagonal with eigenvalues `λ, λ⁻¹`, and
`h ↦ log λ_h` is injective (T1) with discrete image, so `G⁺` is trivial or ℤ. Torsion-freeness (T2) then
removes the index-2 extension.
*My refinement (integer argument, no reals, proof complete).* For `R = R_h ∈ GL(K) ≅ GL₂(ℤ)` every coordinate
sequence `x_k = (R^k v)_i` (`k ∈ ℤ`) is a positive integer sequence with `x_{k+1} = t x_k − d x_{k−1}`
(`t = tr R`, `d = det R`, Cayley–Hamilton) and `x_k ≥ x_0`. Hence:
- `d = 1, t ≤ −2`: `x_{k+1} + x_{k−1} = t x_k < 0`, impossible.
- `d = 1, t = 2`: `x_k` is an arithmetic progression bounded below on ℤ, so constant: `Rv = v`, `h = 1` (T1).
- `d = 1, |t| ≤ 1`: `R³ = I` (`v + Rv + R²v = 0`, impossible for positive vectors), `R² = −I` or `R³ = −I`
  (negative vectors), all impossible.
- `d = −1, t ≠ 0`: even/odd subsequences strictly decrease in one direction (infinite descent), impossible.
- `d = −1, t = 0`: `R² = I`, a reflection.
So **every nontrivial element is hyperbolic with det 1 and trace ≥ 3, or a reflection (det −1) of order 2**, and
the theorem is equivalent to: (a) the det-1 elements form a cyclic group (cone argument above), and (b) there is
no element of order 2. (b) is the torsion part, i.e. T2 restricted to involutions.
*Status of (b).* Open for us at the Lean level. Paper proof = T2. Partial results I have: an involution `g`
cannot stabilize a cube (zero-row argument); the canonical strictly increasing word `a` of `g` satisfies
`x₀·a = x₀·a^rev`, and its first-letter set equals its last-letter set, a clique `c` at `P`; if `|a| = |c|`
then `g` stabilizes the cube `c` at `x₀`, contradiction. The general case needs the conjugation/induction step of
the RACG argument, which leaves the orbit of `x₀` (see §4).

### T6 Rank 2 ⇒ free (log 5314–5475; F12) — CORRECT, Lean feasible but long
*Sketch.* Rank 2: `B_ij = det(z_i, z_j)`, rows nonzero (zero rows impossible, see T2), so "`B_ij = 0`" is an
equivalence relation (parallel classes); a class `L` stays a class while mutating inside it; a panel = the
`2^{|L|}` matrices `μ_S B`, `S ⊆ L`. Bipartite graph Γ_P: labelled matrices in the class of `P` and panels.
Restoring words ↔ loops at `P`; cancellations and zero-entry commutations become backtracking. `π₁(Γ_P, P) → 𝒢(P)`
is onto; injective by T1 + strict normalization (a word acting trivially reduces to the empty word by exactly
those moves). `π₁` of a graph is free.
*Assessment.* Correct. Details I checked: panel nodes must be classes of pairs `(B, L)` under `(B,L) ~ (μ_S B, L)`
(the partition into parallel classes of the other vertices can change inside a panel); distinct subsets give
distinct matrices (pick `j ∉ L`; `L` is never everything since `P ≠ 0`).
*Lean.* Needs (i) normalization with a record of the moves (an inductive "move-equivalence" relation; the current
`normalize` only returns the endpoint), (ii) the panel graph as a quiver, (iii) an `IsFreeGroupoid` instance for
the free groupoid on a quiver (Mathlib has `NielsenSchreier.endIsFreeOfConnectedFree` and
`CategoryTheory.Groupoid.Free.lift`, but no such instance), (iv) the isomorphism. Estimate 1.5–2.5k lines.

### T7 Corank law: F₂^t ≤ 𝒢(P) ⇒ corank ≥ 3t (log 4896–5125; F12) — PLAUSIBLE
*Sketch.* `𝒢(P)` acts faithfully (T1) on `W = span(orbit cone)`, preserving a closed pointed spanning cone.
Composition factors of `F₂^t` on `W ⊗ ℂ` are tensor products; if `dim < 3t` some factor `F` has a single 2-dim
constituent; on `[F,F]` the traces are in `(1/m)ℤ`; the negative-eigenvalue lemma (non-virtually-solvable
subgroup of `SL₂` with discrete real traces has an element of trace `< −2`, via Burnside and a 2-dim cone)
gives a strictly dominant negative eigenvalue, contradicting the invariant pointed cone.
*Assessment.* Correct as a sketch (the restriction to `W` is needed for "spanning" and is justified by T1). Uses
Burnside's theorem and composition series over ℂ: out of scope for Lean here.

### T8 Rank law: ℤ^t ≤ 𝒢(P) ⇒ rank ≥ 2t (log 5756–6001; F12) — PLAUSIBLE
*Sketch.* Proper free action on the finite-dimensional CAT(0) cube complex (T2); Woodhouse's generalized axis
theorem (AGT 2016) gives an invariant convex product of `t` quasi-lines; each unbounded factor has a vertex with two
incident edges not spanning a square; the 2t labels form an induced matching in some `B ~ P`, so `rank ≥ 2t`.
*Assessment.* Correct modulo T2 and Woodhouse (published). Out of scope for Lean.

### T9 Vertex law (log 6001–6130, 8212–8270) — PLAUSIBLE; upper bounds checked
`n ≥ 5t` for `F₂^t` follows from T7 + T8 (`n = rank + corank ≥ 2t + 3t`). Attained by `t` disjoint copies of
`P₅` (`𝒢` of a disjoint union is the product: mutations in one block never touch the others). Connected:
`5t + 1`, upper bound by a hub vertex with row `(0,0,6,6,−6)` to each copy (kernel: per copy `v₂ = v₁ + v_h`,
`v₅ = v₃ + v₄`; checked for t = 2 in `register11_check.py`); lower bound via T3/T4 machinery (orthogonal supports
partition the vertex set ⇒ disconnected). Paper-level.

### T10 Rank 4 (log 6204–6268, 6695–7084) — PLAUSIBLE
Hyperplane labelled `k`: row `k` is constant along its carrier, so `J = {j : B_kj = 0}` is fixed and
`rank B_{J,J} ≤ 2` (`z_j ∈ z_k^⊥`, radical `⟨z_k⟩`); the carrier is convex, so its stabilizer embeds into a
rank-2 panel-graph group (T6 machinery, faithful by convexity in the CAT(0) complex); labelled transformations
cannot swap the two sides (row `k` is negated). Centralizer and orthogonal-support claims use label trees and
Caprace–Sageev. Depends on T2 + T6. Out of scope for Lean before T2.

### T11 Fiber-product obstruction (log 8063–8200) — PLAUSIBLE, paper-level, depends on T3/T4.

## 3. Numerical checks (this folder)
`run_checks.py` (BFS over lifted states, depth 10–12, random frozen extension with 2 frozen rows):
- kernel determination: every pair of paths reaching the same lifted state acts identically on the frozen
  extension (frozen–frozen block included) — 4-cycle (600k states), D2's `S` (857k states), `P₅`, random
  corank-2 `n = 4` sources;
- corank 2: all restoring elements found have det 1 and commute; no torsion found (4-cycle: 6 elements to depth 12).
No counterexample to any wiki statement was found. (Log: `run_checks.log`.)

## 4. Dependencies and Phase 2 order
```
T1 ──► free action on X ──► T5(a) (cone, det-1 part cyclic)  ─┐
 │                                                            ├─► T5 (trivial or ℤ)
 ├──► T2 (CAT(0)) ──► torsion-free ──► T5(b) (no involution) ─┘
 │         └──► T8 ──► T9 (with T7)            T3 ──► T4 ──► T11, T9-connected
 └──► T6 (rank 2 free) ──► T10 (with T2)       T7 (rep theory, independent of T2)
```
Phase 2 plan, in order:
1. **T1** in Lean: `restoringGroup`, `kernelRep` (well defined by charge conservation), injectivity
   (`kernel_determination`), and the `GL (Fin r) ℤ` form with `r = finrank ℤ (ker P)`. ~400–600 lines. Feasible.
2. **T6** in Lean: as in §T6. Feasible, long.
3. **T5**: (a) is feasible (integer recurrences above + 2-dim cone argument + discreteness, ~800 lines);
   (b) needs a torsion argument. Plan: try a direct combinatorial proof for involutions (first/last-letter clique,
   induction) — the obstacle is that the induction conjugates by a letter and leaves the orbit of `x₀`, where no
   strict-source vector is available; candidate fixes: (i) the vector-independence of reduced length plus a
   `g`-invariant averaged vector `u(y) + u(gy)` (strict at the end of averaged descent ⇒ contradiction by T1;
   the remaining case is exact flats), (ii) the RACG route (T3 + Tits normal form + clique conjugacy).
   I will report T5(a) separately if (b) does not close; T5 itself will only be claimed with (b).
4. Later items (torsion-free in general, T7, T8, T9, T10) depend on CAT(0)/Woodhouse/representation theory and
   are not realistic in this session; they stay paper-level.

## 5. Status (2026-12-08) and the open involution statement

**Proved in Lean** (axioms: propext, Classical.choice, Quot.sound): T1 (`Restoring.kernel_determination`,
`orbit_injective`, `kernelRep_injective`, `restoringGroup_embeds_GL`, `finrank_kerLat_add_rank`) and T6
(`Restoring.restoringGroup_isFree`), T5(a) (`Restoring.corank_two_structure`: corank 2 ⇒ the det-1 part is cyclic of
index ≤ 2 and every element outside it is an involution; proved with integers only: Cayley–Hamilton recurrences,
a minimum argument for the invariant `tr Y² + tr(AY)² − t·trY·tr(AY) ≤ 0`, the polynomial identity `key_identity`,
Fricke's identity), and the full wiki corank-2 statement when also `rank P = 2`
(`restoringGroup_cyclic_of_rank_two_corank_two`; every `4 × 4` corank-2 strict source: `restoringGroup_cyclic_four`).

**Open statement (b) (prompt-ready).** *Definitions.* `P` is an `n × n` skew-symmetric integer matrix with all entries
even; `v ∈ ℤⁿ`, `v > 0`, `Pv = 0`, and `S_k(P,v) := Σ_j [P_kj]₊ v_j > 2 v_k` for all `k` (strict source). Mutation
`μ_k` and kernel transport `(B, u) ↦ (μ_k B, u')`, `u'_k = S_k(B,u) − u_k`, `u'_j = u_j` (j ≠ k), are as in
`PROVER-PROMPT-DECIDE.md` §1. A word `w` is *restoring* if `μ_w(P) = P` (labelled); `R_w` is its kernel transport on
`ker P`. Two restoring words are identified when they act identically on every skew-symmetric frozen extension of `P`
(frozen–frozen block included); `𝒢(P)` is the resulting group. Proved (Lean): `g ↦ R_g` is injective, and already
`R_g v = v ⇒ g = 1`.

*Statement.* If `corank P = 2` (or in general), then `𝒢(P)` has no element of order 2.

*Equivalent form (proved reduction).* For every restoring word `a` with `a·a` acting trivially, put
`f₀ = v + R_a v` (`R_a f₀ = f₀`, `f₀ > 0`). Then some greedy descent from `(P, f₀)` (repeatedly mutate at any `k`
with `S_k(B,f) < 2 f_k`, transporting `f`) ends at a **strict** source (all `S_k > 2 f_k`).
- *Why it suffices.* Let `d` be the descent word and `(B', f')` its end. `f' = u(y) + u(gy) > 0` (both summands are
  transports of positive vectors). The word `d⁻¹ a d` restores `B'` and fixes `f'`; if `(B', f')` is strict,
  kernel determination at `(B', f')` makes it trivial on all extensions, so `a` is trivial.
- *Why it is equivalent.* If there is no involution, the only case is `a` trivial, where `f₀ = 2v` is already strict.
- *The obstruction.* Descent always ends at a **weak** source (`S_k ≥ 2f_k`), since coordinate sums decrease. Weak
  normalization (Tang's Lemma 4.1, non-strict) then shows that `g` maps the end state `z` to `z·c` with `c` flat
  (`S_k = 2f_k` at every step). So an involution forces exact flats `φ_k(u(y)) = −φ_k(u(gy)) ≠ 0` at the end. Using
  weighted fields `Σ_{h∈S} (u(hy) + u(hgy))` cannot remove the flats when `𝒢(P) = {1, g}`.
- *Known proof route (paper, not formalized).* T2: a free action on a CAT(0) cube complex, then the Bruhat–Tits
  fixed point, then an invariant cube, then a zero row.
