# The adjacent (braid) descent reaches the slice chamber

Notation as in `writeup/acyclicity.tex` (§§2–5). Draft of 2026-11-20; not refereed.

## The procedure

Fix an order σ, `U = U(B,σ)`, a functional `φ = sλ₊ + s⁻¹λ₋` as in `Spectral`, and keep an
**ordered** list `Γ = (γ_1, …, γ_n)` of vectors whose Gram matrix `G_ab = χ_U(γ_a, γ_b)` is upper
unitriangular. Start from `(±e_1, …, ±e_n)` with signs making all heights `φ(γ_a)` positive. Allowed
operations:

* **wiggle**: swap adjacent `γ_a, γ_{a+1}` when `G_{a,a+1} = 0`;
* **Hurwitz move** at adjacent positions `(x, y) = (γ_a, γ_{a+1})`, with `α = G_{a,a+1} > 0`:
  `σ_a : (x, y) ↦ (s_x y, x)` or `σ_a⁻¹ : (x, y) ↦ (y, s_y x)`, where `s_x y = y − α x` and
  `s_y x = x − α y`; then flip the sign of the new vector if its height is negative.

A step is a Hurwitz move, after wiggles, that strictly lowers the height of the replaced vector.
Greedy rule: any such step (e.g. the largest decrease). Stop when no step exists.

Two positions `a < b` can be made adjacent by wiggles iff there is no `r` with `a ≺ r ≺ b`, where `≺` is
the transitive closure of "`x` before `y` and `G_xy ≠ 0`". Call such a pair **wiggle-adjacent**.

## Invariants

1. **The Gram matrix stays upper unitriangular.** For `σ_a`, with `α = χ(x,y)`, `χ(y,x) = 0`:
   `χ(x, s_x y) = α − α = 0`; `χ(s_x y, s_x y) = 1 − α² + α² = 1`; for `z` before the pair,
   `χ(s_x y, z) = χ(y,z) − αχ(x,z) = 0`; for `z` after it, `χ(z, s_x y) = χ(z,y) − αχ(z,x) = 0`.
   `σ_a⁻¹` is symmetric; wiggles permute an orthogonal pair; sign flips negate a row and column.
2. Every `γ_a` is a real root of `U`, the `s_{γ_a}` generate the same group as the `s_{e_i}`, and
   `s_{γ_1} ⋯ s_{γ_n} = c_U` (moves are `γ_i ↦ ±s_{γ_j}γ_i`, Theorem A's moves; the product by
   Lemma `coxeter`(b) since the Gram matrix is unitriangular).
3. All heights are positive.

Hence, at the end, "no positive pairing" means all `G_ab ≤ 0` (`a < b`): `Q_Γ` is acyclic and needs no
triangularity test.

## Theorem

Let `σ` be a seed order of `B` (or any order in a class of `Λ(B)`, Proposition `anyclass`) and `s`
such that the transported functional `φ_{u(s)}` is generic. Then the adjacent descent terminates,
with an obtuse list `Γ`, and `LΓ = ±Π_φ = Γ_{Σ_u}` — the same chamber as the full descent
(Proposition `descent`). So certification proceeds exactly as before.

## Proof

Transport by `L` (Lemma `transport`); write `P = P_φ` and `Π = Π_φ`. By Corollary `slicechamber`
(Theorem M), `P = Δ⁺_Σ` is the positive system of the slice chamber: in the coordinates of the
basis `Π`, the elements of `P` are exactly the positive real roots of the slice quiver `Q_Σ`, and
`χ_0` becomes the Euler form `χ_Σ` of `Q_Σ`.

*Termination.* Each step strictly lowers one height and keeps the others; all heights lie in
`{φ(β) : β ∈ P}`, which has finitely many elements below any bound (Lemma `tits`, Lemma `axis`).

*No stall.* Suppose some pair `a < b` has `G_ab > 0`. We show some **wiggle-adjacent** pair has
positive pairing; then Lemma `nostuck` (for `γ, γ' ∈ P` with `(γ,γ') > 0`, one of
`|h − αh'| < h`, `|h' − αh| < h'` holds — exactly the two Hurwitz directions) gives a step.

1. *The list is an exceptional sequence of modules.* In `Π`-coordinates the `γ_a` are positive real
   roots of `Q_Σ` whose reflections multiply to the Coxeter matrix of `Q_Σ` (invariant 2, and
   `L c_U L⁻¹ = Φ` is the Coxeter matrix of `Q_Σ` in the basis `Π`, Lemma `coxeter`(b)). By
   Igusa–Schiffler [IS, Thm 4.1, (2)⇒(1)] (formalized as `ST.exists_isExcSeq_of_reflProd`) they are
   the classes of a complete exceptional sequence `(E_1, …, E_n)` in `mod kQ_Σ ∪ mod kQ_Σ[−1]`;
   positive classes force every `E_a` to be a module.
2. *Signs of pairings.* For `a < b`, `Hom(E_b,E_a) = Ext¹(E_b,E_a) = 0`, so by [ST, Lemma 4.1]
   (`ST.hom_eq_zero_or_ext_eq_zero`) at most one of `Hom(E_a,E_b)`, `Ext¹(E_a,E_b)` is nonzero. As
   `G_ab = χ_Σ(E_a,E_b) = dim Hom − dim Ext¹`: `G_ab > 0 ⇔ Hom(E_a,E_b) ≠ 0`, and
   `G_ab < 0 ⇔ Ext¹(E_a,E_b) ≠ 0`.
3. *A closest positive pair is wiggle-adjacent.* Choose `a < b` with `G_ab > 0` and `b − a` minimal.
   Suppose `a ≺ r ≺ b` for some `r`: there is a chain `a = i_0 < i_1 < ⋯ < i_k = b`, `k ≥ 2`, with
   every `G_{i_t i_{t+1}} ≠ 0`. Each link spans less than `b − a`, so by minimality no link is
   positive: every link has `Ext¹(E_{i_t}, E_{i_{t+1}}) ≠ 0`. In the Hom–Ext quiver of the sequence
   (an arrow `x → y` when `Hom(E_x,E_y) ≠ 0` or `Ext¹(E_y,E_x) ≠ 0`) this gives arrows
   `i_{t+1} → i_t`, and `Hom(E_a,E_b) ≠ 0` gives `a → b`: a cycle
   `a → b = i_k → i_{k−1} → ⋯ → i_0 = a`. This contradicts the acyclicity of the Hom–Ext quiver of an
   exceptional sequence [BRT1, Thm 1.4] = [ST, Prop 4.4] (`ST.homExt_acyclic`).

*The end.* When no step exists, by "no stall" no pair has positive pairing: `Γ ⊂ P` is pairwise
obtuse and generates `W` (invariant 2). By Dyer's theorem (Theorem `dyer`) `Γ = Π`. ∎

## Remarks

* The certificate is still needed: an obtuse end proves only that `U(B,σ)` lies in the braid orbit of
  the Euler matrix of an acyclic quiver; the Fomin–Neville pair (writeup §3.3) shows this does not
  imply mutation-acyclicity. Soundness is Theorem A, unchanged.
* The proof uses, beyond the paper's descent argument, only [IS, Thm 4.1] and [ST, L 4.1, Prop 4.4],
  all of which are now formalized in Lean without axioms (`lean/QuiverMutation/ST/`), and Theorem M
  through Corollary `slicechamber` (whose arrow form is formalized).
* Step counts: each step replaces one vector by `±` its reflection in another, as in the full descent,
  so the proof of Theorem `depth` applies when the greedy rule takes a maximal decrease among the
  wiggle-adjacent steps. The only step that the proof must exclude (`ε = −1`, `α = 1`) is excluded
  because the reverse move on the *same pair* lowers a height by more, and that move is available
  here too. So the depth bound `Σ_a dp(w_a) − n` holds for the adjacent descent.

## Lean status

2026-11-20. **The Theorem is formalized** at seed orders, and at every order of `Λ(B^t)`. Files:
`lean/QuiverMutation/AdjDescent/{Precedence,ClassLevel,Step,Moves,Slice,Correct,Wiggles,AnyClass}.lean`
(132 + 125 + 264 + 425 + 95 + 276 + 176 + 53 lines; not yet in `QuiverMutation.lean`).
`lake build QuiverMutation.AdjDescent.<File>` succeeds for each file with no warnings from these
files. There is no `sorry`, `admit`, `native_decide` or `axiom`, and `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for every main theorem (in particular never
`clusterModel_exists` or `fuKeller_gvec_mutation`). Journal: `lean-journal.md`.

**Main theorem** (`Correct.lean`, `adj_descent_correct`). Hypotheses as in `TF.prop_descent`: `B`
skew, upper labelled, connected, wild; `Lᵀ U₀ L = U` upper unitriangular; the columns of `L` real
roots whose reflections generate `W` (a seed order); `ψ = η (φ_u ∘ L)`, `η > 0`, `u > 0` generic.
The start is `Γ₀ = (normPos ψ e_a)_a`. Conclusions:
1. no infinite chain of `AStep U ψ` starts at `Γ₀` (and `exists_terminal`: a terminal state is
   reached);
2. every terminal state `Γ` reachable from `Γ₀`:
   * has upper unitriangular Gram matrix `gram U Γ` with all entries above the diagonal `≤ 0`
     (obtuse);
   * is, after a reindexing `Q`, a terminal state of the full descent `DStep (U + Uᵀ) ψ` reachable
     from `Γ₀`. So it is the same endpoint as the full descent;
   * satisfies `L Γ i = w e_{π i}`, where `P_φ = wΔ⁺` and `w ∈ W`. So `LΓ = Π_φ` up to order, with
     no sign ambiguity because all heights are positive;
   * satisfies `mutateSeq ks B = relabel π0 (quiverOfGram (gram U Γ))`, so certification proceeds as
     for the full descent.

`AnyClass.lean`, `adj_descent_correct_lambda`: the same conclusions at every order `o ∈ Λ(B^t)` of
a seed `t = seedOf B ks`, with the transport data of `isTransport_of_inLambda`.

**The procedure.** `Moves.lean` defines it.
* `AStep U ψ` has two constructors, `fwd` (`σ_p`) and `bwd` (`σ_p⁻¹`). A step:
  1. reorders by a permutation `π` with `gram U (Γ ∘ π)` upper unitriangular;
  2. applies `ST.hurwitz (U + Uᵀ) (b, p)` at positions `p, p + 1`, where `α > 0`, lowering the
     replaced vector's height strictly: `|ψ(new)| < ψ(old)`;
  3. applies `normPos` to the new vector.
* Any step is allowed; no greedy rule is assumed, so the result is stronger.
* The allowed reorderings are exactly the linear extensions of `≺` (`isUnitri_comp_iff`). They are
  also exactly the families reached from `Γ` by wiggles, i.e. adjacent swaps with zero pairing
  (`Wiggles.lean`: `wiggles_of_isUnitri`, `reach_wiggle_iff`, `isUnitri_comp_iff_wiggles`; the
  proof is a bubble sort). This proves the "if" half of the wiggle claim of "The procedure" with no
  remaining gap: a wiggle-adjacent pair can be made adjacent by wiggles (`exists_linExt_adjacent`
  combined with `wiggles_of_isUnitri`). The "only if" half is easy but not formalized, and the
  theorem does not need it.

**Proof structure.**
* *Invariant 1* (`AStep.isUnitri`, through `isUnitri_gram_block`) is the computation of
  "Invariants" 1.
* *Each step is a full-descent step*: `AStep.exists_dstep` shows each step is a `DStep (U + Uᵀ) ψ`
  on a reindexed family. `reach_dstep` and `chain_dstep` lift this to reachability and to infinite
  chains (`dstep_comp_perm`).
* *Termination* is then the termination half of `TF.prop_descent`.
* *Invariants 3 and positivity* (`reach_inv`) follow by reindexing: `TF.descent_start_inv`,
  `dstep_transport` and `DStep.inv` give `L Γ a ∈ P_φ`.
* *No stall* (`exists_astep_of_pos`):
  * Pass to slice coordinates (`Slice.lean`, `exists_slice_coords`). Then apply Milestone B
    (`exists_wiggleAdj_pos`) to the slice quiver, `exists_linExt_adjacent`, and Lemma `nostuck` in
    the coordinates of `B`.
  * `nostuck` needs genericity and a finite inversion set; both are known for `φ_u` there.
  * Terminal states are therefore obtuse (`terminal_obtuse_adj`), and obtuse states have no full
    step (`dstep_terminal_of_obtuse`).
* *The end* is the endpoint half of `TF.prop_descent` / `TF.prop_descent_terminal`, applied to the
  reindexed state. This is Dyer's theorem as used there.

Earlier pieces (steps 1–3 of "No stall") are unchanged:
* `Precedence.lean`: `Prec`, `WiggleAdj`, and `exists_wiggleAdj_hom` (module form of step 3, using
  only `ST.homExt_acyclic`).
* `ClassLevel.lean`: step 1 (`exists_excSeq_of_gram`), step 2 (`pos_iff_homDim_ne_zero`,
  `neg_iff_extDim1_ne_zero`, `clsRel_iff_modRel`), and the class form `exists_wiggleAdj_pos`.
* `Step.lean`: `nostuck_pair`, `exists_wiggleAdj_step`, `exists_step`, `exists_linExt_adjacent`.

**Gaps found: none.** The proof uses less than it states in three places:
* *Slice coordinates.* The proof cites Corollary `slicechamber` (Theorem M: the elements of `P` are
  *exactly* the positive real roots of `Q_Σ` in `Π`-coordinates). Only the inclusion is needed, and
  it is elementary. The slice coordinates of `v ∈ P = wΔ⁺` are `(w⁻¹v) ∘ σ`, where `σ` is the
  topological order of `Q_k`. The reflected quiver `secQ B k` has the same `|b_ab|` as `B`. Hence
  `cartan B_Σ = (cartan B).submatrix σ σ` (`cartan_relabel_secQ`), and real roots transfer by
  relabelling (`isRealRoot_reindex`). The Gram identity `χ_Σ(Tv, Tv') = χ_0(v, v')` holds because
  the frame matrix sends `(w⁻¹v) ∘ σ` back to `v` (`colMat_frame_mulVec`). Only Theorem 2
  (`axis_chamber`) and `SecFrame.sliceChamber` enter. Theorem M is still used: `axis_chamber`
  (every chamber met by the axis is a slice chamber) depends on its arrow form `tu_arrow`, which is
  formalized without axioms. A dependency check (2026-11-20) found `tu_arrow` in the closures of
  `exists_astep_of_pos`, `adj_descent_correct`, `TF.prop_descent` and `TF.theoremBp`, but not of
  `AStep.isUnitri` or `theoremA`.
* *Invariant 2.* It is not needed as a hypothesis (as noted before): the Coxeter factorization
  follows from the unitriangular Gram matrix.
* *Genericity in `Σ`-coordinates.* It is not needed: `nostuck` is applied in the coordinates of
  `B`.
