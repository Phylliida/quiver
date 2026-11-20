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

2026-11-20. Steps 1–3 of "No stall" and the step it produces are formalized. Files:
`lean/QuiverMutation/AdjDescent/{Precedence,ClassLevel,Step}.lean` (132 + 125 + 264 lines; not yet in
`QuiverMutation.lean`). `lake build QuiverMutation.AdjDescent.Step` succeeds with no warnings from these
files. There is no `sorry`, `admit`, `native_decide` or `axiom`, and `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for every main theorem. Journal: `lean-journal.md`.

* `Prec R` is the transitive closure of `x < y ∧ R x y`. `WiggleAdj R a b` means `a < b` and there is
  no `r` with `Prec R a r ∧ Prec R r b`. Only the values of `R` on pairs `x < y` matter
  (`wiggleAdj_congr`).
* **Step 3, module form** (`exists_wiggleAdj_hom`): for an exceptional sequence of modules `E`, with
  `R = modRel E` (meaning `Hom ≠ 0 ∨ Ext¹ ≠ 0`), a pair `a < b` with `Hom(E_a,E_b) ≠ 0` gives a
  wiggle-adjacent pair with the same property. The proof uses only `ST.homExt_acyclic`; [ST, L 4.1]
  is not needed at this level.
* **Step 1** (`exists_excSeq_of_gram`): the hypotheses are positive real roots of `cartan B0` whose
  Gram matrix `bil (companion B0)` is upper unitriangular. They give an exceptional sequence of
  modules with these dimension vectors, over any field. Invariant 2 is not needed as a hypothesis,
  because `reflProd_eq_coxeter_of_gram` derives the Coxeter factorization from the Gram matrix.
  **Step 2** (`pos_iff_homDim_ne_zero`, `neg_iff_extDim1_ne_zero`, `clsRel_iff_modRel`).
  **Steps 1–3, class form** (`exists_wiggleAdj_pos`).
* **Step** (`nostuck_pair`, `exists_wiggleAdj_step`, `exists_step`):
  * `exists_wiggleAdj_step`: if the heights of a generic `φ` with finite inversion set are positive on
    all `γ_a`, some wiggle-adjacent positive pair has a Hurwitz direction that lowers a height.
  * `exists_step`: the same move as `ST.hurwitz (cartan B0) (true/false, p)` at consecutive positions,
    after reordering by a linear extension `π` of `≺`. The Gram matrix of `γ ∘ π` is again upper
    unitriangular.
  * The reordering comes from `exists_linExt_adjacent`, which proves the "if" half of "can be made
    adjacent by wiggles" in linear-extension form.

**Gaps found: none in steps 1–3.** One claim is stated but not proved. The section "The procedure"
says pairs can be made adjacent by wiggles iff they are wiggle-adjacent. This follows from a standard
fact: the linear extensions of `≺` are connected by adjacent swaps of `≺`-incomparable neighbours, and
such neighbours have `G = 0`, so each swap is a wiggle. The Lean files use linear extensions directly
and do not formalize the wiggle sequence.
