# Blueprint: a readable decidability proof, formalized (2026-11-29)

> **v3 update (same day): the descent is not needed.** `cand0_finite` makes the candidate set at each order finite.
> So the algorithm is: box breadth-first search ∨ ∃ order σ ∃ candidate `(N, S) ∈ Cand0(σ)` whose rows
> (`S`-coordinates of `c_U^m e_k`, at the first `m` where they are sign-coherent with `±sgn λ₊`) form a
> Speyer–Thomas certificate (`theoremA_core`).
> * **Completeness:** `select_exists_lambda_cls`, then the slice candidate from `axis_chamber` (its start family
>   is nonnegative because `PosSys = WPos w`), then `certexists_plus`.
> * **What it removes:** the descent, its halting, the no-stuck lemma and `cand_dies`.
>
> Sections 1–4 below describe the earlier v2, which went through the descent.

**Goal (user).** Formalize the readable proof that mutation-acyclicity is decidable
(`docs/adjacent-descent/DECIDABILITY-OUTLINE.md`), then write it up. The Lean proof should mirror the paper step by
step, with a **light dependency footprint**: no `Wide/` (Route A), no `UserImpl/Cap*`, no `UserImpl/Term*`, no
Selection *uniqueness*, no CAP.

The ingredients were mapped by a survey; names and file:line are below. Almost everything exists.

## 1. The algorithm (input: connected skew-symmetric `B`)

1. **Finite/affine branch.** Run breadth-first search on the quivers reachable from `B` inside the box
   `|b_ij| ≤ 2` (existing `reach`, `Decide.lean`). Answer YES if it reaches an acyclic quiver.
2. **Wild branch.** For every linear order `σ` (all `n!` of them, not only Λ):
   * `U = companionAt B σ`. Require spectral data: `EigenOK U lp lm vp vm`, `IsEchelon vp`, `IsEchelon vm` and
     `EigenCheck` (existentially, "some eigen choice", as in `AdjRunsWith`). Require `vp` to have no zero entry.
   * **Sign test:** `∃ g = ±1, StOk U (g • sgn vp)`. This is the λ₊ side. Optionally also the λ₋ side with `vm`;
     the λ₊ side alone suffices for completeness, by `select_exists_lambda_cls`.
   * **Descent with the search rule** at the beacon `ψ = beaconOfR U (sageS n) vp vm` (loop `loopBodyS` with
     `R = False`). By `sRunsTo_halts` it either **fires** (the search set empties) or **ends** at a terminal
     family `Γ` (no admissible move) whose candidate set is nonempty.
   * The order **accepts** iff the run ends at `Γ` with:
     * all off-diagonal entries of `gram U Γ` `≤ 0` (obtuse);
     * `gram U Γ` unitriangular (it always is along runs);
     * `quiverOfGram (gram U Γ)` connected.
3. **Answer** YES iff step 1 succeeds or some order accepts; otherwise NO.

**Why the certificate need not be part of the algorithm.** At an accepting order a Speyer–Thomas certificate
always exists: `certexists_plus` gives some `m`, and `theoremA` then proves `B ~ quiverOfGram`. A program would
search `m = 0, 1, 2, …`, and this terminates by `certexists_plus`. In the relational Lean statement, "accepts"
(a finite check) is the decision, and the certificate is a lemma.

## 2. Target theorems (new file `Readable/Decide.lean`, plus helpers)

* **(H) Halting.** For every order with spectral data, the search-augmented descent fires or ends. This comes
  from `sRunsTo_halts`; it may need restating as a fires/ends dichotomy.
* **(S) Soundness of acceptance.** An accepting order gives `MutationAcyclic B`.
  * `EigenOK` and connectivity give `sdQ` for `quiverOfGram` via `spectralData_nonempty`. Wildness comes from equal
    characteristic polynomials, as in `cand_wild`.
  * Then `certexists_plus` (`Certexists.lean:180`, with `lam = vp` as a left ρ-eigenvector with no zero entry) and
    `theoremA` (`TheoremA.lean:366`; `Reachable` holds since `Γ` is visited).
* **(C) Completeness, wild case.** Suppose `B ~ B0` with `B0` connected, wild and acyclic. Then some order accepts.
  1. `select_exists_lambda_cls` (`SelectExists.lean:158`) gives `o ∈ Λ(B)`, a transport `L`, `ℓ⁺(L e_a) ≠ 0`
     and `StOk (companionAt B o) (sgn ℓ⁺∘L)`.
  2. Eigen data at `o`, using the existing lemmas behind `adj_sage_run`: `eigenOK_theoremB`, `eigenOK_lambda`,
     `isTransport_of_inLambda'`.
     * `vp = κ·ℓ⁺∘L`, so `vp` has no zero entry and the sign test passes with `g = sgn κ`.
     * `EigenCheck` follows as in `eigenCheck_sage`.
  3. **Genericity** at `sageS n` (`sage_hgen`, `phiU_generic'`, as in `theoremB_at_adj_s`) and
     **`adj_descent_correct_lambda`** (`AdjDescent/AnyClass.lean:27`).
     * The plain descent terminates at `Γ`, which is obtuse and unitriangular.
     * `L Γ_i = w e_{π i}` with `PosSys = WPos w`.
     * `quiverOfGram (gram U Γ)` is mutation-equivalent to `B`, hence connected (`isConnected_of_mutateSeq_eq`).
  4. **NEW: `cand_of_seed` (the light soundness of the search rule).** The candidate
     `(1 − gram U Γ, (colMat Γ)⁻¹)` is in `candSet` and is compatible with every visited family:
     * every visited vector is a real root (transport) of positive height (`heights_pos_of_transport`), so its
       `L`-image lies in `PosSys = WPos w`;
     * in the basis `w e_i` its coordinates are therefore nonnegative.

     This replaces `cand_of_obtuse`, which used `visited_lift` from Route A.
  5. Hence the search never fires along the run (as in the proof of `adjSRunsWith_sage_true`), and the augmented
     run ends at `Γ`: the order accepts.
* **(F) Finite/affine branch.** Suppose `B ~ B0` acyclic with `cartan B0` PSD. Then every quiver in the class has
  `|b_ij| ≤ 2` (**NEW standalone lemma**, from `weights_le_two_of_psd`, `SmallFinite.lean:109`). So `reach 2 B`
  contains an acyclic quiver (`mem_reach`). Conversely, every element of `reach` is a mutation of `B`
  (`exists_seq_of_mem_reach`).
* **(D) Decision.** For connected skew `B`: `ReadableYes B ↔ MutationAcyclic B`, where `ReadableYes` is
  (box search succeeds) ∨ (some order accepts).
  * Cases: `cartan B0` PSD gives (F); otherwise `isWild_of_not_psd` (`Axioms/FiniteType.lean:30`) gives (C).
    Soundness is (S) together with the box soundness.
  * General `B` follows by `mutationAcyclic_iff_split`.
  * Halting: (H) for each of the finitely many orders, plus the finite box search.

## 3. Dependency hygiene

* **The problem.** The `Search*` files import `TermCorrect`, whose closure includes Wide and Cap, but their core
  proofs (`cand0_finite`, `cand_dies`, `sRunsTo_halts`) do not use them.
* **The fix.** Move the core into a light base file (say `UserImpl/SearchCore.lean`) that imports only what
  those proofs need. `SearchDefs` and the rest then import the base; existing theorems are unchanged.
* **Target.** The import closure of `Readable/Decide.lean` contains **no** `Wide/`, `UserImpl/Cap*` or
  `UserImpl/Term*` files.
* **Test.** Add one that lists the closure, for example a script or a `#eval` over imported module names, or at
  least a grep over transitive imports, recorded in the journal.

## 4. Work packages

| WP | content | est. |
|---|---|---|
| R0 | dependency refactor: `SearchCore` base file; check that existing theorems still build | 100 |
| R1 | definitions: `OrderAccepts B σ`, the fires/ends dichotomy, `ReadableYes B` | 120 |
| R2 | (S) via `certexists_plus` + `theoremA` | 150 |
| R3 | `cand_of_seed` (light search soundness via `PosSys = WPos w`) | 150 |
| R4 | (C) assembly: `select_exists_lambda_cls`, eigen data, genericity, `adj_descent_correct_lambda`, R3 | 250 |
| R5 | (F): standalone "non-wild class ⇒ entries ≤ 2"; box search | 120 |
| R6 | (D) and halting; the docstring maps each lemma to the paper step | 120 |

Standard axioms only; final theorems carry no hypotheses beyond `IsSkew` and connectivity (or none, with the split).
