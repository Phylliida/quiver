# C-matrix dichotomy: plan (agent MISC, 2026-12-08)

## Source
- Wiki `DECIDABILITY.md` (last line): "For the 244-vertex B₀, either membership in the principal-coefficient exchange graph
  is undecidable, or the C-matrices needed aren't computably bounded."
- Origin: `docs/kernel-descent/FLAT-DECIDABILITY.md` §Queue item 1: "For klrSource: ¬(seed membership decidable ∧
  C-matrices computably bounded)". `OPEN-PROBLEMS.md`: which half fails is open. No further source argument exists in
  the notes; the statement is well-posed once "seed membership" and "computably bounded" are made precise (below).

## Definitions (Lean, `lean/QuiverMutation/CMatDichotomy/`)
Seeds are the library's `Seed n` / `seedOf B₀ ks` (`Seeds.lean`): the extended matrix `(B; C)` reached from `(B₀; I)`
by mutating along `ks` (top half `mutateSeq ks B₀`, bottom half the C-matrix, standard extended-matrix rule).

- `IsPrincipalSeed B₀ B C :≡ ∃ ks, seedOf B₀ ks = ⟨B, C⟩` — "(B; C) is a (labelled) seed of B₀ with principal
  coefficients". Decision problem: `ComputablePred (fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2)`.
- `IsPrincipalSeedUpTo B₀ B C :≡ ∃ ks π, seedOf B₀ ks = ⟨relabel π B, C with columns permuted by π⟩` — membership in
  the exchange graph proper (seeds up to simultaneous relabelling of the mutable indices; frozen rows fixed).
- `CMatBoundedBy B₀ f :≡ ∀ ks, ∃ C, InBox (f (mutateSeq ks B₀)) C ∧ IsPrincipalSeed B₀ (mutateSeq ks B₀) C` —
  every exchange matrix B occurring in the pattern occurs in some seed (B; C) with all |c_ij| ≤ f(B).
  ("the C-matrices needed are bounded by f"). f : Mat n → ℕ arbitrary computable (strongest form; covers
  f(matSize B), f(max entry), and any computable choice function B ↦ C).
- Up-to version: `CMatBoundedUpTo B₀ f :≡ ∀ B, MutEquiv B₀ B → ∃ C, InBox (f B) C ∧ IsPrincipalSeedUpTo B₀ B C`.

## Statements
1. **`cmat_dichotomy`** (generic): for every `B₀ : Mat n` with `¬ ComputablePred (MutEquiv B₀ ·)`,
   `¬ (ComputablePred (IsPrincipalSeed B₀ ·.1 ·.2) ∧ ∃ f, Computable f ∧ CMatBoundedBy B₀ f)`.
2. **`cmat_dichotomy_upTo`**: the same for `IsPrincipalSeedUpTo` / `CMatBoundedUpTo`.
3. Contrapositive forms: decidable seed membership ⇒ no computable C-bound (Busy-Beaver form); computable C-bound ⇒
   seed membership undecidable.
4. Instances: **`klrSource_cmat_dichotomy`** (explicit 244-vertex `klrSource`, `klrSource_undecidable`), plus the
   explicit 64 (`klrSourceN`), 62 (`klrSourceN3`) and the existential 38-vertex Ren quiver.
5. (if cheap) RE side: seed membership is recursively enumerable, so "decidable" ⇔ "complement RE".
6. (if time) path version: a computable bound g(B, C) on the extended matrices along some connecting word makes seed
   membership decidable (pigeonhole shortening for seeds), hence ¬(path-bounded ∧ C-bounded).

## Proof sketch (1)
Assume a decider D for seed membership and computable f with `CMatBoundedBy B₀ f`. Then
`MutEquiv B₀ B ⇔ ∃ π : Perm (Fin n), ∃ C ∈ boxList (f (relabel π B)), D (relabel π B, C)`:
(⇒) `mutateSeq ks B₀ = relabel π B`; the bound gives C in the box with `IsPrincipalSeed B₀ (relabel π B) C`;
(⇐) `seedOf B₀ ks = ⟨relabel π B, C⟩` gives `mutateSeq ks B₀ = relabel π B` (`seedOf_B`).
The right side is computable: `boxList M` (all integer n×n matrices with |c_ij| ≤ M, primrec in M), a computable
`∃ b ∈ L a` over a computable list for a computable predicate (Nat.rec over indices), and a finite `∃ π`. This
contradicts the hypothesis. (2) is the same with `L B = boxList (f B)`. No sign-coherence is used.

## Remark (not a deliverable)
With sign-coherence for B₀ (GHKK 2018; not in Lean for non-acyclic B₀) Nakanishi–Zelevinsky duality gives
B = Cᵀ B₀ C, so the seed is determined by C and one could phrase the dichotomy with C alone. The seed version above
needs no such input and is what is formalized.

## Status (2026-12-08): DONE
All items 1–6 formalized in `lean/QuiverMutation/CMatDichotomy/` (Search, SeedRE, Dichotomy, PathBound, Instances,
CheckAxioms; 770 lines); every headline theorem depends only on propext, Classical.choice, Quot.sound.
Which half of the dichotomy fails for klrSource remains open (OPEN-PROBLEMS); nothing here decides it.
