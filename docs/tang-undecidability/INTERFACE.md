# Interface between Track N (Novikov–Boone) and Track Q (Tang's reduction)

Fixed by the coordinator, 2026-11-29. The blueprints may refine the Lean spelling (exact API names),
but not the mathematical content. If a blueprint needs a change here, it says so explicitly at the top
of its BLUEPRINT file and the coordinator decides.

Goal of the project: Lean proof, with no axioms beyond `propext`, `Classical.choice`, `Quot.sound`,
that mutation equivalence of quivers (skew-symmetric integer matrices, up to relabelling) is undecidable,
in fact r.e.-complete for one fixed source. Later goal: compile arbitrary programs into quiver
mutation-equivalence instances, so **all data is given by top-level `def`s** (computable where possible),
and existence statements are corollaries.

Programs are Mathlib's `Nat.Partrec.Code` (program `c` halts on input `n` iff `(c.eval n).Dom`).

## Track N exports (namespace `WordProblem`, files `lean/QuiverMutation/WordProblem/*.lean`, top file `Main.lean`)

```lean
/-- Words on generators `Fin k`; `FreeGroup.mk` reads them. -/
abbrev Word (k : ℕ) := List (Fin k × Bool)

/-- `w` is trivial in the group presented by the finite relator list `rels`. -/
def IsTrivial {k : ℕ} (rels : List (Word k)) (w : Word k) : Prop :=
  FreeGroup.mk w ∈ Subgroup.normalClosure {g | ∃ r ∈ rels, FreeGroup.mk r = g}

def nbGens : ℕ
def nbRels : List (Word nbGens)
def nbWord : Nat.Partrec.Code → ℕ → Word nbGens

theorem nbWord_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ IsTrivial nbRels (nbWord c n)
theorem nbWord_computable : Computable₂ nbWord

/-- Corollary (many-one completeness of the word problem). -/
theorem novikovBoone : ∃ (k : ℕ) (rels : List (Word k)),
    ∀ A : ℕ → Prop, REPred A →
      ∃ f : ℕ → Word k, Computable f ∧ ∀ n, A n ↔ IsTrivial rels (f n)
```

## Track Q exports (namespace `Tang`, files `lean/QuiverMutation/Tang/*.lean`, top file `Main.lean`)

Track Q is developed for an arbitrary finite presentation `(k, rels)` with words, and specialised to
`(nbGens, nbRels, nbWord)` only in `Main.lean`.

```lean
def tangN : ℕ
def tangB0 : Mat tangN
def tangQuiver : Nat.Partrec.Code → ℕ → Mat tangN

theorem tangB0_skew : IsSkew tangB0
theorem tangQuiver_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ MutEquiv tangB0 (tangQuiver c n)
theorem tangQuiver_computable : Computable₂ tangQuiver   -- needs a `Primcodable (Mat tangN)` instance

theorem mutEquiv_undecidable : ¬ ComputablePred (fun B : Mat tangN => MutEquiv tangB0 B)
theorem mutEquiv_reComplete :
    REPred (fun B : Mat tangN => MutEquiv tangB0 B) ∧
    ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (fun B : Mat tangN => MutEquiv tangB0 B)
theorem exists_undecidable_source :
    ∃ (N : ℕ) (B₀ : Mat N), IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)
```

`Mat`, `IsSkew`, `mutate`, `mutateSeq`, `relabel` are from `lean/QuiverMutation/Basic.lean`;
`MutEquiv` from `lean/QuiverMutation/ReflClass.lean`.
