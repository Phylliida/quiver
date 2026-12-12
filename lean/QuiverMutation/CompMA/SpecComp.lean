import Mathlib

/-!
# Specification: mutation-acyclicity is decidable in Mathlib's standard sense (reviewer-facing)

This file imports **only Mathlib**. In the style of `QuiverMutation/Spec/Spec.lean` it defines, from scratch, exchange
matrices, mutation, mutation equivalence and mutation-acyclicity, and states as propositions `specX : Prop` that

* mutation-acyclicity of skew-symmetric integer matrices is a **primitive recursive** predicate
  (`specMutationAcyclicPrimrec`), hence **decidable** (`specMutationAcyclicDecidable`, Mathlib's
  `ComputablePred`: decided by a total partial-recursive function);
* mutation equivalence `B₁ ~ B₂` with a mutation-acyclic `B₁` is primitive recursive / decidable on pairs
  (`specMutEquivAcyclicPrimrec`, `specMutEquivAcyclicDecidable`);
* in particular the mutation class of every mutation-acyclic quiver is a decidable set
  (`specMutationClassDecidable`; contrast Tang's theorem `Spec.specMutEquivUndecidable`).

These statements involve **no cost model**: `PrimrecPred` and `ComputablePred` are Mathlib's definitions in terms of
primitive recursive / partial recursive functions on `ℕ`, transported along the encoding `Primcodable.finArrow` of
`Fin N → Fin N → ℤ` (the same instance as in `Spec.lean`, §9). It proves nothing. The companion file
`QuiverMutation/CompMA/CheckComp.lean` proves every statement from the library and prints the axioms used.

Conventions as in `Spec.lean`: a quiver without loops and 2-cycles on the vertices `0, …, n-1` is its exchange matrix
`B : Matrix (Fin n) (Fin n) ℤ`, `B i j = #(arrows i → j) − #(arrows j → i)`; mutation sequences are lists of vertices,
applied from left to right.

References.
* [FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007).
* [ST] D. Speyer, H. Thomas, *Acyclic cluster algebras revisited*, in: Algebras, Quivers and Representations,
  Abel Symp. 8 (2013) — the characterisation of `c`-vectors behind the library's decider.
-/

namespace SpecComp

open Matrix

variable {n : ℕ}

/-! ## Quivers, mutation, mutation equivalence -/

/-- Exchange matrices on `n` vertices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- Skew-symmetry `B j i = -B i j`. -/
def IsSkew (B : Mat n) : Prop := ∀ i j, B j i = -B i j

/-- **Matrix mutation** at `k` [FZ IV, (2.4)]: `b'_ij = -b_ij` if `i = k` or `j = k`, and otherwise
`b'_ij = b_ij + sgn(b_ik) · [b_ik b_kj]₊`. -/
def mutate (k : Fin n) (B : Mat n) : Mat n := fun i j =>
  if i = k ∨ j = k then -B i j else B i j + Int.sign (B i k) * max (B i k * B k j) 0

/-- Mutation along a sequence of vertices, applied from left to right. -/
def mutateSeq (ks : List (Fin n)) (B : Mat n) : Mat n := ks.foldl (fun B k => mutate k B) B

/-- Relabelling the vertices by a permutation `σ`: vertex `a` of the result is vertex `σ a` of `B`. -/
def relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) : Mat n := fun i j => B (σ i) (σ j)

/-- **Mutation equivalence** (up to relabelling): some mutation sequence takes `B` to a relabelling of `B'`. -/
def MutEquiv (B B' : Mat n) : Prop :=
  ∃ (ks : List (Fin n)) (σ : Equiv.Perm (Fin n)), mutateSeq ks B = relabel σ B'

/-- **Acyclic**: the vertices can be ordered so that every arrow goes from an earlier to a later vertex
(for skew `B` this is "no oriented cycle"). -/
def IsAcyclic (B : Mat n) : Prop := ∃ σ : Equiv.Perm (Fin n), ∀ i j, i < j → 0 ≤ B (σ i) (σ j)

/-- **Mutation-acyclic**: mutation equivalent to an acyclic quiver. -/
def MutationAcyclic (B : Mat n) : Prop := ∃ ks : List (Fin n), IsAcyclic (mutateSeq ks B)

/-! ## Decidability (Mathlib's computability theory, no cost model) -/

/-- Exchange matrices are encoded as functions `Fin N → Fin N → ℤ` (Mathlib's `Primcodable.finArrow`). -/
instance instPrimcodableMat (N : ℕ) : Primcodable (Mat N) := Primcodable.finArrow

/-- **Mutation-acyclicity is primitive recursive**: for every `n`, the set of skew-symmetric mutation-acyclic
`n × n` exchange matrices is a primitive recursive predicate (Mathlib's `PrimrecPred`). -/
def specMutationAcyclicPrimrec : Prop :=
  ∀ n : ℕ, PrimrecPred fun B : Mat n => IsSkew B ∧ MutationAcyclic B

/-- **Mutation-acyclicity is decidable**: for every `n`, the set of skew-symmetric mutation-acyclic `n × n`
exchange matrices is computable (Mathlib's `ComputablePred`). -/
def specMutationAcyclicDecidable : Prop :=
  ∀ n : ℕ, ComputablePred fun B : Mat n => IsSkew B ∧ MutationAcyclic B

/-- **Mutation equivalence with a mutation-acyclic quiver is primitive recursive**, as a predicate on pairs. -/
def specMutEquivAcyclicPrimrec : Prop :=
  ∀ n : ℕ, PrimrecPred fun p : Mat n × Mat n => IsSkew p.1 ∧ MutationAcyclic p.1 ∧ MutEquiv p.1 p.2

/-- **Mutation equivalence with a mutation-acyclic quiver is decidable**, as a predicate on pairs. -/
def specMutEquivAcyclicDecidable : Prop :=
  ∀ n : ℕ, ComputablePred fun p : Mat n × Mat n => IsSkew p.1 ∧ MutationAcyclic p.1 ∧ MutEquiv p.1 p.2

/-- **Mutation classes of mutation-acyclic quivers are decidable**: if `B₀` is skew-symmetric and mutation-acyclic,
then `{B | B₀ ~ B}` is a computable set. (For general `B₀` this fails: Tang's theorem, `Spec.specMutEquivUndecidable`.) -/
def specMutationClassDecidable : Prop :=
  ∀ (n : ℕ) (B0 : Mat n), IsSkew B0 → MutationAcyclic B0 → ComputablePred fun B : Mat n => MutEquiv B0 B

/-! ## Sanity checks -/

/-- The linearly oriented `A₃` quiver `0 → 1 → 2`. -/
def linearA3 : Mat 3 := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

example : IsSkew linearA3 := by unfold IsSkew; decide

example : MutationAcyclic linearA3 := ⟨[], 1, by unfold mutateSeq linearA3; decide⟩

end SpecComp
