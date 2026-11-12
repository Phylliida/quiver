import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Exchange matrices and mutation

Writeup §2.1. A quiver on `n` vertices is a skew-symmetric integer matrix `B`, with `B i j` arrows
`i → j` when `B i j > 0`. Everything here is concrete: no opaque types, so that the axioms stated
later are plain statements about integer matrices.
-/

namespace QuiverMutation

/-- Integer `n × n` matrices (exchange matrices, companions, Coxeter matrices). -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- Integer vectors (classes in `K₀ = ℤⁿ`). -/
abbrev Vec (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

/-- Skew-symmetry. -/
def IsSkew (B : Mat n) : Prop := ∀ i j, B j i = -B i j

instance (B : Mat n) : Decidable (IsSkew B) := by unfold IsSkew; infer_instance

/-- The positive part `[x]₊`. -/
def pos (x : ℤ) : ℤ := max x 0

/-- Matrix mutation at `k` (writeup §2.1). -/
def mutate (k : Fin n) (B : Mat n) : Mat n := fun i j =>
  if i = k ∨ j = k then -B i j
  else B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j)

/-- Mutation along a sequence, applied left to right. -/
def mutateSeq (ks : List (Fin n)) (B : Mat n) : Mat n := ks.foldl (fun B k => mutate k B) B

/-- Relabelling: position `a` of `relabel σ B` is vertex `σ a` of `B` (the matrix `B_σ`). -/
def relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) : Mat n := B.submatrix σ σ

/-- `b i j ≥ 0` for `i < j`: all arrows go from smaller to larger labels. -/
def UpperLabelled (B : Mat n) : Prop := ∀ i j, i < j → 0 ≤ B i j

instance (B : Mat n) : Decidable (UpperLabelled B) := by unfold UpperLabelled; infer_instance

/-- A quiver is acyclic if some relabelling is upper labelled (a topological order exists). -/
def IsAcyclic (B : Mat n) : Prop := ∃ σ : Equiv.Perm (Fin n), UpperLabelled (relabel σ B)

/-- Some sequence of mutations makes `B` acyclic. -/
def MutationAcyclic (B : Mat n) : Prop := ∃ ks : List (Fin n), IsAcyclic (mutateSeq ks B)

/-! ### Basic lemmas -/

@[simp] lemma pos_neg_neg (x : ℤ) : pos (-(-x)) = pos x := by rw [neg_neg]

lemma mutate_apply_k_left (k j : Fin n) (B : Mat n) : mutate k B k j = -B k j := by
  simp [mutate]

lemma mutate_apply_k_right (k i : Fin n) (B : Mat n) : mutate k B i k = -B i k := by
  simp [mutate]

/-- Mutation is an involution (on all matrices). -/
@[simp] lemma mutate_mutate (k : Fin n) (B : Mat n) : mutate k (mutate k B) = B := by
  ext i j
  by_cases h : i = k ∨ j = k
  · simp [mutate, h]
  · have hi : i ≠ k := fun e => h (Or.inl e)
    have hj : j ≠ k := fun e => h (Or.inr e)
    simp only [mutate, if_false, hi, hj, false_or, or_false, if_true, neg_neg]
    ring

lemma mutate_isSkew {k : Fin n} {B : Mat n} (hB : IsSkew B) : IsSkew (mutate k B) := by
  intro i j
  have hii : ∀ x, B x x = 0 := fun x => by have := hB x x; omega
  simp only [mutate]
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst hi hj; simp [hii]
  · subst hi; simp [hj, hB i j]
  · subst hj; simp [hi, hB j i]
  · have h1 : ¬ (j = k ∨ i = k) := by tauto
    have h2 : ¬ (i = k ∨ j = k) := by tauto
    rw [if_neg h1, if_neg h2]
    conv_lhs => rw [hB i j, hB i k, hB k j]
    simp only [neg_neg]
    ring

@[simp] lemma mutateSeq_nil (B : Mat n) : mutateSeq [] B = B := rfl

@[simp] lemma mutateSeq_cons (k : Fin n) (ks : List (Fin n)) (B : Mat n) :
    mutateSeq (k :: ks) B = mutateSeq ks (mutate k B) := rfl

lemma mutateSeq_append (ks ls : List (Fin n)) (B : Mat n) :
    mutateSeq (ks ++ ls) B = mutateSeq ls (mutateSeq ks B) := by
  simp [mutateSeq, List.foldl_append]

@[simp] lemma mutateSeq_reverse (ks : List (Fin n)) (B : Mat n) :
    mutateSeq ks.reverse (mutateSeq ks B) = B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.reverse_cons, mutateSeq_append, mutateSeq_cons, mutateSeq_nil, ih,
      mutate_mutate]

lemma mutateSeq_isSkew (ks : List (Fin n)) {B : Mat n} (hB : IsSkew B) :
    IsSkew (mutateSeq ks B) := by
  induction ks generalizing B with
  | nil => exact hB
  | cons k ks ih => exact ih (mutate_isSkew hB)

@[simp] lemma relabel_apply (σ : Equiv.Perm (Fin n)) (B : Mat n) (a b : Fin n) :
    relabel σ B a b = B (σ a) (σ b) := rfl

lemma relabel_relabel (σ τ : Equiv.Perm (Fin n)) (B : Mat n) :
    relabel τ (relabel σ B) = relabel (τ.trans σ) B := rfl

@[simp] lemma relabel_one (B : Mat n) : relabel 1 B = B := rfl

lemma relabel_symm (σ : Equiv.Perm (Fin n)) (B : Mat n) : relabel σ.symm (relabel σ B) = B := by
  ext a b; simp

/-- Mutation commutes with relabelling. -/
lemma relabel_mutate (σ : Equiv.Perm (Fin n)) (k : Fin n) (B : Mat n) :
    relabel σ (mutate (σ k) B) = mutate k (relabel σ B) := by
  ext a b
  simp only [relabel_apply, mutate, σ.injective.eq_iff]

lemma relabel_mutateSeq (σ : Equiv.Perm (Fin n)) (ks : List (Fin n)) (B : Mat n) :
    relabel σ (mutateSeq (ks.map σ) B) = mutateSeq ks (relabel σ B) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => simp [ih, relabel_mutate]

lemma isAcyclic_relabel_iff (σ : Equiv.Perm (Fin n)) (B : Mat n) :
    IsAcyclic (relabel σ B) ↔ IsAcyclic B := by
  constructor
  · rintro ⟨τ, h⟩; exact ⟨τ.trans σ, h⟩
  · rintro ⟨τ, h⟩
    refine ⟨τ.trans σ.symm, ?_⟩
    rw [relabel_relabel]
    convert h using 2
    ext x; simp

lemma UpperLabelled.isAcyclic {B : Mat n} (h : UpperLabelled B) : IsAcyclic B := ⟨1, h⟩

/-- If a relabelling of `B` is obtained from an acyclic quiver by mutations, `B` is
mutation-acyclic. -/
lemma mutationAcyclic_of_mutateSeq {B B0 : Mat n} (hB0 : IsAcyclic B0) (ks : List (Fin n))
    (π : Equiv.Perm (Fin n)) (h : mutateSeq ks B0 = relabel π B) : MutationAcyclic B := by
  refine ⟨ks.reverse.map π, ?_⟩
  rw [← isAcyclic_relabel_iff π, relabel_mutateSeq, ← h, mutateSeq_reverse]
  exact hB0

lemma IsAcyclic.mutationAcyclic {B : Mat n} (h : IsAcyclic B) : MutationAcyclic B := ⟨[], h⟩

end QuiverMutation
