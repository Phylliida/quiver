import QuiverMutation.Basic

/-!
# Seeds and `c`-vectors

Writeup §2.2. Seeds are attached to mutation sequences, starting from the extended matrix
`(B⁰; I)`. We keep the top half `B` and the bottom half `C`. Mutating the `2n × n` extended matrix
at `k` changes the bottom half by the rule in `Seed.mutate`. The `c`-vectors of a seed are the
columns of `C`.
-/

namespace QuiverMutation

variable {n : ℕ}

/-- A seed of the cluster pattern, as the extended exchange matrix `(B; C)`. -/
structure Seed (n : ℕ) where
  /-- The exchange matrix (top half). -/
  B : Mat n
  /-- The `C`-matrix (bottom half); its columns are the `c`-vectors. -/
  C : Mat n

/-- Mutation of the extended exchange matrix at `k`. -/
def Seed.mutate (k : Fin n) (t : Seed n) : Seed n where
  B := QuiverMutation.mutate k t.B
  C := fun i j => if j = k then -t.C i j
    else t.C i j + pos (t.C i k) * pos (t.B k j) - pos (-t.C i k) * pos (-t.B k j)

/-- The seed reached from `(B⁰; I)` by mutating along `ks` (left to right). -/
def seedOf (B0 : Mat n) (ks : List (Fin n)) : Seed n :=
  ks.foldl (fun t k => t.mutate k) ⟨B0, 1⟩

/-- The `a`-th `c`-vector: column `a` of `C`. -/
def Seed.cvec (t : Seed n) (a : Fin n) : Vec n := fun i => t.C i a

lemma foldl_seed_B (ks : List (Fin n)) (t : Seed n) :
    (ks.foldl (fun t k => t.mutate k) t).B = mutateSeq ks t.B := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => exact ih (t.mutate k)

@[simp] lemma seedOf_B (B0 : Mat n) (ks : List (Fin n)) : (seedOf B0 ks).B = mutateSeq ks B0 :=
  foldl_seed_B ks _

@[simp] lemma seedOf_nil (B0 : Mat n) : seedOf B0 [] = ⟨B0, 1⟩ := rfl

end QuiverMutation
