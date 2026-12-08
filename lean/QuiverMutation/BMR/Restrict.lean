import QuiverMutation.Seeds

/-!
# BMR, step 1: restriction to a vertex set, and the seed normal form

`docs/formalization-survey/bmr/BLUEPRINT.md` §3.

* `submatrix_mutate`, `submatrix_mutateSeq_map` (Lemma 1.1): for an embedding `e : Fin m ↪ Fin n`,
  restricting to `range e` commutes with mutation at vertices of `range e`.
* `exists_seed_of_mutationAcyclic` (Lemma 1.2): a skew mutation-acyclic `B` is, after a relabelling
  `σ`, the exchange matrix of a seed of an upper labelled skew `B₀`.
* `submatrix_relabel` (Lemma 1.3): `B.submatrix e e = (relabel σ B).submatrix f f` for
  `f = e.trans σ.symm`.
-/

namespace QuiverMutation.BMR

variable {n m : ℕ}

/-- **Lemma 1.1**: restriction to `range e` commutes with mutation at a vertex of `range e`. -/
lemma submatrix_mutate (e : Fin m ↪ Fin n) (a : Fin m) (M : Mat n) :
    (mutate (e a) M).submatrix e e = mutate a (M.submatrix e e) := by
  ext i j
  simp only [Matrix.submatrix_apply, mutate, e.injective.eq_iff]

/-- **Lemma 1.1**, along a sequence. -/
lemma submatrix_mutateSeq_map (e : Fin m ↪ Fin n) (ls : List (Fin m)) (M : Mat n) :
    (mutateSeq (ls.map e) M).submatrix e e = mutateSeq ls (M.submatrix e e) := by
  induction ls generalizing M with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.map_cons, mutateSeq_cons]
    rw [ih, submatrix_mutate]

/-- Relabelling preserves skew-symmetry. -/
lemma isSkew_relabel (σ : Equiv.Perm (Fin n)) {B : Mat n} (hB : IsSkew B) : IsSkew (relabel σ B) :=
  fun i j => hB (σ i) (σ j)

/-- **Lemma 1.2** (seed normal form): if `B` is skew and mutation-acyclic, then some relabelling of
`B` is the exchange matrix of a seed of an upper labelled skew matrix. -/
theorem exists_seed_of_mutationAcyclic {B : Mat n} (hskew : IsSkew B) (hB : MutationAcyclic B) :
    ∃ (B0 : Mat n) (σ : Equiv.Perm (Fin n)) (ks : List (Fin n)),
      IsSkew B0 ∧ UpperLabelled B0 ∧ relabel σ B = (seedOf B0 ks).B := by
  obtain ⟨ks₀, σ, hup⟩ := hB
  set B0 := relabel σ (mutateSeq ks₀ B) with hB0
  have hs : IsSkew B0 := isSkew_relabel σ (mutateSeq_isSkew ks₀ hskew)
  set ks₁ := ks₀.map σ.symm with hks₁
  have hks₀ : ks₀ = ks₁.map σ := by
    rw [hks₁, List.map_map]
    conv_lhs => rw [← List.map_id ks₀]
    congr 1
    funext x
    simp
  have h1 : B0 = mutateSeq ks₁ (relabel σ B) := by
    rw [hB0, hks₀, relabel_mutateSeq]
  refine ⟨B0, σ, ks₁.reverse, hs, hup, ?_⟩
  rw [seedOf_B, h1, mutateSeq_reverse]

/-- **Lemma 1.3**: the full subquiver on `range e` is the full subquiver of the relabelled matrix
on `range (e.trans σ.symm)`. -/
lemma submatrix_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) (e : Fin m ↪ Fin n) :
    B.submatrix e e =
      (relabel σ B).submatrix (e.trans σ.symm.toEmbedding) (e.trans σ.symm.toEmbedding) := by
  ext i j
  simp

end QuiverMutation.BMR
