import QuiverMutation.Basic

/-!
# One frozen row attached to a principal part

`withRow P q` is the `(n+1)`-vertex matrix with principal part `P` and an extra (frozen) vertex `n` with
row `q` (`B[n][i] = q_i`, `B[i][n] = −q_i`), as in `docs/size-reduction/numerics/ig3_check*.py`
(`withrow`).  Mutation at a principal vertex acts on the pair `(P, q)` by `mutate k P` and `rowStep P q k`.
-/

namespace FinChecks

open QuiverMutation Matrix

variable {n : ℕ}

/-- Principal part `P` plus a frozen last vertex with row `q`. -/
def withRow (P : Mat n) (q : Vec n) : Mat (n + 1) := fun i j =>
  if hi : i.val < n then
    (if hj : j.val < n then P ⟨i, hi⟩ ⟨j, hj⟩ else -q ⟨i, hi⟩)
  else (if hj : j.val < n then q ⟨j, hj⟩ else 0)

@[simp] lemma withRow_cc (P : Mat n) (q : Vec n) (i j : Fin n) :
    withRow P q i.castSucc j.castSucc = P i j := by simp [withRow]
@[simp] lemma withRow_cl (P : Mat n) (q : Vec n) (i : Fin n) :
    withRow P q i.castSucc (Fin.last n) = -q i := by simp [withRow]
@[simp] lemma withRow_lc (P : Mat n) (q : Vec n) (j : Fin n) :
    withRow P q (Fin.last n) j.castSucc = q j := by simp [withRow]
@[simp] lemma withRow_ll (P : Mat n) (q : Vec n) : withRow P q (Fin.last n) (Fin.last n) = 0 := by
  simp [withRow]

/-- The frozen row after mutation at the principal vertex `k`. -/
def rowStep (P : Mat n) (q : Vec n) (k : Fin n) : Vec n := fun j =>
  if j = k then -q j else q j + pos (q k) * pos (P k j) - pos (-q k) * pos (-P k j)

theorem mutate_withRow {P : Mat n} (hP : IsSkew P) (q : Vec n) (k : Fin n) :
    mutate k.castSucc (withRow P q) = withRow (mutate k P) (rowStep P q k) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [mutate, pos]; intro _; ring
    | cast j =>
      by_cases hj : j = k
      · subst hj; simp [mutate, rowStep]
      · have : j.castSucc ≠ k.castSucc := fun h => hj (Fin.castSucc_injective _ h)
        simp [mutate, rowStep, hj, this, (Fin.castSucc_ne_last k).symm]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      by_cases hi : i = k
      · subst hi; simp [mutate, rowStep]
      · have : i.castSucc ≠ k.castSucc := fun h => hi (Fin.castSucc_injective _ h)
        simp [mutate, rowStep, hi, this, (Fin.castSucc_ne_last k).symm, hP k i]
        ring
    | cast j =>
      simp [mutate, Fin.castSucc_inj]

/-- The frozen row along a word of principal vertices. -/
def rowSeq : List (Fin n) → Mat n → Vec n → Vec n
  | [], _, q => q
  | k :: ks, P, q => rowSeq ks (mutate k P) (rowStep P q k)

theorem mutateSeq_withRow (ks : List (Fin n)) {P : Mat n} (hP : IsSkew P) (q : Vec n) :
    mutateSeq (ks.map Fin.castSucc) (withRow P q) = withRow (mutateSeq ks P) (rowSeq ks P q) := by
  induction ks generalizing P q with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, mutateSeq, List.foldl_cons] at ih ⊢
    rw [mutate_withRow hP]
    exact ih (mutate_isSkew hP) _

/-- Relabelling by a permutation fixing the frozen vertex. -/
theorem relabel_withRow (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n + 1)))
    (hτ : ∀ i, τ i.castSucc = (σ i).castSucc) (hl : τ (Fin.last n) = Fin.last n) (P : Mat n)
    (q : Vec n) : relabel τ (withRow P q) = withRow (relabel σ P) (q ∘ σ) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [relabel, hτ, hl]

end FinChecks
