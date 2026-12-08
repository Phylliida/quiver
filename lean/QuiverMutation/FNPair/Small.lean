import QuiverMutation.FNPair.Big
import QuiverMutation.BMR.Main
import QuiverMutation.BBH.Classify
import QuiverMutation.CK.Cor1

/-!
# The small pair of `writeup/acyclicity.tex` (example section)

`Q = (b₁₂, b₁₃, b₁₄, b₂₃, b₂₄, b₃₄) = (1, 2, -2, 0, -2, 2)` (`smallQ`) and
`Q' = (-1, 2, 0, 0, -2, -2)` (`smallQ'`), library convention `b_ij > 0` for arrows `i → j`.

* `small_congruent`: `gᵀ U(Q', τ) g = U(Q, σ)` with `det g = ±1`, for `τ = (3,1,0,2)` (a
  topological order of `Q'`) and `σ = (2,1,0,3)`; `small_inBraidOrbit`: more precisely `U(Q, σ)`
  lies in the signed braid orbit of `U(Q', τ)` (one move `σ₁⁻¹` and two sign changes).
* `smallQ'_isAcyclic`: `Q'` is acyclic; `smallQ_not_mutationAcyclic`: `Q` is not mutation-acyclic
  (its full subquiver on `{0, 2, 3}` is the Markov quiver; Buan–Marsh–Reiten + BBH).
* `small_not_mutEquiv`: `Q` and `Q'` are not mutation equivalent.
* `smallQ'_inLambda`, `smallQ_not_inLambda`: `τ ∈ Λ(Q')`, but `σ ∉ Λ(Q)`. In fact no order in
  `Λ(Q)` has a companion congruent to `U(Q', τ)`: the cosquares of `Λ(Q)`-companions have
  characteristic polynomial `x⁴ + 9x³ + 16x² + 9x + 1`, that of `U(Q', τ)` is
  `x⁴ + 17x³ + 17x + 1` (computation recorded in the journal, not formalized).
-/

namespace QuiverMutation

namespace FNPair

open Matrix

/-- `Q = (1, 2, -2, 0, -2, 2)` (`writeup/acyclicity.tex`, example section). -/
def smallQ : Mat 4 := !![0, 1, 2, -2; -1, 0, 0, -2; -2, 0, 0, 2; 2, 2, -2, 0]

/-- `Q' = (-1, 2, 0, 0, -2, -2)`. -/
def smallQ' : Mat 4 := !![0, -1, 2, 0; 1, 0, 0, -2; -2, 0, 0, -2; 0, 2, 2, 0]

lemma smallQ_isSkew : IsSkew smallQ := by decide
lemma smallQ'_isSkew : IsSkew smallQ' := by decide

/-- The order `σ = (2, 1, 0, 3)` of `Q` (position `a` holds vertex `σ a`). -/
def sigmaS : Equiv.Perm (Fin 4) := Equiv.swap 0 2

/-- The topological order `τ = (3, 1, 0, 2)` of `Q'`. -/
def tauS : Equiv.Perm (Fin 4) where
  toFun := ![3, 1, 0, 2]
  invFun := ![2, 1, 3, 0]
  left_inv := by decide
  right_inv := by decide

/-- The congruence certificate. -/
def gS : Mat 4 := !![1, 0, 0, 0; 0, 0, -1, 0; 0, -1, -1, 0; 0, 0, 0, 1]

lemma gS_congr_m4 : m4 (m4 gSᵀ (companionAt smallQ' tauS)) gS = companionAt smallQ sigmaS := by
  decide

/-- **Integral congruence**: `gᵀ U(Q', τ) g = U(Q, σ)`, `det g = ±1`. -/
theorem small_congruent :
    gSᵀ * companionAt smallQ' tauS * gS = companionAt smallQ sigmaS ∧ IsUnit gS.det := by
  have h : gSᵀ * companionAt smallQ' tauS * gS = companionAt smallQ sigmaS := by
    rw [← m4_eq, ← m4_eq]; exact gS_congr_m4
  exact ⟨h, isUnit_det_of_congr h⟩

/-- `Q'` is acyclic (`τ` is a topological order). -/
theorem smallQ'_isAcyclic : IsAcyclic smallQ' := ⟨tauS, by decide⟩

theorem smallQ'_mutationAcyclic : MutationAcyclic smallQ' := smallQ'_isAcyclic.mutationAcyclic

/-- The full subquiver on `{0, 2, 3}`. -/
def embS : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], by decide⟩

/-- `Q` is not mutation-acyclic: it contains the Markov quiver (cyclic triangle with double arrows,
Markov constant `4`), which is mutation-cyclic by BBH Theorem 1.2 (`bbh_mutationCyclic_iff`), and
full subquivers of mutation-acyclic quivers are mutation-acyclic (Buan–Marsh–Reiten). -/
theorem smallQ_not_mutationAcyclic : ¬ MutationAcyclic smallQ := by
  apply BMR.not_mutationAcyclic_of_submatrix smallQ smallQ_isSkew embS
  have hs : IsSkew (smallQ.submatrix embS embS) := by decide
  rw [BBH.bbh_mutationCyclic_iff _ hs]
  refine ⟨Or.inl (by decide), by decide, by decide, by decide, ?_⟩
  have e1 : |(smallQ.submatrix embS embS) 0 1| = 2 := by decide
  have e2 : |(smallQ.submatrix embS embS) 1 2| = 2 := by decide
  have e3 : |(smallQ.submatrix embS embS) 2 0| = 2 := by decide
  rw [e1, e2, e3]; norm_num [BBH.markovC]

/-- Mutation-acyclicity is a mutation invariant (local copy of
`GIUp.mutationAcyclic_of_mutEquiv`). -/
lemma mutationAcyclic_of_mutEquiv' {n : ℕ} {B B' : Mat n} (hma : MutationAcyclic B)
    (h : MutEquiv B B') : MutationAcyclic B' := by
  obtain ⟨ls, hls⟩ := hma
  have h1 : MutEquiv (mutateSeq ls B) B' :=
    (show MutEquiv B (mutateSeq ls B) from ⟨ls, 1, rfl⟩).symm.trans h
  obtain ⟨ks, π, hks⟩ := h1
  exact mutationAcyclic_of_mutateSeq hls ks π hks

/-- **`Q` and `Q'` are not mutation equivalent.** -/
theorem small_not_mutEquiv : ¬ MutEquiv smallQ smallQ' := fun h =>
  smallQ_not_mutationAcyclic (mutationAcyclic_of_mutEquiv' smallQ'_mutationAcyclic h.symm)

/-! ### Braid orbit and `Λ` -/

/-- The braid-moved sequence: `σ₁⁻¹` on the standard basis, then negate positions `1` and `2`. -/
def VS : Fin 4 → Vec 4 :=
  braidRho 2 (braidRho 1 (CKWild.braidSigInv (companionAt smallQ' tauS) 1 simple))

lemma gram_VS : gramSeq (companionAt smallQ' tauS) VS = companionAt smallQ sigmaS := by
  decide

/-- **`U(Q, σ)` lies in the signed braid orbit of `U(Q', τ)`.** -/
theorem small_inBraidOrbit :
    CKWild.InBraidOrbit (companionAt smallQ' tauS) (companionAt smallQ sigmaS) := by
  refine ⟨VS, ?_, gram_VS⟩
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.tail
    (Relation.ReflTransGen.single (CKWild.BraidStep.sigInv 1 simple)) (CKWild.BraidStep.rho 1 _))
    (CKWild.BraidStep.rho 2 _)

instance {n ℓ : ℕ} (B : Mat n) (w : Fin ℓ → Fin n) : Decidable (IsChordlessCycle B w) :=
  decidable_of_iff (3 ≤ ℓ ∧ Function.Injective w ∧ (∀ i, B (w i) (w (finRotate ℓ i)) ≠ 0) ∧
      ∀ i j, i ≠ j → j ≠ finRotate ℓ i → i ≠ finRotate ℓ j → B (w i) (w j) = 0)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- The `Λ` condition for one cycle. -/
def LamOK {n ℓ : ℕ} (B : Mat n) (o : Equiv.Perm (Fin n)) (w : Fin ℓ → Fin n) : Prop :=
  IsChordlessCycle B w → wind B o w = if IsFwd B w then 1 else if IsBwd B w then -1 else 0

instance {n ℓ : ℕ} (B : Mat n) (o : Equiv.Perm (Fin n)) (w : Fin ℓ → Fin n) :
    Decidable (LamOK B o w) := by
  unfold LamOK; infer_instance

/-- `Λ` membership for `4`-vertex quivers reduces to cycles of length `3` and `4`. -/
lemma inLambda_of_four (B : Mat 4) (o : Equiv.Perm (Fin 4))
    (h3 : ∀ a b c : Fin 4, LamOK B o ![a, b, c])
    (h4 : ∀ a b c d : Fin 4, LamOK B o ![a, b, c, d]) : InLambda B o := by
  intro ℓ w hw
  have hℓ : ℓ ≤ 4 := by simpa using Fintype.card_le_of_injective w hw.inj
  have h3' := hw.three
  interval_cases ℓ
  · have e : w = ![w 0, w 1, w 2] := by funext i; fin_cases i <;> rfl
    rw [e] at hw ⊢
    exact h3 _ _ _ hw
  · have e : w = ![w 0, w 1, w 2, w 3] := by funext i; fin_cases i <;> rfl
    rw [e] at hw ⊢
    exact h4 _ _ _ _ hw

/-- `τ ∈ Λ(Q')`. -/
theorem smallQ'_inLambda : InLambda smallQ' tauS :=
  inLambda_of_four _ _ (by decide) (by decide)

/-- `σ ∉ Λ(Q)`: the oriented chordless triangle `0 → 2 → 3 → 0` has winding number `≠ 1`. -/
theorem smallQ_not_inLambda : ¬ InLambda smallQ sigmaS := by
  intro h
  have hc : IsChordlessCycle smallQ ![(0 : Fin 4), 2, 3] := by decide
  have := h 3 _ hc
  revert this
  decide

end FNPair

end QuiverMutation
