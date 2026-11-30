import QuiverMutation.UserImpl.LemmaP
import QuiverMutation.UserImpl.AdjModel

/-!
# `Aut(χ)`-equivariance of the adjacent program (WP7, Theorem C⁺ step 3)

`docs/adjacent-descent/fable/REPORT.md` §3.2, step 3. For an automorphism `M` of the Euler form
(`IsAut U M`: `Mᵀ U M = U`, acting on vectors by `x ↦ M x`) and a family `C`:
* `act M C` is the family `i ↦ M (C i)`; its Gram matrix is that of `C` (`adjGram_act`);
* the first-found move at `act M C` for the covector `ψ` is the `M`-image of the first-found move at `C` for the
  covector `ψ ∘ M = precomp ψ M` (`adjStep_act`), and likewise for iterates (`adjIter_act`).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- The family `i ↦ M (C i)`. -/
def act (M : Mat n) (C : Fin n → Vec n) : Fin n → Vec n := fun i => M *ᵥ C i

lemma act_apply (M : Mat n) (C : Fin n → Vec n) (i : Fin n) : act M C i = M *ᵥ C i := rfl

lemma act_mul (M N : Mat n) (C : Fin n → Vec n) : act (M * N) C = act M (act N C) := by
  funext i; simp [act, mulVec_mulVec]

lemma act_one (C : Fin n → Vec n) : act 1 C = C := by
  funext i; simp [act]

lemma dot_mulVec_left (M : Mat n) (x z : Vec n) : (M *ᵥ x) ⬝ᵥ z = x ⬝ᵥ (Mᵀ *ᵥ z) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

/-- An automorphism preserves `χ`. -/
lemma bil_aut {U M : Mat n} (hM : IsAut U M) (x y : Vec n) :
    bil U (M *ᵥ x) (M *ᵥ y) = bil U x y := by
  unfold bil
  rw [dot_mulVec_left, mulVec_mulVec, mulVec_mulVec]
  unfold IsAut at hM
  rw [hM]

lemma adjGram_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) :
    adjGram U (act M C) = adjGram U C := by
  ext a b; rw [adjGram_apply, adjGram_apply, act_apply, act_apply, bil_aut hM]

lemma adjRel_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) :
    adjRel U (act M C) = adjRel U C := by
  funext x y; simp only [adjRel, adjGram_act hM]

lemma adjPrec_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) :
    adjPrec U (act M C) = adjPrec U C := by
  unfold adjPrec; rw [adjRel_act hM]

lemma lList_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) (a b : Fin n) :
    lList U (act M C) a b = lList U C a b := by
  unfold lList; rw [adjPrec_act hM]

lemma rList_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) (a b : Fin n) :
    rList U (act M C) a b = rList U C a b := by
  unfold rList; rw [adjPrec_act hM]

lemma wigOrd_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) (a b : Fin n) :
    wigOrd U (act M C) a b = wigOrd U C a b := by
  unfold wigOrd; rw [lList_act hM, rList_act hM]

lemma wigPos_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) (a b : Fin n) :
    wigPos U (act M C) a b = wigPos U C a b := by
  unfold wigPos; rw [lList_act hM]

/-- `ψ ∘ M` as a row vector. -/
lemma precomp_eq_vecMul (ψ : Fin n → ℝ) (M : Mat n) : precomp ψ M = ψ ᵥ* toReal M := by
  funext j
  simp only [precomp, ev, vecMul, dotProduct, toReal, simple, mulVec, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.map_apply, Int.coe_castRingHom]

lemma precomp_mul (ψ : Fin n → ℝ) (M N : Mat n) : precomp ψ (M * N) = precomp (precomp ψ M) N := by
  funext j; simp only [precomp, ev_precomp, mulVec_mulVec]

lemma normalize_mulVec (ψ : Fin n → ℝ) (M : Mat n) (v : Vec n) :
    normalize ψ (M *ᵥ v) = M *ᵥ normalize (precomp ψ M) v := by
  unfold normalize
  rw [ev_precomp]
  split_ifs <;> simp [mulVec_neg]

lemma hurVec_act {U M : Mat n} (hM : IsAut U M) (C : Fin n → Vec n) (m : Fin n × Fin n × Bool) :
    hurVec U (act M C) m = M *ᵥ hurVec U C m := by
  unfold hurVec
  rw [adjGram_act hM, mulVec_sub, mulVec_smul]
  unfold movedOf pivotOf
  split_ifs <;> rfl

lemma adjTest_act {U M : Mat n} (hM : IsAut U M) (ψ : Fin n → ℝ) (C : Fin n → Vec n)
    (m : Fin n × Fin n × Bool) : AdjTest U ψ (act M C) m ↔ AdjTest U (precomp ψ M) C m := by
  unfold AdjTest
  rw [adjGram_act hM, adjRel_act hM, hurVec_act hM, ← ev_precomp, act_apply, ← ev_precomp]

lemma adjResult_act {U M : Mat n} (hM : IsAut U M) (ψ : Fin n → ℝ) (C : Fin n → Vec n)
    (m : Fin n × Fin n × Bool) : adjResult U ψ (act M C) m = act M (adjResult U (precomp ψ M) C m) := by
  funext k
  simp only [adjResult, act_apply, wigPos_act hM, wigOrd_act hM, hurVec_act hM, normalize_mulVec]
  split_ifs <;> rfl

/-- **Equivariance of the first-found move.** -/
theorem adjStep_act {U M : Mat n} (hM : IsAut U M) (ψ : Fin n → ℝ) (C : Fin n → Vec n) :
    adjStep U ψ (act M C) = (adjStep U (precomp ψ M) C).map fun r => (r.1, act M r.2) := by
  unfold adjStep
  have hfind : (adjMoves n).find? (fun m => decide (AdjTest U ψ (act M C) m)) =
      (adjMoves n).find? (fun m => decide (AdjTest U (precomp ψ M) C m)) := by
    congr 1; funext m; simp only [adjTest_act hM]
  rw [hfind, Option.map_map]
  congr 1
  funext m
  simp only [Function.comp_apply, adjResult_act hM]

/-- **Equivariance of the iterates.** -/
theorem adjIter_act {U M : Mat n} (hM : IsAut U M) (ψ : Fin n → ℝ) :
    ∀ (k : ℕ) (C : Fin n → Vec n), adjIter U ψ k (act M C) = (adjIter U (precomp ψ M) k C).map (act M)
  | 0, C => rfl
  | k + 1, C => by
    simp only [adjIter, adjStep_act hM]
    cases adjStep U (precomp ψ M) C with
    | none => rfl
    | some r => exact adjIter_act hM ψ k r.2

/-- The iterate one step further. -/
lemma adjIter_succ' (U : Mat n) (ψ : Fin n → ℝ) :
    ∀ (k : ℕ) (C : Fin n → Vec n),
      adjIter U ψ (k + 1) C = (adjIter U ψ k C).bind fun D => (adjStep U ψ D).map Prod.snd
  | 0, C => by
    simp only [adjIter, Option.bind_some]
    cases adjStep U ψ C <;> rfl
  | k + 1, C => by
    rw [adjIter]
    conv_rhs => rw [adjIter]
    cases h : adjStep U ψ C with
    | none => rfl
    | some r => exact adjIter_succ' U ψ k r.2

/-- Iterates of a run. -/
lemma adjIter_run {U : Mat n} {ψ : Fin n → ℝ} {Γ : ℕ → Fin n → Vec n}
    (hrun : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1))) :
    ∀ (j t : ℕ), adjIter U ψ j (Γ t) = some (Γ (t + j))
  | 0, t => rfl
  | j + 1, t => by
    obtain ⟨ab, h⟩ := hrun t
    simp only [adjIter, h, Option.bind_some]
    rw [adjIter_run hrun j (t + 1)]
    congr 2; omega

end QuiverMutation.UserImpl
