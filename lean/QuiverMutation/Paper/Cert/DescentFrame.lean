import QuiverMutation.Paper.Cert.Exchange

/-!
# Paper §2.3: Lemma 2.9 (a descent produces a frame)

`DStep U F G`: one exchange, division (Lemma 2.4, for consecutive vectors with `(v, w) = 2`) or sign change.
`lemma_2_9`: if such steps turn the standard basis into the columns of `W` and `E = WᵀUW` is obtuse, then
`(E, W⁻¹)` is a frame for `U`.

Proof: divisions are exchanges and sign changes (Lemma 2.4); exchanges and sign changes keep the χ-matrix
upper unitriangular (Proposition 2.3) and keep the library invariant `MoveInv` (each `e_k` is `±M v_l` for
`M` a product of reflections in the current vectors); transporting to the final coordinates makes the
columns of `W⁻¹` real roots of `E`.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- One step of a descent: an exchange, a division (Lemma 2.4) or a sign change. -/
inductive DStep (U : Mat n) : (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | exch {F G : Fin n → Vec n} : Exch U F G → DStep U F G
  | neg (F : Fin n → Vec n) (a : Fin n) : DStep U F (Function.update F a (-F a))
  | div (F : Fin n → Vec n) (p q : Fin n) (hpq : q.val = p.val + 1 ∨ p.val = q.val + 1)
      (h2 : pair U (F p) (F q) = 2) (k : ℕ) : DStep U F (divFam F p q k)

/-! ### `MoveInv` under reindexing, negation and exchanges -/

section Inv

variable {S : Mat n} (hS : IsCartanLike S)
include hS

lemma isWgen_comp_perm {γ : Fin n → Vec n} (π : Equiv.Perm (Fin n)) {M : Mat n} :
    IsWgen S (γ ∘ π) M ↔ IsWgen S γ M := by
  constructor
  · intro h
    exact h.induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun i => IsWgen.gen (π i)
  · intro h
    refine h.induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun l => ?_
    have : γ l = (γ ∘ π) (π.symm l) := by simp
    rw [this]; exact IsWgen.gen _

lemma moveInv_comp_perm {γ : Fin n → Vec n} (h : MoveInv S γ) (π : Equiv.Perm (Fin n)) :
    MoveInv S (γ ∘ π) where
  root i := h.root (π i)
  gen_isW M hM := h.gen_isW M ((isWgen_comp_perm hS π).1 hM)
  simple_eq k := by
    obtain ⟨M, l, ε, hM, hε, hk⟩ := h.simple_eq k
    refine ⟨M, π.symm l, ε, (isWgen_comp_perm hS π).2 hM, hε, ?_⟩
    simpa using hk

lemma moveInv_negate {γ : Fin n → Vec n} (h : MoveInv S γ) (a : Fin n) :
    MoveInv S (Function.update γ a (-γ a)) := by
  set γ' := Function.update γ a (-γ a)
  have hgen : ∀ l, reflMat S (γ' l) = reflMat S (γ l) := by
    intro l; by_cases hl : l = a
    · subst hl; simp [γ', reflMat_neg]
    · simp [γ', hl]
  have hiff : ∀ M, IsWgen S γ' M ↔ IsWgen S γ M := by
    intro M; constructor
    · intro hM; exact hM.induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun l => by
        rw [hgen l]; exact IsWgen.gen l
    · intro hM; exact hM.induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun l => by
        rw [← hgen l]; exact IsWgen.gen l
  refine ⟨fun l => ?_, fun M hM => h.gen_isW M ((hiff M).1 hM), fun k => ?_⟩
  · by_cases hl : l = a
    · subst hl; simp only [γ', Function.update_self]; exact (h.root l).neg hS
    · simp only [γ', Function.update_of_ne hl]; exact h.root l
  · obtain ⟨M, l, ε, hM, hε, hk⟩ := h.simple_eq k
    by_cases hl : l = a
    · subst hl
      refine ⟨M, l, -ε, (hiff M).2 hM, by rcases hε with rfl | rfl <;> simp, ?_⟩
      simp only [γ', Function.update_self, mulVec_neg, hk, neg_smul, smul_neg, neg_neg]
    · refine ⟨M, l, ε, (hiff M).2 hM, hε, ?_⟩
      simp only [γ', Function.update_of_ne hl]; exact hk

end Inv

lemma moveInv_exch {U : Mat n} (hU : IsUnitri U) {F G : Fin n → Vec n} (h : Exch U F G)
    (hI : MoveInv (U + Uᵀ) F) : MoveInv (U + Uᵀ) G := by
  have hS := isCartanLike_G hU
  cases h with
  | left a b hab =>
    have hne := fin_ne_of_succ hab
    have h1 := hI.move hS b a hne.symm 1 (Or.inl rfl)
    have h2 := moveInv_comp_perm hS h1 (Equiv.swap a b)
    convert h2 using 1
    funext i
    simp only [Function.comp_apply, one_smul, ← sv_eq_reflMat]
    by_cases hia : i = a
    · rw [hia, Equiv.swap_apply_left]; simp [hne, hne.symm]
    · by_cases hib : i = b
      · rw [hib, Equiv.swap_apply_right]; simp [hne, hne.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; simp [hia, hib]
  | right a b hab =>
    have hne := fin_ne_of_succ hab
    have h1 := hI.move hS a b hne 1 (Or.inl rfl)
    have h2 := moveInv_comp_perm hS h1 (Equiv.swap a b)
    convert h2 using 1
    funext i
    simp only [Function.comp_apply, one_smul, ← sv_eq_reflMat]
    by_cases hia : i = a
    · rw [hia, Equiv.swap_apply_left]; simp [hne, hne.symm]
    · by_cases hib : i = b
      · rw [hib, Equiv.swap_apply_right]; simp [hne, hne.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; simp [hia, hib]

lemma moveInv_moves {U : Mat n} (hU : IsUnitri U) {k : ℕ} {F G : Fin n → Vec n} (h : Moves U k F G)
    (hI : MoveInv (U + Uᵀ) F) : MoveInv (U + Uᵀ) G := by
  induction h with
  | refl => exact hI
  | exch he _ ih => exact ih (moveInv_exch hU he hI)
  | neg a _ ih => exact ih (moveInv_negate (isCartanLike_G hU) hI a)

/-- Every descent step is `k` exchanges and some sign changes, for some `k`. -/
lemma DStep.moves {U : Mat n} {F G : Fin n → Vec n} (h : DStep U F G) (hF : IsUnitri (gram U F)) :
    ∃ k, Moves U k F G := by
  cases h with
  | exch he => exact ⟨1, Moves.exch he (Moves.refl _)⟩
  | neg a => exact ⟨0, Moves.neg a (Moves.refl _)⟩
  | div p q hpq h2 k => exact ⟨k + 1, lemma_2_4 hF hpq h2 k⟩

/-- Along descent steps from the standard basis, the χ-matrix stays upper unitriangular and `MoveInv`
holds. -/
theorem descent_inv {U : Mat n} (hU : IsUnitri U) {F : Fin n → Vec n}
    (h : Relation.ReflTransGen (DStep U) simple F) :
    IsUnitri (gram U F) ∧ MoveInv (U + Uᵀ) F := by
  induction h with
  | refl => rw [gram_simple]; exact ⟨hU, moveInv_init⟩
  | tail _ hst ih =>
    obtain ⟨k, hk⟩ := hst.moves ih.1
    exact ⟨hk.unitri ih.1, moveInv_moves hU hk ih.2⟩

/-- The transport to the coordinates of a family `F` with unitriangular χ-matrix: the input basis vectors
become real roots of `E = gram U F`. -/
theorem roots_of_moveInv {U : Mat n} (hU : IsUnitri U) {F : Fin n → Vec n}
    (hF : IsUnitri (gram U F)) (hI : MoveInv (U + Uᵀ) F) (k : Fin n) :
    IsRealRoot (gram U F + (gram U F)ᵀ) ((colMat F)⁻¹ *ᵥ simple k) := by
  set P := colMat F
  set S := U + Uᵀ
  set S0 := gram U F + (gram U F)ᵀ
  have hS0 : IsCartanLike S0 := isCartanLike_G hF
  have hiso : Pᵀ * S * P = S0 := by
    simp only [S0, gram_eq_mul, S, P, Matrix.mul_add, Matrix.add_mul, transpose_mul,
      transpose_transpose, Matrix.mul_assoc]
  have hdet := basis_of_unitri hU hF
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hdet
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul P hdet
  have hPe : ∀ l, F l = P *ᵥ simple l := fun l => (colMat_mulVec_simple F l).symm
  have htrans : ∀ M, IsWgen S F M → IsW S0 (P⁻¹ * M * P) := by
    intro M hM
    refine hM.induction_mem (P := fun M => IsW S0 (P⁻¹ * M * P)) ?_ ?_ ?_
    · show IsW S0 (P⁻¹ * 1 * P); rw [Matrix.mul_one, hPinvP]; exact .one
    · intro X Y hX hY
      have : P⁻¹ * (X * Y) * P = (P⁻¹ * X * P) * (P⁻¹ * Y * P) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P⁻¹, hPP, Matrix.one_mul]
      show IsW S0 (P⁻¹ * (X * Y) * P)
      rw [this]; exact hX.comp hY
    · intro l
      show IsW S0 (P⁻¹ * reflMat S (F l) * P)
      rw [hPe l, reflMat_transport hiso hPP]
      exact isW_simple _
  obtain ⟨M, l, ε, hM, hε, hk⟩ := hI.simple_eq k
  have : P⁻¹ *ᵥ simple k = ε • ((P⁻¹ * M * P) *ᵥ simple l) := by
    rw [hk, mulVec_smul, hPe l, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [this]
  exact smul_pm_isRealRoot hS0 hε ((htrans M hM).isRealRoot (.simple l))

/-- **Lemma 2.9** (`lem:descent-frame`). If exchanges, divisions and sign changes turn the standard basis
into the columns of `W`, and `E = WᵀUW` is obtuse, then `(E, W⁻¹)` is a frame for `U`. -/
theorem lemma_2_9 {U : Mat n} (hU : IsUnitri U) {F : Fin n → Vec n}
    (h : Relation.ReflTransGen (DStep U) simple F)
    (hob : IsObtuse ((colMat F)ᵀ * U * colMat F)) :
    IsFrame U ((colMat F)ᵀ * U * colMat F) (colMat F)⁻¹ := by
  obtain ⟨hF, hI⟩ := descent_inv hU h
  have hdet := basis_of_unitri hU hF
  set P := colMat F
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hdet
  refine ⟨⟨by rw [← gram_eq_mul]; exact hF, hob⟩, ?_, fun i => ?_⟩
  · have : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPP, transpose_one]
    calc U = ((P⁻¹)ᵀ * Pᵀ) * U * (P * P⁻¹) := by rw [this, hPP, Matrix.one_mul, Matrix.mul_one]
      _ = (P⁻¹)ᵀ * (Pᵀ * U * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
  · rw [col_eq_mulVec, ← gram_eq_mul]
    exact roots_of_moveInv hU hF hI i

end QuiverMutation.Paper
