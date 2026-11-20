import QuiverMutation.UserImpl.Model

/-!
# (Y): a `True` answer of `is_mutation_acyclic.sage` is correct

For every integer upper unitriangular `U`, every beacon `ψ` (even a wrong one) and every `certify`
window `mmax`: if the program returns `True`, then `B = Uᵀ - U` is mutation-acyclic (`yes`).
No assumption on the beacon is needed, so `BeaconOK` plays no role (`is_mutation_acyclic_yes`).

Proof: the rows of `C_vectors` are reached from the standard basis by the moves
`γ_i ↦ ±s_{γ_j}γ_i` (`Reachable`: the normalized simple family `±e_i` takes two moves per sign
when `n ≥ 2`, and each `descend` is a `DStep`, hence a move). `tri_order` gives the order `π`,
`certify` gives `m`, `g`, `r`, and `theoremA` (with `σ = id`, since `U = companion (Uᵀ - U)`)
gives a mutation sequence to the acyclic quiver of the Gram matrix. For `n ≤ 1` every quiver is
acyclic.
-/

namespace QuiverMutation.UserImpl

open Matrix

variable {n : ℕ}

/-! ### Unitriangular matrices and companions -/

lemma isSkew_transpose_sub (U : Mat n) : IsSkew (Uᵀ - U) := by
  intro i j; simp only [sub_apply, transpose_apply]; ring

/-- `U = U(Uᵀ - U, id)` for an upper unitriangular `U`. -/
lemma companion_transpose_sub {U : Mat n} (hU : IsUnitri U) : companion (Uᵀ - U) = U := by
  ext a b
  simp only [companion, sub_apply, transpose_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg (ne_of_lt h), if_pos h, hU.lower b a h]; ring
  · rw [if_pos rfl, hU.diag]
  · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), hU.lower a b h]

/-- `B = Uᵀ - U` for `U = U(B, id)`, `B` skew. -/
lemma transpose_sub_companion {B : Mat n} (hB : IsSkew B) : (companion B)ᵀ - companion B = B := by
  ext a b
  simp only [companion, sub_apply, transpose_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), if_neg (ne_of_lt h), if_pos h]; ring
  · have := hB a a; simp; omega
  · rw [if_neg (ne_of_lt h), if_pos h, if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), hB a b]
    ring

/-- The integer upper unitriangular matrices are exactly the companions `U(B, id)` of skew `B`,
and then `B = Uᵀ - U`. -/
lemma isUnitri_iff_companion (U : Mat n) :
    IsUnitri U ↔ ∃ B, IsSkew B ∧ companion B = U := by
  constructor
  · intro hU; exact ⟨Uᵀ - U, isSkew_transpose_sub U, companion_transpose_sub hU⟩
  · rintro ⟨B, -, rfl⟩; exact companion_isUnitri B

lemma eq_transpose_sub_of_companion {U B : Mat n} (hB : IsSkew B) (h : companion B = U) :
    B = Uᵀ - U := by
  rw [← h, transpose_sub_companion hB]

lemma coxPow_congr {U V : Mat n} (hU : IsUnitri U) (hV : IsUnitri V) (h : U = V) (m : ℤ) :
    coxPow hU m = coxPow hV m := by
  subst h; rfl

/-! ### The families of the program are `Reachable` -/

/-- Two moves at `(i, j)` negate `γ_i`. -/
lemma reachable_neg_at {S : Mat n} (hS : IsCartanLike S) {γ : Fin n → Vec n}
    (h : Reachable S γ) {i j : Fin n} (hij : i ≠ j) :
    Reachable S (Function.update γ i (-γ i)) := by
  have hjj : bil S (γ j) (γ j) = 2 := ((h.moveInv hS).root j).bil_self hS
  have h2 := (h.move i j hij (-1) (Or.inr rfl)).move i j hij 1 (Or.inl rfl)
  have hj' : Function.update γ i ((-1 : ℤ) • (reflMat S (γ j) *ᵥ γ i)) j = γ j :=
    Function.update_of_ne (Ne.symm hij) _ _
  rw [hj', Function.update_self, Function.update_idem, mulVec_smul, mulVec_mulVec,
    reflMat_mul_self hjj, one_mulVec, smul_smul] at h2
  simpa using h2

/-- Every sign pattern on the standard basis is reachable when `n ≥ 2`. -/
lemma reachable_signs {S : Mat n} (hS : IsCartanLike S) (hn : ∀ i : Fin n, ∃ j, j ≠ i)
    (T : Finset (Fin n)) :
    Reachable S (fun i => if i ∈ T then -simple i else simple i) := by
  induction T using Finset.induction_on with
  | empty => simpa using Reachable.init
  | @insert a T ha ih =>
    obtain ⟨j, hj⟩ := hn a
    have := reachable_neg_at hS ih (Ne.symm hj)
    convert this using 1
    funext i
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi]

/-- The normalized simple family `normalize(e_i)` is reachable when `n ≥ 2`. -/
lemma reachable_initFamily {S : Mat n} (hS : IsCartanLike S) (hn : 2 ≤ n) (ψ : Fin n → ℝ) :
    Reachable S (initFamily ψ) := by
  have hn' : ∀ i : Fin n, ∃ j, j ≠ i := fun i => by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (by simp [Fin.ext_iff] at e; omega)⟩
  convert reachable_signs hS hn' (Finset.univ.filter fun i => ev ψ (simple i) < 0) using 1
  funext i
  simp [initFamily, normalize]

/-- A descent step is a move. -/
lemma dstep_reachable {S : Mat n} (hS : IsCartanLike S) {ψ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n}
    (h : DStep S ψ Γ Γ') (hΓ : Reachable S Γ) : Reachable S Γ' := by
  cases h with
  | step i j hij hα hdec =>
    obtain ⟨ε, hε, he⟩ := normPos_eq ψ (Γ i - bil S (Γ i) (Γ j) • Γ j)
    have hr : Γ i - bil S (Γ i) (Γ j) • Γ j = reflMat S (Γ j) *ᵥ Γ i := by
      rw [reflMat_mulVec, bil_comm hS]
    rw [he, hr]
    exact hΓ.move i j hij ε hε

lemma reachable_of_chain {S : Mat n} (hS : IsCartanLike S) {ψ : Fin n → ℝ}
    {Γ Γ' : Fin n → Vec n} (h : Relation.ReflTransGen (DStep S ψ) Γ Γ') (hΓ : Reachable S Γ) :
    Reachable S Γ' := by
  induction h with
  | refl => exact hΓ
  | tail _ hs ih => exact dstep_reachable hS hs ih

/-- Every family that the loop exits with is reachable (`n ≥ 2`). -/
lemma LoopEnds.reachable {U : Mat n} (hU : IsUnitri U) (hn : 2 ≤ n) {ψ : Fin n → ℝ}
    {C : Fin n → Vec n} (h : LoopEnds U ψ C) : Reachable (U + Uᵀ) C :=
  reachable_of_chain (isCartanLike_symm_of_unitri hU) h.spec.1
    (reachable_initFamily (isCartanLike_symm_of_unitri hU) hn ψ)

lemma isUnit_det_of_gram {U : Mat n} (hU : IsUnitri U) {C : Fin n → Vec n}
    {π : Equiv.Perm (Fin n)} (hG : IsUnitri ((colMat (C ∘ π))ᵀ * U * colMat (C ∘ π))) :
    IsUnit (colMat C).det := by
  have h1 := det_eq_one_of_unitri hG
  rw [det_mul, det_mul, det_transpose, det_eq_one_of_unitri hU, mul_one] at h1
  exact isUnit_det_colMat_of_comp (IsUnit.of_mul_eq_one _ h1)

/-! ### (Y) -/

lemma upperLabelled_of_le_one {B : Mat n} (hn : n ≤ 1) : UpperLabelled B := by
  intro i j hij
  have := Fin.lt_def.1 hij
  omega

/-- **(Y) A `True` answer is correct.** For every integer upper unitriangular `U`, every beacon
`ψ` and every `certify` window `mmax`: if the program returns `True`, then `B = Uᵀ - U` is
mutation-acyclic. -/
theorem yes {U : Mat n} (hU : IsUnitri U) (ψ : Fin n → ℝ) (mmax : ℕ)
    (h : Returns U ψ mmax true) : MutationAcyclic (Uᵀ - U) := by
  by_cases hn : n ≤ 1
  · exact (upperLabelled_of_le_one hn).isAcyclic.mutationAcyclic
  push Not at hn
  obtain ⟨C, hloop, hfin⟩ := h
  have hreach := hloop.reachable hU hn
  simp only [finalTest, Bool.and_eq_true] at hfin
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hfin.1
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hfin.2
  obtain ⟨π, -, hG1, hG2⟩ := tri_order_sound_gram hl
  obtain ⟨-, g, r, hg, hr, hne, hsc, hst⟩ := certify_sound hU (isUnit_det_of_gram hU hG1) π hm
  set B := Uᵀ - U
  have hB : IsSkew B := isSkew_transpose_sub U
  have hUB : companionAt B 1 = U := companion_transpose_sub hU
  have hcox : coxPow (companion_isUnitri (relabel 1 B)) m = coxPow hU m :=
    coxPow_congr _ _ hUB m
  obtain ⟨ks, π', hmut⟩ := theoremA hB 1 (γ := C) (by rw [hUB]; exact hreach) π
    (by rw [hUB]; exact hG1) (by rw [hUB]; exact hG2) m g hg r (by rw [hcox]; exact hr) hne hsc
    (by rw [hUB]; exact hst)
  rw [hUB] at hmut
  exact mutationAcyclic_of_mutateSeq (quiverOfGram_upper hG2).isAcyclic ks π' hmut

/-- (Y) in terms of the quiver: for a skew `B`, a `True` answer on `U(B, id)` is correct. -/
theorem yes_companion {B : Mat n} (hB : IsSkew B) (ψ : Fin n → ℝ) (mmax : ℕ)
    (h : Returns (companion B) ψ mmax true) : MutationAcyclic B := by
  have := yes (companion_isUnitri B) ψ mmax h
  rwa [transpose_sub_companion hB] at this

/-- (Y) for the whole program (beacon included; `certify` window `mmax`). -/
theorem runsWith_yes {U : Mat n} (hU : IsUnitri U) {s : ℚ} {mmax : ℕ}
    (h : RunsWith U s mmax true) : MutationAcyclic (Uᵀ - U) := by
  obtain ⟨ψ, -, hψ⟩ := h
  exact yes hU ψ mmax hψ

/-- (Y) for `is_mutation_acyclic(U, s)` as written (window `40`). -/
theorem is_mutation_acyclic_yes {U : Mat n} (hU : IsUnitri U) {s : ℚ}
    (h : is_mutation_acyclic U s true) : MutationAcyclic (Uᵀ - U) :=
  runsWith_yes hU h

/-- On a quiver that is not mutation-acyclic, a halting run returns `False`. -/
theorem returns_false_of_not_mutationAcyclic {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ}
    (hna : ¬ MutationAcyclic (Uᵀ - U)) (hh : Halts U ψ) (mmax : ℕ) : Returns U ψ mmax false := by
  obtain ⟨b, hb⟩ := hh.returns mmax
  cases b
  · exact hb
  · exact absurd (yes hU ψ mmax hb) hna

end QuiverMutation.UserImpl
