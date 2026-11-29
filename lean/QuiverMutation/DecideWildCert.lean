import QuiverMutation.CertStage
import QuiverMutation.UserImpl.Model

/-!
# Certificate-level lemmas for the decision procedure on connected wild inputs

* `partPerm p`: the computable "stable partition" permutation listing first the indices satisfying `p`
  (in increasing order), then the others (`partPerm_first`, `partPerm_prod`). It is the labelling `τ`
  that `theoremA_core` constructs (existentially, `exists_perm_filter_first`).
* `theoremA_core_at`, `check_of_signs_at`: Theorem A and `CertStage.check_of_signs` with this explicit `τ`.
* `check_reorder`: the facts of `check_of_signs` transfer from one triangular order of a basis to any other
  triangular (obtuse) order, so the certificate built from the order computed by `UserImpl.tri_order` passes.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace DecideW

/-! ### The stable partition permutation -/

/-- The list of the indices satisfying `p`, then the others. -/
def partList (p : Fin n → Prop) [DecidablePred p] : List (Fin n) :=
  (List.finRange n).filter (fun x => p x) ++ (List.finRange n).filter (fun x => ¬ p x)

lemma partList_perm (p : Fin n → Prop) [DecidablePred p] : (partList p).Perm (List.finRange n) := by
  simpa [partList] using List.filter_append_perm (fun x => decide (p x)) (List.finRange n)

lemma partList_nodup (p : Fin n → Prop) [DecidablePred p] : (partList p).Nodup :=
  (partList_perm p).nodup_iff.2 (List.nodup_finRange n)

lemma partList_mem (p : Fin n → Prop) [DecidablePred p] (x : Fin n) : x ∈ partList p :=
  (partList_perm p).mem_iff.2 (List.mem_finRange x)

lemma partList_length (p : Fin n → Prop) [DecidablePred p] : (partList p).length = n := by
  rw [(partList_perm p).length_eq, List.length_finRange]

/-- **The stable partition permutation** (computable): `a ↦ (partList p)[a]`. -/
def partPerm (p : Fin n → Prop) [DecidablePred p] : Equiv.Perm (Fin n) :=
  (finCongr (partList_length p).symm).trans
    ((partList_nodup p).getEquivOfForallMemList (partList p) (partList_mem p))

lemma partPerm_apply (p : Fin n → Prop) [DecidablePred p] (a : Fin n) :
    partPerm p a = (partList p)[a.val]'(by rw [partList_length]; exact a.isLt) := rfl

lemma map_partPerm (p : Fin n → Prop) [DecidablePred p] :
    (List.finRange n).map (partPerm p) = partList p := by
  apply List.ext_getElem (by simp [partList_length])
  intro i h1 h2; simp [partPerm_apply]

/-- Indices satisfying `p` come first. -/
lemma partPerm_first (p : Fin n → Prop) [DecidablePred p] :
    ∀ a b, a < b → p (partPerm p b) → p (partPerm p a) := by
  set L1 := (List.finRange n).filter (fun x => p x)
  set L2 := (List.finRange n).filter (fun x => ¬ p x)
  have hlen : (partList p).length = n := partList_length p
  have hL : partList p = L1 ++ L2 := rfl
  intro a b hab hb
  rw [partPerm_apply] at hb ⊢
  simp only [hL] at hb ⊢
  have hb1 : b.val < L1.length := by
    by_contra hcon
    rw [List.getElem_append_right (by omega)] at hb
    have := List.mem_filter.1 (List.getElem_mem (l := L2) (n := b.val - L1.length) (by
      have := b.isLt; rw [hL, List.length_append] at hlen; omega))
    exact (by simpa using this.2 : ¬ p _) hb
  rw [List.getElem_append_left (by have := Fin.lt_def.1 hab; omega)]
  exact (by simpa using (List.mem_filter.1 (List.getElem_mem (l := L1) (n := a.val)
    (by have := Fin.lt_def.1 hab; omega))).2)

/-- Products of a family whose crossing pairs commute are unchanged by `partPerm`. -/
lemma partPerm_prod (p : Fin n → Prop) [DecidablePred p] {M : Type*} [Monoid M] (f : Fin n → M)
    (hc : ∀ a b, a < b → ¬ p a → p b → Commute (f a) (f b)) :
    ((List.finRange n).map (f ∘ partPerm p)).prod = ((List.finRange n).map f).prod := by
  rw [← List.map_map, map_partPerm, partList, List.map_append, List.prod_append]
  exact (prod_map_filter p f (List.finRange n) (List.pairwise_lt_finRange n)
    (fun a b hab => hc a b hab)).symm

/-! ### Theorem A with the explicit labelling -/

/-- **Theorem A**, core, with the explicit labelling `τ = partPerm (Nonneg ∘ r)` (positive rows first, each
block in increasing order). The proof is that of `theoremA_core`. -/
theorem theoremA_core_at {B : Mat n} (hB : IsSkew B) (σ : Equiv.Perm (Fin n)) {γ : Fin n → Vec n}
    (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)) a b ≤ 0)
    (m g : ℤ) (hg : g = 1 ∨ g = -1) (r : Fin n → Vec n)
    (hr : ∀ k, colMat (γ ∘ π) *ᵥ r k =
      g • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k))
    (hne : ∀ k, r k ≠ 0) (_hsc : ∀ k, Nonneg (r k) ∨ Nonpos (r k))
    (hst : StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1))
    (hroots : ∀ k, IsRealRoot
      (cartan (quiverOfGram ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)))) (r k)) :
    (Certificate.mk
      (quiverOfGram ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)))
      (r ∘ partPerm (fun k => Nonneg (r k)))
      ((partPerm (fun k => Nonneg (r k))).trans σ)).Valid B := by
  -- notation
  set U := companionAt B σ with hUdef
  have hU : IsUnitri U := companion_isUnitri (relabel σ B)
  set S := U + Uᵀ
  have hS : IsCartanLike S := isCartanLike_symm_of_unitri hU
  set P := colMat (γ ∘ π)
  set G := Pᵀ * U * P
  set B0 := quiverOfGram G
  have hB0skew : IsSkew B0 := quiverOfGram_isSkew G
  have hB0up : UpperLabelled B0 := quiverOfGram_upper hG2
  have hcompB0 : companion B0 = G := companion_quiverOfGram hG1
  have hS0 : cartan B0 = G + Gᵀ := by rw [cartan_eq_companion_add hB0skew hB0up, hcompB0]
  have hS0' : IsCartanLike (cartan B0) := isCartanLike_cartan hB0skew
  have hiso : Pᵀ * S * P = cartan B0 := by
    rw [hS0]; simp only [S, Matrix.mul_add, Matrix.add_mul, G, transpose_mul, transpose_transpose,
      Matrix.mul_assoc]
  -- `P` is invertible
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    have h2 : U.det = 1 := det_eq_one_of_unitri hU
    simp only [G, det_mul, det_transpose, h2, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Pinv := P⁻¹
  have hPP : P * Pinv = 1 := mul_nonsing_inv P hdetP
  have hPinvP : Pinv * P = 1 := nonsing_inv_mul P hdetP
  have hPe : ∀ a, P *ᵥ simple a = γ (π a) := fun a => colMat_mulVec_simple _ a
  -- `c^m`
  set c := reflProd S simple
  set cm := coxPow hU m
  set cmi := coxPow hU (-m)
  have hcm : IsW S cm := isW_coxPow hU m
  obtain ⟨hcmi_cm, hcm_cmi⟩ := coxPow_inv hU m
  set w : Fin n → Vec n := fun k => cm *ᵥ simple k
  have hr' : ∀ k, P *ᵥ r k = g • (cm *ᵥ simple k) := hr
  have hrk : ∀ k, r k = g • (Pinv *ᵥ w k) := by
    intro k
    have := congrArg (Pinv *ᵥ ·) (hr' k)
    simp only at this
    rw [show Pinv *ᵥ (P *ᵥ r k) = r k by rw [mulVec_mulVec, hPinvP, one_mulVec], mulVec_smul] at this
    exact this
  -- the bilinear forms
  have hbilS0 : ∀ a b, bil (cartan B0) (r a) (r b) = U a b + U b a := by
    intro a b
    have hra : P *ᵥ r a = g • w a := hr' a
    have hrb : P *ᵥ r b = g • w b := hr' b
    rw [← hiso, ← bil_mulVec_mulVec, hra, hrb]
    simp only [bil, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hgg : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
    have := hcm.bil_mulVec hS (simple a) (simple b)
    simp only [bil] at this
    rw [← mul_assoc, hgg, one_mul]
    change bil S (w a) (w b) = _
    simp only [w]
    rw [hcm.bil_mulVec hS]
    simp [bil, S, simple, mulVec, dotProduct, Pi.single_apply]
  have hbilG : ∀ a b, bil G (r a) (r b) = U a b := by
    intro a b
    have hra : P *ᵥ r a = g • w a := hr' a
    have hrb : P *ᵥ r b = g • w b := hr' b
    rw [show G = Pᵀ * U * P from rfl, ← bil_mulVec_mulVec, hra, hrb]
    simp only [bil, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hgg : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
    rw [← mul_assoc, hgg, one_mul]
    change bil U (cm *ᵥ simple a) (cm *ᵥ simple b) = _
    rw [bil_mulVec_mulVec, coxPow_preserves hU m]
    simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
  -- signs
  set ε : Fin n → ℤ := fun k => if Nonneg (r k) then 1 else -1
  have hnn_np : ∀ k, Nonpos (r k) → ¬ Nonneg (r k) := by
    intro k h1 h2; exact hne k (funext fun i => le_antisymm (h1 i) (h2 i))
  have hsame : ∀ a b, SameSign (r a) (r b) → ε a = ε b := by
    intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ε, ha, hb]
    · simp [ε, hnn_np a ha, hnn_np b hb]
  -- (2) same-sign pairs are obtuse
  have hobtuse : ∀ a b, a ≠ b → SameSign (r a) (r b) →
      bil (cartan B0) (r a) (r b) ≤ 0 := by
    intro a b hab hss
    rw [hbilS0]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [hU.lower b a h, add_zero]; exact (hst a b h).1 (hsame a b hss)
    · rw [hU.lower a b h, zero_add]
      have hss' : SameSign (r b) (r a) := by
        rcases hss with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩
      exact (hst b a h).1 (hsame b a hss')
  -- (4) the predicted exchange matrix
  have hexch : ∀ a b, B (σ a) (σ b) = r a ⬝ᵥ (B0 *ᵥ r b) := by
    intro a b
    rw [show B0 = Gᵀ - G from quiverOfGram_eq hG1, sub_mulVec, dotProduct_sub]
    have h1 : r a ⬝ᵥ (Gᵀ *ᵥ r b) = bil G (r b) (r a) := by
      simp only [bil]; rw [dotProduct_comm, ← vecMul_transpose, transpose_transpose,
        ← dotProduct_mulVec]
    rw [h1, show r a ⬝ᵥ (G *ᵥ r b) = bil G (r a) (r b) from rfl, hbilG, hbilG]
    simp only [U, companionAt, companion, relabel_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h]
    · have := hB (σ a) (σ a); simp; omega
    · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h, hB (σ b) (σ a)]
  -- (3) the product of the reflections
  have hrefl : ∀ k, reflMat (cartan B0) (r k) = (Pinv * cm) * reflMat S (simple k) * (cmi * P) := by
    intro k
    rw [← reflMat_transport hiso hPP (r k), hr' k]
    have hgs : ∀ v : Vec n, reflMat S (g • v) = reflMat S v := by
      intro v; rcases hg with rfl | rfl
      · rw [one_smul]
      · rw [neg_one_smul, reflMat_neg]
    rw [hgs, reflMat_mulVec_conj hS hcm hcmi_cm hcm_cmi]
    simp only [Matrix.mul_assoc]
    rfl
  have hconj : ∀ (l : List (Fin n)) (A A' : Mat n), A' * A = 1 → A * A' = 1 →
      (l.map fun k => A * reflMat S (simple k) * A').prod =
        A * (l.map fun k => reflMat S (simple k)).prod * A' := by
    intro l A A' h1 h2
    induction l with
    | nil => simp [h2]
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A' A, h1, Matrix.one_mul]
  have hprod : reflProd (cartan B0) r = Pinv * c * P := by
    unfold reflProd
    simp only [hrefl]
    rw [hconj (List.finRange n) (Pinv * cm) (cmi * P)]
    · change Pinv * cm * c * (cmi * P) = Pinv * c * P
      rw [Matrix.mul_assoc Pinv cm c, coxPow_commute hU m]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc cm cmi, hcm_cmi, Matrix.one_mul]
    · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P Pinv, hPP, Matrix.one_mul, hcmi_cm]
    · simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc cm cmi, hcm_cmi, Matrix.one_mul, hPinvP]
  have hcP : c * P = P * coxeter B0 := by
    have hUc : U * c = -Uᵀ := mul_reflProd_simple hU
    have hB0c : G * coxeter B0 = -Gᵀ := by rw [← hcompB0]; exact companion_mul_coxeter hB0skew hB0up
    have hdetU : IsUnit U.det := by rw [det_eq_one_of_unitri hU]; exact isUnit_one
    have hL : (U⁻¹ * Pinvᵀ) * (Pᵀ * U) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pinvᵀ, ← transpose_mul, hPP, transpose_one,
        Matrix.one_mul, nonsing_inv_mul U hdetU]
    have heq : (Pᵀ * U) * (c * P) = (Pᵀ * U) * (P * coxeter B0) := by
      calc (Pᵀ * U) * (c * P) = Pᵀ * (U * c) * P := by simp only [Matrix.mul_assoc]
        _ = -(Gᵀ) := by rw [hUc]; simp [G, transpose_mul, Matrix.mul_assoc]
        _ = G * coxeter B0 := hB0c.symm
        _ = (Pᵀ * U) * (P * coxeter B0) := by simp only [G, Matrix.mul_assoc]
    calc c * P = (U⁻¹ * Pinvᵀ) * (Pᵀ * U) * (c * P) := by rw [hL, Matrix.one_mul]
      _ = (U⁻¹ * Pinvᵀ) * (Pᵀ * U) * (P * coxeter B0) := by
        rw [Matrix.mul_assoc _ (Pᵀ * U), heq, ← Matrix.mul_assoc]
      _ = P * coxeter B0 := by rw [hL, Matrix.one_mul]
  have hcox : reflProd (cartan B0) r = coxeter B0 := by
    rw [hprod, Matrix.mul_assoc, hcP, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]
  -- (3') move the positive vectors to the front
  set τ := partPerm (fun k => Nonneg (r k)) with hτdef
  have hτpos := partPerm_first (fun k => Nonneg (r k))
  have hτprod := fun {M : Type} [Monoid M] (f : Fin n → M) => partPerm_prod (fun k => Nonneg (r k)) (M := M) f
  have hcomm : ∀ a b, a < b → ¬ Nonneg (r a) → Nonneg (r b) →
      Commute (reflMat (cartan B0) (r a)) (reflMat (cartan B0) (r b)) := by
    intro a b hab ha hb
    have hU0 : U a b = 0 := (hst a b hab).2 (by simp [ε, ha]) (by simp [ε, hb])
    have horth : bil (cartan B0) (r a) (r b) = 0 := by rw [hbilS0, hU0, hU.lower b a hab]; simp
    have horth' : bil (cartan B0) (r b) (r a) = 0 := by rw [bil_comm hS0', horth]
    rw [Commute, SemiconjBy, ext_iff_mulVec]; intro x
    simp only [← mulVec_mulVec, reflMat_mulVec, bil_sub_smul_right, horth, horth']
    ext i; simp; ring
  let cert : Certificate n := ⟨B0, r ∘ τ, τ.trans σ⟩
  have hvalid : cert.Valid B := by
    refine ⟨hB0skew, hB0up, fun a => hroots (τ a), ?_, ?_, ?_, ?_⟩
    · intro a b hab hss; exact hobtuse (τ a) (τ b) (τ.injective.ne hab) hss
    · intro a b hab ⟨hna, hpb⟩
      have hpa := hτpos a b hab hpb
      exact hnn_np (τ a) hna hpa
    · change ((List.finRange n).map ((fun k => reflMat (cartan B0) (r k)) ∘ τ)).prod = _
      rw [hτprod _ hcomm]; exact hcox
    · intro a b; exact hexch (τ a) (τ b)
  exact hvalid


/-- The labelling of the certificate at `(P, g, m)`: positive rows first. -/
noncomputable def certTau (U P : Mat n) (hU : IsUnitri U) (g m : ℤ) : Equiv.Perm (Fin n) :=
  partPerm (fun k => Nonneg (g • (P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k))))

/-- **`CertStage.check_of_signs` with the explicit labelling `certTau`.** -/
theorem check_of_signs_at {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n} {π : Equiv.Perm (Fin n)}
    (hG1 : IsUnitri ((colMat (γ ∘ π))ᵀ * U * colMat (γ ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (γ ∘ π))ᵀ * U * colMat (γ ∘ π)) a b ≤ 0)
    (hRR : ∀ v, IsRealRoot (U + Uᵀ) v →
      IsRealRoot (cartan (quiverOfGram ((colMat (γ ∘ π))ᵀ * U * colMat (γ ∘ π)))) ((colMat (γ ∘ π))⁻¹ *ᵥ v))
    (m g : ℤ) (hg : g = 1 ∨ g = -1)
    (hne : ∀ k, (colMat (γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k) ≠ 0)
    (hsc : ∀ k, Nonneg ((colMat (γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) ∨
      Nonpos ((colMat (γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
    (hst : StOk U (fun k => if Nonneg (g • ((colMat (γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
      then 1 else -1)) :
    (CertStage.cert U (colMat (γ ∘ π)) hU g m (certTau U (colMat (γ ∘ π)) hU g m)).check (Uᵀ - U) = true := by
  have hB : IsSkew (Uᵀ - U) := UserImpl.isSkew_transpose_sub U
  have hUB : companionAt (Uᵀ - U) 1 = U := UserImpl.companion_transpose_sub hU
  have hcox : coxPow (companion_isUnitri (relabel 1 (Uᵀ - U))) m = coxPow hU m :=
    UserImpl.coxPow_congr _ _ hUB m
  set P := colMat (γ ∘ π) with hPdef
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P (det_isUnit_of_gram hU hG1 rfl)
  set r : Fin n → Vec n := fun k => g • (P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) with hr
  have hS0 : IsCartanLike (cartan (quiverOfGram (Pᵀ * U * P))) := isCartanLike_cartan (quiverOfGram_isSkew _)
  have hv := theoremA_core_at hB 1 (γ := γ) π (by rw [hUB]; exact hG1) (by rw [hUB]; exact hG2) m g hg r
    (fun k => by
      rw [hcox, ← hPdef]
      simp only [r, mulVec_smul]
      rw [mulVec_mulVec, hPP, one_mulVec])
    (fun k => by
      intro h0; apply hne k
      have := congrArg (g • ·) h0
      simp only [r, smul_smul, smul_zero] at this
      rcases hg with rfl | rfl <;> simpa using this)
    (fun k => by
      rcases hsc k with h | h <;> rcases hg with rfl | rfl
      · left; simpa [r] using h
      · right; intro i; simp only [r, Pi.smul_apply, smul_eq_mul]; linarith [h i]
      · right; simpa [r] using h
      · left; intro i; simp only [r, Pi.smul_apply, smul_eq_mul]; linarith [h i])
    (by rw [hUB]; exact hst)
    (fun k => by
      rw [hUB]
      exact smul_pm_isRealRoot hS0 hg (hRR _ ((isW_coxPow hU m).isRealRoot (.simple k))))
  rw [hUB] at hv
  have hτ : (partPerm fun k => Nonneg (r k)).trans (1 : Equiv.Perm (Fin n)) = partPerm fun k => Nonneg (r k) := by
    ext; simp
  rw [hτ] at hv
  exact Certificate.check_complete hv

/-! ### Changing the triangular order -/

section Reorder

variable {Γ : Fin n → Vec n} {π' π : Equiv.Perm (Fin n)}

lemma colMat_comp_reorder (Γ : Fin n → Vec n) (π' π : Equiv.Perm (Fin n)) (y : Vec n) :
    colMat (Γ ∘ π) *ᵥ (y ∘ (π.trans π'.symm)) = colMat (Γ ∘ π') *ᵥ y := by
  ext i
  simp only [mulVec, dotProduct, colMat, of_apply, Function.comp_apply, Equiv.trans_apply]
  have h : ∀ a, Γ (π a) i = Γ (π' (π'.symm (π a))) i := fun a => by rw [Equiv.apply_symm_apply]
  simp only [h]
  exact Equiv.sum_comp (π.trans π'.symm) (fun b => Γ (π' b) i * y b)

lemma gram_reorder (U : Mat n) (Γ : Fin n → Vec n) (π' π : Equiv.Perm (Fin n)) :
    (colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π) =
      ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')).submatrix (π.trans π'.symm) (π.trans π'.symm) := by
  ext a b
  rw [submatrix_apply, transpose_colMat_mul_mul_apply, transpose_colMat_mul_mul_apply]
  simp [Function.comp_apply, Equiv.trans_apply]

lemma cartan_submatrix (B : Mat n) (ρ : Equiv.Perm (Fin n)) :
    cartan (B.submatrix ρ ρ) = (cartan B).submatrix ρ ρ := by
  ext a b
  simp only [cartan, submatrix_apply, ρ.injective.eq_iff]

lemma inv_reorder {U : Mat n} (hU : IsUnitri U)
    (hG1' : IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')))
    (hG1 : IsUnitri ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π))) (x : Vec n) :
    (colMat (Γ ∘ π))⁻¹ *ᵥ x = ((colMat (Γ ∘ π'))⁻¹ *ᵥ x) ∘ (π.trans π'.symm) := by
  have hP' : colMat (Γ ∘ π') * (colMat (Γ ∘ π'))⁻¹ = 1 :=
    mul_nonsing_inv _ (det_isUnit_of_gram hU hG1' rfl)
  have hP : (colMat (Γ ∘ π))⁻¹ * colMat (Γ ∘ π) = 1 :=
    nonsing_inv_mul _ (det_isUnit_of_gram hU hG1 rfl)
  have h1 : colMat (Γ ∘ π) *ᵥ (((colMat (Γ ∘ π'))⁻¹ *ᵥ x) ∘ (π.trans π'.symm)) = x := by
    rw [colMat_comp_reorder, mulVec_mulVec, hP', one_mulVec]
  conv_lhs => rw [← h1]
  rw [mulVec_mulVec, hP, one_mulVec]

lemma nonneg_comp_iff (x : Vec n) (ρ : Equiv.Perm (Fin n)) : Nonneg (x ∘ ρ) ↔ Nonneg x := by
  constructor
  · intro h i; have := h (ρ.symm i); simpa using this
  · intro h i; exact h (ρ i)

lemma nonpos_comp_iff (x : Vec n) (ρ : Equiv.Perm (Fin n)) : Nonpos (x ∘ ρ) ↔ Nonpos x := by
  constructor
  · intro h i; have := h (ρ.symm i); simpa using this
  · intro h i; exact h (ρ i)

lemma comp_ne_zero {x : Vec n} (hx : x ≠ 0) (ρ : Equiv.Perm (Fin n)) : x ∘ ρ ≠ 0 := by
  intro h; apply hx; funext i
  have := congrFun h (ρ.symm i); simpa using this

/-- **Changing the triangular order.** If the facts of `check_of_signs` hold for the order `π'` of `Γ`, and
`π` is another order with upper unitriangular, obtuse Gram matrix, then the certificate at `π` with the
labelling `certTau` passes the checker. -/
theorem check_reorder {U : Mat n} (hU : IsUnitri U)
    (hG1' : IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')))
    (hRR' : ∀ v, IsRealRoot (U + Uᵀ) v →
      IsRealRoot (cartan (quiverOfGram ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')))) ((colMat (Γ ∘ π'))⁻¹ *ᵥ v))
    (m g : ℤ) (hg : g = 1 ∨ g = -1)
    (hne' : ∀ k, (colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k) ≠ 0)
    (hsc' : ∀ k, Nonneg ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) ∨
      Nonpos ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
    (hst' : StOk U (fun k => if Nonneg (g • ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
      then 1 else -1))
    (hG1 : IsUnitri ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)) a b ≤ 0) :
    (CertStage.cert U (colMat (Γ ∘ π)) hU g m (certTau U (colMat (Γ ∘ π)) hU g m)).check (Uᵀ - U) = true := by
  set ρ := π.trans π'.symm with hρ
  have hinv := inv_reorder hU hG1' hG1
  have hq : quiverOfGram ((colMat (Γ ∘ π))ᵀ * U * colMat (Γ ∘ π)) =
      (quiverOfGram ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π'))).submatrix ρ ρ := by
    rw [quiverOfGram_eq hG1, quiverOfGram_eq hG1', gram_reorder U Γ π' π]
    ext a b; rfl
  refine check_of_signs_at hU hG1 hG2 (fun v hv => ?_) m g hg (fun k => ?_) (fun k => ?_) ?_
  · rw [hq, cartan_submatrix, hinv]
    exact AdjDescent.isRealRoot_reindex (hRR' v hv) ρ
  · rw [hinv]; exact comp_ne_zero (hne' k) ρ
  · rw [hinv, nonneg_comp_iff, nonpos_comp_iff]; exact hsc' k
  · have e : (fun k => if Nonneg (g • ((colMat (Γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k))) then (1 : ℤ) else -1) =
        fun k => if Nonneg (g • ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k))) then 1 else -1 := by
      funext k
      rw [hinv]
      have : g • (((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) ∘ ρ) =
          (g • ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k))) ∘ ρ := by
        ext i; simp
      rw [this]
      exact if_congr (nonneg_comp_iff _ ρ) rfl rfl
    rw [e]; exact hst'

end Reorder

/-! ### The certificate stage, with the facts the algorithm needs -/

/-- **What the algorithm needs about the output `Γ` of the run** (a strengthening of `CertStage.CertFacts`,
`λ₊` part): an order `π'` with upper unitriangular obtuse Gram matrix, `P⁻¹` (`P = colMat (Γ ∘ π')`) maps
real roots of `U + Uᵀ` to real roots of the Gram quiver, the entry bound `|P⁻¹ c^m e_k| ≤ ρ^{|m|} Rb`, and,
under the `λ₊` test, at every `m` past the threshold a sign `g'` such that the coordinates of `c^m e_k` are
nonzero, sign-coherent, and `StOk` holds for the signs of `g' P⁻¹ c^m e_k`. -/
def CertFactsAlg (U : Mat n) (hU : IsUnitri U) (ρ C Rb : ℝ) (lamP : Fin n → ℝ) (Γ : Fin n → Vec n) :
    Prop :=
  ∃ π' : Equiv.Perm (Fin n),
    IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) ∧
    (∀ a b, a < b → ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) a b ≤ 0) ∧
    (∀ v, IsRealRoot (U + Uᵀ) v →
      IsRealRoot (cartan (quiverOfGram ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π'))))
        ((colMat (Γ ∘ π'))⁻¹ *ᵥ v)) ∧
    (∀ (m : ℤ) (k i : Fin n),
      |((((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| ≤ ρ ^ m.natAbs * Rb) ∧
    ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ (lamP k))) →
      ∀ m : ℕ, C ^ n * ρ ^ 2 < ρ ^ (2 * m) →
        ∃ g' : ℤ, (g' = 1 ∨ g' = -1) ∧
          (∀ k, (colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k) ≠ 0) ∧
          (∀ k, Nonneg ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) ∨
            Nonpos ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k))) ∧
          StOk U (fun k => if Nonneg (g' • ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
            then 1 else -1))

open CertStage Kac in
/-- **The certificate stage, algorithmic form** (the proof is that of `CertStage.cert_stage`). In the setting
of `seed_run`: some `m₀ ≤ mStar` passes the threshold with `ρ^{m₀} ≤ Λ² cCⁿ`; and there are rows `r±`
(`r₊` with a nonzero adjugate row), signs `σ, ε` and `j ≤ 2n` such that for every exact oracle of `σψ_j` the
computable run returns `Γ''` within the budget, and `CertFactsAlg` holds for `Γ''`. -/
theorem cert_stage_alg {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    (∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 ≤ (Caps.LamN n βin : ℝ) ^ 2 * (cCN n βin : ℝ) ^ n) ∧
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      (∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0) ∧
      ∀ (O' : Accel.Oracle ((σ : ℝ) •
          Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t))
        {X E Ub : ℕ}, Caps.BnC n βin ≤ 2 ^ X →
        Caps.BnC n βin * (n.factorial * (max 1 (Caps.BnC n βin)) ^ n) ≤ E →
        (∀ r < n, Accel.ubd r (Caps.BnC n βin) ≤ Ub) →
        ∃ (Γ'' : Fin n → Vec n) (c : ℕ),
          (c : ℝ) ≤ n * Real.logb 2 (Caps.BnC n βin) +
            n * (Accel.ubd n (Caps.BnC n βin) + 1) * (n * Real.logb 2 (Caps.BnC n βin) + 1) ∧
          (∀ budget, c ≤ budget →
            (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (Accel.capOK E) E Ub
              budget Finset.univ (fun a => normPos ((σ : ℝ) •
                Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t)
                  (simple a))).val.map Subtype.val = some (Γ'', budget - c)) ∧
          CertFactsAlg U hU sd.ρ (cC n βin) (Caps.BnC n βin)
            (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k) Γ'' := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hBs := fun μ i k => adjugate_scalar_sub_eq (reflProd (U + Uᵀ) simple) μ i k
  obtain ⟨⟨rp, hp0⟩, ⟨rm, hm0⟩⟩ := exists_nonzero_rows hskew hup hconn hwild sd hgram hU hcox
  obtain ⟨hdet1, hdet2, hΛ, hρm1, hbdP, hbdM⟩ :=
    rows_facts hskew hup hconn hwild sd hgram hU hcox hroots hβin hp0 hm0
  have hC1 : 1 ≤ cC n βin := by
    unfold cC
    have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : (1 : ℝ) ≤ cBound n βin ^ n := one_le_pow₀ (one_le_cBound n βin)
    nlinarith
  have hC0 : 0 < cC n βin := by linarith
  -- the exponent
  have hthr : cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * mStar n βin) := by
    have hΛ0 : (0 : ℝ) ≤ Caps.LamN n βin := Nat.cast_nonneg _
    have := thr_of_ge (M := cCN n βin ^ n * (Caps.LamN n βin + 1) ^ (n - 1)) hρ1 hC1 hΛ0 hρm1
      (by rw [cC_eq]; push_cast; exact le_rfl)
    unfold mStar; exact this
  have hsmall : ∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 ≤ (Caps.LamN n βin : ℝ) ^ 2 * (cCN n βin : ℝ) ^ n := by
    obtain ⟨m0, hm0le, hm0thr, hm0bd⟩ := exists_small_thr hρ1 hΛ hC1 hthr
    refine ⟨m0, hm0le, hm0thr, ?_⟩
    rw [← cC_eq]; exact hm0bd
  refine ⟨hsmall, ?_⟩
  -- the functional, as in `Caps.caps_closed_height`
  obtain ⟨σ, ε, κ, A, hσ, hε, hκ, hA, hψall⟩ :=
    psiF_phiU hskew hup hconn hwild sd hgram hU hcox hBs ht htq hp0 hm0
  obtain ⟨j, hj, hgood⟩ := exists_good_grid hskew hup sd hA ht htq
  obtain ⟨hwt, hne, Kmax, rlo, rhi, hrlo, hK, hr, hBn⟩ :=
    Caps.caps_closed hskew hup hconn hwild sd hgram hU hcox hBs ht htq hp0 hm0 hroots hβin hσ hε hκ hA hj
      (hψall j)
  have hη : 0 < t ^ j * κ := by positivity
  have hu : 0 < A / (t ^ j) ^ 2 := by positivity
  have hδ : 0 < Real.log sd.ρ / (2 * (2 * n + 1)) := by have := Real.log_pos hρ1; positivity
  obtain ⟨hH0, hH⟩ := Accel.caps_height hskew hup hconn hwild sd i0 hwt hgram hU hroots hgenL hη hu hδ
    hgood (hψall j) hne hrlo hK hr hBn
  obtain ⟨w0, hw0, hP0, hsimple0⟩ := gstar hskew hup hconn hwild sd i0 hwt hu hδ hgood
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, hp0, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨Γ'', c, ⟨π, hπ⟩, hc, hrun⟩ := Accel.accel_input_affineF_at hskew hup hconn hwild sd i0 hgram hU
    hroots hgenL hη hu hδ hgood (hψall j) hH0 hH le_rfl hw0 hP0 hsimple0 O' hX hE hUb
  refine ⟨Γ'', c, hc, hrun, ?_⟩
  -- the chamber basis in a triangular order
  have hugen : ∀ x, tu sd x ≠ A / (t ^ j) ^ 2 := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  obtain ⟨π', hG1, hG2, hRR⟩ := chamber_order hskew hup hconn hwild sd hu hugen hw0 hP0 hgram hU hroots hπ
  -- the adjugate rows and the functional `ψ_g = θ λ₊' + λ₋'`
  obtain ⟨lamP, hlamP⟩ : ∃ f : Fin n → ℝ,
      f = fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k := ⟨_, rfl⟩
  obtain ⟨lamM, hlamM⟩ : ∃ f : Fin n → ℝ,
      f = fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k := ⟨_, rfl⟩
  rw [← hlamP]
  have hlamPk : ∀ k, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k = lamP k :=
    fun k => by rw [hlamP]
  have hlamMk : ∀ k, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k = lamM k :=
    fun k => by rw [hlamM]
  have hlamPe : ∀ x, lamP ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lamP ⬝ᵥ x) := by
    rw [hlamP]; exact adj_row_eig hdet1 rp
  have hlamMe : ∀ x, lamM ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ⁻¹ * (lamM ⬝ᵥ x) := by
    rw [hlamM]; exact adj_row_eig hdet2 rm
  have hbdP' : ∀ k, 1 ≤ |lamP k| * cC n βin ^ (n - 1) ∧ |lamP k| ≤ cC n βin := fun k => by
    rw [← hlamPk]; exact hbdP k
  have hbdM' : ∀ k, 1 ≤ |lamM k| * cC n βin ^ (n - 1) ∧ |lamM k| ≤ cC n βin := fun k => by
    rw [← hlamMk]; exact hbdM k
  have hlamPpos : ∀ k, 0 < |lamP k| := fun k => by
    by_contra h; push Not at h
    have h0 : |lamP k| = 0 := le_antisymm h (abs_nonneg _)
    have := (hbdP' k).1; rw [h0, zero_mul] at this; linarith
  have hlamMpos : ∀ k, 0 < |lamM k| := fun k => by
    by_contra h; push Not at h
    have h0 : |lamM k| = 0 := le_antisymm h (abs_nonneg _)
    have := (hbdM' k).1; rw [h0, zero_mul] at this; linarith
  have hσabs : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  have hσεpm : σ * ε = 1 ∨ σ * ε = -1 := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
  have hσεabs : |((σ * ε : ℤ) : ℝ)| = 1 := by rcases hσεpm with h | h <;> simp [h]
  obtain ⟨lp, hlp_def⟩ : ∃ f : Fin n → ℝ, f = (σ : ℝ) • lamP := ⟨_, rfl⟩
  obtain ⟨lm, hlm_def⟩ : ∃ f : Fin n → ℝ, f = ((σ * ε : ℤ) : ℝ) • lamM := ⟨_, rfl⟩
  have hlpk : ∀ k, lp k = σ * lamP k := fun k => by rw [hlp_def]; rfl
  have hlmk : ∀ k, lm k = ((σ * ε : ℤ) : ℝ) * lamM k := fun k => by rw [hlm_def]; rfl
  have habs1 : ∀ k, |lp k| = |lamP k| := fun k => by rw [hlpk, abs_mul, hσabs, one_mul]
  have habs2 : ∀ k, |lm k| = |lamM k| := fun k => by rw [hlmk, abs_mul, hσεabs, one_mul]
  have hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lp ⬝ᵥ x) := fun x => by
    rw [hlp_def, smul_dotProduct, smul_dotProduct, hlamPe, smul_eq_mul, smul_eq_mul]; ring
  have hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ⁻¹ * (lm ⬝ᵥ x) := fun x => by
    rw [hlm_def, smul_dotProduct, smul_dotProduct, hlamMe, smul_eq_mul, smul_eq_mul]; ring
  -- the separation `σ λ₊ = κ ℓ⁺ ∘ L`, `σ ε λ₋ = -κ A ℓ⁻ ∘ L`
  have ht1 : 1 < t := by
    by_contra h; push Not at h
    have : t ^ (2 * n + 1) ≤ 1 := pow_le_one₀ ht.le h
    linarith
  have hsep : ∀ k, (σ : ℝ) * lamP k = κ * ev (ellP sd) (L *ᵥ simple k) ∧
      ((σ * ε : ℤ) : ℝ) * lamM k = -(κ * A * ev (ellM sd) (L *ᵥ simple k)) := by
    intro k
    have h0 := hψall 0 (simple k)
    have h1 := hψall 1 (simple k)
    rw [ev_smul_fun, ev_simple, Caps.psiF_split hBs htq rp rm ε 0 k, ev_phiU_split] at h0
    rw [ev_smul_fun, ev_simple, Caps.psiF_split hBs htq rp rm ε 1 k, ev_phiU_split] at h1
    rw [hlamPk, hlamMk] at h0 h1
    simp only [pow_zero, pow_one, inv_one, one_mul, mul_one, one_pow, div_one] at h0 h1
    have e : t * κ * (ev (ellP sd) (L *ᵥ simple k) - A / t ^ 2 * ev (ellM sd) (L *ᵥ simple k)) =
        t * (κ * ev (ellP sd) (L *ᵥ simple k)) + t⁻¹ * (-(κ * A * ev (ellM sd) (L *ᵥ simple k))) := by
      field_simp; ring
    refine separate ht1 ?_ ?_
    · push_cast; linear_combination h0
    · push_cast; linear_combination h1 + e
  -- the grid value
  have hψj := hψall j
  set s := t ^ j with hsdef
  have hs1 : 1 ≤ s := one_le_pow₀ ht1.le
  have hsρ : s ≤ sd.ρ := by rw [← htq]; exact pow_le_pow_right₀ ht1.le (by omega)
  have hs0 : 0 < s := by linarith
  set u := A / s ^ 2 with hudef
  have hψdef : ∀ v, ev ((σ : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε
      (2 * n + 1) j t) v = s * ev lp v + s⁻¹ * ev lm v := by
    intro v
    rw [hlp_def, hlm_def]
    simp only [ev_smul_fun]
    unfold ev
    simp only [Caps.psiF_split hBs htq rp rm ε j, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hlamPk, hlamMk, ← hsdef]; push_cast; ring
  have hψg : ∀ v : Vec n, s ^ 2 * (lp ⬝ᵥ vR v) + lm ⬝ᵥ vR v =
      s * ((s * κ) * ev (phiU sd u) (L *ᵥ v)) := by
    intro v
    rw [← hψj v, hψdef, ev_eq_dotProduct, ev_eq_dotProduct]
    field_simp
  -- the height floor of the chamber basis
  set g0 := min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
    Real.sqrt (nuLow n (wT n (wT n βin)) * |ellP sd ⬝ᵥ sd.yp|) with hg0
  have hnu : 0 < nuLow n (wT n (wT n βin)) := nuLow_pos n _ hn
  have hly : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
  have hg0pos : 0 < g0 := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos hnu hly))
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  set hmin := s * ((s * κ) * (Real.sqrt u * g0)) with hhmin
  have hmin0 : 0 < hmin := by positivity
  have hpos : ∀ a, hmin ≤ s ^ 2 * (lp ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a)) +
      lm ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a) := by
    intro a
    rw [hψg, colMat_mulVec_simple, Function.comp_apply, hπ]
    have h1 := hsimple0 (π (π' a))
    rw [le_div_iff₀ hsu] at h1
    rw [hhmin]
    apply mul_le_mul_of_nonneg_left _ hs0.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_comm g0 (Real.sqrt u)]
  have hpos' : ∀ a, 0 < s ^ 2 * (lp ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a)) +
      lm ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a) := fun a => lt_of_lt_of_le hmin0 (hpos a)
  have hgs := fun (m : ℤ) k => gset_core hU hG1 hρ0 hlp hlm hmin0.le hpos hpos' m k
    (hRR _ ((isW_coxPow hU m).isRealRoot (.simple k)))
  -- the entry bound
  have hEnt : ∀ (m : ℤ) (k i : Fin n),
      |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| ≤
        sd.ρ ^ m.natAbs * Caps.BnC n βin := by
    intro m k i
    have hx := (hgs m k).2.2.2.2 i
    have hρm : sd.ρ ^ m ≤ sd.ρ ^ m.natAbs := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hρ1.le Int.le_natAbs
    have hρm' : sd.ρ ^ (-m) ≤ sd.ρ ^ m.natAbs := by
      rw [← zpow_natCast, ← Int.natAbs_neg]; exact zpow_le_zpow_right₀ hρ1.le Int.le_natAbs
    have hzp : 0 < sd.ρ ^ m := zpow_pos hρ0 m
    have hzm : 0 < sd.ρ ^ (-m) := zpow_pos hρ0 (-m)
    have hs2 : 0 < s ^ 2 := by positivity
    have htri : |s ^ 2 * sd.ρ ^ m * lp k + sd.ρ ^ (-m) * lm k| ≤
        sd.ρ ^ m.natAbs * (s ^ 2 * |lamP k| + |lamM k|) := by
      calc |s ^ 2 * sd.ρ ^ m * lp k + sd.ρ ^ (-m) * lm k|
          ≤ |s ^ 2 * sd.ρ ^ m * lp k| + |sd.ρ ^ (-m) * lm k| := abs_add_le _ _
        _ = s ^ 2 * sd.ρ ^ m * |lamP k| + sd.ρ ^ (-m) * |lamM k| := by
            rw [abs_mul, abs_mul, abs_mul, habs1, habs2, abs_of_pos hs2, abs_of_pos hzp, abs_of_pos hzm]
        _ ≤ s ^ 2 * sd.ρ ^ m.natAbs * |lamP k| + sd.ρ ^ m.natAbs * |lamM k| := by gcongr
        _ = _ := by ring
    have hcap : s ^ 2 * |lamP k| + |lamM k| ≤ hmin * Caps.BnC n βin := by
      obtain ⟨h1, h2⟩ := hsep k
      have ha : |lamP k| = κ * |ev (ellP sd) (L *ᵥ simple k)| := by
        have := congrArg abs h1
        rwa [abs_mul, hσabs, one_mul, abs_mul, abs_of_pos hκ] at this
      have hb : |lamM k| = κ * A * |ev (ellM sd) (L *ᵥ simple k)| := by
        have := congrArg abs h2
        rwa [abs_mul, hσεabs, one_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hA] at this
      obtain ⟨hr1, hr2⟩ := hr k
      have hsum := sum_le_cap (hne k).1 (hne k).2 hu hly hrlo (hK k) hr1 hr2 hBn
      have hsqrt : Real.sqrt u * Real.sqrt |ellP sd ⬝ᵥ sd.yp| *
          (min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 * Real.sqrt (nuLow n (wT n (wT n βin))) *
            (Caps.BnC n βin : ℝ)) = Real.sqrt u * g0 * Caps.BnC n βin := by
        rw [hg0, Real.sqrt_mul hnu.le]; ring
      rw [hsqrt] at hsum
      have hid : s ^ 2 * |lamP k| + |lamM k| = s ^ 2 * κ *
          (|ev (ellP sd) (L *ᵥ simple k)| + u * |ev (ellM sd) (L *ᵥ simple k)|) := by
        rw [ha, hb, hudef]; field_simp
      rw [hid, hhmin]
      calc s ^ 2 * κ * (|ev (ellP sd) (L *ᵥ simple k)| + u * |ev (ellM sd) (L *ᵥ simple k)|)
          ≤ s ^ 2 * κ * (Real.sqrt u * g0 * Caps.BnC n βin) := by gcongr
        _ = s * (s * κ * (Real.sqrt u * g0)) * Caps.BnC n βin := by ring
    have hfin : |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| * hmin ≤
        sd.ρ ^ m.natAbs * Caps.BnC n βin * hmin := by
      calc _ ≤ _ := hx
        _ ≤ sd.ρ ^ m.natAbs * (s ^ 2 * |lamP k| + |lamM k|) := htri
        _ ≤ sd.ρ ^ m.natAbs * (hmin * Caps.BnC n βin) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right hfin hmin0
  refine ⟨π', hG1, hG2, hRR, hEnt, ?_⟩
  · -- the `λ₊` test
    rintro ⟨g, hg, hst⟩ m hthrm
    have hgσ : g * σ = 1 ∨ g * σ = -1 := by
      rcases hg with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
    have hbig : ∀ k, |lm k| < s ^ 2 * sd.ρ ^ (2 * (m : ℤ)) * |lp k| := by
      intro k
      rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, habs1, habs2]
      obtain ⟨hl1, -⟩ := hbdP' k
      obtain ⟨-, hu2⟩ := hbdM' k
      have hCn : cC n βin ^ n = cC n βin * cC n βin ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hρ2 : 1 ≤ sd.ρ ^ 2 := one_le_pow₀ hρ1.le
      have hθ1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
      have hp := hlamPpos k
      calc |lamM k| ≤ cC n βin := hu2
        _ ≤ cC n βin * (|lamP k| * cC n βin ^ (n - 1)) := le_mul_of_one_le_right hC0.le hl1
        _ = cC n βin ^ n * |lamP k| := by rw [hCn]; ring
        _ ≤ cC n βin ^ n * sd.ρ ^ 2 * |lamP k| := by
            have h := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ cC n βin ^ n * |lamP k|)
            linarith
        _ < sd.ρ ^ (2 * m) * |lamP k| := mul_lt_mul_of_pos_right hthrm hp
        _ ≤ s ^ 2 * sd.ρ ^ (2 * m) * |lamP k| := by
            have : 0 ≤ sd.ρ ^ (2 * m) * |lamP k| := by positivity
            rw [mul_assoc]; exact le_mul_of_one_le_left this hθ1
    have hpat : (fun k => if Nonneg ((g * σ) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
        then (1 : ℤ) else -1) = fun k => g * sgnZ (lamP k) := by
      funext k
      obtain ⟨-, h2, h3, h4, -⟩ := hgs m k
      rw [pattern_smul h4 h3 hgσ h2]
      have hlam0 : lamP k ≠ 0 := abs_pos.1 (hlamPpos k)
      have e1 : (if 0 < s ^ 2 * sd.ρ ^ (2 * (m : ℤ)) * lp k + lm k then (1 : ℤ) else -1) =
          if 0 < (σ : ℝ) * lamP k then 1 else -1 := by
        rw [← hlpk]
        by_cases h : 0 < lp k
        · rw [if_pos ((pos_iff_of_big (hbig k)).2 h), if_pos h]
        · rw [if_neg (fun h' => h ((pos_iff_of_big (hbig k)).1 h')), if_neg h]
      rw [e1, mul_assoc, sigma_sgn hσ hlam0]
    have hst' : StOk U (fun k => if Nonneg ((g * σ) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ
        (coxPow hU m *ᵥ simple k))) then (1 : ℤ) else -1) := by rw [hpat]; exact hst
    exact ⟨g * σ, hgσ, fun k => (hgs m k).2.2.2.1, fun k => (hgs m k).2.2.1, hst'⟩

end DecideW

end QuiverMutation
