import QuiverMutation.CoxeterPow
import QuiverMutation.Certificate

/-!
# Theorem A (soundness), algorithmic form

Writeup Theorem `soundness`. Let `U = U(B, σ)` and let `Γ = (γ_1, …, γ_n)` be obtained from the
standard basis by descent moves. Suppose that, for an order `π`, the Gram matrix
`G = (χ_U(γ_{π a}, γ_{π b}))` is upper unitriangular with nonpositive off-diagonal entries, and let
`Q_Γ` be its quiver. Suppose `Certify` returned `(m, C)`: the rows `r_k` of `C` are the
coordinates of `g c^m e_k` in the basis `(γ_{π a})`, they are nonzero and sign-coherent, and
`StOk(U, ε)` holds for their signs. Then `B` is mutation equivalent to `Q_Γ`.

The proof follows the writeup: the `r_k` are real roots of `Q_Γ` (moves preserve the Weyl group),
same-sign pairs are obtuse, the reflections multiply to the Coxeter element of `Q_Γ` after
moving the positive vectors to the front (the vectors that cross are orthogonal by `StOk`), and the
predicted exchange matrix is `B`. Then Theorem A in direct form applies.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### The quiver of a Gram matrix, `StOk`, column matrices -/

/-- The quiver of an upper unitriangular Gram matrix: `b_ab = -G_ab` for `a < b`. -/
def quiverOfGram (G : Mat n) : Mat n := fun a b =>
  if a < b then -G a b else if b < a then G b a else 0

lemma quiverOfGram_isSkew (G : Mat n) : IsSkew (quiverOfGram G) := by
  intro i j
  unfold quiverOfGram
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt_of_gt h]
  · simp
  · simp [h, not_lt_of_gt h]

lemma quiverOfGram_upper {G : Mat n} (hG : ∀ a b, a < b → G a b ≤ 0) :
    UpperLabelled (quiverOfGram G) := by
  intro a b h; simp only [quiverOfGram, h, if_true]; linarith [hG a b h]

lemma companion_quiverOfGram {G : Mat n} (hG : IsUnitri G) : companion (quiverOfGram G) = G := by
  ext a b
  unfold companion quiverOfGram
  rcases lt_trichotomy a b with h | rfl | h
  · simp [ne_of_lt h, h]
  · simp [hG.diag]
  · simp [ne_of_gt h, not_lt_of_gt h, hG.lower a b h]

lemma quiverOfGram_eq {G : Mat n} (hG : IsUnitri G) : quiverOfGram G = Gᵀ - G := by
  ext a b
  simp only [quiverOfGram, sub_apply, transpose_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, hG.lower b a h]
  · simp
  · simp [h, not_lt_of_gt h, hG.lower a b h]

/-- The test `StOk` of Algorithm 2. -/
def StOk (U : Mat n) (ε : Fin n → ℤ) : Prop :=
  ∀ a b, a < b → (ε a = ε b → U a b ≤ 0) ∧ (ε a = -1 → ε b = 1 → U a b = 0)

/-- The matrix whose `a`-th column is `w a`. -/
def colMat (w : Fin n → Vec n) : Mat n := Matrix.of fun i a => w a i

lemma colMat_mulVec_simple (w : Fin n → Vec n) (a : Fin n) : colMat w *ᵥ simple a = w a := by
  ext i; simp [colMat, simple, mulVec, dotProduct, Pi.single_apply]

lemma bil_mulVec_mulVec (S P : Mat n) (x y : Vec n) :
    bil S (P *ᵥ x) (P *ᵥ y) = bil (Pᵀ * S * P) x y := by
  simp only [bil]
  conv_rhs => rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

lemma transpose_colMat_mul_mul_apply (U : Mat n) (w : Fin n → Vec n) (a b : Fin n) :
    ((colMat w)ᵀ * U * colMat w) a b = bil U (w a) (w b) := by
  rw [← colMat_mulVec_simple w a, ← colMat_mulVec_simple w b, bil_mulVec_mulVec]
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-- Transport of reflections along an isometry `P` (`Pᵀ S P = S₀`). -/
lemma reflMat_transport {S S0 P Pinv : Mat n} (hiso : Pᵀ * S * P = S0) (hPP : P * Pinv = 1)
    (v : Vec n) : Pinv * reflMat S (P *ᵥ v) * P = reflMat S0 v := by
  rw [ext_iff_mulVec]; intro x
  have hPinvP : Pinv * P = 1 := mul_eq_one_comm.1 hPP
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, bil_mulVec_mulVec, hiso,
    mulVec_sub, mulVec_smul]
  simp [mulVec_mulVec, hPinvP]

/-- **Lemma `coxeter`(b), general basis**: if the columns `w_a = P e_a` have Gram matrix
`Pᵀ S P = S₀`, then `s_{w_1} ⋯ s_{w_n} = P (s_1 ⋯ s_n)_{S₀} P⁻¹`; with `S₀ = U + Uᵀ` the right side
is `P c_U P⁻¹`, i.e. `c_U` in the coordinates of `(w_a)`. -/
lemma reflProd_gram {S S0 P Pinv : Mat n} (hiso : Pᵀ * S * P = S0) (hPP : P * Pinv = 1) :
    reflProd S (fun a => P *ᵥ simple a) = P * reflProd S0 simple * Pinv := by
  have hPinvP : Pinv * P = 1 := mul_eq_one_comm.1 hPP
  have hr : ∀ a, reflMat S (P *ᵥ simple a) = P * reflMat S0 (simple a) * Pinv := by
    intro a
    rw [← reflMat_transport hiso hPP (simple a)]
    simp only [Matrix.mul_assoc]
    rw [hPP, Matrix.mul_one, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
  unfold reflProd
  simp only [hr]
  generalize List.finRange n = l
  induction l with
  | nil => simp [hPP]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pinv P, hPinvP, Matrix.one_mul]

/-! ### Reordering: positive vectors first -/

lemma prod_map_filter {α : Type*} {M : Type*} [Monoid M] (p : α → Prop) [DecidablePred p]
    (f : α → M) {r : α → α → Prop} :
    ∀ l : List α, l.Pairwise r → (∀ a b, r a b → ¬ p a → p b → Commute (f a) (f b)) →
      (l.map f).prod = ((l.filter (fun x => p x)).map f).prod *
        ((l.filter (fun x => ¬ p x)).map f).prod
  | [], _, _ => by simp
  | x :: xs, hl, hc => by
    rw [List.pairwise_cons] at hl
    have ih := prod_map_filter p f xs hl.2 hc
    by_cases hx : p x
    · simp [hx, ih, mul_assoc]
    · have hcomm : Commute (f x) ((xs.filter (fun x => p x)).map f).prod := by
        refine Commute.list_prod_right _ _ fun y hy => ?_
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        have hz' := List.mem_filter.1 hz
        exact hc x z (hl.1 z hz'.1) hx (by simpa using hz'.2)
      have hf1 : (x :: xs).filter (fun x => p x) = xs.filter (fun x => p x) := by
        simp [hx]
      have hf2 : (x :: xs).filter (fun x => ¬ p x) = x :: xs.filter (fun x => ¬ p x) := by
        simp [hx]
      rw [hf1, hf2, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih,
        ← mul_assoc, hcomm.eq, mul_assoc]

/-- A permutation listing first the indices satisfying `p` (in increasing order), then the
others. Products of a family whose crossing pairs commute are unchanged. -/
lemma exists_perm_filter_first (p : Fin n → Prop) [DecidablePred p] :
    ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → p (τ b) → p (τ a)) ∧
      ∀ {M : Type*} [Monoid M] (f : Fin n → M),
        (∀ a b, a < b → ¬ p a → p b → Commute (f a) (f b)) →
        ((List.finRange n).map (f ∘ τ)).prod = ((List.finRange n).map f).prod := by
  set L1 := (List.finRange n).filter (fun x => p x)
  set L2 := (List.finRange n).filter (fun x => ¬ p x)
  set L := L1 ++ L2
  have hperm : L.Perm (List.finRange n) := by
    simpa [L, L1, L2] using List.filter_append_perm (fun x => decide (p x)) (List.finRange n)
  have hnd : L.Nodup := hperm.nodup_iff.2 (List.nodup_finRange n)
  have hmem : ∀ x, x ∈ L := fun x => hperm.mem_iff.2 (List.mem_finRange x)
  have hlen : L.length = n := by rw [hperm.length_eq, List.length_finRange]
  let e : Fin L.length ≃ Fin n := hnd.getEquivOfForallMemList L hmem
  let τ : Equiv.Perm (Fin n) := (finCongr hlen.symm).trans e
  have hτ : ∀ a : Fin n, τ a = L[a.val]'(by omega) := fun a => rfl
  have hmap : (List.finRange n).map τ = L := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2; simp [hτ]
  refine ⟨τ, fun a b hab hb => ?_, fun f hc => ?_⟩
  · rw [hτ] at hb ⊢
    have hb1 : b.val < L1.length := by
      by_contra hcon
      rw [List.getElem_append_right (by omega)] at hb
      have := List.mem_filter.1 (List.getElem_mem (l := L2) (n := b.val - L1.length) (by
        have := b.isLt; simp only [L, List.length_append] at hlen; omega))
      exact (by simpa using this.2 : ¬ p _) hb
    rw [List.getElem_append_left (by have := Fin.lt_def.1 hab; omega)]
    exact (by simpa using (List.mem_filter.1 (List.getElem_mem (l := L1) (n := a.val)
      (by have := Fin.lt_def.1 hab; omega))).2)
  · rw [← List.map_map, hmap, List.map_append, List.prod_append]
    exact (prod_map_filter p f (List.finRange n) (List.pairwise_lt_finRange n)
      (fun a b hab => hc a b hab)).symm

/-! ### Theorem A -/

lemma det_eq_one_of_unitri {V : Mat n} (hV : IsUnitri V) : V.det = 1 := by
  rw [det_of_upperTriangular (fun i j hij => hV.lower i j hij)]
  simp [hV.diag]

/-- **Theorem A**, core: the explicit certificate, given that the `r k` are real roots. -/
theorem theoremA_core {B : Mat n} (hB : IsSkew B) (σ : Equiv.Perm (Fin n)) {γ : Fin n → Vec n}
    (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)) a b ≤ 0)
    (m g : ℤ) (hg : g = 1 ∨ g = -1) (r : Fin n → Vec n)
    (hr : ∀ k, colMat (γ ∘ π) *ᵥ r k =
      g • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k))
    (hne : ∀ k, r k ≠ 0) (hsc : ∀ k, Nonneg (r k) ∨ Nonpos (r k))
    (hst : StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1))
    (hroots : ∀ k, IsRealRoot
      (cartan (quiverOfGram ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)))) (r k)) :
    ∃ τ : Equiv.Perm (Fin n), (Certificate.mk
      (quiverOfGram ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π))) (r ∘ τ)
      (τ.trans σ)).Valid B := by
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
  obtain ⟨τ, hτpos, hτprod⟩ := exists_perm_filter_first (fun k => Nonneg (r k))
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
  exact ⟨τ, hvalid⟩

/-- **Theorem A (algorithmic form).** -/
theorem theoremA {B : Mat n} (hB : IsSkew B) (σ : Equiv.Perm (Fin n)) {γ : Fin n → Vec n}
    (hγ : Reachable (companionAt B σ + (companionAt B σ)ᵀ) γ) (π : Equiv.Perm (Fin n))
    (hG1 : IsUnitri ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π)) a b ≤ 0)
    (m g : ℤ) (hg : g = 1 ∨ g = -1) (r : Fin n → Vec n)
    (hr : ∀ k, colMat (γ ∘ π) *ᵥ r k =
      g • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k))
    (hne : ∀ k, r k ≠ 0) (hsc : ∀ k, Nonneg (r k) ∨ Nonpos (r k))
    (hst : StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1)) :
    ∃ (ks : List (Fin n)) (π' : Equiv.Perm (Fin n)),
      mutateSeq ks (quiverOfGram ((colMat (γ ∘ π))ᵀ * companionAt B σ * colMat (γ ∘ π))) =
        relabel π' B := by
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
  -- (1) the `r k` are real roots of `B0`
  have hinv := hγ.moveInv hS
  have htransW : ∀ N, IsWgen S γ N → IsW (cartan B0) (Pinv * N * P) := by
    intro N hN
    refine hN.induction_mem (P := fun N => IsW (cartan B0) (Pinv * N * P)) ?_ ?_ ?_
    · show IsW (cartan B0) (Pinv * 1 * P); rw [Matrix.mul_one, hPinvP]; exact .one
    · intro X Y hX hY
      simp only at hX hY ⊢
      have : Pinv * (X * Y) * P = (Pinv * X * P) * (Pinv * Y * P) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P Pinv, hPP, Matrix.one_mul]
      rw [this]; exact hX.comp hY
    · intro l
      show IsW (cartan B0) (Pinv * reflMat S (γ l) * P)
      have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
      rw [hl, reflMat_transport hiso hPP]
      exact isW_simple _
  have hroot_transport : ∀ v, IsRealRoot S v → IsRealRoot (cartan B0) (Pinv *ᵥ v) := by
    intro v hv
    obtain ⟨M, i, hM, rfl⟩ := isRealRoot_iff_exists.1 hv
    obtain ⟨M', l, ε, hM', hε, hk⟩ := hinv.simple_eq i
    have hN : IsWgen S γ (M * M') := (hγ.isWgen_iff hS).2 (hM.comp (hinv.gen_isW M' hM'))
    have hl : γ l = P *ᵥ simple (π.symm l) := by rw [hPe]; simp
    have : Pinv *ᵥ (M *ᵥ simple i) =
        ε • ((Pinv * (M * M') * P) *ᵥ simple (π.symm l)) := by
      rw [hk, hl, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    rw [this]
    exact smul_pm_isRealRoot hS0' hε ((htransW _ hN).isRealRoot (.simple _))
  have hroots : ∀ k, IsRealRoot (cartan B0) (r k) := by
    intro k; rw [hrk k]
    exact smul_pm_isRealRoot hS0' hg (hroot_transport _ (hcm.isRealRoot (.simple k)))
  obtain ⟨τ, hv⟩ := theoremA_core hB σ π hG1 hG2 m g hg r hr hne hsc hst hroots
  exact hv.exists_seed

end QuiverMutation
