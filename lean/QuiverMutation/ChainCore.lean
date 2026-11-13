import QuiverMutation.PrefixFrame
import QuiverMutation.SelectMinus

/-!
# Theorem `chain`: Perron vectors from frames

For an order `o` of `B'` with a frame `L` (`Lᵀ U₀ L = U(B', o)`) and the right `χ₀`-dual basis
`Dm` of the frame (`Dmᵀ U₀ L = 1`), the Perron vectors with `χ_U(z, -) = κ ℓ^± ∘ L` are
`z_a = κ ρ p(d_a)` and `z_a = κ ρ⁻¹ q(d_a)` (writeup (eq:zp)). Two such vectors are correctly
normalized (`χ_U(z⁺, z⁻) + χ_U(z⁻, z⁺) > 0`, the relative sign of `Spectral`) exactly when
`κ₊ κ₋ < 0`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

section Frames

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

private lemma frame_aux {U L Dm : Mat n} (hU : IsUnitri U) (hgramL : Lᵀ * companion B0 * L = U)
    (hDU : Dmᵀ * companion B0 * L = 1) {lam z : Fin n → ℝ} {κ : ℝ}
    (hz : ∀ v, chiR U z v = κ * (lam ⬝ᵥ (toReal L *ᵥ v))) (a : Fin n) :
    (∀ y, chiR (companion B0) (toReal L *ᵥ z) y = κ * (lam ⬝ᵥ y)) ∧
      z a = chiR (companion B0) (vR (Dm *ᵥ simple a)) (toReal L *ᵥ z) := by
  have hdetL := det_isUnit_of_gram (companion_isUnitri B0) hU hgramL
  have hdetLR : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact (Int.isUnit_iff.1 hdetL).elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
  have hUL : toReal U = (toReal L)ᵀ * toReal (companion B0) * toReal L := by
    rw [← hgramL, toReal_mul, toReal_mul, toReal_transpose]
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ : ∃ v, toReal L *ᵥ v = y :=
      ⟨(toReal L)⁻¹ *ᵥ y, by rw [mulVec_mulVec, mul_nonsing_inv _ hdetLR, one_mulVec]⟩
    rw [← hz]
    simp only [chiR]
    rw [hUL, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
  · have h1 : z a = (toReal (Dmᵀ * companion B0 * L) *ᵥ z) a := by
      rw [hDU]; simp [toReal]
    rw [h1, toReal_mul, toReal_mul, toReal_transpose, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [chiR, ← toReal_mulVec]
    generalize toReal (companion B0) *ᵥ (toReal L *ᵥ z) = u
    simp only [mulVec, dotProduct, transpose_apply, vR, simple, Pi.single_apply, Int.cast_ite,
      Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

/-- **(eq:zp)**, `λ₊`: `z_a = κ ρ p(d_a)`. -/
theorem zFormula_plus (sd : SpectralData B0) {U L Dm : Mat n} (hU : IsUnitri U)
    (hgramL : Lᵀ * companion B0 * L = U) (hDU : Dmᵀ * companion B0 * L = 1) {κ : ℝ}
    {z : Fin n → ℝ} (hz : ∀ v, chiR U z v = κ * (ellP sd ⬝ᵥ (toReal L *ᵥ v))) (a : Fin n) :
    z a = κ * sd.ρ * ev (pF sd) (Dm *ᵥ simple a) := by
  obtain ⟨hzL, hza⟩ := frame_aux hskew hup hU hgramL hDU hz a
  rw [hza, chiR_mulVec_coxeter hskew hup, hzL, ellP_coxeter hskew hup, ← ev_eq_dotProduct]
  simp only [pF, ev_neg_fun]; ring

/-- **(eq:zp)**, `λ₋`: `z_a = κ ρ⁻¹ q(d_a)`. -/
theorem zFormula_minus (sd : SpectralData B0) {U L Dm : Mat n} (hU : IsUnitri U)
    (hgramL : Lᵀ * companion B0 * L = U) (hDU : Dmᵀ * companion B0 * L = 1) {κ : ℝ}
    {z : Fin n → ℝ} (hz : ∀ v, chiR U z v = κ * (ellM sd ⬝ᵥ (toReal L *ᵥ v))) (a : Fin n) :
    z a = κ * sd.ρ⁻¹ * ev (qF sd) (Dm *ᵥ simple a) := by
  obtain ⟨hzL, hza⟩ := frame_aux hskew hup hU hgramL hDU hz a
  rw [hza, chiR_mulVec_coxeter hskew hup, hzL, ellM_coxeter hskew hup, ← ev_eq_dotProduct]
  simp only [qF, ev_neg_fun]; ring

/-- `L z = κ y` when `χ_U(z, -) = κ χ₀(y, L -)`. -/
private lemma frame_vec {U L : Mat n} (hU : IsUnitri U) (hgramL : Lᵀ * companion B0 * L = U)
    {z y : Fin n → ℝ} {κ : ℝ}
    (hz : ∀ v, chiR U z v = κ * chiR (companion B0) y (toReal L *ᵥ v)) :
    toReal L *ᵥ z = κ • y := by
  have hdetL := det_isUnit_of_gram (companion_isUnitri B0) hU hgramL
  have hdetLR : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact (Int.isUnit_iff.1 hdetL).elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
  have hdetW : IsUnit (toReal (companion B0)).det := by
    rw [show (toReal (companion B0)).det = (((companion B0).det : ℤ) : ℝ) from
      (RingHom.map_det _ _).symm, det_eq_one_of_unitri (companion_isUnitri B0)]; simp
  have hUL : toReal U = (toReal L)ᵀ * toReal (companion B0) * toReal L := by
    rw [← hgramL, toReal_mul, toReal_mul, toReal_transpose]
  set X := toReal L *ᵥ z with hX
  set W := toReal (companion B0) with hW
  have key : ∀ w, X ⬝ᵥ (W *ᵥ w) = (κ • y) ⬝ᵥ (W *ᵥ w) := by
    intro w
    obtain ⟨v, rfl⟩ : ∃ v, toReal L *ᵥ v = w :=
      ⟨(toReal L)⁻¹ *ᵥ w, by rw [mulVec_mulVec, mul_nonsing_inv _ hdetLR, one_mulVec]⟩
    have h := hz v
    simp only [chiR] at h
    rw [hUL, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose] at h
    rw [smul_dotProduct, smul_eq_mul]; exact h
  have h2 : X ᵥ* W = (κ • y) ᵥ* W := by
    ext i
    have := key (Pi.single i 1)
    rw [dotProduct_mulVec, dotProduct_mulVec] at this
    simpa using this
  have := congrArg (fun x => x ᵥ* W⁻¹) h2
  simpa only [vecMul_vecMul, mul_nonsing_inv _ hdetW, vecMul_one] using this

/-- **Normalization**: `χ_U(z⁺, z⁻) + χ_U(z⁻, z⁺) = κ₊ κ₋ (1 - ρ) ℓ⁺(y⁺)`. -/
theorem norm_pair (sd : SpectralData B0) {U L : Mat n} (hU : IsUnitri U)
    (hgramL : Lᵀ * companion B0 * L = U) {κp κm : ℝ} {zp zm : Fin n → ℝ}
    (hzp : ∀ v, chiR U zp v = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ v)))
    (hzm : ∀ v, chiR U zm v = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ v))) :
    chiR U zp zm + chiR U zm zp = κp * κm * (1 - sd.ρ) * (ellP sd ⬝ᵥ sd.yp) := by
  have hLp : toReal L *ᵥ zp = κp • sd.ym :=
    frame_vec hskew hup hU hgramL fun v => by rw [hzp, ellP_dot]
  have hLm : toReal L *ᵥ zm = κm • sd.yp :=
    frame_vec hskew hup hU hgramL fun v => by rw [hzm, ellM_dot]
  rw [hzp, hzm, hLp, hLm, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ellM_ym_eq hskew hup sd]
  ring

end Frames

/-! ### The root `r_j`: frames and seeds -/

/-- Conjugating a product of reflections. -/
lemma reflProd_conj {S S0 P Pinv : Mat n} (hiso : Pᵀ * S * P = S0) (hPP : P * Pinv = 1)
    (v : Fin n → Vec n) : reflProd S (fun a => P *ᵥ v a) = P * reflProd S0 v * Pinv := by
  have hPinvP : Pinv * P = 1 := mul_eq_one_comm.1 hPP
  have hr : ∀ a, reflMat S (P *ᵥ v a) = P * reflMat S0 (v a) * Pinv := by
    intro a
    rw [← reflMat_transport hiso hPP (v a)]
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

/-- Conjugating a product of a list. -/
lemma conj_list_prod {P Pinv : Mat n} (hPP : P * Pinv = 1) (hPinvP : Pinv * P = 1)
    (l : List (Fin n)) (f : Fin n → Mat n) :
    P * (l.map f).prod * Pinv = (l.map fun a => P * f a * Pinv).prod := by
  induction l with
  | nil => simp [hPP]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pinv P, hPinvP, Matrix.one_mul]

/-- The relabelled exchange matrix of the root `r_j` (upper labelled). -/
noncomputable abbrev rootQ (B0 : Mat n) (j : ℕ) : Mat n := relabel (rotPerm j) (seedOf B0 (srcPrefix n j)).B

section Root

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j ≤ n)
include hskew hup hj

lemma rootQ_skew : IsSkew (rootQ B0 j) := fun a b => by
  simp only [rootQ, relabel_apply, seedOf_B]; exact mutateSeq_isSkew _ hskew _ _

lemma rootQ_upper : UpperLabelled (rootQ B0 j) := upper_rot hskew hup hj

lemma frameP_det : IsUnit (frameP B0 j).det :=
  det_isUnit_of_gram (companion_isUnitri B0) (companion_isUnitri _) (frameP_gram hskew hup hj)

lemma frameP_cartan : (frameP B0 j)ᵀ * cartan B0 * frameP B0 j = cartan (rootQ B0 j) := by
  have hg := frameP_gram hskew hup hj
  rw [cartan_eq_companion_add hskew hup, cartan_eq_companion_add (rootQ_skew hskew hup hj)
    (rootQ_upper hskew hup hj), Matrix.mul_add, Matrix.add_mul, hg, ← hg]
  simp [transpose_mul, Matrix.mul_assoc]

lemma frameP_coxeter : coxeter B0 * frameP B0 j = frameP B0 j * coxeter (rootQ B0 j) := by
  have := coxeter_conj_of_gram (companion_isUnitri B0) (companion_isUnitri _)
    (frameP_gram hskew hup hj)
  show reflProd (cartan B0) simple * _ = _ * reflProd (cartan (rootQ B0 j)) simple
  rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add (rootQ_skew hskew hup hj)
    (rootQ_upper hskew hup hj)]

lemma frameP_col_root (a : Fin n) : IsRealRoot (cartan B0) (frameP B0 j *ᵥ simple a) := by
  have h := (moveInv_prefix hskew hup j hj).root (rotPerm j a)
  have e : frameP B0 j *ᵥ simple a = fun i => (seedOf B0 (srcPrefix n j)).C i (rotPerm j a) := by
    rw [frameP, colMat_mulVec_simple]
  rw [e]; exact h

theorem frameP_isRealRoot {v : Vec n} (hv : IsRealRoot (cartan (rootQ B0 j)) v) :
    IsRealRoot (cartan B0) (frameP B0 j *ᵥ v) :=
  isRealRoot_of_iso (isCartanLike_cartan hskew) (frameP_cartan hskew hup hj)
    (mul_nonsing_inv _ (frameP_det hskew hup hj)) (frameP_col_root hskew hup hj) hv

theorem frameP_inv_isRealRoot {v : Vec n} (hv : IsRealRoot (cartan B0) v) :
    IsRealRoot (cartan (rootQ B0 j)) ((frameP B0 j)⁻¹ *ᵥ v) := by
  have hc : companionAt B0 1 = companion B0 := by simp [companionAt]
  have hmove : MoveInv (companionAt B0 1 + (companionAt B0 1)ᵀ)
      (fun c i => (seedOf B0 (srcPrefix n j)).C i c) := by
    rw [hc, ← cartan_eq_companion_add hskew hup]; exact moveInv_prefix hskew hup j hj
  have hg : (colMat ((fun c i => (seedOf B0 (srcPrefix n j)).C i c) ∘ rotPerm j))ᵀ *
      companionAt B0 1 * colMat ((fun c i => (seedOf B0 (srcPrefix n j)).C i c) ∘ rotPerm j) =
      companion (rootQ B0 j) := by
    rw [hc]; exact frameP_gram hskew hup hj
  have hv' : IsRealRoot (companionAt B0 1 + (companionAt B0 1)ᵀ) v := by
    rw [hc, ← cartan_eq_companion_add hskew hup]; exact hv
  have h := moveInv_isRealRoot 1 hmove (rotPerm j) (by rw [hg]; exact companion_isUnitri _)
    (fun a b hab => by
      rw [hg]; simp only [companion, if_neg hab.ne, if_pos hab]
      have := rootQ_upper hskew hup hj a b hab; linarith) hv'
  rw [hg, quiverOfGram_companion (rootQ_skew hskew hup hj)] at h
  exact h

/-- **Lemma `seedframe` at `r_j`**: a frame whose `Σ_j`-signs satisfy `StOk` is (in the
coordinates of `Γ_j`) the family of `c`-vectors of a seed of the pattern rooted at `r_j`. -/
theorem seedframe_prefix {U : Mat n} (hU : IsUnitri U) (w : Fin n → Vec n)
    (hroots : ∀ a, IsRealRoot (cartan B0) (w a))
    (hgram : ∀ a b, bil (cartan B0) (w a) (w b) = U a b + U b a)
    (hcox : reflProd (cartan B0) w = coxeter B0)
    (hst : StOk U (fun a => if Nonneg ((frameP B0 j)⁻¹ *ᵥ w a) then 1 else -1)) :
    ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)),
      ∀ a, (seedOf (rootQ B0 j) ks).cvec (ℓ a) = (frameP B0 j)⁻¹ *ᵥ w a := by
  set P := frameP B0 j
  have hdet := frameP_det hskew hup hj
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hPinvP : P⁻¹ * P = 1 := nonsing_inv_mul _ hdet
  have hwP : ∀ a, w a = P *ᵥ (P⁻¹ *ᵥ w a) := fun a => by rw [mulVec_mulVec, hPP, one_mulVec]
  refine seed_of_frame (rootQ_skew hskew hup hj) (rootQ_upper hskew hup hj) hU _
    (fun a => frameP_inv_isRealRoot hskew hup hj (hroots a)) (fun a b => ?_) ?_ hst
  · rw [← frameP_cartan hskew hup hj, ← bil_mulVec_mulVec, ← hwP, ← hwP]; exact hgram a b
  · have h : reflProd (cartan B0) (fun a => P *ᵥ (P⁻¹ *ᵥ w a)) =
        P * reflProd (cartan (rootQ B0 j)) (fun a => P⁻¹ *ᵥ w a) * P⁻¹ :=
      reflProd_conj (frameP_cartan hskew hup hj) hPP _
    have hw' : (fun a => P *ᵥ (P⁻¹ *ᵥ w a)) = w := funext fun a => (hwP a).symm
    rw [hw', hcox] at h
    have : coxeter (rootQ B0 j) = P⁻¹ * coxeter B0 * P := by
      rw [Matrix.mul_assoc, frameP_coxeter hskew hup hj, ← Matrix.mul_assoc, hPinvP,
        Matrix.one_mul]
    rw [this, h]
    simp only [Matrix.mul_assoc]
    rw [hPinvP, Matrix.mul_one, ← Matrix.mul_assoc, hPinvP, Matrix.one_mul]

/-- **Frames from seeds at `r_j`**: the `c`-vectors of a seed of the pattern rooted at `r_j`, in a
seed order and mapped to `K₀` by `Γ_j`, form a transport. -/
theorem frame_of_seed_prefix (ks : List (Fin n)) {σ : Equiv.Perm (Fin n)}
    (hgram0 : ∀ a b, bil (companion (rootQ B0 j)) ((seedOf (rootQ B0 j) ks).cvec (σ a))
      ((seedOf (rootQ B0 j) ks).cvec (σ b)) = companionAt (seedOf (rootQ B0 j) ks).B σ a b)
    (hgen0 : ∀ i, ∃ L : List (Fin n), reflMat (cartan (rootQ B0 j)) (simple i) =
      (L.map fun a => reflMat (cartan (rootQ B0 j)) ((seedOf (rootQ B0 j) ks).cvec (σ a))).prod)
    (hroot0 : ∀ a, IsRealRoot (cartan (rootQ B0 j)) ((seedOf (rootQ B0 j) ks).cvec (σ a))) :
    IsTransport B0 (companionAt (seedOf (rootQ B0 j) ks).B σ)
      (frameP B0 j * colMat fun a => (seedOf (rootQ B0 j) ks).cvec (σ a)) := by
  set P := frameP B0 j
  set V : Fin n → Vec n := fun a => (seedOf (rootQ B0 j) ks).cvec (σ a)
  set S := cartan B0
  have hS := isCartanLike_cartan hskew
  have hdet := frameP_det hskew hup hj
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hLe : ∀ a, (P * colMat V) *ᵥ simple a = P *ᵥ V a := fun a => by
    rw [← mulVec_mulVec, colMat_mulVec_simple]
  refine ⟨?_, fun a => ?_, fun k => ?_⟩
  · rw [transpose_mul, show (colMat V)ᵀ * Pᵀ * companion B0 * (P * colMat V) =
      (colMat V)ᵀ * (Pᵀ * companion B0 * P) * colMat V by simp only [Matrix.mul_assoc],
      frameP_gram hskew hup hj]
    ext a b; rw [transpose_colMat_mul_mul_apply]; exact hgram0 a b
  · rw [hLe]; exact frameP_isRealRoot hskew hup hj (hroot0 a)
  · -- `W` is generated by the `s_{P V_a}`
    have hmove := moveInv_prefix hskew hup j hj
    set γ : Fin n → Vec n := fun c i => (seedOf B0 (srcPrefix n j)).C i c
    have hγP : ∀ c, γ c = P *ᵥ simple ((rotPerm j).symm c) := fun c => by
      simp only [P, frameP, colMat_mulVec_simple, γ, Equiv.apply_symm_apply]
    have hrefl : ∀ v, reflMat S (P *ᵥ v) = P * reflMat (cartan (rootQ B0 j)) v * P⁻¹ := by
      intro v
      rw [← reflMat_transport (frameP_cartan hskew hup hj) hPP v]
      simp only [Matrix.mul_assoc]
      rw [hPP, Matrix.mul_one, ← Matrix.mul_assoc, hPP, Matrix.one_mul]
    have hgenγ : ∀ c, IsWgen S (fun a => (P * colMat V) *ᵥ simple a) (reflMat S (γ c)) := by
      intro c
      obtain ⟨l, hl⟩ := hgen0 ((rotPerm j).symm c)
      rw [hγP, hrefl, hl]
      have : P * (l.map fun a => reflMat (cartan (rootQ B0 j)) (V a)).prod * P⁻¹ =
          (l.map fun a => reflMat S ((P * colMat V) *ᵥ simple a)).prod := by
        rw [conj_list_prod hPP (nonsing_inv_mul _ hdet)]
        simp only [hLe, hrefl]
      rw [this]; exact isWgen_of_list l
    have hsub : ∀ M, IsWgen S γ M → IsWgen S (fun a => (P * colMat V) *ᵥ simple a) M :=
      fun M hM => hM.induction_mem .one (fun _ _ h1 h2 => h1.comp h2) hgenγ
    obtain ⟨M, l, ε, hM, hε, hk⟩ := hmove.simple_eq k
    have hMW := hmove.gen_isW M hM
    have hll : ∀ l, reflMat S (γ l) * reflMat S (γ l) = 1 :=
      fun l => reflMat_mul_self ((hmove.root l).bil_self hS)
    obtain ⟨N, hN, hNM, hMN⟩ := hM.exists_inv hll
    rw [hk]
    rcases hε with rfl | rfl
    · rw [one_smul, reflMat_mulVec_conj hS hMW hNM hMN]
      exact hsub _ ((hM.comp (IsWgen.gen l)).comp hN)
    · rw [neg_one_smul, reflMat_neg, reflMat_mulVec_conj hS hMW hNM hMN]
      exact hsub _ ((hM.comp (IsWgen.gen l)).comp hN)

end Root

end QuiverMutation
