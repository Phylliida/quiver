import QuiverMutation.PrefixFrame
import QuiverMutation.SelectMinus
import Mathlib.Topology.Algebra.Module.Cardinality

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

/-! ### Normalized Perron pairs -/

/-- The relative normalization of a pair of Perron vectors (vertex-indexed): with `X = X_O`,
`z⁺ᵀ (X + Xᵀ) z⁻ > 0`. -/
def NormPV (B' : Mat n) (o : Equiv.Perm (Fin n)) (zp zm : Fin n → ℝ) : Prop :=
  0 < ∑ x, ∑ y, zp x * (((compV B' o x y : ℤ) : ℝ) + ((compV B' o y x : ℤ) : ℝ)) * zm y

lemma normSum_pos (B' : Mat n) (o : Equiv.Perm (Fin n)) (z z' : Fin n → ℝ) :
    ∑ x, ∑ y, z (o.symm x) * (((compV B' o x y : ℤ) : ℝ) + ((compV B' o y x : ℤ) : ℝ)) *
      z' (o.symm y) = chiR (companionAt B' o) z z' + chiR (companionAt B' o) z' z := by
  rw [← Equiv.sum_comp o]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_congr rfl fun a _ => (Equiv.sum_comp o _).symm]
  simp only [Equiv.symm_apply_apply, compV_eq_companionAt]
  have h1 : ∀ a b, z a * (((companionAt B' o a b : ℤ) : ℝ) + ((companionAt B' o b a : ℤ) : ℝ)) *
      z' b = z a * (((companionAt B' o a b : ℤ) : ℝ) * z' b) +
        z' b * (((companionAt B' o b a : ℤ) : ℝ) * z a) := by intros; ring
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  · simp [chiR, dotProduct, mulVec, toReal, Finset.mul_sum]
  · rw [Finset.sum_comm]; simp [chiR, dotProduct, mulVec, toReal, Finset.mul_sum]

/-- Perron vectors from a frame: `χ_U(z, -) = κ ℓ⁺ ∘ L` defines a Perron vector for `ρ`. -/
lemma perron_of_frame_plus {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (sd : SpectralData B0) {B' : Mat n} {o : Equiv.Perm (Fin n)} {L : Mat n}
    (hgram : Lᵀ * companion B0 * L = companionAt B' o) (κ : ℝ) :
    ∃ z : Fin n → ℝ, (∀ v, chiR (companionAt B' o) z v = κ * (ellP sd ⬝ᵥ (toReal L *ᵥ v))) ∧
      IsPerronVec B' o sd.ρ (fun x => z (o.symm x)) := by
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  set lp : Fin n → ℝ := (toReal L)ᵀ *ᵥ (κ • ellP sd)
  have hlp : ∀ v : Fin n → ℝ, lp ⬝ᵥ v = κ * (ellP sd ⬝ᵥ (toReal L *ᵥ v)) := by
    intro v
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, smul_dotProduct,
      smul_eq_mul]
  have hdetU : IsUnit ((toReal U)ᵀ).det := by
    rw [det_transpose, show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm,
      det_eq_one_of_unitri hU]; simp
  set z : Fin n → ℝ := ((toReal U)ᵀ)⁻¹ *ᵥ lp
  have hz : ∀ v : Fin n → ℝ, chiR U z v = lp ⬝ᵥ v := by
    intro v
    simp only [chiR, z]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ hdetU, one_mulVec]
  have hcoxL : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hU hgram
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have heig : ∀ v : Fin n → ℝ, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ v) =
      sd.ρ * (lp ⬝ᵥ v) := by
    intro v
    rw [hlp, hlp, mulVec_mulVec, ← toReal_mul, ← hcoxL, toReal_mul, ← mulVec_mulVec,
      ellP_coxeter hskew hup]
    ring
  exact ⟨z, fun v => by rw [hz, hlp], isPerronVec_of_chi heig hz⟩

/-- Perron vectors from a frame: `χ_U(z, -) = κ ℓ⁻ ∘ L` defines a Perron vector for `ρ⁻¹`. -/
lemma perron_of_frame_minus {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (sd : SpectralData B0) {B' : Mat n} {o : Equiv.Perm (Fin n)} {L : Mat n}
    (hgram : Lᵀ * companion B0 * L = companionAt B' o) (κ : ℝ) :
    ∃ z : Fin n → ℝ, (∀ v, chiR (companionAt B' o) z v = κ * (ellM sd ⬝ᵥ (toReal L *ᵥ v))) ∧
      IsPerronVec B' o sd.ρ⁻¹ (fun x => z (o.symm x)) := by
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  set lp : Fin n → ℝ := (toReal L)ᵀ *ᵥ (κ • ellM sd)
  have hlp : ∀ v : Fin n → ℝ, lp ⬝ᵥ v = κ * (ellM sd ⬝ᵥ (toReal L *ᵥ v)) := by
    intro v
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm, smul_dotProduct,
      smul_eq_mul]
  have hdetU : IsUnit ((toReal U)ᵀ).det := by
    rw [det_transpose, show (toReal U).det = ((U.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm,
      det_eq_one_of_unitri hU]; simp
  set z : Fin n → ℝ := ((toReal U)ᵀ)⁻¹ *ᵥ lp
  have hz : ∀ v : Fin n → ℝ, chiR U z v = lp ⬝ᵥ v := by
    intro v
    simp only [chiR, z]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ hdetU, one_mulVec]
  have hcoxL : coxeter B0 * L = L * reflProd (U + Uᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hU hgram
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have heig : ∀ v : Fin n → ℝ, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ v) =
      sd.ρ⁻¹ * (lp ⬝ᵥ v) := by
    intro v
    rw [hlp, hlp, mulVec_mulVec, ← toReal_mul, ← hcoxL, toReal_mul, ← mulVec_mulVec,
      ellM_coxeter hskew hup]
    ring
  exact ⟨z, fun v => by rw [hz, hlp], isPerronVec_of_chi heig hz⟩

lemma bil_entry2 (M N Q : Mat n) (a b : Fin n) :
    bil Q (fun i => M i a) (fun i => N i b) = (Mᵀ * Q * N) a b := by
  simp only [bil, dotProduct, mulVec, mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

namespace DerivedModel

variable {m : ℕ} {B0 : Mat (m + 1)} {D : DerivedModel B0}

/-- **`V_tr` and `r` from a seed.** Let `p` be a path of the pattern of `B⁰` whose exchange matrix is
`B'` up to the relabelling `λ`, with cluster-tilting object `T`. For a normalized pair of Perron
vectors `(z⁺, z⁻)` at an order `o⁺ ∈ Λ(B')` with `z⁺ > 0`: `z⁺_x z⁻_x < 0` exactly when the summand
`T_{lam x}` is transjective, and then `|z⁺_x / z⁻_x| = K u(T_{lam x})` for one constant `K > 0`. The proof
uses the frame of the deep seed `srcRep M ++ p` (cluster-tilting object `τ_C^M T`), whose class is the
one with a positive Perron vector. -/
theorem deep_ratio (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    {B' : Mat (m + 1)} (hB' : IsSkew B') (p : List (Fin (m + 1))) (lam : Equiv.Perm (Fin (m + 1)))
    (hBlam : B' = relabel lam (seedOf B0 p).B)
    {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op) {Lp : Mat (m + 1)}
    (hLp : IsTransport B0 (companionAt B' op) Lp)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x) (hzm0 : zm ≠ 0)
    (hnorm : NormPV B' op zp zm) :
    (∀ x, zp x * zm x < 0 ↔ ∃ y, (ctOf C.complement p).1 (lam x) = D.cT y) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ x y, (ctOf C.complement p).1 (lam x) = D.cT y →
      |zp x / zm x| = K * D.uT sd y := by
  set T := ctOf C.complement p with hTdef
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  -- a depth `M` past all transjective summands
  have hMc : ∀ c, ∃ Mc : ℕ, ∀ y, T.1 c = D.cT y → 1 ≤ y.1 + Mc := by
    intro c
    by_cases h : ∃ y, T.1 c = D.cT y
    · obtain ⟨y0, hy0⟩ := h
      refine ⟨(1 - y0.1).toNat, fun y hy => ?_⟩
      have := cT_injective (hy.symm.trans hy0); subst this; omega
    · push Not at h; exact ⟨0, fun y hy => absurd hy (h y)⟩
  choose Mc hMc using hMc
  set M := Finset.univ.sup Mc
  have hM : ∀ c y, T.1 c = D.cT y → 1 ≤ y.1 + M := fun c y hy => by
    have := hMc c y hy; have : Mc c ≤ M := Finset.le_sup (Finset.mem_univ c); omega
  -- the deep seed
  set pM := srcRep (m + 1) M ++ p
  have hTM : ∀ c, (ctOf C.complement pM).1 c = (D.tauC)^[M] (T.1 c) := fun c => by
    rw [ctOf_srcRep_append C hskew hup, iter_tauCT_val]
  have hBM : (seedOf B0 pM).B = (seedOf B0 p).B := by
    rw [seedOf_B, seedOf_B, mutateSeq_append, mutateSeq_srcRep hskew hup]
  -- classes of the deep summands
  have hdv : ∀ c, dvec B0 pM c = -D.cls ((D.tauC)^[M] (T.1 c)) := fun c => by
    rw [C.lemmaD, hTM]
  have htr : ∀ c y, T.1 c = D.cT y →
      dvec B0 pM c = D.cls (D.tobj (y.1 + M - 1, y.2)) := by
    intro c y hy
    rw [hdv, hy, tauC_iter_cT]
    have h1 := hM c y hy
    simp only [cT]
    rw [if_neg (by push_cast; omega), D.cls_sh, neg_neg]
  have hreg : ∀ c, D.IsRegular (T.1 c) → D.IsRegular ((D.tauC)^[M] (T.1 c)) := fun c hc =>
    (tauC_iter_regular C M hc).1
  have hpd : ∀ c, 0 < ev (pF sd) (dvec B0 pM c) := by
    intro c
    rcases fd_cases (T.2.fd c) with ⟨y, hy⟩ | hc
    · rw [htr c y hy]; exact D.pv_tobj_pos sd hskew hup _
    · rw [hdv, ev_neg, neg_pos]; exact (D.perron_regular hskew hup hconn hwild sd i0 (hreg c hc)).1
  -- the seed order of the deep seed and its frame
  obtain ⟨σ, hgram0, -, -, -, -⟩ := seedOrder hskew hup pM
  set LM := colMat fun a => (seedOf B0 pM).cvec (σ a)
  set oM := σ.trans lam.symm
  have hσo : ∀ x, σ (oM.symm x) = lam x := fun x => by simp [oM]
  have hUM : companionAt B' oM = companionAt (seedOf B0 pM).B σ := by
    rw [hBM, hBlam]
    simp only [companionAt, relabel_relabel]
    congr 2; ext a; simp [oM]
  have hgramM : LMᵀ * companion B0 * LM = companionAt B' oM := by
    rw [hUM]; ext a b; rw [transpose_colMat_mul_mul_apply]; exact hgram0 a b
  have hoM : InLambda B' oM := by
    have h := thmP hskew hup pM hgram0
    rw [hBM] at h
    have h' : InLambda (relabel lam.symm B') σ := by
      rw [hBlam, relabel_relabel]; simpa using h
    exact h'.of_relabel
  have hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w →
      wind B' oM w = wind B' op w := fun ℓ w hw => by rw [hoM ℓ w hw, hop ℓ w hw]
  -- the dual basis of the frame
  set Dm := colMat fun a => dvec B0 pM (σ a)
  have hDU : Dmᵀ * companion B0 * LM = 1 := by
    have hspec := dualBasis_spec hskew hup pM
    ext a b
    rw [← bil_entry2]
    show bil (companion B0) (fun i => dualBasis B0 pM i (σ a))
      (fun i => (seedOf B0 pM).C i (σ b)) = _
    rw [bil_entry2, hspec, one_apply, one_apply]
    simp only [σ.injective.eq_iff]
  -- Perron vectors at `oM`
  have hUMu : IsUnitri (companionAt B' oM) := companion_isUnitri _
  obtain ⟨zP, hzP, hPP⟩ := perron_of_frame_plus hskew hup sd hgramM 1
  obtain ⟨zM, hzM, hPM⟩ := perron_of_frame_minus hskew hup sd hgramM (-1)
  have hzPa : ∀ a, zP a = sd.ρ * ev (pF sd) (dvec B0 pM (σ a)) := fun a => by
    rw [zFormula_plus hskew hup sd hUMu hgramM hDU hzP a, colMat_mulVec_simple]; ring
  have hzMa : ∀ a, zM a = -(sd.ρ⁻¹ * ev (qF sd) (dvec B0 pM (σ a))) := fun a => by
    rw [zFormula_minus hskew hup sd hUMu hgramM hDU hzM a, colMat_mulVec_simple]; ring
  set zPv : Fin (m + 1) → ℝ := fun x => zP (oM.symm x)
  set zMv : Fin (m + 1) → ℝ := fun x => zM (oM.symm x)
  have hzPv : ∀ x, zPv x = sd.ρ * ev (pF sd) (dvec B0 pM (lam x)) := fun x => by
    simp only [zPv, hzPa, hσo]
  have hzMv : ∀ x, zMv x = -(sd.ρ⁻¹ * ev (qF sd) (dvec B0 pM (lam x))) := fun x => by
    simp only [zMv, hzMa, hσo]
  have hposP : ∀ x, 0 < zPv x := fun x => by rw [hzPv]; exact mul_pos hρ0 (hpd _)
  -- the class of `oM` is the class of `op`
  have hlineP : ∀ y, IsPerronVec B' op sd.ρ y → ∃ c : ℝ, y = c • zp := fun y hy =>
    perron_line hskew hup sd hLp hy hzp (fun h => by have := hpos i0; rw [h] at this; simp at this)
  have hsame : SameOr B' oM op :=
    perron_unique hB' hw hρ0 hPP hposP hlineP hpos
  have hcompV := compV_congr hsame
  have hPPo : IsPerronVec B' op sd.ρ zPv := by
    intro x; have := hPP x; rwa [hcompV] at this
  have hPMo : IsPerronVec B' op sd.ρ⁻¹ zMv := by
    intro x; have := hPM x; rwa [hcompV] at this
  -- scalars
  obtain ⟨c₁, hc₁⟩ := perron_line hskew hup sd hLp hzp hPPo
    (fun h => by have := hposP i0; rw [h] at this; simp at this)
  have hqd0 : ∀ c, ev (qF sd) (dvec B0 pM c) ≠ 0 := by
    intro c
    rcases fd_cases (T.2.fd c) with ⟨y, hy⟩ | hc
    · rw [htr c y hy]; exact (D.qv_tobj_pos sd hskew hup _).ne'
    · rw [hdv, ev_neg, neg_ne_zero]
      exact (D.perron_regular hskew hup hconn hwild sd i0 (hreg c hc)).2.ne'
  have hzMv0 : zMv ≠ 0 := fun h => by
    have := congrFun h i0
    rw [hzMv] at this
    simp only [Pi.zero_apply, neg_eq_zero, mul_eq_zero, inv_eq_zero] at this
    rcases this with h1 | h1
    · linarith
    · exact hqd0 _ h1
  obtain ⟨c₂, hc₂⟩ := perron_line_minus hskew hup sd hLp hzm hPMo hzMv0
  have hc₁pos : 0 < c₁ := by
    have h1 := congrFun hc₁ i0; simp only [Pi.smul_apply, smul_eq_mul] at h1
    have := hpos i0; have := hposP i0
    rw [h1] at *; exact pos_of_mul_pos_left (by linarith) (hposP i0).le
  have hnormM : 0 < chiR (companionAt B' oM) zP zM + chiR (companionAt B' oM) zM zP := by
    rw [norm_pair hskew hup sd hUMu hgramM hzP hzM]
    have := D.ellP_yp_pos hskew hup hconn hwild sd i0
    have := sd.one_lt
    nlinarith
  have hc₁₂ : 0 < c₁ * c₂ := by
    unfold NormPV at hnorm
    rw [hcompV.symm] at hnorm
    have e : ∑ x, ∑ y, zp x * (((compV B' oM x y : ℤ) : ℝ) + ((compV B' oM y x : ℤ) : ℝ)) * zm y =
        c₁ * c₂ * (chiR (companionAt B' oM) zP zM + chiR (companionAt B' oM) zM zP) := by
      rw [← normSum_pos, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hc₁, hc₂]; simp only [Pi.smul_apply, smul_eq_mul, zPv, zMv]; ring
    rw [e] at hnorm
    exact pos_of_mul_pos_left hnorm hnormM.le
  have hc₂pos : 0 < c₂ := pos_of_mul_pos_right hc₁₂ hc₁pos.le
  -- conclusions
  have hzpx : ∀ x, zp x = c₁ * zPv x := fun x => by
    have := congrFun hc₁ x; simpa using this
  have hzmx : ∀ x, zm x = c₂ * zMv x := fun x => by
    have := congrFun hc₂ x; simpa using this
  refine ⟨fun x => ?_, ⟨c₁ / c₂ * sd.ρ ^ (2 * M), by positivity, fun x y hy => ?_⟩⟩
  · rw [hzpx, hzmx, hzPv, hzMv]
    constructor
    · intro hneg
      rcases fd_cases (T.2.fd (lam x)) with hy | hc
      · exact hy
      · exfalso
        rw [hdv, ev_neg, ev_neg] at hneg
        have h1 := (D.perron_regular hskew hup hconn hwild sd i0 (hreg _ hc)).1
        have h2 := (D.perron_regular hskew hup hconn hwild sd i0 (hreg _ hc)).2
        have : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
        have h3 : 0 < c₁ * c₂ * sd.ρ * sd.ρ⁻¹ := by positivity
        nlinarith [mul_pos (neg_pos.2 h1) h2]
    · rintro ⟨y, hy⟩
      rw [htr _ y hy]
      have h1 := D.pv_tobj_pos sd hskew hup (y.1 + M - 1, y.2)
      have h2 := D.qv_tobj_pos sd hskew hup (y.1 + M - 1, y.2)
      simp only [pv, qv] at h1 h2
      have : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
      have h3 : 0 < c₁ * c₂ * sd.ρ * sd.ρ⁻¹ := by positivity
      nlinarith [mul_pos h1 h2]
  · rw [hzpx, hzmx, hzPv, hzMv, htr _ y hy]
    set z : ℤ × Fin (m + 1) := (y.1 + M - 1, y.2)
    have h1 := D.pv_tobj_pos sd hskew hup z
    have h2 := D.qv_tobj_pos sd hskew hup z
    simp only [pv, qv] at h1 h2
    set P := ev (pF sd) (D.cls (D.tobj z))
    set Q := ev (qF sd) (D.cls (D.tobj z))
    have hPQ : P / Q = D.uT sd z := rfl
    have hz : D.uT sd z = sd.ρ ^ (2 * ((M : ℤ) - 1)) * D.uT sd y := by
      have := D.uT_shift sd hskew hup y ((M : ℤ) - 1)
      rw [show (y.1 + ((M : ℤ) - 1), y.2) = z from Prod.ext (by simp [z]; ring) rfl] at this
      exact this
    have hρne : sd.ρ ≠ 0 := hρ0.ne'
    have key : c₁ * (sd.ρ * P) / (c₂ * -(sd.ρ⁻¹ * Q)) = -(c₁ / c₂ * sd.ρ ^ 2 * (P / Q)) := by
      field_simp
    rw [key, abs_neg, abs_of_pos (by positivity), hPQ, hz]
    have hpow : sd.ρ ^ 2 * sd.ρ ^ (2 * ((M : ℤ) - 1)) = sd.ρ ^ (2 * M) := by
      rw [← zpow_natCast sd.ρ 2, ← zpow_add₀ hρne, ← zpow_natCast]
      congr 1; push_cast; ring
    rw [← hpow]; ring

end DerivedModel

/-! ### Helpers for Theorem `chain` -/

/-- `φ_{ρ^{-2k} u}(v) = ρ^{-k} φ_u(Φ^k v)`. -/
lemma phiU_coxPow {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (sd : SpectralData B0)
    (k : ℤ) (u : ℝ) (v : Vec n) :
    ev (phiU sd (sd.ρ ^ (-2 * k) * u)) v =
      sd.ρ ^ (-k) * ev (phiU sd u) (coxPow (companion_isUnitri B0) k *ᵥ v) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  rw [ev_phiU, ev_phiU, ev_qF_coxPow hskew hup, ev_pF_coxPow hskew hup]
  rw [show -2 * k = -k + -k by ring, zpow_add₀ hρ]
  have : sd.ρ ^ (-k) * sd.ρ ^ k = 1 := by rw [← zpow_add₀ hρ]; simp
  linear_combination (ev (pF sd) v) * this

/-- A skew matrix is `Uᵀ - U` for its companion in any order. -/
lemma companion_transpose_sub {M : Mat n} (hM : IsSkew M) : (companion M)ᵀ - companion M = M := by
  ext a b
  simp only [sub_apply, transpose_apply, companion]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg h.ne', if_neg (not_lt.2 h.le), if_neg h.ne, if_pos h]; ring
  · have := hM a a; simp; omega
  · rw [if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.2 h.le)]
    have := hM b a; linarith

/-- Perturbing `u` without changing finitely many signs, to avoid a countable set. -/
lemma exists_generic_u {α β : Fin n → ℝ} {u : ℝ} (hu : 0 < u) (hne : ∀ a, u * α a - β a ≠ 0)
    {S : Set ℝ} (hS : S.Countable) :
    ∃ u₁, 0 < u₁ ∧ u₁ ∉ S ∧ ∀ a, (0 < u₁ * α a - β a ↔ 0 < u * α a - β a) ∧
      u₁ * α a - β a ≠ 0 := by
  have hev : ∀ᶠ u' in nhds u, 0 < u' ∧ ∀ a, (0 < u' * α a - β a ↔ 0 < u * α a - β a) ∧
      u' * α a - β a ≠ 0 := by
    refine (lt_mem_nhds hu).and (Filter.eventually_all.2 fun a => ?_)
    have hc : Continuous fun u' : ℝ => u' * α a - β a := by fun_prop
    rcases lt_or_gt_of_ne (hne a) with h | h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with u' hu'
      exact ⟨⟨fun h' => absurd h' (not_lt.2 hu'.le), fun h' => absurd h' (not_lt.2 h.le)⟩,
        hu'.ne⟩
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with u' hu'
      exact ⟨⟨fun _ => h, fun _ => hu'⟩, hu'.ne'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨u₁, hu₁S, hu₁⟩ := (hS.dense_compl ℝ).exists_between (show u - ε < u + ε by linarith)
  have hd : dist u₁ u < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu₁.1, hu₁.2]
  obtain ⟨h1, h2⟩ := hball hd
  exact ⟨u₁, h1, hu₁S, h2⟩

/-- Recovering `B'` from the Gram matrix of a frame of `c`-vectors. -/
lemma relabel_of_gram {B0 Bt B' X : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hBt : Bt = Xᵀ * B0 * X) (hB' : IsSkew B') {o τ : Equiv.Perm (Fin n)}
    (hgram : (colMat fun a i => X i (τ a))ᵀ * companion B0 * colMat (fun a i => X i (τ a)) =
      companionAt B' o) :
    B' = relabel (o.symm.trans τ) Bt := by
  have hB'o : IsSkew (relabel o B') := fun a b => hB' (o a) (o b)
  ext x y
  simp only [relabel_apply, Equiv.trans_apply]
  set a := o.symm x
  set b := o.symm y
  have hG : ∀ a b, bil (companion B0) (fun i => X i (τ a)) (fun i => X i (τ b)) =
      companionAt B' o a b := fun a b => by
    rw [← hgram]
    exact bil_entry2 (colMat fun a i => X i (τ a)) (colMat fun a i => X i (τ a)) _ a b
  have hbB : ∀ v w : Vec n, bil B0 v w = bil (companion B0) w v - bil (companion B0) v w := by
    intro v w
    have h := companion_eq_sub hskew hup
    conv_lhs => rw [h]
    simp only [bil, sub_mulVec, dotProduct_sub]
    congr 1
    rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
  have e : Bt (τ a) (τ b) = companionAt B' o b a - companionAt B' o a b := by
    rw [hBt, ← hG, ← hG, ← bil_entry, hbB]
  rw [e]
  have := congrFun (congrFun (companion_transpose_sub hB'o) a) b
  simp only [sub_apply, transpose_apply, relabel_apply, companionAt] at this ⊢
  rw [this]; simp [a, b]

/-- `Σ_j`-coordinates through the frame matrix `P`. -/
lemma frameP_inv_apply {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ}
    (hj : j ≤ n) (x : Vec n) (a : Fin n) :
    ((frameP B0 j)⁻¹ *ᵥ x) a =
      bil (companion B0) (fun i => dualBasis B0 (srcPrefix n j) i (rotPerm j a)) x := by
  set y : Fin n → ℤ := fun a =>
    bil (companion B0) (fun i => dualBasis B0 (srcPrefix n j) i (rotPerm j a)) x
  have hdet := frameP_det hskew hup hj
  have hspec := dualBasis_spec hskew hup (srcPrefix n j)
  have hinv : (seedOf B0 (srcPrefix n j)).C * ((dualBasis B0 (srcPrefix n j))ᵀ * companion B0) =
      1 := mul_eq_one_comm.1 hspec
  have hy : ∀ c, y ((rotPerm j).symm c) =
      ((dualBasis B0 (srcPrefix n j))ᵀ *ᵥ (companion B0 *ᵥ x)) c := by
    intro c
    simp only [y, Equiv.apply_symm_apply, bil, mulVec, dotProduct, transpose_apply]
  have hPy : frameP B0 j *ᵥ y = x := by
    have h1 : frameP B0 j *ᵥ y = (seedOf B0 (srcPrefix n j)).C *ᵥ
        (fun c => y ((rotPerm j).symm c)) := by
      ext i
      simp only [frameP, mulVec, dotProduct, colMat, of_apply]
      rw [← Equiv.sum_comp (rotPerm j).symm]
      simp only [Equiv.apply_symm_apply]
    rw [h1, show (fun c => y ((rotPerm j).symm c)) =
      (dualBasis B0 (srcPrefix n j))ᵀ *ᵥ (companion B0 *ᵥ x) from funext hy,
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hinv, one_mulVec]
  calc ((frameP B0 j)⁻¹ *ᵥ x) a = ((frameP B0 j)⁻¹ *ᵥ (frameP B0 j *ᵥ y)) a := by rw [hPy]
    _ = y a := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-- **The window of a slope reference**: for `u` just above the largest `u(P_b)`, the set
`{x ∈ T : u(x) < u}` is the section `Σ_j` of a partial source round. -/
theorem window_index (hskew : IsSkew B0) (hup : UpperLabelled B0) (sd : SpectralData B0)
    (hsort : ∀ a b : Fin n, a ≤ b → D.uT sd (0, a) ≤ D.uT sd (0, b))
    (hwin : ∀ a b : Fin n, D.uT sd (0, b) < sd.ρ ^ 2 * D.uT sd (0, a)) {last : Fin n}
    (hlast : ∀ b, b ≤ last) {u : ℝ} (hlo : D.uT sd (0, last) < u)
    (hhi : u ≤ sd.ρ ^ 2 * D.uT sd (0, last)) (hgen : ∀ b, u ≠ sd.ρ ^ 2 * D.uT sd (0, b)) :
    ∃ j, j < n ∧ ∀ x : ℤ × Fin n, D.uT sd x < u ↔ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0) := by
  have hρ1 := sd.one_lt
  have hex : ∃ k, ∃ h : k < n, u ≤ sd.ρ ^ 2 * D.uT sd (0, ⟨k, h⟩) := ⟨last, last.isLt, hhi⟩
  classical
  set j := Nat.find hex
  obtain ⟨hjn, hju⟩ := Nat.find_spec hex
  have hbelow : ∀ b : Fin n, (b : ℕ) < j → sd.ρ ^ 2 * D.uT sd (0, b) < u := by
    intro b hb
    by_contra hc; push Not at hc
    exact Nat.find_min hex hb ⟨b.isLt, hc⟩
  have habove : ∀ b : Fin n, j ≤ (b : ℕ) → u < sd.ρ ^ 2 * D.uT sd (0, b) := by
    intro b hb
    have h1 := hsort ⟨j, hjn⟩ b (Fin.le_def.2 hb)
    exact lt_of_le_of_ne (le_trans hju (by nlinarith)) (hgen b)
  refine ⟨j, hjn, fun x => ?_⟩
  have hux := D.uT_eq sd hskew hup x
  have ha := D.uT_pos sd hskew hup (0, x.2)
  have hlx := hlast x.2
  have hmax := hsort x.2 last hlx
  rcases le_or_gt x.1 0 with h0 | h0
  · have hp : sd.ρ ^ (2 * x.1) ≤ 1 := zpow_le_one_of_nonpos₀ hρ1.le (by omega)
    have : D.uT sd x < u := by rw [hux]; nlinarith
    simp only [this, true_iff]; split_ifs <;> omega
  · rcases eq_or_lt_of_le (show 1 ≤ x.1 by omega) with h1 | h1
    · rw [hux, ← h1]
      simp only [show (2 : ℤ) * 1 = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
      by_cases hb : (x.2 : ℕ) < j
      · simp only [hb, if_true, le_refl, iff_true]; exact hbelow _ hb
      · simp only [hb, if_false]
        have := habove x.2 (by omega)
        constructor
        · intro h; linarith
        · intro h; omega
    · have hp : sd.ρ ^ (4 : ℤ) ≤ sd.ρ ^ (2 * x.1) := zpow_le_zpow_right₀ hρ1.le (by omega)
      have h4 : sd.ρ ^ (4 : ℤ) = sd.ρ ^ 2 * sd.ρ ^ 2 := by
        rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]; ring
      have hw := hwin x.2 last
      have : ¬ D.uT sd x < u := by
        rw [hux]; push Not
        have hρ2 : 0 < sd.ρ ^ 2 := by positivity
        have key : sd.ρ ^ (4 : ℤ) * D.uT sd (0, x.2) = sd.ρ ^ 2 * (sd.ρ ^ 2 * D.uT sd (0, x.2)) := by
          rw [h4]; ring
        have e1 : u < sd.ρ ^ (4 : ℤ) * D.uT sd (0, x.2) := by
          rw [key]
          exact lt_of_le_of_lt hhi (mul_lt_mul_of_pos_left hw hρ2)
        exact le_trans e1.le (mul_le_mul_of_nonneg_right hp ha.le)
      simp only [this, false_iff, not_le]; split_ifs <;> omega

/-- **Chamber signs**: in the window of `Σ_j`, a real root is `Σ_j`-positive iff `φ_u > 0`. -/
theorem prefix_sign (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {j : ℕ}
    (hj : j ≤ n) {u : ℝ} (hu : 0 < u)
    (hsec : ∀ x : ℤ × Fin n, D.uT sd x < u ↔ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0))
    {β : Vec n} (hβ : IsRealRoot (cartan B0) β) (hne : ev (phiU sd u) β ≠ 0) :
    Nonneg ((frameP B0 j)⁻¹ *ᵥ β) ↔ 0 < ev (phiU sd u) β := by
  constructor
  · intro hnn
    by_contra hle; push Not at hle
    have hneg : 0 < ev (phiU sd u) (-β) := by rw [ev_neg]; exact neg_pos.2 (lt_of_le_of_ne hle hne)
    have hβ' : IsRealRoot (cartan B0) (-β) := hβ.neg (isCartanLike_cartan hskew)
    have hz : (frameP B0 j)⁻¹ *ᵥ β = 0 := by
      ext a
      have h1 := hnn a
      have h2 := prefix_coord_nonneg C hskew hup hconn hwild sd i0 hj hu hsec hβ' hneg
        (rotPerm j a)
      rw [← frameP_inv_apply hskew hup hj, mulVec_neg] at h2
      simp only [Pi.neg_apply, neg_nonneg] at h2
      simp only [Pi.zero_apply]; omega
    apply realRoot_ne_zero hskew hβ
    have := congrArg (fun v => frameP B0 j *ᵥ v) hz
    simp only [mulVec_mulVec, mul_nonsing_inv _ (frameP_det hskew hup hj), one_mulVec,
      mulVec_zero] at this
    exact this
  · intro hpos a
    rw [frameP_inv_apply hskew hup hj]
    exact prefix_coord_nonneg C hskew hup hconn hwild sd i0 hj hu hsec hβ hpos _

end DerivedModel

end QuiverMutation
