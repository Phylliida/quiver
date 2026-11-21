import QuiverMutation.PrefixFrame
import QuiverMutation.SelectMinus
import QuiverMutation.PerronCT
import QuiverMutation.AxisFactsProof
import QuiverMutation.Comb.ChainSign
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Theorem `chain`: Perron vectors from frames

For an order `o` of `B'` with a frame `L` (`Lᵀ U₀ L = U(B', o)`) and the right `χ₀`-dual basis
`Dm` of the frame (`Dmᵀ U₀ L = 1`), the Perron vectors with `χ_U(z, -) = κ ℓ^± ∘ L` are
`z_a = κ ρ p(d_a)` and `z_a = κ ρ⁻¹ q(d_a)` (writeup (eq:zp)). Two such vectors are correctly
normalized (`χ_U(z⁺, z⁻) + χ_U(z⁻, z⁺) > 0`, the relative sign of `Spectral`) exactly when
`κ₊ κ₋ < 0`.

**Class level (axiom-removal milestone M-A7).** Theorem `chain` is proved without a derived or
cluster category: `deep_ratio_cls`, `prefix_sign_cls`, `sign_at_prefix_cls`, `chain_sub_cls`,
`chain_sup_cls`, `chain_minus_cls` replace the summands of cluster-tilting objects by `d`-vectors
(the trichotomy `tcls y` / regular, `Comb/TauShift.lean`), the lifts `liftP` by `liftD`
(`dual_at_prefix`, `pF_liftD`), the re-rooting `τ_C` by (TS+) (`dvec_srcRep_append`, `dvec_shift`),
and `u(τ^m P_i)` by `tu`. The model versions keep their statements: `window_index`,
`window_shift`, `prefix_sign`, `chain_sub`, `chain_sup`, `chain_minus` call the class-level
theorems; `deep_ratio`, `pF_liftP`, `sign_at_prefix`, `shift_ctOf` (statements about objects) keep
their proofs and are not used any more.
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

section Root

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j ≤ n)
include hskew hup hj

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

/-- **`V_tr` and `r` from a seed, class level** (class-level `DerivedModel.deep_ratio`; no derived
or cluster category). Let `p` be a path of the pattern of `B⁰` whose exchange matrix is `B'` up to
the relabelling `λ`. For a normalized pair of Perron vectors `(z⁺, z⁻)` at an order `o⁺ ∈ Λ(B')`
with `z⁺ > 0`: `z⁺_x z⁻_x < 0` exactly when the `d`-vector `d_{λ x}(p)` is transjective, `tcls y`,
and then `|z⁺_x / z⁻_x| = K u(τ^{y₁} P_{y₂})` (`tu`) for one constant `K > 0`. The proof uses the
frame of the deep seed `srcRep' M ++ p`, whose `d`-vectors are `tauD^M d(p)` ((TS+)): transjective
ones become `tcls (y₁ + M, y₂) = [τ^{y₁+M-1} P_{y₂}]`, regular ones stay regular, so `p > 0` on all
of them, and the class of the deep frame is the one with a positive Perron vector. -/
theorem deep_ratio_cls {m : ℕ} {B0 : Mat (m + 1)} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    {B' : Mat (m + 1)} (hB' : IsSkew B') (p : List (Fin (m + 1))) (lam : Equiv.Perm (Fin (m + 1)))
    (hBlam : B' = relabel lam (seedOf B0 p).B)
    {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op) {Lp : Mat (m + 1)}
    (hLp : IsTransport B0 (companionAt B' op) Lp)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x)
    (hnorm : NormPV B' op zp zm) :
    (∀ x, zp x * zm x < 0 ↔ ∃ y, dvec B0 p (lam x) = tcls B0 y) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ x y, dvec B0 p (lam x) = tcls B0 y →
      |zp x / zm x| = K * tu sd y := by
  have hT : TclassSep B0 := tclassSep hskew hup hconn hwild
  have hF := axisFacts hskew hup hconn hwild sd
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  -- a depth `M` past all transjective summands
  have hMc : ∀ c, ∃ Mc : ℕ, ∀ y, dvec B0 p c = tcls B0 y → 1 ≤ y.1 + Mc := by
    intro c
    by_cases h : ∃ y, dvec B0 p c = tcls B0 y
    · obtain ⟨y0, hy0⟩ := h
      refine ⟨(1 - y0.1).toNat, fun y hy => ?_⟩
      have := tcls_injective hskew hup hT (hy.symm.trans hy0); subst this; omega
    · push Not at h; exact ⟨0, fun y hy => absurd hy (h y)⟩
  choose Mc hMc using hMc
  set M := Finset.univ.sup Mc
  have hM : ∀ c y, dvec B0 p c = tcls B0 y → 1 ≤ y.1 + M := fun c y hy => by
    have := hMc c y hy; have : Mc c ≤ M := Finset.le_sup (Finset.mem_univ c); omega
  -- the deep seed
  set pM := srcRep' (m + 1) M ++ p
  have hdM : ∀ c, dvec B0 pM c = (tauD B0)^[M] (dvec B0 p c) := fun c =>
    dvec_srcRep_append hskew hup M p c
  have hBM : (seedOf B0 pM).B = (seedOf B0 p).B := by
    rw [seedOf_B, seedOf_B, mutateSeq_append, mutateSeq_srcRep' hskew hup]
  -- classes of the deep summands
  have htr : ∀ c y, dvec B0 p c = tcls B0 y →
      dvec B0 pM c = tclass B0 (y.1 + M - 1) y.2 := by
    intro c y hy
    have h1 := hM c y hy
    rw [hdM, hy, iterate_tauD_tcls hskew hup hT, tcls_of_pos B0 (y := (y.1 + M, y.2)) h1]
  have hperr : ∀ c, IsRegClass B0 (dvec B0 p c) →
      0 < ev (pF sd) (dvec B0 pM c) ∧ ev (qF sd) (dvec B0 pM c) < 0 := fun c hc =>
    pF_qF_regClass hF hskew (regClass_srcRep hskew hup hT hc M).1
  have hpd : ∀ c, 0 < ev (pF sd) (dvec B0 pM c) := by
    intro c
    rcases dvec_tcls_or_regClass hskew hup hT p c with ⟨y, hy⟩ | hc
    · rw [htr c y hy]; exact pF_tclass_pos hskew hup sd _ _
    · exact (hperr c hc).1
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
    rcases dvec_tcls_or_regClass hskew hup hT p c with ⟨y, hy⟩ | hc
    · rw [htr c y hy]; exact (qF_tclass_pos hskew hup sd _ _).ne'
    · exact (hperr c hc).2.ne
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
    have := ellP_yp_pos_comb hskew hup hconn hwild sd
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
      rcases dvec_tcls_or_regClass hskew hup hT p (lam x) with hy | hc
      · exact hy
      · exfalso
        have h1 := (hperr _ hc).1
        have h2 := (hperr _ hc).2
        have : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
        have h3 : 0 < c₁ * c₂ * sd.ρ * sd.ρ⁻¹ := by positivity
        nlinarith [mul_pos h3 (mul_pos h1 (neg_pos.2 h2))]
    · rintro ⟨y, hy⟩
      rw [htr _ y hy]
      have h1 := pF_tclass_pos hskew hup sd (y.1 + M - 1) y.2
      have h2 := qF_tclass_pos hskew hup sd (y.1 + M - 1) y.2
      have : 0 < sd.ρ⁻¹ := inv_pos.2 hρ0
      have h3 : 0 < c₁ * c₂ * sd.ρ * sd.ρ⁻¹ := by positivity
      nlinarith [mul_pos h1 h2]
  · rw [hzpx, hzmx, hzPv, hzMv, htr _ y hy]
    have h1 := pF_tclass_pos hskew hup sd (y.1 + M - 1) y.2
    have h2 := qF_tclass_pos hskew hup sd (y.1 + M - 1) y.2
    set P := ev (pF sd) (tclass B0 (y.1 + M - 1) y.2)
    set Q := ev (qF sd) (tclass B0 (y.1 + M - 1) y.2)
    have hPQ : P / Q = tu sd (y.1 + M - 1, y.2) := rfl
    have hz : tu sd (y.1 + M - 1, y.2) = sd.ρ ^ (2 * ((M : ℤ) - 1)) * tu sd y := by
      have := tu_shift hskew hup sd y ((M : ℤ) - 1)
      rw [show y.1 + ((M : ℤ) - 1) = y.1 + M - 1 by ring] at this
      exact this
    have hρne : sd.ρ ≠ 0 := hρ0.ne'
    have key : c₁ * (sd.ρ * P) / (c₂ * -(sd.ρ⁻¹ * Q)) = -(c₁ / c₂ * sd.ρ ^ 2 * (P / Q)) := by
      field_simp
    rw [key, abs_neg, abs_of_pos (by positivity), hPQ, hz]
    have hpow : sd.ρ ^ 2 * sd.ρ ^ (2 * ((M : ℤ) - 1)) = sd.ρ ^ (2 * M) := by
      rw [← zpow_natCast sd.ρ 2, ← zpow_add₀ hρne, ← zpow_natCast]
      congr 1; push_cast; ring
    rw [← hpow]; ring

namespace DerivedModel

variable {m : ℕ} {B0 : Mat (m + 1)} {D : DerivedModel B0}

/-- **`V_tr` and `r` from a seed.** Let `p` be a path of the pattern of `B⁰` whose exchange matrix is
`B'` up to the relabelling `λ`, with cluster-tilting object `T`. For a normalized pair of Perron
vectors `(z⁺, z⁻)` at an order `o⁺ ∈ Λ(B')` with `z⁺ > 0`: `z⁺_x z⁻_x < 0` exactly when the summand
`T_{lam x}` is transjective, and then `|z⁺_x / z⁻_x| = K u(T_{lam x})` for one constant `K > 0`. The proof
uses the frame of the deep seed `srcRep M ++ p` (cluster-tilting object `τ_C^M T`), whose class is the
one with a positive Perron vector. Statement about objects, not used any more: the class-level
version is `deep_ratio_cls`. -/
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
    rw [C.lemmaD hskew hup, hTM]
  have htr : ∀ c y, T.1 c = D.cT y →
      dvec B0 pM c = D.cls (D.tobj (y.1 + M - 1, y.2)) := by
    intro c y hy
    rw [hdv, hy, tauC_iter_cT]
    have h1 := hM c y hy
    simp only [cT]
    rw [if_neg (by push_cast; omega), D.cls_sh, neg_neg]
  have hreg : ∀ c, D.IsRegular (T.1 c) → D.IsRegular ((D.tauC)^[M] (T.1 c)) := fun c hc =>
    (tauC_iter_regular C M hc).1
  have hperr : ∀ c, D.IsRegular (T.1 c) →
      ev (pF sd) (D.cls ((D.tauC)^[M] (T.1 c))) < 0 ∧ 0 < ev (qF sd) (D.cls ((D.tauC)^[M] (T.1 c))) :=
    fun c hc => by
      have := perron_regular_ct C (axisFacts hskew hup hconn hwild sd) hskew hup pM c
        (by rw [hTM]; exact hreg c hc)
      rwa [hTM] at this
  have hpd : ∀ c, 0 < ev (pF sd) (dvec B0 pM c) := by
    intro c
    rcases fd_cases (T.2.fd c) with ⟨y, hy⟩ | hc
    · rw [htr c y hy]; exact D.pv_tobj_pos sd hskew hup _
    · rw [hdv, ev_neg, neg_pos]; exact (hperr c hc).1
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
      exact (hperr c hc).2.ne'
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
    have := ellP_yp_pos_comb hskew hup hconn hwild sd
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
        have h1 := (hperr _ hc).1
        have h2 := (hperr _ hc).2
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

/-! ### Class-level slices, chamber signs and sign patterns -/

section Cls

variable {B0 : Mat n}

/-- **The window of a slope reference**, class level (`u = tu`): for `u` just above the largest
`u(P_b)`, the set `{x : u(τ^{x₁} P_{x₂}) < u}` is the section `Σ_j` of a partial source round. -/
theorem window_index_cls (hskew : IsSkew B0) (hup : UpperLabelled B0) (sd : SpectralData B0)
    (hsort : ∀ a b : Fin n, a ≤ b → tu sd (0, a) ≤ tu sd (0, b))
    (hwin : ∀ a b : Fin n, tu sd (0, b) < sd.ρ ^ 2 * tu sd (0, a)) {last : Fin n}
    (hlast : ∀ b, b ≤ last) {u : ℝ} (hlo : tu sd (0, last) < u)
    (hhi : u ≤ sd.ρ ^ 2 * tu sd (0, last)) (hgen : ∀ b, u ≠ sd.ρ ^ 2 * tu sd (0, b)) :
    ∃ j, j < n ∧ ∀ x : ℤ × Fin n, tu sd x < u ↔ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0) := by
  have hρ1 := sd.one_lt
  have hex : ∃ k, ∃ h : k < n, u ≤ sd.ρ ^ 2 * tu sd (0, ⟨k, h⟩) := ⟨last, last.isLt, hhi⟩
  classical
  set j := Nat.find hex
  obtain ⟨hjn, hju⟩ := Nat.find_spec hex
  have hbelow : ∀ b : Fin n, (b : ℕ) < j → sd.ρ ^ 2 * tu sd (0, b) < u := by
    intro b hb
    by_contra hc; push Not at hc
    exact Nat.find_min hex hb ⟨b.isLt, hc⟩
  have habove : ∀ b : Fin n, j ≤ (b : ℕ) → u < sd.ρ ^ 2 * tu sd (0, b) := by
    intro b hb
    have h1 := hsort ⟨j, hjn⟩ b (Fin.le_def.2 hb)
    exact lt_of_le_of_ne (le_trans hju (by nlinarith)) (hgen b)
  refine ⟨j, hjn, fun x => ?_⟩
  have hux := tu_eq hskew hup sd x
  have ha := tu_pos hskew hup sd (0, x.2)
  have hlx := hlast x.2
  have hmax := hsort x.2 last hlx
  rcases le_or_gt x.1 0 with h0 | h0
  · have hp : sd.ρ ^ (2 * x.1) ≤ 1 := zpow_le_one_of_nonpos₀ hρ1.le (by omega)
    have : tu sd x < u := by rw [hux]; nlinarith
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
      have : ¬ tu sd x < u := by
        rw [hux]; push Not
        have hρ2 : 0 < sd.ρ ^ 2 := by positivity
        have key : sd.ρ ^ (4 : ℤ) * tu sd (0, x.2) = sd.ρ ^ 2 * (sd.ρ ^ 2 * tu sd (0, x.2)) := by
          rw [h4]; ring
        have e1 : u < sd.ρ ^ (4 : ℤ) * tu sd (0, x.2) := by
          rw [key]
          exact lt_of_le_of_lt hhi (mul_lt_mul_of_pos_left hw hρ2)
        exact le_trans e1.le (mul_le_mul_of_nonneg_right hp ha.le)
      simp only [this, false_iff, not_le]; split_ifs <;> omega

/-- **Chamber of the slice `Σ_j`**, class level (port of `DerivedModel.prefix_coord_nonneg`, whose
model enters only through the signs of the transjective classes, here `tclass_nonneg_of_sep`,
`tclass_nonpos_of_sep`). Let `u` lie in the window of `Σ_j`: every `u(P_b) < u`, `u(τP_b) < u`
exactly for `b < j`, and `u(τ²P_b) > u`. Then every real root with `φ_u > 0` has nonnegative
`Σ_j`-coordinates. -/
theorem prefix_coord_nonneg_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (sd : SpectralData B0) (hF : AxisFacts sd) (hT : TclassSep B0) {j : ℕ}
    (hj : j ≤ n) {u : ℝ} (hu : 0 < u)
    (hsec : ∀ x : ℤ × Fin n, tu sd x < u ↔ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0))
    {β : Vec n} (hβ : IsRealRoot (cartan B0) β) (hpos : 0 < ev (phiU sd u) β) (b : Fin n) :
    0 ≤ bil (companion B0) (fun i => dualBasis B0 (srcPrefix n j) i b) β := by
  rw [prefix_coord hskew hup hj]
  have hΦinv : ∀ (m : ℤ) (a : Fin n), coxPow (companion_isUnitri B0) (-1) *ᵥ tclass B0 m a =
      tclass B0 (m - 1) a := fun m a => by rw [coxPow_mulVec_tclass']; ring_nf
  have hmod : ∀ (m : ℤ) (a : Fin n), m ≤ 0 → Nonneg (tclass B0 m a) := fun m a hm =>
    tclass_nonneg_of_sep hskew hup hT hm a
  have h0 : ∀ a c : Fin n, c < a → tclass B0 0 a c = 0 := fun a c hca => by
    have e : tclass B0 0 a = projClass B0 a := by unfold tclass; simp [coxPow]
    rw [e]
    simp only [projClass, mulVec, dotProduct, transpose_apply, simple, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact companionInv_lower B0 hca
  have h1 : ∀ a c : Fin n, a < c → tclass B0 1 a c = 0 := fun a c hac => by
    have : tclass B0 1 a = coxeter B0 *ᵥ projClass B0 a := by
      simp only [tclass]; rw [coxPow_one_eq hskew hup]
    rw [this, coxeter_projClass hskew hup]
    simp only [Pi.neg_apply, mulVec, dotProduct, simple, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_eq_zero]
    exact companionInv_lower B0 hac
  rcases hF.split hskew hβ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨hnn, hT1, hT2, hp, hq⟩ | ⟨-, -, -, hp, hq⟩
  · -- a transjective class below the section
    rw [ev_phiU_tclass hskew hup sd, show tu sd (x.1, x.2) = tu sd x from rfl] at hpos
    have hux : tu sd x < u := by nlinarith [qF_tclass_pos hskew hup sd x.1 x.2]
    have hx := (hsec x).1 hux
    split_ifs with hb
    · rw [hΦinv]; exact hmod _ _ (by split_ifs at hx <;> omega) b
    · by_cases hx0 : x.1 ≤ 0
      · exact hmod _ _ hx0 b
      · have hx1 : x.1 = 1 := by split_ifs at hx <;> omega
        have hx2 : (x.2 : ℕ) < j := by by_contra hc; rw [if_neg hc] at hx; omega
        have hlt : x.2 < b := Fin.lt_def.2 (by omega)
        have : x = (1, x.2) := Prod.ext hx1 rfl
        rw [this, h1 _ _ hlt]
  · -- minus a transjective class above the section
    rw [ev_neg, ev_phiU_tclass hskew hup sd, show tu sd (x.1, x.2) = tu sd x from rfl] at hpos
    have hux : u < tu sd x := by nlinarith [qF_tclass_pos hskew hup sd x.1 x.2]
    have hx : ¬ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0) := fun h => by
      have := (hsec x).2 h; linarith
    push Not at hx
    split_ifs with hb
    · rw [mulVec_neg, hΦinv, Pi.neg_apply, neg_nonneg]
      by_cases hx2 : 2 ≤ x.1
      · exact tclass_nonpos_of_sep hskew hup hT (by omega) x.2 b
      · have hx1 : x.1 = 1 := by split_ifs at hx <;> omega
        have hxj : ¬ (x.2 : ℕ) < j := by intro h; rw [if_pos h] at hx; omega
        rw [show x.1 - 1 = 0 by omega, h0 _ _ (Fin.lt_def.2 (by omega))]
    · rw [Pi.neg_apply, neg_nonneg]
      exact tclass_nonpos_of_sep hskew hup hT (by split_ifs at hx <;> omega) x.2 b
  · -- a real root outside `±T` with `p < 0 < q`: `β ≥ 0` and `Φ⁻¹β ≥ 0`
    split_ifs with hb
    · set γ := coxPow (companion_isUnitri B0) (-1) *ᵥ β
      have hγ : IsRealRoot (cartan B0) γ := by
        have hW : IsW (cartan B0) (coxPow (companion_isUnitri B0) (-1)) := by
          rw [cartan_eq_companion_add hskew hup]; exact isW_coxPow (companion_isUnitri B0) (-1)
        exact hW.isRealRoot hβ
      have hβγ : β = coxPow (companion_isUnitri B0) 1 *ᵥ γ := by
        simp only [γ, mulVec_mulVec, coxPow_mul_coxPow']; simp [coxPow]
      rcases hF.split hskew hγ with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨hγn, -⟩ | ⟨-, -, -, -, hγq⟩
      · exfalso; apply hT1 (x.1 + 1, x.2)
        rw [hβγ, hx, coxPow_mulVec_tclass']; ring_nf
      · exfalso; apply hT2 (x.1 + 1, x.2)
        rw [hβγ, hx, mulVec_neg, coxPow_mulVec_tclass']; ring_nf
      · exact hγn b
      · exfalso
        have := ev_qF_coxPow hskew hup sd (-1) β
        have hρ : 0 < sd.ρ ^ (-(-1 : ℤ)) := by have := sd.one_lt; positivity
        change ev (qF sd) γ = _ at this
        nlinarith
    · exact hnn b
  · -- `q < 0 < p` contradicts `φ_u > 0`
    exfalso
    rw [ev_phiU] at hpos
    nlinarith

/-- **Chamber signs**, class level: in the window of `Σ_j`, a real root is `Σ_j`-positive iff
`φ_u > 0`. -/
theorem prefix_sign_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {j : ℕ}
    (hj : j ≤ n) {u : ℝ} (hu : 0 < u)
    (hsec : ∀ x : ℤ × Fin n, tu sd x < u ↔ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0))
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
      have h2 := prefix_coord_nonneg_cls hskew hup sd (axisFacts hskew hup hconn hwild sd)
        (tclassSep hskew hup hconn hwild) hj hu hsec hβ' hneg (rotPerm j a)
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
    exact prefix_coord_nonneg_cls hskew hup sd (axisFacts hskew hup hconn hwild sd)
      (tclassSep hskew hup hconn hwild) hj hu hsec hβ hpos _

/-- **The sign pattern at a root `r_j`**, class level (class-level `DerivedModel.sign_at_prefix`).
For an order `o` whose frame consists of the `c`-vectors (relative to `r_j`) of the seed `q` of the
pattern rooted at `r_j` (positions `a ↦` labels `τ a`), there is a Perron vector for `ρ` at `o`
without zero entries, negative exactly where `p` is negative on the lift `liftD j d` of the
corresponding `d`-vector `d` of `srcPrefix n j ++ q`. The lifts are the right `χ₀`-dual basis of
the frame (`dual_at_prefix`), and `p ≠ 0` on them (`pF_liftD`). -/
theorem sign_at_prefix_cls (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {j : ℕ}
    (hj : j ≤ n) (q : List (Fin n)) {B' : Mat n} {o τ : Equiv.Perm (Fin n)}
    (hgram : (colMat fun a i => ((seedOf B0 (srcPrefix n j)).C *
        (seedOf (seedOf B0 (srcPrefix n j)).B q).C) i (τ a))ᵀ * companion B0 *
      colMat (fun a i => ((seedOf B0 (srcPrefix n j)).C *
        (seedOf (seedOf B0 (srcPrefix n j)).B q).C) i (τ a)) = companionAt B' o) :
    ∃ z : Fin n → ℝ, IsPerronVec B' o sd.ρ z ∧ ∀ x, z x ≠ 0 ∧
      (z x < 0 ↔ ev (pF sd) (liftD B0 j (dvec B0 (srcPrefix n j ++ q) (τ (o.symm x)))) < 0) := by
  set X := (seedOf B0 (srcPrefix n j)).C * (seedOf (seedOf B0 (srcPrefix n j)).B q).C
  set Lv := colMat fun a i => X i (τ a)
  have hU : IsUnitri (companionAt B' o) := companion_isUnitri _
  obtain ⟨zp, hzp, hP⟩ := perron_of_frame_plus hskew hup sd hgram 1
  set Dl := colMat fun c => liftD B0 j (dvec B0 (srcPrefix n j ++ q) c)
  set Dm := colMat fun a i => Dl i (τ a)
  have hDU : Dmᵀ * companion B0 * Lv = 1 := by
    have hLD := dual_at_prefix hskew hup j hj q
    ext a b
    rw [← bil_entry2]
    show bil (companion B0) (fun i => Dl i (τ a)) (fun i => X i (τ b)) = _
    rw [bil_entry2, hLD, one_apply, one_apply]
    simp only [τ.injective.eq_iff]
  have hza : ∀ a, zp a = sd.ρ * ev (pF sd) (liftD B0 j (dvec B0 (srcPrefix n j ++ q) (τ a))) := by
    intro a
    rw [zFormula_plus hskew hup sd hU hgram hDU hzp a, colMat_mulVec_simple]
    have : (fun i => Dl i (τ a)) = liftD B0 j (dvec B0 (srcPrefix n j ++ q) (τ a)) := by
      funext i; rfl
    rw [this]; ring
  refine ⟨fun x => zp (o.symm x), hP, fun x => ?_⟩
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  obtain ⟨hne, -⟩ := pF_liftD (axisFacts hskew hup hconn hwild sd) hskew hup
    (pF_tclass_pos hskew hup sd) j (dvec_tcls_or_regClass hskew hup
      (tclassSep hskew hup hconn hwild) (srcPrefix n j ++ q) (τ (o.symm x)))
  simp only [hza]
  refine ⟨fun h => hne ((mul_eq_zero.1 h).resolve_left hρ.ne'), ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc; push Not at hc; nlinarith [mul_nonneg hρ.le hc]
  · exact mul_neg_of_pos_of_neg hρ h

/-- Shifting a generic `u` into the window `(u(P_last), ρ² u(P_last)]` by a power of `ρ²`, class
level (`u = tu`). -/
lemma window_shift_cls (hskew : IsSkew B0) (hup : UpperLabelled B0) (sd : SpectralData B0)
    {u₁ : ℝ} (hu₁ : 0 < u₁) (hgen : u₁ ∉ Set.range (tu sd)) (last : Fin n) :
    ∃ k : ℤ, tu sd (0, last) < sd.ρ ^ (-2 * k) * u₁ ∧
      sd.ρ ^ (-2 * k) * u₁ ≤ sd.ρ ^ 2 * tu sd (0, last) ∧
      ∀ x, tu sd x ≠ sd.ρ ^ (-2 * k) * u₁ := by
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have ha := tu_pos hskew hup sd (0, last)
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow (div_pos hu₁ ha) (show 1 < sd.ρ ^ 2 by nlinarith)
  have hpow : ∀ t : ℤ, (sd.ρ ^ 2) ^ t = sd.ρ ^ (2 * t) := fun t => by
    rw [show (sd.ρ ^ 2 : ℝ) = sd.ρ ^ (2 : ℤ) by norm_cast, ← _root_.zpow_mul]
  rw [hpow] at hk1 hk2
  have hinv : sd.ρ ^ (-2 * k) * sd.ρ ^ (2 * k) = 1 := by
    rw [← zpow_add₀ hρ0.ne']; simp
  have hpos : 0 < sd.ρ ^ (-2 * k) := zpow_pos hρ0 _
  refine ⟨k, ?_, ?_, fun x hx => hgen ⟨(x.1 + k, x.2), ?_⟩⟩
  · rw [lt_div_iff₀ ha] at hk1
    have e := mul_lt_mul_of_pos_left hk1 hpos
    calc tu sd (0, last) = (sd.ρ ^ (-2 * k) * sd.ρ ^ (2 * k)) * tu sd (0, last) := by
          rw [hinv, one_mul]
      _ = sd.ρ ^ (-2 * k) * (sd.ρ ^ (2 * k) * tu sd (0, last)) := by ring
      _ < _ := e
  · rw [div_le_iff₀ ha] at hk2
    have : sd.ρ ^ (2 * (k + 1)) = sd.ρ ^ (2 * k) * sd.ρ ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, zpow_add₀ hρ0.ne']; norm_cast
    rw [this] at hk2
    have e : sd.ρ ^ (-2 * k) * u₁ ≤
        sd.ρ ^ (-2 * k) * (sd.ρ ^ (2 * k) * sd.ρ ^ 2 * tu sd (0, last)) :=
      mul_le_mul_of_nonneg_left hk2 hpos.le
    calc sd.ρ ^ (-2 * k) * u₁ ≤ _ := e
      _ = (sd.ρ ^ (-2 * k) * sd.ρ ^ (2 * k)) * (sd.ρ ^ 2 * tu sd (0, last)) := by ring
      _ = _ := by rw [hinv, one_mul]
  · rw [tu_shift hskew hup sd, hx, ← mul_assoc, show 2 * k = -(-2 * k) by ring,
      _root_.zpow_neg, inv_mul_cancel₀ hpos.ne', one_mul]

end Cls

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
  have e : D.uT sd = tu sd := funext (D.uT_eq_tu hskew hup sd)
  rw [e] at hsort hwin hlo hhi hgen ⊢
  exact window_index_cls hskew hup sd hsort hwin hlast hlo hhi hgen

-- `C` and `i0` are not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Chamber signs**: in the window of `Σ_j`, a real root is `Σ_j`-positive iff `φ_u > 0`. -/
theorem prefix_sign (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {j : ℕ}
    (hj : j ≤ n) {u : ℝ} (hu : 0 < u)
    (hsec : ∀ x : ℤ × Fin n, D.uT sd x < u ↔ x.1 ≤ (if (x.2 : ℕ) < j then 1 else 0))
    {β : Vec n} (hβ : IsRealRoot (cartan B0) β) (hne : ev (phiU sd u) β ≠ 0) :
    Nonneg ((frameP B0 j)⁻¹ *ᵥ β) ↔ 0 < ev (phiU sd u) β := by
  have e : D.uT sd = tu sd := funext (D.uT_eq_tu hskew hup sd)
  rw [e] at hsec
  exact prefix_sign_cls hskew hup hconn hwild sd hj hu hsec hβ hne

/-- The value of `p` on the lift of a fundamental-domain object to the fundamental domain of `Σ_j`:
positive exactly on the transjective objects of `T_{≥Σ_j}`, negative on regular objects.
Statement about objects, not used any more: the class-level version is `pF_liftD`. -/
lemma pF_liftP (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) (j : ℕ) {X : D.Obj} (hX : D.IsFD X)
    (hpreg : D.IsRegular X → ev (pF sd) (D.cls X) < 0) :
    ev (pF sd) (D.cls (D.liftP j X)) ≠ 0 ∧
    ((∃ y, X = D.cT y ∧ (0 < ev (pF sd) (D.cls (D.liftP j X)) ↔
        y.1 ≤ (if (y.2 : ℕ) < j then 1 else 0))) ∨
      (D.IsRegular X ∧ ev (pF sd) (D.cls (D.liftP j X)) < 0)) := by
  rcases fd_cases hX with ⟨y, rfl⟩ | hR
  · have hpos : ∀ z, 0 < ev (pF sd) (D.cls (D.tobj z)) := fun z => D.pv_tobj_pos sd hskew hup z
    by_cases hy0 : y.1 ≤ 0
    · have hcT : D.cT y = D.tobj y := by simp [cT, hy0]
      have hl : D.liftP j (D.cT y) = D.tobj y := by
        rw [hcT]
        exact D.liftP_of_not fun b _ h => sh_ne_mod_of_mod (D.P_mod b) (D.tobj_isMod hy0) h.symm
      rw [hl]
      refine ⟨(hpos y).ne', Or.inl ⟨y, rfl, ⟨fun _ => by split_ifs <;> omega, fun _ => hpos y⟩⟩⟩
    · have hcT : D.cT y = D.sh (D.tobj (y.1 - 1, y.2)) := by simp [cT, hy0]
      by_cases hb : y.1 = 1 ∧ (y.2 : ℕ) < j
      · have hP : D.tobj (y.1 - 1, y.2) = D.P y.2 := by rw [hb.1]; simp [tobj_zero]
        have hl : D.liftP j (D.cT y) = D.tobj (1, y.2) := by
          rw [hcT, hP, D.liftP_shP hb.2]; simp [tobj]
        rw [hl]
        refine ⟨(hpos _).ne', Or.inl ⟨y, rfl, ⟨fun _ => ?_, fun _ => hpos _⟩⟩⟩
        rw [if_pos hb.2]; omega
      · have hl : D.liftP j (D.cT y) = D.cT y := by
          rw [hcT]
          refine D.liftP_of_not fun b hbj h => ?_
          have h' := D.sh.injective h
          have : (y.1 - 1, y.2) = (0, b) := D.tobj_injective (by rw [h', tobj_zero])
          have h1 : y.1 = 1 := by have := congrArg Prod.fst this; simp at this; omega
          have h2 : y.2 = b := congrArg Prod.snd this
          exact hb ⟨h1, h2 ▸ hbj⟩
        rw [hl, hcT, D.cls_sh, ev_neg]
        have := hpos (y.1 - 1, y.2)
        refine ⟨by linarith, Or.inl ⟨y, hcT.symm, ⟨fun h => by linarith, fun h => ?_⟩⟩⟩
        exfalso
        split_ifs at h with hj'
        · exact hb ⟨by omega, hj'⟩
        · omega
  · have hl : D.liftP j X = X :=
      D.liftP_of_not fun b _ h => sh_ne_mod_of_mod (D.P_mod b) hR.1 h.symm
    rw [hl]
    have := hpreg hR
    exact ⟨this.ne, Or.inr ⟨hR, this⟩⟩

/-- **The sign pattern at a root `r_j`.** For an order `o` whose frame consists of the `c`-vectors
(relative to `r_j`) of the seed `q` of the pattern rooted at `r_j` (positions `a ↦` labels `τ a`),
there is a Perron vector for `ρ` at `o` without zero entries, negative exactly where the lift of the
corresponding summand of the cluster-tilting object to the fundamental domain of `Σ_j` has `p > 0`.
Statement about objects, not used any more: the class-level version is `sign_at_prefix_cls`. -/
theorem sign_at_prefix (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin n) {j : ℕ}
    (hj : j ≤ n) (q : List (Fin n)) {B' : Mat n} {o τ : Equiv.Perm (Fin n)}
    (hgram : (colMat fun a i => ((seedOf B0 (srcPrefix n j)).C *
        (seedOf (seedOf B0 (srcPrefix n j)).B q).C) i (τ a))ᵀ * companion B0 *
      colMat (fun a i => ((seedOf B0 (srcPrefix n j)).C *
        (seedOf (seedOf B0 (srcPrefix n j)).B q).C) i (τ a)) = companionAt B' o) :
    ∃ z : Fin n → ℝ, IsPerronVec B' o sd.ρ z ∧ ∀ x, z x ≠ 0 ∧
      (z x < 0 ↔ 0 < ev (pF sd)
        (D.cls (D.liftP j ((ctOf C.complement (srcPrefix n j ++ q)).1 (τ (o.symm x)))))) := by
  set X := (seedOf B0 (srcPrefix n j)).C * (seedOf (seedOf B0 (srcPrefix n j)).B q).C
  set Lv := colMat fun a i => X i (τ a)
  have hU : IsUnitri (companionAt B' o) := companion_isUnitri _
  obtain ⟨zp, hzp, hP⟩ := perron_of_frame_plus hskew hup sd hgram 1
  set Dm := colMat fun a i => Dmat C j q i (τ a)
  have hDU : Dmᵀ * companion B0 * Lv = 1 := by
    have hLD := lemmaD_prefix C hskew hup j hj q
    ext a b
    rw [← bil_entry2]
    show bil (companion B0) (fun i => Dmat C j q i (τ a)) (fun i => X i (τ b)) = _
    rw [bil_entry2, hLD, one_apply, one_apply]
    simp only [τ.injective.eq_iff]
  have hza : ∀ a, zp a = -(sd.ρ * ev (pF sd)
      (D.cls (D.liftP j ((ctOf C.complement (srcPrefix n j ++ q)).1 (τ a))))) := by
    intro a
    rw [zFormula_plus hskew hup sd hU hgram hDU hzp a, colMat_mulVec_simple]
    have : (fun i => Dmat C j q i (τ a)) =
        -D.cls (D.liftP j ((ctOf C.complement (srcPrefix n j ++ q)).1 (τ a))) := by
      funext i; simp [Dmat]
    rw [this, ev_neg]; ring
  refine ⟨fun x => zp (o.symm x), hP, fun x => ?_⟩
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  obtain ⟨hne, -⟩ := pF_liftP hskew hup hconn hwild sd i0 j
    ((ctOf C.complement (srcPrefix n j ++ q)).2.fd (τ (o.symm x)))
    (fun hR => (perron_regular_ct C (axisFacts hskew hup hconn hwild sd) hskew hup _ _ hR).1)
  simp only [hza]
  refine ⟨fun h => hne (by nlinarith [h]), ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc; push Not at hc; nlinarith [mul_le_mul_of_nonneg_left hc hρ.le]
  · nlinarith [mul_pos hρ h]

/-- Shifting a generic `u` into the window `(u(P_last), ρ² u(P_last)]` by a power of `ρ²`. -/
lemma window_shift (hskew : IsSkew B0) (hup : UpperLabelled B0) (sd : SpectralData B0)
    {u₁ : ℝ} (hu₁ : 0 < u₁) (hgen : u₁ ∉ Set.range (D.uT sd)) (last : Fin n) :
    ∃ k : ℤ, D.uT sd (0, last) < sd.ρ ^ (-2 * k) * u₁ ∧
      sd.ρ ^ (-2 * k) * u₁ ≤ sd.ρ ^ 2 * D.uT sd (0, last) ∧
      ∀ x, D.uT sd x ≠ sd.ρ ^ (-2 * k) * u₁ := by
  have e : D.uT sd = tu sd := funext (D.uT_eq_tu hskew hup sd)
  rw [e] at hgen ⊢
  exact window_shift_cls hskew hup sd hu₁ hgen last

end DerivedModel

/-! ### Theorem `chain` -/

/-- `J` is an initial segment of `V_tr = {z⁺ z⁻ < 0}` for the order `r = |z⁺/z⁻|`, ties kept
together. -/
def IsInitSeg (zp zm : Fin n → ℝ) (J : Set (Fin n)) : Prop :=
  (∀ x ∈ J, zp x * zm x < 0) ∧
    ∀ x ∈ J, ∀ y, zp y * zm y < 0 → |zp y / zm y| ≤ |zp x / zm x| → y ∈ J

/-- The orientation of `o` is that of `o'` with the arrows between `J` and its complement
reversed (`O' ⊕ cut(J)`). -/
def CutOr (B' : Mat n) (o o' : Equiv.Perm (Fin n)) (J : Set (Fin n)) : Prop :=
  ∀ v w, B' v w ≠ 0 → ((opos o v < opos o w ↔ opos o' v < opos o' w) ↔ (v ∈ J ↔ w ∈ J))

/-- `G(o) ≠ ∅`: for some transport `L` and some `u > 0`, the signs of the axis functional `φ_u` on
the frame satisfy `StOk` up to a global sign (writeup Lemma `gset`, with `θ = 1/u`). -/
def GNon (B0 : Mat n) (sd : SpectralData B0) (B' : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∃ L : Mat n, IsTransport B0 (companionAt B' o) L ∧ ∃ u : ℝ, 0 < u ∧
    (∀ a, ev (phiU sd u) (L *ᵥ simple a) ≠ 0) ∧ ∃ g : ℤ, (g = 1 ∨ g = -1) ∧
      StOk (companionAt B' o) (fun a => g * if 0 < ev (phiU sd u) (L *ᵥ simple a) then 1 else -1)

lemma pos_mul_iff_sign {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ (a < 0 ↔ b < 0) := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · exact ⟨fun _ => ⟨fun _ => h2, fun _ => h1⟩, fun _ => mul_pos_of_neg_of_neg h1 h2⟩
  · refine ⟨fun h => absurd h (not_lt.2 (mul_neg_of_neg_of_pos h1 h2).le), fun h => ?_⟩
    exact absurd (h.1 h1) (not_lt.2 h2.le)
  · refine ⟨fun h => absurd h (not_lt.2 (mul_neg_of_pos_of_neg h1 h2).le), fun h => ?_⟩
    exact absurd (h.2 h2) (not_lt.2 h1.le)
  · exact ⟨fun _ => ⟨fun h => absurd h (not_lt.2 h1.le), fun h => absurd h (not_lt.2 h2.le)⟩,
      fun _ => mul_pos h1 h2⟩

namespace DerivedModel

variable {m : ℕ} {B0 : Mat (m + 1)} {D : DerivedModel B0}

/-- The frame of `c`-vectors of a seed rooted at `r_j`, in `K₀`, and its exchange matrix. -/
lemma prefix_exchange (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j ≤ m + 1)
    (q : List (Fin (m + 1))) :
    (seedOf B0 (srcPrefix (m + 1) j ++ q)).B =
      ((seedOf B0 (srcPrefix (m + 1) j)).C * (seedOf (seedOf B0 (srcPrefix (m + 1) j)).B q).C)ᵀ *
        B0 * ((seedOf B0 (srcPrefix (m + 1) j)).C *
          (seedOf (seedOf B0 (srcPrefix (m + 1) j)).B q).C) := by
  have hRskew : IsSkew (seedOf B0 (srcPrefix (m + 1) j)).B := by
    rw [seedOf_B]; exact mutateSeq_isSkew _ hskew
  have h1 : (seedOf B0 (srcPrefix (m + 1) j ++ q)).B = (seedOf (seedOf B0 (srcPrefix (m + 1) j)).B q).B := by
    rw [seedOf_B, seedOf_B, seedOf_B, mutateSeq_append]
  rw [h1, exchange_of_relabel hRskew (upper_rot hskew hup hj) q,
    exchange_eq_cT_mul_mul_c B0 hskew hup (srcPrefix (m + 1) j)]
  simp only [transpose_mul, Matrix.mul_assoc]

end DerivedModel

/-- **Theorem `chain`, (⊆)**, class level (no derived or cluster category; `u = tu`). Let `B⁰` be a
slope reference: the `u(P_b)` increase with `b` and lie in one window of ratio `ρ²`. For an order
`o ∈ Λ(B')` with `G(o) ≠ ∅`, the orientation of `o` is `O⁺ ⊕ cut(J)` for an initial segment `J` of
`(V_tr, r)`. Here `O⁺` is the class of an order `o⁺` whose `ρ`-Perron vector `z⁺` is positive, and
`V_tr`, `r` come from a normalized Perron pair at `o⁺` (`deep_ratio_cls`). -/
theorem chain_sub_cls {m : ℕ} {B0 : Mat (m + 1)} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hsort : ∀ a b : Fin (m + 1), a ≤ b → tu sd (0, a) ≤ tu sd (0, b))
    (hwin : ∀ a b : Fin (m + 1), tu sd (0, b) < sd.ρ ^ 2 * tu sd (0, a))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x)
    (hnorm : NormPV B' op zp zm) {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o)
    (hG : GNon B0 sd B' o) :
    ∃ J, IsInitSeg zp zm J ∧ CutOr B' o op J := by
  obtain ⟨L, hL, u, hu, hne, g, hg, hst⟩ := hG
  obtain ⟨Lp, hLp⟩ := isTransport_of_inLambda' hskew hup hks hop
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  set U := companionAt B' o
  have hU : IsUnitri U := companion_isUnitri _
  set w : Fin (m + 1) → Vec (m + 1) := fun a => L *ᵥ simple a
  -- a generic `u₁` with the same signs
  obtain ⟨u₁, hu₁, hu₁S, hsign₁⟩ := exists_generic_u (α := fun a => ev (qF sd) (w a))
    (β := fun a => ev (pF sd) (w a)) hu (fun a => by rw [← ev_phiU]; exact hne a)
    (Set.countable_range (tu sd))
  -- into the window
  obtain ⟨k, hk1, hk2, hk3⟩ := window_shift_cls hskew hup sd hu₁ hu₁S (Fin.last m)
  set u₂ := sd.ρ ^ (-2 * k) * u₁ with hu₂def
  have hu₂ : 0 < u₂ := by positivity
  have hgenb : ∀ b, u₂ ≠ sd.ρ ^ 2 * tu sd (0, b) := fun b h => by
    have := hk3 (1, b)
    rw [tu_eq hskew hup sd] at this
    exact this (by rw [h]; norm_num [zpow_two, sq])
  obtain ⟨j, hjn, hsec⟩ := window_index_cls hskew hup sd hsort hwin (fun b => Fin.le_last b) hk1
    hk2 hgenb
  -- the translated frame `V = g Φ^{-k} w`
  obtain ⟨hVroots, hVgram, hVcox⟩ := frame_zpow hskew hup hU hL.1 hL.2.1 (-k) hg
  set V : Fin (m + 1) → Vec (m + 1) :=
    fun a => g • (coxPow (companion_isUnitri B0) (-k) *ᵥ (L *ᵥ simple a)) with hV
  have hφV : ∀ a, ev (phiU sd u₂) (V a) = g * (sd.ρ ^ (-k) * ev (phiU sd u₁) (w a)) := by
    intro a
    rw [hV, ev_zsmul, hu₂def, phiU_coxPow hskew hup sd k u₁, mulVec_mulVec, coxPow_mul_coxPow',
      add_neg_cancel]
    simp [coxPow, w]
  have hφne : ∀ a, ev (phiU sd u₂) (V a) ≠ 0 := fun a => by
    rw [hφV]
    have := (hsign₁ a).2; rw [← ev_phiU] at this
    have hgne : (g : ℝ) ≠ 0 := by rcases hg with h | h <;> rw [h] <;> norm_num
    exact mul_ne_zero hgne (mul_ne_zero (zpow_pos hρ0 _).ne' this)
  have hch : ∀ a, (Nonneg ((frameP B0 j)⁻¹ *ᵥ V a) ↔ 0 < ev (phiU sd u₂) (V a)) := fun a =>
    prefix_sign_cls hskew hup hconn hwild sd hjn.le hu₂ hsec (hVroots a) (hφne a)
  have hst' : StOk U (fun a => if Nonneg ((frameP B0 j)⁻¹ *ᵥ V a) then 1 else -1) := by
    have heq : (fun a => if Nonneg ((frameP B0 j)⁻¹ *ᵥ V a) then (1 : ℤ) else -1) =
        fun a => g * if 0 < ev (phiU sd u) (L *ᵥ simple a) then 1 else -1 := by
      funext a
      have h1 := hsign₁ a
      rw [← ev_phiU, ← ev_phiU] at h1
      have hρk : 0 < sd.ρ ^ (-k) := zpow_pos hρ0 _
      simp only [hch a, hφV a]
      rcases hg with rfl | rfl
      · by_cases hp : 0 < ev (phiU sd u) (L *ᵥ simple a)
        · have : 0 < ev (phiU sd u₁) (w a) := h1.1.2 hp
          simp only [hp, if_true]; rw [if_pos (by push_cast; positivity)]; norm_num
        · have : ¬ 0 < ev (phiU sd u₁) (w a) := fun h => hp (h1.1.1 h)
          simp only [hp, if_false]
          rw [if_neg (by push_cast; intro h; exact this (by nlinarith))]; norm_num
      · by_cases hp : 0 < ev (phiU sd u) (L *ᵥ simple a)
        · have : 0 < ev (phiU sd u₁) (w a) := h1.1.2 hp
          simp only [hp, if_true]
          rw [if_neg (by push_cast; intro h; nlinarith [mul_pos hρk this])]; norm_num
        · have h2 : ev (phiU sd u₁) (w a) < 0 :=
            lt_of_le_of_ne (not_lt.1 fun h => hp (h1.1.1 h)) h1.2
          simp only [hp, if_false]
          rw [if_pos (by push_cast; nlinarith [mul_neg_of_pos_of_neg hρk h2])]; norm_num
    rw [heq]; exact hst
  -- the seed rooted at `r_j`
  obtain ⟨ks', ℓ, hℓ⟩ := seedframe_prefix hskew hup hjn.le hU V hVroots hVgram hVcox hst'
  set ρj := rotPerm (n := m + 1) j
  set R := (seedOf B0 (srcPrefix (m + 1) j)).B
  set Γ := (seedOf B0 (srcPrefix (m + 1) j)).C
  set q := ks'.map ρj
  have hks' : q.map ρj.symm = ks' := by simp [q, List.map_map]
  have hrel := seedOf_relabel ρj R q
  rw [hks'] at hrel
  set C'' := (seedOf R q).C
  set X := Γ * C''
  set τ := ℓ.trans ρj
  have hVX : ∀ a, V a = fun i => X i (τ a) := by
    intro a
    have h1 : V a = frameP B0 j *ᵥ (seedOf (rootQ B0 j) ks').cvec (ℓ a) := by
      rw [hℓ, mulVec_mulVec, mul_nonsing_inv _ (frameP_det hskew hup hjn.le), one_mulVec]
    rw [h1]
    funext i
    rw [show rootQ B0 j = relabel ρj R from rfl, hrel]
    simp only [Seed.cvec, relabel_apply, frameP, mulVec, dotProduct, colMat, of_apply]
    rw [show X i (τ a) = ∑ c, Γ i c * C'' c (ρj (ℓ a)) by simp [X, mul_apply, τ]]
    exact Equiv.sum_comp ρj (fun c => Γ i c * C'' c (ρj (ℓ a)))
  have hcolV : (colMat fun a i => X i (τ a)) = colMat V := by
    congr 1; funext a; exact (hVX a).symm
  have hgramX : (colMat fun a i => X i (τ a))ᵀ * companion B0 * colMat (fun a i => X i (τ a)) =
      companionAt B' o := by
    rw [hcolV]
    ext a b
    rw [transpose_colMat_mul_mul_apply]
    simp only [hV, bil_smul_smul]
    rw [bil_mulVec_mulVec, coxPow_preserves]
    have hgg : g * g = 1 := by rcases hg with h | h <;> rw [h] <;> norm_num
    have hLg : Lᵀ * companion B0 * L = companionAt B' o := hL.1
    rw [hgg, one_mul, ← hLg, ← col_eq_mulVec_simple L a, ← col_eq_mulVec_simple L b, bil_entry2]
  -- the Perron vector at `o` and the deep frame
  obtain ⟨z, hz, hzx⟩ := sign_at_prefix_cls hskew hup hconn hwild sd hjn.le q hgramX
  have hBlam : B' = relabel (o.symm.trans τ) (seedOf B0 (srcPrefix (m + 1) j ++ q)).B :=
    relabel_of_gram hskew hup (DerivedModel.prefix_exchange hskew hup hjn.le q) hB' hgramX
  obtain ⟨hVtr, K, hK, hr⟩ := deep_ratio_cls hskew hup hconn hwild sd i0 hB'
    (srcPrefix (m + 1) j ++ q) (o.symm.trans τ) hBlam hop hLp hzp hzm hpos hnorm
  have hT : TclassSep B0 := tclassSep hskew hup hconn hwild
  -- membership in `J`
  have hJ : ∀ x, z x < 0 ↔
      ∃ y, dvec B0 (srcPrefix (m + 1) j ++ q) (τ (o.symm x)) = tcls B0 y ∧ tu sd y < u₂ := by
    intro x
    rw [(hzx x).2]
    obtain ⟨-, hcase⟩ := pF_liftD (axisFacts hskew hup hconn hwild sd) hskew hup
      (pF_tclass_pos hskew hup sd) j
      (dvec_tcls_or_regClass hskew hup hT (srcPrefix (m + 1) j ++ q) (τ (o.symm x)))
    rcases hcase with ⟨y, hy, hiff⟩ | ⟨hR, hpos'⟩
    · rw [hiff]
      constructor
      · intro h; exact ⟨y, hy, (hsec y).2 h⟩
      · rintro ⟨y', hy', hu'⟩
        have := tcls_injective hskew hup hT (hy.symm.trans hy'); subst this
        exact (hsec y).1 hu'
    · constructor
      · intro h; linarith
      · rintro ⟨y', hy', -⟩; exact absurd (hy' ▸ hR) (tcls_not_regClass B0 _)
  refine ⟨{x | z x < 0}, ⟨fun x hx => ?_, fun x hx y hy hle => ?_⟩, fun v w hvw => ?_⟩
  · obtain ⟨y, hy, -⟩ := (hJ x).1 hx
    exact (hVtr x).2 ⟨y, hy⟩
  · obtain ⟨y₁, hy₁, hu₁'⟩ := (hJ x).1 hx
    obtain ⟨y₂, hy₂⟩ := (hVtr y).1 hy
    have h1 := hr x y₁ hy₁
    have h2 := hr y y₂ hy₂
    have : tu sd y₂ ≤ tu sd y₁ := by
      rw [h1, h2] at hle; exact le_of_mul_le_mul_left hle hK
    exact (hJ y).2 ⟨y₂, hy₂, lt_of_le_of_lt this hu₁'⟩
  · have hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w →
        wind B' o w = wind B' op w := fun ℓ w hw => by rw [ho ℓ w hw, hop ℓ w hw]
    have hlineP : ∀ y, IsPerronVec B' op sd.ρ y → ∃ c : ℝ, y = c • zp := fun y hy =>
      perron_line hskew hup sd hLp hy hzp
        (fun h => by have := hpos i0; rw [h] at this; simp at this)
    rw [perron_rule hB' hw hρ0 hz (fun x => (hzx x).1) hlineP hpos hvw]
    exact pos_mul_iff_sign (hzx v).1 (hzx w).1

namespace DerivedModel

variable {m : ℕ} {B0 : Mat (m + 1)} {D : DerivedModel B0}

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `chain`, (⊆)** (model version of `chain_sub_cls`). -/
theorem chain_sub (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hsort : ∀ a b : Fin (m + 1), a ≤ b → D.uT sd (0, a) ≤ D.uT sd (0, b))
    (hwin : ∀ a b : Fin (m + 1), D.uT sd (0, b) < sd.ρ ^ 2 * D.uT sd (0, a))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x) (hzm0 : zm ≠ 0)
    (hnorm : NormPV B' op zp zm) {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o)
    (hG : GNon B0 sd B' o) :
    ∃ J, IsInitSeg zp zm J ∧ CutOr B' o op J := by
  have e : D.uT sd = tu sd := funext (D.uT_eq_tu hskew hup sd)
  rw [e] at hsort hwin
  exact chain_sub_cls hskew hup hconn hwild sd i0 hsort hwin hB' hks hop hzp hzm hpos hnorm ho hG

end DerivedModel

/-- Separating two finite sets of positive reals by a point outside a countable set. -/
lemma exists_sep_generic (A B : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) {S : Set ℝ} (hS : S.Countable) :
    ∃ c, 0 < c ∧ c ∉ S ∧ (∀ a ∈ A, a < c) ∧ ∀ b ∈ B, c < b := by
  obtain ⟨lo, hi, hlo0, hlohi, hlo, hhi⟩ : ∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ (∀ a ∈ A, a ≤ lo) ∧
      ∀ b ∈ B, hi ≤ b := by
    by_cases hA' : A.Nonempty <;> by_cases hB' : B.Nonempty
    · exact ⟨A.max' hA', B.min' hB', (hA _ (A.max'_mem hA')).le,
        hAB _ (A.max'_mem hA') _ (B.min'_mem hB'), fun a ha => A.le_max' a ha,
        fun b hb => B.min'_le b hb⟩
    · exact ⟨A.max' hA', A.max' hA' + 1, (hA _ (A.max'_mem hA')).le, by linarith,
        fun a ha => A.le_max' a ha, fun b hb => absurd ⟨b, hb⟩ hB'⟩
    · exact ⟨0, B.min' hB', le_rfl, hB _ (B.min'_mem hB'), fun a ha => absurd ⟨a, ha⟩ hA',
        fun b hb => B.min'_le b hb⟩
    · exact ⟨0, 1, le_rfl, one_pos, fun a ha => absurd ⟨a, ha⟩ hA',
        fun b hb => absurd ⟨b, hb⟩ hB'⟩
  obtain ⟨c, hcS, hc⟩ := (hS.dense_compl ℝ).exists_between hlohi
  exact ⟨c, by linarith [hc.1], hcS, fun a ha => lt_of_le_of_lt (hlo a ha) hc.1,
    fun b hb => lt_of_lt_of_le hc.2 (hhi b hb)⟩

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-- **Shifting a seed by source rounds**, forwards (`a` rounds) and backwards (`b` rounds): the
cluster-tilting object is `τ_C^{a-b}` of the original one, labelwise. -/
lemma shift_ctOf (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (a b : ℕ) (ks : List (Fin n)) (c : Fin n) :
    ((∀ y, (ctOf C.complement ks).1 c = D.cT y →
        (ctOf C.complement (srcRep n a ++ (srcRep n b).reverse ++ ks)).1 c =
          D.cT (y.1 + a - b, y.2)) ∧
      (D.IsRegular ((ctOf C.complement ks).1 c) →
        D.IsRegular ((ctOf C.complement (srcRep n a ++ (srcRep n b).reverse ++ ks)).1 c))) := by
  set T1 := ctOf C.complement ((srcRep n b).reverse ++ ks)
  have hback : (D.tauC)^[b] (T1.1 c) = (ctOf C.complement ks).1 c :=
    iter_ctOf_reroot C hskew hup b ks c
  have hfwd : (ctOf C.complement (srcRep n a ++ (srcRep n b).reverse ++ ks)).1 c =
      (D.tauC)^[a] (T1.1 c) := by
    rw [List.append_assoc, ctOf_srcRep_append C hskew hup, iter_tauCT_val]
  rw [hfwd]
  rcases fd_cases (T1.2.fd c) with ⟨y1, hy1⟩ | hreg
  · rw [hy1, tauC_iter_cT] at hback ⊢
    refine ⟨fun y hy => ?_, fun hR => absurd (hback ▸ hR) (cT_ne_regular _)⟩
    have := cT_injective (hback.trans hy)
    congr 1
    have h1 := congrArg Prod.fst this; have h2 := congrArg Prod.snd this
    simp only at h1 h2
    exact Prod.ext (by simp only; omega) h2
  · refine ⟨fun y hy => ?_, fun _ => (tauC_iter_regular C a hreg).1⟩
    exfalso
    have := (tauC_iter_regular C b hreg).1
    rw [hback, hy] at this
    exact cT_ne_regular _ this

end DerivedModel

/-- The columns of the frame of a seed rooted at `r_j`, in `K₀`. -/
lemma frameP_cvec {B0 : Mat n} (q : List (Fin n)) (j : ℕ) (c : Fin n) :
    frameP B0 j *ᵥ (seedOf (rootQ B0 j) (q.map (rotPerm j).symm)).cvec c =
      fun i => ((seedOf B0 (srcPrefix n j)).C * (seedOf (seedOf B0 (srcPrefix n j)).B q).C) i
        (rotPerm j c) := by
  funext i
  rw [show rootQ B0 j = relabel (rotPerm j) (seedOf B0 (srcPrefix n j)).B from rfl,
    seedOf_relabel]
  simp only [Seed.cvec, relabel_apply, frameP, mulVec, dotProduct, colMat, of_apply, mul_apply]
  exact Equiv.sum_comp (rotPerm j) (fun c' => (seedOf B0 (srcPrefix n j)).C i c' *
    (seedOf (seedOf B0 (srcPrefix n j)).B q).C c' (rotPerm j c))

/-- **Theorem `chain`, (⊇)**, class level (no derived or cluster category; `u = tu`). Every initial
segment `J` of `(V_tr, r)` is realized: some order `o ∈ Λ(B')` with `G(o) ≠ ∅` has orientation
`O⁺ ⊕ cut(J)`. -/
theorem chain_sup_cls {m : ℕ} {B0 : Mat (m + 1)} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hsort : ∀ a b : Fin (m + 1), a ≤ b → tu sd (0, a) ≤ tu sd (0, b))
    (hwin : ∀ a b : Fin (m + 1), tu sd (0, b) < sd.ρ ^ 2 * tu sd (0, a))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x)
    (hnorm : NormPV B' op zp zm) {J : Set (Fin (m + 1))} (hJ : IsInitSeg zp zm J) :
    ∃ o, InLambda B' o ∧ GNon B0 sd B' o ∧ CutOr B' o op J := by
  classical
  obtain ⟨Lp, hLp⟩ := isTransport_of_inLambda' hskew hup hks hop
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  have hT : TclassSep B0 := tclassSep hskew hup hconn hwild
  set lam₀ := π.symm
  have hBlam₀ : B' = relabel lam₀ (seedOf B0 ks).B := by
    rw [seedOf_B, hks, relabel_relabel]; simp [lam₀]; rfl
  obtain ⟨hVtr, K, hK, hr⟩ := deep_ratio_cls hskew hup hconn hwild sd i0 hB' ks lam₀ hBlam₀ hop
    hLp hzp hzm hpos hnorm
  have hidx : ∀ x, zp x * zm x < 0 → ∃ y, dvec B0 ks (lam₀ x) = tcls B0 y := fun x hx =>
    (hVtr x).1 hx
  choose! yx hyx using hidx
  -- a generic threshold `c` separating `J` from the rest of `V_tr`
  set Vs := Finset.univ.filter (fun x => zp x * zm x < 0)
  set A := (Vs.filter (· ∈ J)).image (fun x => tu sd (yx x))
  set Bs := (Vs.filter (· ∉ J)).image (fun x => tu sd (yx x))
  have hAB : ∀ a ∈ A, ∀ b ∈ Bs, a < b := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hb
    simp only [Vs, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    by_contra hle; push Not at hle
    apply hx'.2
    refine hJ.2 x hx.2 x' hx'.1 ?_
    rw [hr x' _ (hyx x' hx'.1), hr x _ (hyx x hx.1)]
    exact mul_le_mul_of_nonneg_left hle hK.le
  obtain ⟨c, hc, hcS, hcA, hcB⟩ := exists_sep_generic A Bs
    (fun a ha => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha; exact tu_pos hskew hup sd _)
    (fun b hb => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hb; exact tu_pos hskew hup sd _)
    hAB (Set.countable_range (tu sd))
  have hJc : ∀ x, x ∈ J ↔ ∃ y, dvec B0 ks (lam₀ x) = tcls B0 y ∧ tu sd y < c := by
    intro x
    constructor
    · intro hx
      have hxV := hJ.1 x hx
      exact ⟨yx x, hyx x hxV, hcA _ (Finset.mem_image.2 ⟨x, by simp [Vs, hxV, hx], rfl⟩)⟩
    · rintro ⟨y, hy, hyc⟩
      by_contra hxJ
      have hxV : zp x * zm x < 0 := (hVtr x).2 ⟨y, hy⟩
      have hye : yx x = y := tcls_injective hskew hup hT ((hyx x hxV).symm.trans hy)
      have := hcB _ (Finset.mem_image.2 ⟨x, by simp [Vs, hxV, hxJ], rfl⟩)
      rw [hye] at this; linarith
  -- the window
  obtain ⟨k, hk1, hk2, hk3⟩ := window_shift_cls hskew hup sd hc hcS (Fin.last m)
  set u₂ := sd.ρ ^ (-2 * k) * c with hu₂def
  have hu₂ : 0 < u₂ := by positivity
  have hgenb : ∀ b, u₂ ≠ sd.ρ ^ 2 * tu sd (0, b) := fun b h => by
    have := hk3 (1, b)
    rw [tu_eq hskew hup sd] at this
    exact this (by rw [h]; norm_num [zpow_two, sq])
  obtain ⟨j, hjn, hsec⟩ := window_index_cls hskew hup sd hsort hwin (fun b => Fin.le_last b) hk1
    hk2 hgenb
  -- the shifted seed
  set a := (-k).toNat
  set b := k.toNat
  have hab : (a : ℤ) - b = -k := by simp only [a, b]; omega
  set pT := srcRep' (m + 1) a ++ (srcRep' (m + 1) b).reverse ++ ks
  have hBT : (seedOf B0 pT).B = (seedOf B0 ks).B := by
    simp only [pT, seedOf_B, mutateSeq_append, mutateSeq_srcRep' hskew hup]
    congr 1
    have := mutateSeq_reverse (srcRep' (m + 1) b) B0
    rwa [mutateSeq_srcRep' hskew hup] at this
  -- the root `r_j`
  set ρj := rotPerm (n := m + 1) j
  set R := (seedOf B0 (srcPrefix (m + 1) j)).B
  set q := (srcPrefix (m + 1) j).reverse ++ pT
  have hqd : dvec B0 (srcPrefix (m + 1) j ++ q) = dvec B0 pT := by
    rw [show srcPrefix (m + 1) j ++ q = srcPrefix (m + 1) j ++ (srcPrefix (m + 1) j).reverse ++ pT
      by simp only [q, List.append_assoc]]
    exact dvec_eq_of_seedOf_eq hskew hup (seedOf_append_reverse_append B0 _ pT)
  have hqB : (seedOf R q).B = relabel π B' := by
    have h1 : (seedOf R q).B = mutateSeq pT B0 := by
      simp only [R, q, seedOf_B, mutateSeq_append, mutateSeq_reverse]
    rw [h1, ← seedOf_B, hBT, seedOf_B, hks]
  set ks' := q.map ρj.symm
  obtain ⟨σ, hgram0, hst0, hgen0, -, hroot0⟩ := seedOrder (rootQ_skew hskew hup hjn.le)
    (rootQ_upper hskew hup hjn.le) ks'
  set L := frameP B0 j * colMat fun a => (seedOf (rootQ B0 j) ks').cvec (σ a)
  have hL := frame_of_seed_prefix hskew hup hjn.le ks' hgram0 hgen0 hroot0
  set o := σ.trans (ρj.trans π)
  have hBR : (seedOf (rootQ B0 j) ks').B = relabel (ρj.trans π) B' := by
    rw [show rootQ B0 j = relabel ρj R from rfl, seedOf_relabel]
    simp only
    rw [hqB, relabel_relabel]
  have hUo : companionAt (seedOf (rootQ B0 j) ks').B σ = companionAt B' o := by
    rw [hBR]; simp only [companionAt, relabel_relabel]; rfl
  rw [hUo] at hL
  have ho : InLambda B' o := by
    have h := thmP (rootQ_skew hskew hup hjn.le) (rootQ_upper hskew hup hjn.le) ks' hgram0
    rw [hBR] at h
    exact h.of_relabel
  -- `G(o) ≠ ∅`
  have hLe : ∀ a, L *ᵥ simple a = frameP B0 j *ᵥ (seedOf (rootQ B0 j) ks').cvec (σ a) :=
    fun a => by rw [← mulVec_mulVec, colMat_mulVec_simple]
  have hPinv : ∀ a, (frameP B0 j)⁻¹ *ᵥ (L *ᵥ simple a) = (seedOf (rootQ B0 j) ks').cvec (σ a) :=
    fun a => by
      rw [hLe, mulVec_mulVec, nonsing_inv_mul _ (frameP_det hskew hup hjn.le), one_mulVec]
  have hgen2 : Generic B0 (phiU sd u₂) := phiU_generic' hskew hup hconn hwild sd hu₂
    (fun x => hk3 x)
  have hsgn : ∀ a, (Nonneg ((seedOf (rootQ B0 j) ks').cvec (σ a)) ↔
      0 < ev (phiU sd u₂) (L *ᵥ simple a)) := fun a => by
    rw [← hPinv]
    exact prefix_sign_cls hskew hup hconn hwild sd hjn.le hu₂ hsec (hL.2.1 a) (hgen2 _ (hL.2.1 a))
  have hGNon : GNon B0 sd B' o := by
    refine ⟨L, hL, u₂, hu₂, fun a => hgen2 _ (hL.2.1 a), 1, Or.inl rfl, ?_⟩
    rw [← hUo]
    intro a b hab
    have := hst0 a b hab
    simp only [one_mul, ← hsgn]
    exact this
  -- the sign pattern at `o`
  set τ := σ.trans ρj
  have hcol : (colMat fun a i => ((seedOf B0 (srcPrefix (m + 1) j)).C *
      (seedOf (seedOf B0 (srcPrefix (m + 1) j)).B q).C) i (τ a)) = L := by
    ext i a
    have h1 := congrFun (frameP_cvec (B0 := B0) q j (σ a)) i
    have h2 : L i a = (L *ᵥ simple a) i := by rw [← col_eq_mulVec_simple]
    rw [h2, hLe a, h1]
    rfl
  have hgramX : (colMat fun a i => ((seedOf B0 (srcPrefix (m + 1) j)).C *
      (seedOf (seedOf B0 (srcPrefix (m + 1) j)).B q).C) i (τ a))ᵀ * companion B0 *
      colMat (fun a i => ((seedOf B0 (srcPrefix (m + 1) j)).C *
        (seedOf (seedOf B0 (srcPrefix (m + 1) j)).B q).C) i (τ a)) = companionAt B' o := by
    rw [hcol]; exact hL.1
  obtain ⟨z, hz, hzx⟩ := sign_at_prefix_cls hskew hup hconn hwild sd hjn.le q hgramX
  have hτo : ∀ x, τ (o.symm x) = lam₀ x := fun x => by simp [τ, o, lam₀]
  have hzJ : ∀ x, z x < 0 ↔ x ∈ J := by
    intro x
    rw [(hzx x).2, hτo, hqd, hJc]
    obtain ⟨hsh1, hsh2⟩ := dvec_shift hskew hup hT a b ks (lam₀ x)
    obtain ⟨-, hcase⟩ := pF_liftD (axisFacts hskew hup hconn hwild sd) hskew hup
      (pF_tclass_pos hskew hup sd) j (dvec_tcls_or_regClass hskew hup hT pT (lam₀ x))
    rcases hcase with ⟨y', hy', hiff⟩ | ⟨hR, hpos'⟩
    · rw [hiff, ← hsec]
      rcases dvec_tcls_or_regClass hskew hup hT ks (lam₀ x) with ⟨y, hy⟩ | hR0
      · have hTy := hsh1 y hy
        have hyy : y' = (y.1 + a - b, y.2) := tcls_injective hskew hup hT (hy'.symm.trans hTy)
        rw [hyy]
        have hu := tu_shift hskew hup sd y ((a : ℤ) - b)
        simp only [show y.1 + ((a : ℤ) - b) = y.1 + a - b by ring] at hu
        rw [hu, hab]
        constructor
        · intro h; refine ⟨y, hy, ?_⟩
          have hpos' : 0 < sd.ρ ^ (2 * -k) := zpow_pos hρ0 _
          rw [hu₂def, show 2 * -k = -2 * k by ring] at *
          exact lt_of_mul_lt_mul_left h (zpow_pos hρ0 _).le
        · rintro ⟨y'', hy'', hc''⟩
          have := tcls_injective hskew hup hT (hy.symm.trans hy''); subst this
          rw [hu₂def, show 2 * -k = -2 * k by ring]
          exact mul_lt_mul_of_pos_left hc'' (zpow_pos hρ0 _)
      · exfalso; exact tcls_not_regClass B0 _ (hy' ▸ hsh2 hR0)
    · constructor
      · intro h; linarith
      · rintro ⟨y, hy, -⟩; exact absurd (hsh1 y hy ▸ hR) (tcls_not_regClass B0 _)
  refine ⟨o, ho, hGNon, fun v w hvw => ?_⟩
  have hw : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B' w →
      wind B' o w = wind B' op w := fun ℓ w hw => by rw [ho ℓ w hw, hop ℓ w hw]
  have hlineP : ∀ y, IsPerronVec B' op sd.ρ y → ∃ c : ℝ, y = c • zp := fun y hy =>
    perron_line hskew hup sd hLp hy hzp (fun h => by have := hpos i0; rw [h] at this; simp at this)
  rw [perron_rule hB' hw hρ0 hz (fun x => (hzx x).1) hlineP hpos hvw,
    pos_mul_iff_sign (hzx v).1 (hzx w).1, hzJ v, hzJ w]

/-- **Theorem `chain`, `O⁻`**, class level: the class passing the `λ₋` test is `O⁺ ⊕ cut(V_tr)`. -/
theorem chain_minus_cls {m : ℕ} {B0 : Mat (m + 1)} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hpos : ∀ x, 0 < zp x)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hzm0 : zm ≠ 0) :
    ∃ (om : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' om ∧
      IsTransport B0 (companionAt B' om) L ∧ (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' om) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) ∧
      CutOr B' om op {x | zp x * zm x < 0} := by
  obtain ⟨hnz, om, L, hΛ, hL, hne, hst, hrule⟩ :=
    perronNO_minus_cls hskew hup hconn hwild sd i0 hB' hks hop hzm hzm0
  refine ⟨om, L, hΛ, hL, hne, hst, fun v w hvw => ?_⟩
  have hiff : ∀ x, zm x < 0 ↔ x ∈ {x | zp x * zm x < 0} := fun x => by
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h; exact mul_neg_of_pos_of_neg (hpos x) h
    · intro h; by_contra hc; push Not at hc; nlinarith [mul_nonneg (hpos x).le hc]
  have h := hrule v w hvw
  rw [← hiff v, ← hiff w, ← pos_mul_iff_sign (hnz v) (hnz w), ← h]
  exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩

namespace DerivedModel

variable {m : ℕ} {B0 : Mat (m + 1)} {D : DerivedModel B0}

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `chain`, (⊇)** (model version of `chain_sup_cls`). -/
theorem chain_sup (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    (hsort : ∀ a b : Fin (m + 1), a ≤ b → D.uT sd (0, a) ≤ D.uT sd (0, b))
    (hwin : ∀ a b : Fin (m + 1), D.uT sd (0, b) < sd.ρ ^ 2 * D.uT sd (0, a))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hzp : IsPerronVec B' op sd.ρ zp)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hpos : ∀ x, 0 < zp x) (hzm0 : zm ≠ 0)
    (hnorm : NormPV B' op zp zm) {J : Set (Fin (m + 1))} (hJ : IsInitSeg zp zm J) :
    ∃ o, InLambda B' o ∧ GNon B0 sd B' o ∧ CutOr B' o op J := by
  have e : D.uT sd = tu sd := funext (D.uT_eq_tu hskew hup sd)
  rw [e] at hsort hwin
  exact chain_sup_cls hskew hup hconn hwild sd i0 hsort hwin hB' hks hop hzp hzm hpos hnorm hJ

-- `C` is not used any more; the statement is kept for its users.
set_option linter.unusedVariables false in
/-- **Theorem `chain`, `O⁻`** (model version of `chain_minus_cls`). -/
theorem chain_minus (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) (i0 : Fin (m + 1))
    {B' : Mat (m + 1)} (hB' : IsSkew B') {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B0 = relabel π B') {op : Equiv.Perm (Fin (m + 1))} (hop : InLambda B' op)
    {zp zm : Fin (m + 1) → ℝ} (hpos : ∀ x, 0 < zp x)
    (hzm : IsPerronVec B' op sd.ρ⁻¹ zm) (hzm0 : zm ≠ 0) :
    ∃ (om : Equiv.Perm (Fin (m + 1))) (L : Mat (m + 1)), InLambda B' om ∧
      IsTransport B0 (companionAt B' om) L ∧ (∀ a, ev (qF sd) (L *ᵥ simple a) ≠ 0) ∧
      StOk (companionAt B' om) (fun a => if 0 < ev (qF sd) (L *ᵥ simple a) then 1 else -1) ∧
      CutOr B' om op {x | zp x * zm x < 0} :=
  chain_minus_cls hskew hup hconn hwild sd i0 hB' hks hop hpos hzm hzm0

end DerivedModel

/-- Initial segments are nested. -/
lemma IsInitSeg.total {zp zm : Fin n → ℝ} {J J' : Set (Fin n)} (hJ : IsInitSeg zp zm J)
    (hJ' : IsInitSeg zp zm J') : J ⊆ J' ∨ J' ⊆ J := by
  by_contra h
  push Not at h
  obtain ⟨x, hxJ, hxJ'⟩ := Set.not_subset.1 h.1
  obtain ⟨y, hyJ', hyJ⟩ := Set.not_subset.1 h.2
  rcases le_total |zp y / zm y| |zp x / zm x| with hle | hle
  · exact hyJ (hJ.2 x hxJ y (hJ'.1 y hyJ') hle)
  · exact hxJ' (hJ'.2 y hyJ' x (hJ.1 x hxJ) hle)

open Classical in
/-- **Theorem `chain`, the count**: there are at most `n + 1` initial segments, hence at most
`n + 1` classes with `G ≠ ∅`. -/
theorem initSeg_card_le (zp zm : Fin n → ℝ) :
    (Finset.univ.filter fun J : Finset (Fin n) => IsInitSeg zp zm (J : Set (Fin n))).card ≤
      n + 1 := by
  set F := Finset.univ.filter fun J : Finset (Fin n) => IsInitSeg zp zm (J : Set (Fin n))
  have hinj : Set.InjOn Finset.card (F : Set (Finset (Fin n))) := by
    intro J hJ J' hJ' hc
    simp only [F, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hJ hJ'
    rcases hJ.total hJ' with h | h
    · exact Finset.eq_of_subset_of_card_le (by exact_mod_cast h) hc.symm.le
    · exact (Finset.eq_of_subset_of_card_le (by exact_mod_cast h) hc.le).symm
  have hmaps : Set.MapsTo Finset.card (F : Set (Finset (Fin n))) (Finset.range (n + 1) : Set ℕ) :=
    fun J _ => by
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Finset.card_le_univ J; simp at this; omega
  have := Finset.card_le_card_of_injOn Finset.card hmaps hinj
  simpa using this

end QuiverMutation
