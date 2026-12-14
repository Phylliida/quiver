import QuiverMutation.DyadicDecide.RootCert
import QuiverMutation.PsiLink
import QuiverMutation.CapsClosed

/-!
# `ExactOrder` at an order carrying a frame of a connected wild acyclic quiver (DYAD2)

Setting: `B₀` skew, upper labelled, connected, wild with spectral data `sd`, and `Lᵀ (companion B₀) L = U` with `U`
upper unitriangular (an order "transported" from the seed). Then the oracle is exact at `ρ = sd.ρ`
(`sgnR_eq`), the root certificate passes (`rootCert_pos`), `ρ` is a simple root (`deriv_ne`), and Python's rows
`λ₊`, `λ₋` exist (`firstRow_lp`, `firstRow_lm`).
-/

namespace QuiverMutation.Dyadic

open Matrix Polynomial

variable {n : ℕ}

section Pos

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
  (sd : SpectralData B0) {L U : Mat n} (hgram : Lᵀ * companion B0 * L = U) (hU : IsUnitri U)

include hskew hup hgram hU in
lemma coxP : coxeter B0 * L = L * phiU U := E2E.A.cox_of_gram hskew hup hU hgram

include hskew hup hgram hU in
lemma charpoly_phiU : (toReal (phiU U)).charpoly = coxPoly ℝ B0 := by
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B0) hU hgram
  have hcp : (coxeter B0).charpoly = (phiU U).charpoly := charpoly_eq_of_conj hdetL (coxP hskew hup hgram hU)
  rw [← charpoly_toReal_coxeter, show toReal (coxeter B0) = (coxeter B0).map (Int.castRingHom ℝ) from rfl,
    show toReal (phiU U) = (phiU U).map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, Matrix.charpoly_map,
    hcp]

include hskew hup hgram hU in
/-- The oracle is exact at `ρ`. -/
lemma sgnR_eq (G : List ℤ) : sgnR U G = SignType.sign (LP.eval sd.ρ G) :=
  Sel.sgnAt_spec sd hgram hU (coxP hskew hup hgram hU) G

include hskew hup hgram hU in
lemma realPoly_charL : Exact.realPoly (charL U) = coxPoly ℝ B0 := by
  rw [charL, realPoly_berk, charpoly_phiU hskew hup hgram hU]

include hskew hup hgram hU in
/-- `ρ` is a simple root of `charpoly Φ`. -/
lemma deriv_ne : (Exact.realPoly (charL U)).derivative.eval sd.ρ ≠ 0 := by
  rw [realPoly_charL hskew hup hgram hU]
  exact eval_derivative_ne_zero_of_simple sd.simple

include hskew hup hgram hU sd in
/-- **The root certificate passes.** -/
lemma rootCert_pos : rootCert U = true := by
  obtain ⟨hmon, hdeg, hroot, hdom, ⟨v, hv0, hv⟩, hS1, hc, hρS⟩ :=
    seed_oracle_inputs sd hgram hU (coxP hskew hup hgram hU) (q := 1) one_pos (t := sd.ρ) (pow_one _)
  exact rootCert_complete hmon hdeg hroot hdom hv0 hv hS1 hc hρS sd.one_lt (deriv_ne hskew hup sd hgram hU)

/-- Python's `nonzero_row`: `firstRow` returns a row with an entry of nonzero sign, and finds one if one exists. -/
lemma firstRow_spec (U : Mat n) (P : Fin n → Fin n → List ℤ) :
    (∀ r, firstRow U P = some r → ∃ a, sgnR U (P r a) ≠ 0) ∧
      ((∃ r a, sgnR U (P r a) ≠ 0) → ∃ r, firstRow U P = some r) := by
  constructor
  · intro r hr
    have := List.find?_some hr
    simp only [List.any_eq_true, bne_iff_ne, ne_eq] at this
    obtain ⟨a, -, ha⟩ := this
    exact ⟨a, ha⟩
  · rintro ⟨r, a, ha⟩
    cases h : firstRow U P with
    | some r' => exact ⟨r', rfl⟩
    | none =>
      exfalso
      rw [firstRow, List.find?_eq_none] at h
      have := h r (List.mem_finRange r)
      simp only [List.any_eq_true, bne_iff_ne, ne_eq, not_exists, not_and, not_not] at this
      exact ha (this a (List.mem_finRange a))

lemma lp_eval (r k : Fin n) :
    LP.eval sd.ρ (lpPoly U r k) = adjugate (scalar (Fin n) sd.ρ - toReal (phiU U)) r k :=
  Sel.eval_adjEntry _ _ _ _

lemma lm_eval (r k : Fin n) :
    LP.eval sd.ρ (lmPoly U r k) =
      sd.ρ ^ ((LinAlg.adjC n (phiU U)).val.length - 1) * adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (phiU U)) r k :=
  E2E.A.eval_adjEntryM _ (by linarith [sd.one_lt]) _ _

include hskew hup hconn hwild hgram hU in
/-- `λ₊` exists: a row of `adj(ρI − Φ)` with a nonzero entry. -/
lemma firstRow_lp : ∃ r, firstRow U (lpPoly U) = some r ∧
    ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (phiU U)) r a ≠ 0 := by
  obtain ⟨⟨r0, a0, h0⟩, -⟩ := exists_nonzero_rows hskew hup hconn hwild sd hgram hU (coxP hskew hup hgram hU)
  obtain ⟨r, hr⟩ := (firstRow_spec U (lpPoly U)).2 ⟨r0, a0, by
    rw [sgnR_eq hskew hup sd hgram hU, lp_eval sd]; exact sign_ne_zero.2 h0⟩
  obtain ⟨a, ha⟩ := (firstRow_spec U (lpPoly U)).1 r hr
  rw [sgnR_eq hskew hup sd hgram hU, lp_eval sd] at ha
  exact ⟨r, hr, a, sign_ne_zero.1 ha⟩

include hskew hup hconn hwild hgram hU in
/-- `λ₋` exists: a row of `adj(ρ⁻¹I − Φ)` with a nonzero entry. -/
lemma firstRow_lm : ∃ r, firstRow U (lmPoly U) = some r ∧
    ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (phiU U)) r a ≠ 0 := by
  have hρ : sd.ρ ^ ((LinAlg.adjC n (phiU U)).val.length - 1) ≠ 0 := pow_ne_zero _ (by linarith [sd.one_lt])
  obtain ⟨-, ⟨r0, a0, h0⟩⟩ := exists_nonzero_rows hskew hup hconn hwild sd hgram hU (coxP hskew hup hgram hU)
  obtain ⟨r, hr⟩ := (firstRow_spec U (lmPoly U)).2 ⟨r0, a0, by
    rw [sgnR_eq hskew hup sd hgram hU, lm_eval sd]
    exact sign_ne_zero.2 (mul_ne_zero hρ h0)⟩
  obtain ⟨a, ha⟩ := (firstRow_spec U (lmPoly U)).1 r hr
  rw [sgnR_eq hskew hup sd hgram hU, lm_eval sd] at ha
  exact ⟨r, hr, a, fun h => sign_ne_zero.1 ha (by rw [h, mul_zero])⟩

end Pos

/-! ### The relative-sign form `q = (λ₊ + λ₋) U⁻¹ (λ₊ + λ₋)ᵀ` -/

lemma lp_eval_add (x : ℝ) (l m : List ℤ) : LP.eval x (LP.add l m) = LP.eval x l + LP.eval x m := by
  rw [LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_add, map_add]

lemma lp_eval_scale (x : ℝ) (c : ℤ) (l : List ℤ) : LP.eval x (LP.scale c l) = (c : ℝ) * LP.eval x l := by
  rw [LP.eval_eq, LP.eval_eq, LP.toPoly_scale, map_mul, aeval_C]; rfl

lemma lp_eval_mul (x : ℝ) (l m : List ℤ) : LP.eval x (LP.mul l m) = LP.eval x l * LP.eval x m := by
  rw [LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_mul, map_mul]

lemma lp_eval_foldr (x : ℝ) (F : Fin n → List ℤ) (l : List (Fin n)) :
    LP.eval x (l.foldr (fun j acc => LP.add (F j) acc) []) = (l.map fun j => LP.eval x (F j)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, lp_eval_add, ih, List.map_cons, List.sum_cons]

lemma lp_eval_sumF (x : ℝ) (F : Fin n → List ℤ) : LP.eval x (sumF F) = ∑ j, LP.eval x (F j) := by
  rw [sumF, lp_eval_foldr, Fin.sum_univ_def]

/-- The bilinear form `β(x, y) = Σ Ui_jk x_j y_k`. -/
noncomputable def bqR (Ui : Mat n) (x y : Fin n → ℝ) : ℝ := ∑ j, ∑ k, (Ui j k : ℝ) * (x j * y k)

lemma eval_qPoly (x : ℝ) (Ui : Mat n) (ph : Fin n → List ℤ) :
    LP.eval x (qPoly Ui ph) = bqR Ui (fun j => LP.eval x (ph j)) (fun j => LP.eval x (ph j)) := by
  rw [qPoly, lp_eval_sumF]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lp_eval_sumF]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lp_eval_scale, lp_eval_mul]

lemma bqR_eq (Ui : Mat n) (x y : Fin n → ℝ) : bqR Ui x y = x ⬝ᵥ (toReal Ui *ᵥ y) := by
  simp only [bqR, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [toReal]; ring

lemma bqR_add_add (Ui : Mat n) (x y : Fin n → ℝ) :
    bqR Ui (x + y) (x + y) = bqR Ui x x + bqR Ui y y + (bqR Ui x y + bqR Ui y x) := by
  simp only [bqR_eq, mulVec_add, add_dotProduct, dotProduct_add]; ring

lemma bqR_smul (Ui : Mat n) (a c : ℝ) (x y : Fin n → ℝ) : bqR Ui (a • x) (c • y) = a * c * bqR Ui x y := by
  simp only [bqR_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring

lemma ev_col (φ : Fin n → ℝ) (L : Mat n) (k : Fin n) : ev φ (L *ᵥ simple k) = (φ ᵥ* toReal L) k := by
  simp only [ev, vecMul, dotProduct, mulVec, simple, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, toReal]
  simp

section PosQ

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
  (sd : SpectralData B0) {L U : Mat n} (hgram : Lᵀ * companion B0 * L = U) (hU : IsUnitri U)

include hgram hU in
/-- `L U⁻¹ Lᵀ = A⁻¹` for `A = companion B₀`. -/
lemma L_Ui_Lt {Ui : Mat n} (hUi : Ui * U = 1) :
    toReal L * toReal Ui * (toReal L)ᵀ = (toReal (companion B0))⁻¹ := by
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B0) hU hgram
  have hLr : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) L).symm]
    exact (Int.isUnit_iff.1 hdetL).elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
  have hgr : (toReal L)ᵀ * toReal (companion B0) * toReal L = toReal U := by
    rw [← hgram, toReal_mul, toReal_mul, show toReal Lᵀ = (toReal L)ᵀ from (Matrix.transpose_map).symm]
  have hUir : toReal Ui * toReal U = 1 := by rw [← toReal_mul, hUi]; ext i j; simp [toReal, Matrix.one_apply]
  have hLL : toReal L * (toReal L)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hLr
  have hLA : (toReal L)ᵀ * toReal (companion B0) = toReal U * (toReal L)⁻¹ := by
    rw [← hgr, Matrix.mul_assoc _ (toReal L), hLL, Matrix.mul_one]
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc toReal L * toReal Ui * (toReal L)ᵀ * toReal (companion B0)
      = toReal L * (toReal Ui * toReal U) * (toReal L)⁻¹ := by
        rw [Matrix.mul_assoc (toReal L * toReal Ui), hLA]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUir, Matrix.mul_one, hLL]

omit hgram hU in
include hskew hup in
lemma ellP_ym_zero : ellP sd ⬝ᵥ sd.ym = 0 := by
  have h := chiR_mulVec_coxeter hskew hup sd.ym sd.ym
  rw [sd.ym_eig] at h
  simp only [chiR, mulVec_smul, dotProduct_smul, smul_eq_mul] at h
  rw [ellP_dot, chiR]
  have hρ : 0 < sd.ρ⁻¹ := inv_pos.2 (by linarith [sd.one_lt])
  nlinarith

omit hgram hU in
include hskew hup in
lemma ellM_yp_zero : ellM sd ⬝ᵥ sd.yp = 0 := by
  have h := chiR_mulVec_coxeter hskew hup sd.yp sd.yp
  rw [sd.yp_eig] at h
  simp only [chiR, mulVec_smul, dotProduct_smul, smul_eq_mul] at h
  rw [ellM_dot, chiR]
  have hρ : 0 < sd.ρ := by linarith [sd.one_lt]
  nlinarith

lemma dot_inv_vecMul {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) (w z : Fin n → ℝ) :
    (w ᵥ* A) ⬝ᵥ (A⁻¹ *ᵥ (z ᵥ* A)) = (z ᵥ* A) ⬝ᵥ w := by
  rw [← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec, dotProduct_comm]

include hskew hup hconn hwild hgram hU in
/-- **The relative-sign form does not vanish at a transported order**: `q(ρ) = a_p c (1 − ρ) ℓ⁺(y⁺) ≠ 0`. -/
lemma q_ne {Ui : Mat n} (hUi : Ui * U = 1) {rp rm : Fin n}
    (hrp : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (phiU U)) rp a ≠ 0)
    (hrm : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (phiU U)) rm a ≠ 0) :
    LP.eval sd.ρ (qPoly Ui fun j => LP.add (lpPoly U rp j) (lmPoly U rm j)) ≠ 0 := by
  have hcox := coxP hskew hup hgram hU
  obtain ⟨⟨ap, hap⟩, -⟩ := Caps.adj_rows hskew hup hconn hwild sd hgram hU hcox rp
  obtain ⟨-, ⟨bm, hbm⟩⟩ := Caps.adj_rows hskew hup hconn hwild sd hgram hU hcox rm
  have hap0 : ap ≠ 0 := by
    obtain ⟨a, ha⟩ := hrp; intro h0; apply ha; rw [hap, h0, zero_mul]
  have hbm0 : bm ≠ 0 := by
    obtain ⟨a, ha⟩ := hrm; intro h0; apply ha; rw [hbm, h0, zero_mul]
  set N := (LinAlg.adjC n (phiU U)).val.length - 1
  set c := sd.ρ ^ N * bm with hc
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by linarith [sd.one_lt])) hbm0
  have hfun : (fun j => LP.eval sd.ρ (LP.add (lpPoly U rp j) (lmPoly U rm j))) =
      ap • (ellP sd ᵥ* toReal L) + c • (ellM sd ᵥ* toReal L) := by
    funext j
    rw [lp_eval_add, lp_eval sd, lm_eval sd, hap, hbm, ev_col, ev_col]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]; ring
  have hLUL := L_Ui_Lt hgram hU hUi
  set A := toReal (companion B0) with hAdef
  have hAu : IsUnit A.det := by
    rw [hAdef, show (toReal (companion B0)).det = (((companion B0).det : ℤ) : ℝ) from
      (RingHom.map_det (Int.castRingHom ℝ) _).symm, det_eq_one_of_unitri (companion_isUnitri B0)]
    simp
  have hT : ∀ x y, bqR Ui (x ᵥ* toReal L) (y ᵥ* toReal L) = x ⬝ᵥ (A⁻¹ *ᵥ y) := by
    intro x y
    rw [bqR_eq, ← hLUL, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose]
  have eP : ellP sd = sd.ym ᵥ* A := rfl
  have eM : ellM sd = sd.yp ᵥ* A := rfl
  rw [eval_qPoly, hfun, bqR_add_add, bqR_smul, bqR_smul, bqR_smul, bqR_smul, hT, hT, hT, hT, eP, eM,
    dot_inv_vecMul hAu, dot_inv_vecMul hAu, dot_inv_vecMul hAu, dot_inv_vecMul hAu, ← eP, ← eM,
    ellP_ym_zero hskew hup sd, ellM_yp_zero hskew hup sd, ellM_ym_eq hskew hup sd]
  have he := ellP_yp_ne_zero hskew hup hconn hwild sd
  have hρ1 : 1 - sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have : ap * ap * 0 + c * c * 0 + (ap * c * (-sd.ρ * (ellP sd ⬝ᵥ sd.yp)) + c * ap * (ellP sd ⬝ᵥ sd.yp)) =
      ap * c * (1 - sd.ρ) * (ellP sd ⬝ᵥ sd.yp) := by ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hap0 hc0) hρ1) he

end PosQ

/-- **`ExactOrder` at a transported order has type `'wild'`**, with Python's rows and the relative sign `ε` of
`q(ρ)`. -/
theorem exactOrder_complete {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0)
    (hwild : IsWild B0) (sd : SpectralData B0) {B : Mat n} {o : Equiv.Perm (Fin n)} {L : Mat n}
    (hgram : Lᵀ * companion B0 * L = companionAt B o) :
    ∃ e, exactOrder B o = some e ∧ e.U = companionAt B o ∧ e.Ui = companionInv (relabel o B) ∧
      firstRow e.U (lpPoly e.U) = some e.rp ∧ firstRow e.U (lmPoly e.U) = some e.rm ∧
      (∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (phiU e.U)) e.rp a ≠ 0) ∧
      (∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (phiU e.U)) e.rm a ≠ 0) ∧
      (e.eps = 1 ∨ e.eps = -1) ∧
      0 < (e.eps : ℝ) * LP.eval sd.ρ (qPoly e.Ui fun j => LP.add (lpPoly e.U e.rp j) (lmPoly e.U e.rm j)) := by
  set U := companionAt B o with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  have hUi : companionInv (relabel o B) * U = 1 := companionInv_mul _
  have hrc := rootCert_pos hskew hup sd hgram hU
  have hd : sgnR U (derivL (charL U)) ≠ 0 := by
    rw [sgnR_eq hskew hup sd hgram hU, ← eval_realPoly, realPoly_derivL]
    exact sign_ne_zero.2 (deriv_ne hskew hup sd hgram hU)
  obtain ⟨rp, hrp, hrp0⟩ := firstRow_lp hskew hup hconn hwild sd hgram hU
  obtain ⟨rm, hrm, hrm0⟩ := firstRow_lm hskew hup hconn hwild sd hgram hU
  have hq := q_ne hskew hup hconn hwild sd hgram hU hUi hrp0 hrm0
  set qv := LP.eval sd.ρ (qPoly (companionInv (relabel o B)) fun j => LP.add (lpPoly U rp j) (lmPoly U rm j))
  have hs : sgnR U (qPoly (companionInv (relabel o B)) fun j => LP.add (lpPoly U rp j) (lmPoly U rm j)) =
      SignType.sign qv := sgnR_eq hskew hup sd hgram hU _
  have hs0 : SignType.sign qv ≠ 0 := sign_ne_zero.2 hq
  refine ⟨⟨U, companionInv (relabel o B), rp, rm, if SignType.sign qv = SignType.neg then -1 else 1⟩, ?_,
    rfl, rfl, hrp, hrm, hrp0, hrm0, ?_, ?_⟩
  · simp only [exactOrder, ← hUdef, hrc, Bool.true_eq_false, if_false, hd, hrp, hrm, hs, hs0]
  · split_ifs <;> simp
  · show 0 < ((if SignType.sign qv = SignType.neg then -1 else 1 : ℤ) : ℝ) * qv
    rcases lt_or_gt_of_ne hq with h | h
    · have h' : SignType.sign qv = SignType.neg := sign_neg h
      rw [if_pos h']; push_cast; linarith
    · have h' : SignType.sign qv ≠ SignType.neg := by rw [sign_pos h]; decide
      rw [if_neg h']; push_cast; linarith



end QuiverMutation.Dyadic
