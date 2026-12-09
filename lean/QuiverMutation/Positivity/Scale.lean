import QuiverMutation.Positivity.Peel

/-!
# Scaling the form

For `λ ≥ 1`, `σ(Φ)_m := Φ_{λ m}` maps `G(λ B)` homomorphically into `G(B)`, with
`σ(exp{h,·}_{λB}) = exp{λ h, ·}_B` (`scaleOp_expG`), hence `log σ(φ) = λ log φ` (`logG_scaleU`); it commutes with zero
parts (`zeroPart_scaleU`) and multiplies the diagonal data by `λ` (`thetaD_scaleU`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

def scaleOp (lam : ℕ) (Φ : OpFam n) : OpFam n := fun m => Φ ((lam : ℤ) • m)

noncomputable def scaleHom (lam : ℕ) : OpFam n →* OpFam n where
  toFun := scaleOp lam
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def scaleU (lam : ℕ) (u : (OpFam n)ˣ) : (OpFam n)ˣ := Units.map (scaleHom lam) u

lemma scaleU_val (lam : ℕ) (u : (OpFam n)ˣ) : (scaleU lam u).val = scaleOp lam u.val := rfl

lemma scaleU_mul (lam : ℕ) (u v : (OpFam n)ˣ) : scaleU lam (u * v) = scaleU lam u * scaleU lam v :=
  map_mul (Units.map (scaleHom lam)) u v

lemma scaleU_one (lam : ℕ) : scaleU lam (1 : (OpFam n)ˣ) = 1 := map_one (Units.map (scaleHom lam))

lemma om_scale (B : Mat n) (c : ℤ) (a b : Fin n →₀ ℕ) : om (c • B) a b = c * om B a b := by
  simp only [om, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma pair_scale (c : ℤ) (m : Wt n) (a : Fin n →₀ ℕ) : pair (c • m) a = c * pair m a := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma wbr_scale (B : Mat n) (lam : ℕ) (m m' : Wt n) (F G : PS n) :
    wbr ((lam : ℤ) • B) ((lam : ℤ) • m) ((lam : ℤ) • m') F G = (lam : ℚ) • wbr B m m' F G := by
  ext c
  rw [coeff_wbr, coeff_smul, coeff_wbr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [om_scale, pair_scale, pair_scale]
  push_cast; ring

lemma wbr_smul_left (B : Mat n) (m m' : Wt n) (q : ℚ) (F G : PS n) :
    wbr B m m' (q • F) G = q • wbr B m m' F G := by
  ext c
  rw [coeff_wbr, coeff_smul, coeff_wbr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_smul]; ring

lemma bsh_scale (B : Mat n) (c : ℤ) (b : Fin n →₀ ℕ) : bsh (c • B) b = c • bsh B b := by
  funext i
  simp only [bsh, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma zfun_scale (B : Mat n) (c : ℤ) (v : Fin n →₀ ℕ) : zfun (c • B) v = c • zfun B v := by
  funext i
  simp only [zfun, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {B : Mat n} {S : Set (Fin n →₀ ℕ)}

theorem isGElt_scale {lam : ℕ} (hlam : 1 ≤ lam) {Φ : OpFam n} (h : IsGElt ((lam : ℤ) • B) S Φ) :
    IsGElt B S (scaleOp lam Φ) where
  unip m := h.unip _
  mult m m' F G := by simp only [scaleOp, smul_add]; exact h.mult _ _ F G
  tfix m b F := by simp only [scaleOp]; rw [h.tfix, bsh_scale, smul_add]
  poisson m m' F G := by
    simp only [scaleOp]
    have := h.poisson ((lam : ℤ) • m) ((lam : ℤ) • m') F G
    rw [wbr_scale, wbr_scale, map_smul, ← smul_add] at this
    have hl : (lam : ℚ) ≠ 0 := by exact_mod_cast (show lam ≠ 0 by omega)
    exact smul_right_injective (PS n) hl this
  supp m := h.supp _

lemma ham_scale (lam : ℕ) (h : PS n) (m : Wt n) :
    ham ((lam : ℤ) • B) h ((lam : ℤ) • m) = ham B ((lam : ℚ) • h) m := by
  ext1 F
  rw [ham_apply, ham_apply, wbr_smul_left, ← wbr_scale, smul_zero]

lemma scaleOp_expG (lam : ℕ) (h : PS n) :
    scaleOp lam (expG ((lam : ℤ) • B) h) = expG B ((lam : ℚ) • h) := by
  funext m
  simp only [scaleOp, expG, ham_scale]

lemma isSkew_scale (hB : IsSkew B) (c : ℤ) : IsSkew (c • B) := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul, hB i j]; ring

lemma scaleU_mem {lam : ℕ} (hlam : 1 ≤ lam) {hS : AddClosed S} {φ : (OpFam n)ˣ}
    (hφ : φ ∈ G ((lam : ℤ) • B) S hS) : scaleU lam φ ∈ G B S hS :=
  isGElt_scale hlam (show IsGElt _ _ _ from hφ)

variable (hB : IsSkew B)

include hB in
theorem logG_scaleU {lam : ℕ} (hlam : 1 ≤ lam) {hS : AddClosed S} {φ : (OpFam n)ˣ}
    (hφ : φ ∈ G ((lam : ℤ) • B) S hS) :
    logG B (scaleU lam φ).val = (lam : ℚ) • logG ((lam : ℤ) • B) φ.val := by
  obtain ⟨h0, hs, he⟩ := log_exists (isSkew_scale hB lam) hS hφ
  rw [scaleU_val, ← he, scaleOp_expG, he]
  refine logG_expG hB hS (by rw [coeff_smul, h0, mul_zero]) fun a ha hc => hs a ha ?_
  rw [coeff_smul] at hc; exact right_ne_zero_of_mul hc

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

include hB in
theorem zeroPart_scaleU {lam : ℕ} (hlam : 1 ≤ lam) (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S)
    (z : Fin n → Γ) {g : (OpFam n)ˣ} (hg : g ∈ G ((lam : ℤ) • B) S hS) :
    scaleU lam (zeroPart ((lam : ℤ) • B) S hS z g) = zeroPart B S hS z (scaleU lam g) := by
  obtain ⟨hx, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart hS hS0 (isSkew_scale hB lam) z hg
  symm
  refine zeroPart_eq hS hS0 z ⟨scaleU_mem hlam hx, scaleU lam gp, scaleU_mem hlam hgp, scaleU lam gm,
    scaleU_mem hlam hgm, ?_⟩
  conv_lhs => rw [e]
  rw [scaleU_mul, scaleU_mul]

lemma zeroPart_set_congr {T T' : Set (Fin n →₀ ℕ)} (h : T = T') (hT : AddClosed T) (hT' : AddClosed T')
    (B' : Mat n) (z : Fin n → Γ) (x : (OpFam n)ˣ) : zeroPart B' T hT z x = zeroPart B' T' hT' z x := by
  subst h; rfl

include hB in
theorem thetaD_scaleU {lam : ℕ} (hlam : 1 ≤ lam) (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S)
    {g : (OpFam n)ˣ} (hg : g ∈ G ((lam : ℤ) • B) S hS) :
    ThetaD B S hS (scaleU lam g) = (lam : ℚ) • ThetaD ((lam : ℤ) • B) S hS g := by
  have hB' := isSkew_scale hB lam
  have hl : (0 : ℤ) < lam := by exact_mod_cast hlam
  ext a
  rw [coeff_smul, coeff_ThetaD, coeff_ThetaD]
  split_ifs with ha0
  · rw [mul_zero]
  · rw [thetaR, thetaR]
    set p := zfun B a
    have hset : Szero (zfun ((lam : ℤ) • B) a) S = Szero p S := by
      ext x; simp only [Szero, Set.mem_setOf_eq, zfun_scale, p]
      rw [show zval ((lam : ℤ) • zfun B a) x = lam * zval (zfun B a) x by
        simp only [zval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul, nsmul_eq_mul]; ring]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (mul_eq_zero.1 h2).resolve_left hl.ne'⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, mul_zero]⟩
    have hin : zeroPart ((lam : ℤ) • B) S hS (zfun ((lam : ℤ) • B) a) g =
        zeroPart ((lam : ℤ) • B) S hS p g := by
      refine zeroPart_congr_sign hB' hS hS0 (fun x _ => ?_) (fun x _ => ?_) hg <;>
        rw [zfun_scale, show zval ((lam : ℤ) • zfun B a) x = lam * zval (zfun B a) x by
          simp only [zval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul, nsmul_eq_mul]; ring]
      · exact ⟨fun h => pos_of_mul_pos_right h hl.le, fun h => mul_pos hl h⟩
      · exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hl.ne', fun h => by rw [h, mul_zero]⟩
    have hpsi : psiR B S hS a (scaleU lam g) = scaleU lam (psiR ((lam : ℤ) • B) S hS a g) := by
      rw [psiR, psiR, hin, ← zeroPart_scaleU hB hlam hS hS0 p hg,
        zeroPart_set_congr hset (hS.zero _) (hS.zero _)]
      rw [← zeroPart_scaleU hB hlam (hS.zero p) (zero_not_mem_Szero hS0 p) (xiF a)
        (zeroPart_mem hS hS0 hB' p hg)]
    rw [hpsi, logG_scaleU hB hlam ((psiR_spec hS hS0 hB' ha0 hg).1), coeff_smul]

end QuiverMutation.Positivity
