import QuiverMutation.UserImpl.CapSage
import QuiverMutation.UserImpl.Cap.CapConst
import QuiverMutation.UserImpl.Cap.CapCoords
import QuiverMutation.AdjBounds
import QuiverMutation.AdjEigen
import QuiverMutation.CoxInv
import QuiverMutation.SpectralAdj
import QuiverMutation.PerronLimit
import QuiverMutation.Trace
import QuiverMutation.Bounds
import QuiverMutation.CapsClosed

/-!
# The setup bundle of the cap proof (CAP-LEAN-BLUEPRINT M1)

`CapSetup B σ ψ` collects, for an input in scope and a beacon `ψ` that Sage can compute at its default
`s = sageS n`:
* the acyclic seed `B0`, its spectral data and the frame `L` (`IsTransport B0 (companionAt B σ) L`);
* Sage's rows `v₊` and `v₋' = sageVm` (the flipped `v₋`), with `ψ = s v₊ + s⁻¹ v₋'`;
* the transport scalars: `v₊ = κ₊ ℓ⁺∘L`, `v₋' = κ₋ ℓ⁻∘L`, `κ₊κ₋ < 0`;
* the genericity of `u = -κ₋/(κ₊ s²)` (M0.3);
* the echelon indices `k₀`, `k₁` (`v₊ k₀ = 1`, `|v₋' k₁| = 1`);
* the adjugate form of the rows (M0.1, assumption (S)): `v₊ = a / a_{k₀}` with `a` a row of `adj(ρI − c)`,
  and `v₋' = ε b / b_{k₁}` with `b` a row of `adj(ρI − c⁻¹)`.

`capSetup_exists`: such a bundle exists.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-- The real adjugate entry `adj(ρI − N)_{ij}`. -/
noncomputable def adjR (N : Mat n) (ρ : ℝ) (i j : Fin n) : ℝ :=
  adjugate (scalar (Fin n) ρ - toReal N) i j

/-- The Coxeter matrix `c` of the user's order. -/
abbrev cU (B : Mat n) (σ : Equiv.Perm (Fin n)) : Mat n :=
  reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple

/-- `c⁻¹`. -/
abbrev cUi (B : Mat n) (σ : Equiv.Perm (Fin n)) : Mat n :=
  coxPow (companion_isUnitri (relabel σ B)) (-1)

/-- **An echelon left eigenvector is a ratio of adjugate entries** (simple eigenvalue). -/
lemma echelon_adj_ratio (M : Matrix (Fin n) (Fin n) ℝ) {ρ : ℝ}
    (hsimple : M.charpoly.rootMultiplicity ρ = 1) {y v : Fin n → ℝ} (hy : M *ᵥ y = ρ • y)
    (hy0 : y ≠ 0) (hv : Mᵀ *ᵥ v = ρ • v) (hvy : v ⬝ᵥ y ≠ 0) {k0 : Fin n} (hk0 : v k0 = 1) :
    ∃ r, adjugate (scalar (Fin n) ρ - M) r k0 ≠ 0 ∧
      ∀ j, v j = adjugate (scalar (Fin n) ρ - M) r j / adjugate (scalar (Fin n) ρ - M) r k0 := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hk0
  have hadj := adjugate_simple_eig M hsimple hy hy0 hv hv0 hvy
  obtain ⟨r, hr⟩ : ∃ r, y r ≠ 0 := by
    by_contra h; push_neg at h; exact hy0 (funext h)
  have hD := eval_derivative_ne_zero_of_simple hsimple
  have hk : adjugate (scalar (Fin n) ρ - M) r k0 ≠ 0 := by
    rw [hadj, hk0, mul_one]; exact mul_ne_zero (div_ne_zero hD hvy) hr
  refine ⟨r, hk, fun j => ?_⟩
  rw [eq_div_iff hk, hadj, hadj, hk0]; ring

/-- **The setup bundle** (M1). -/
structure CapSetup (B : Mat n) (σ : Equiv.Perm (Fin n)) (ψ : Fin n → ℝ) where
  B0 : Mat n
  sd : SpectralData B0
  L : Mat n
  hskew0 : IsSkew B0
  hup0 : UpperLabelled B0
  hconn0 : IsConnected B0
  hwild0 : IsWild B0
  hL : IsTransport B0 (companionAt B σ) L
  vp : Fin n → ℝ
  vm : Fin n → ℝ
  κp : ℝ
  κm : ℝ
  hκ : κp * κm < 0
  hvpL : ∀ z, vp ⬝ᵥ z = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ z))
  hvmL : ∀ z, vm ⬝ᵥ z = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ z))
  hvT : (toReal (cU B σ))ᵀ *ᵥ vp = sd.ρ • vp
  hψ : ψ = sageS n • vp + (sageS n)⁻¹ • vm
  hugen : ∀ x, tu sd x ≠ -κm / (κp * sageS n ^ 2)
  k0 : Fin n
  k1 : Fin n
  hk0 : vp k0 = 1
  hk1 : |vm k1| = 1
  r : Fin n
  r' : Fin n
  ε : ℝ
  hε : ε = 1 ∨ ε = -1
  hadj0 : adjR (cU B σ) sd.ρ r k0 ≠ 0
  hvp_adj : ∀ j, vp j = adjR (cU B σ) sd.ρ r j / adjR (cU B σ) sd.ρ r k0
  hadj1 : adjR (cUi B σ) sd.ρ r' k1 ≠ 0
  hvm_adj : ∀ j, vm j = ε * (adjR (cUi B σ) sd.ρ r' j / adjR (cUi B σ) sd.ρ r' k1)

lemma relabel_le {B : Mat n} {σ : Equiv.Perm (Fin n)} {β : ℕ} (hβ : maxAbs B ≤ β) :
    ∀ i j, |relabel σ B i j| ≤ β := fun i j => by
  rw [relabel_apply]; exact (abs_le_maxAbs B _ _).trans (by exact_mod_cast hβ)

lemma one_le_capB0 {β : ℕ} (hn : 0 < n) : 1 ≤ capB0 n β := by
  unfold capB0
  rw [Nat.le_sqrt]
  nlinarith [Nat.one_le_pow n (1 + β) (by omega)]

namespace CapSetup

variable {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : CapSetup B σ ψ)

/-- The axis parameter `u = -κ₋/(κ₊ s²)` of the user's beacon. -/
noncomputable def u : ℝ := -S.κm / (S.κp * sageS n ^ 2)

/-- The scale `η = s κ₊`. -/
noncomputable def η : ℝ := sageS n * S.κp

lemma hκp : S.κp ≠ 0 := fun h => by have := S.hκ; rw [h, zero_mul] at this; exact lt_irrefl _ this

lemma hκm : S.κm ≠ 0 := fun h => by have := S.hκ; rw [h, mul_zero] at this; exact lt_irrefl _ this

lemma hη : S.η ≠ 0 := mul_ne_zero (sageS_pos n).ne' S.hκp

lemma hu : 0 < S.u := (DerivedModel.transport_axis S.sd S.hκ S.hvpL S.hvmL (sageS_pos n)).1

lemma hψφ : ∀ v : Vec n, ev ψ v = S.η * ev (phiU S.sd S.u) (S.L *ᵥ v) := by
  intro v
  have h := (DerivedModel.transport_axis S.sd S.hκ S.hvpL S.hvmL (sageS_pos n)).2 (vR v)
  have h2 : ψ ⬝ᵥ vR v = (sageS n • S.vp + (sageS n)⁻¹ • S.vm) ⬝ᵥ vR v := congrArg (· ⬝ᵥ vR v) S.hψ
  rw [ev_eq_dotProduct, ev_eq_dotProduct, h2, h, toReal_mulVec]; rfl

lemma hgram : S.Lᵀ * companion S.B0 * S.L = companionAt B σ := S.hL.1

lemma hcox : coxeter S.B0 * S.L = S.L * cU B σ := by
  have := coxeter_conj_of_gram (companion_isUnitri S.B0) (companion_isUnitri _) S.hgram
  show reflProd (cartan S.B0) simple * _ = _
  rwa [cartan_eq_companion_add S.hskew0 S.hup0]

lemma hdetL : IsUnit S.L.det :=
  det_isUnit_of_gram (companion_isUnitri _) (companion_isUnitri _) S.hgram

lemma hcp : (cU B σ).charpoly = (coxeter S.B0).charpoly :=
  (charpoly_eq_of_conj S.hdetL S.hcox).symm

include S in
lemma npos : 0 < n := pos_of_spectralData S.sd

include S in
lemma two_le : 2 ≤ n := two_le_of_wild S.hskew0 S.hup0 S.hwild0

/-! ### Basic bounds -/

variable {β : ℕ}

lemma rho_root_C : ((cU B σ).charpoly.map (algebraMap ℤ ℂ)).IsRoot (S.sd.ρ : ℂ) := by
  rw [S.hcp]; exact Caps.isRoot_of_eig S.sd.yp_eig (vec_ne_zero_of_pos S.npos S.sd.yp_pos)

lemma rho_root_R : ((cU B σ).charpoly.map (algebraMap ℤ ℝ)).IsRoot S.sd.ρ := by
  rw [S.hcp, algebraMap_int_eq]; exact S.sd.isRoot

/-- `ρ ≤ Θ`. -/
lemma rho_le (hβ : maxAbs B ≤ β) : S.sd.ρ ≤ capTheta n β := by
  have hne : (cU B σ).charpoly.map (algebraMap ℤ ℂ) ≠ 0 :=
    ((Matrix.charpoly_monic _).map _).ne_zero
  have := cox_eigenvalue_le (relabel_le hβ) (z := (S.sd.ρ : ℂ)) ((mem_roots hne).2 S.rho_root_C)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [S.sd.one_lt])] at this
  unfold capTheta; exact this

/-- `ρ − 1 ≥ (Θ + 1)^{1−n}`. -/
lemma rho_sub_one (hβ : maxAbs B ≤ β) : 1 ≤ (S.sd.ρ - 1) * (capTheta n β + 1) ^ (n - 1) :=
  rho_sub_one_ge (relabel_le hβ) S.sd.one_lt S.rho_root_R

/-- **The weights of `B0`** (M3.1): `|b_ij(B0)| ≤ ⌊√(n + Θ)⌋`. -/
lemma weights (hβ : maxAbs B ≤ β) : ∀ i j, |S.B0 i j| ≤ capB0 n β := by
  have htr : trace (cU B σ) ≤ n * (1 + β) ^ n := by
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ i, cU B σ i i ≤ ∑ i, |cU B σ i i| := Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ _i : Fin n, ((1 + β) ^ n : ℤ) := Finset.sum_le_sum fun i _ =>
          cox_abs_le (relabel_le hβ) i i
      _ = n * (1 + β) ^ n := by simp
  have hsum := sum_sq_le_trace S.hskew0 S.hup0
  rw [← trace_eq_of_charpoly_eq S.hcp] at hsum
  exact weights_le_sqrt S.hskew0 (T := n + n * (1 + β) ^ n) (by push_cast; linarith)

end CapSetup

/-- **The setup bundle exists** for every input in scope and every beacon Sage can compute at `sageS n`. -/
theorem capSetup_exists {β : ℕ} {B : Mat n} {σ : Equiv.Perm (Fin n)} (hin : InScope β B σ)
    {ψ : Fin n → ℝ} (hψ : AdjBeaconOK (companionAt B σ) (sageS n) ψ) : Nonempty (CapSetup B σ ψ) := by
  obtain ⟨⟨B0, ks, π, hskew0, hup0, hconn0, hwild0, hks⟩, -, hσ, -⟩ := hin
  obtain ⟨-, lp, lm, vp, vm, he, ep, em, rfl⟩ := hψ
  obtain ⟨sd⟩ := spectralData_nonempty hskew0 hup0 hconn0 hwild0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (pos_of_wild hwild0).ne'
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks hσ
  have hUunit : IsUnitri (companionAt B σ) := companion_isUnitri _
  have hcp := (theoremB_at_adj_s hskew0 hup0 hconn0 hwild0 sd σ hL).1
  obtain ⟨hlpρ, hlmρ, hvp, hvm, x0, hx0, hpos⟩ :=
    eigenOK_theoremB hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he
  have hF := axisFacts hskew0 hup0 hconn0 hwild0 sd
  obtain ⟨hgram, hroots, hgenL⟩ := hL
  have hcox : coxeter B0 * L = L * cU B σ := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hUunit hgram
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew0 hup0]
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    TF.transport hskew0 hup0 hconn0 hwild0 sd 0 hgram hUunit hcox hvp hvm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  have hκm : κm ≠ 0 := fun h => by rw [h, mul_zero] at hκ; exact lt_irrefl _ hκ
  set vm' := sageVm (companion (relabel σ B)) vp vm with hvm'def
  set s := sageS (m + 1) with hsdef
  -- genericity (M0.3)
  have hrows := sage_rows_mem hskew0 hup0 hconn0 hwild0 sd (relabel σ B) hcp he ep em
  have hgen := sage_hgen (n := m + 1) sd (fun k => (hrows k).1) (fun k => (hrows k).2)
  have hsgen : ∀ x : ℤ × Fin (m + 1), tu sd x ≠ -κm / (κp * s ^ 2) := by
    intro x hx
    set t := tclass B0 x.1 x.2 with htdef
    have htroot : IsRealRoot (cartan B0) t := tclass_isRealRoot hskew0 hup0 x.1 x.2
    obtain ⟨hpt, hqt⟩ := hF.pq_ne htroot
    have hφ : ev (phiU sd (-κm / (κp * s ^ 2))) t = 0 := by
      rw [htdef, ev_phiU_tclass hskew0 hup0 sd, ← hx]; ring
    set β : Vec (m + 1) := L⁻¹ *ᵥ t with hβdef
    have hLβ : L *ᵥ β = t := by
      rw [hβdef, mulVec_mulVec, mul_nonsing_inv _ hdetL, one_mulVec]
    have hlpβ : vp ⬝ᵥ vR β = -κp * ev (pF sd) t := by
      rw [hlp', toReal_mulVec, hLβ, ev_eq_dotProduct, pF, neg_dotProduct]; ring
    have hlmβ : vm' ⬝ᵥ vR β = -κm * ev (qF sd) t := by
      rw [hlm', toReal_mulVec, hLβ, ev_eq_dotProduct, qF, neg_dotProduct]; ring
    have hne : vp ⬝ᵥ vR β ≠ 0 := by rw [hlpβ]; exact mul_ne_zero (neg_ne_zero.2 hκp) hpt
    apply hgen β hne
    rw [hlpβ, hlmβ]
    have hφ' : (-κm / (κp * s ^ 2)) * ev (qF sd) t - ev (pF sd) t = 0 := by
      rw [← hφ, phiU, ev_sub_fun, ev_smul_fun']
    have hs0 : s ≠ 0 := (sageS_pos _).ne'
    field_simp at hφ'
    linear_combination hφ'
  -- echelon indices
  obtain ⟨k0, hk0, -⟩ := ep
  obtain ⟨k1, hk1, -⟩ := em
  -- the sign of the flip
  set ε : ℝ := if signForm (companion (relabel σ B)) (vp + vm) < 0 then -1 else 1 with hεdef
  have hε : ε = 1 ∨ ε = -1 := by rw [hεdef]; split_ifs <;> simp
  have hvmε : vm' = ε • vm := by
    rw [hvm'def, hεdef]; unfold sageVm; split_ifs <;> simp
  have hk1' : |vm' k1| = 1 := by rw [hvm'def, abs_sageVm, hk1, abs_one]
  -- real inverse of `L`
  set Li := (toReal L)⁻¹ with hLidef
  have hdetR : IsUnit (toReal L).det := by
    rw [show (toReal L).det = ((L.det : ℤ) : ℝ) from (RingHom.map_det _ _).symm]
    exact hdetL.map (Int.castRingHom ℝ)
  have hLLi : toReal L * Li = 1 := mul_nonsing_inv _ hdetR
  have hLiL : Li * toReal L = 1 := nonsing_inv_mul _ hdetR
  have hcR : toReal (cU B σ) = Li * toReal (coxeter B0) * toReal L := by
    have hcoxR : toReal (coxeter B0) * toReal L = toReal L * toReal (cU B σ) := by
      rw [← toReal_mul, ← toReal_mul, hcox]
    rw [Matrix.mul_assoc, hcoxR, ← Matrix.mul_assoc, hLiL, Matrix.one_mul]
  have hconj : ∀ (y : Fin (m + 1) → ℝ) (μ : ℝ), toReal (coxeter B0) *ᵥ y = μ • y →
      toReal (cU B σ) *ᵥ (Li *ᵥ y) = μ • (Li *ᵥ y) := by
    intro y μ hy
    rw [hcR, mulVec_mulVec, Matrix.mul_assoc (Li * toReal (coxeter B0)) (toReal L) Li, hLLi,
      Matrix.mul_one, ← mulVec_mulVec, hy, mulVec_smul]
  have hLi0 : ∀ y : Fin (m + 1) → ℝ, y ≠ 0 → Li *ᵥ y ≠ 0 := by
    intro y hy h0
    apply hy
    rw [← one_mulVec y, ← hLLi, ← mulVec_mulVec, h0, mulVec_zero]
  have hLLiv : ∀ y : Fin (m + 1) → ℝ, toReal L *ᵥ (Li *ᵥ y) = y := by
    intro y; rw [mulVec_mulVec, hLLi, one_mulVec]
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hn0 : 0 < m + 1 := Nat.succ_pos m
  -- the row of `adj(ρI − c)` (M0.1 for `v₊`)
  have hs1 : (toReal (cU B σ)).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [toReal, Matrix.charpoly_map, hcp]; exact sd.simple
  obtain ⟨-, hvpe, -, hvme, -⟩ := he
  have hU' : IsUnitri (companion (relabel σ B)) := companion_isUnitri _
  rw [coxQ_real hUunit] at hvpe hvme
  rw [hlpρ] at hvpe
  rw [hlmρ] at hvme
  have hvT : (toReal (cU B σ))ᵀ *ᵥ vp = sd.ρ • vp := by rw [mulVec_transpose]; exact hvpe
  have hvy : vp ⬝ᵥ (Li *ᵥ sd.yp) ≠ 0 := by
    rw [hlp', hLLiv]; exact mul_ne_zero hκp (ellP_yp_ne_zero hskew0 hup0 hconn0 hwild0 sd)
  obtain ⟨r, hr0, hrv⟩ := echelon_adj_ratio (toReal (cU B σ)) hs1 (hconj _ _ sd.yp_eig)
    (hLi0 _ (vec_ne_zero_of_pos hn0 sd.yp_pos)) hvT hvy hk0
  -- the row of `adj(ρI − c⁻¹)` (M0.1 for `v₋`)
  set ci := coxPow hU' (-1) with hcidef
  have hs2 : (toReal ci).charpoly.rootMultiplicity sd.ρ = 1 := by
    rw [toReal, Matrix.charpoly_map, charpoly_coxInv' (relabel σ B)]
    rw [toReal, Matrix.charpoly_map] at hs1; exact hs1
  have hcic : ci * cU B σ = 1 := by
    have := (coxPow_inv hU' 1).1; rwa [coxPow_one'] at this
  have hym : toReal ci *ᵥ (Li *ᵥ sd.ym) = sd.ρ • (Li *ᵥ sd.ym) := by
    have h1 := hconj _ _ sd.ym_eig
    have h2 : toReal ci *ᵥ (toReal (cU B σ) *ᵥ (Li *ᵥ sd.ym)) = Li *ᵥ sd.ym := by
      rw [mulVec_mulVec, ← toReal_mul, hcic, toReal_one, one_mulVec]
    rw [h1, mulVec_smul] at h2
    calc toReal ci *ᵥ (Li *ᵥ sd.ym) = sd.ρ • (sd.ρ⁻¹ • toReal ci *ᵥ (Li *ᵥ sd.ym)) := by
          rw [smul_smul, mul_inv_cancel₀ hρ0, one_smul]
      _ = sd.ρ • (Li *ᵥ sd.ym) := by rw [h2]
  have hvmT : (toReal ci)ᵀ *ᵥ vm = sd.ρ • vm := by
    rw [mulVec_transpose, vecMul_coxInv hU' (inv_ne_zero hρ0) hvme, inv_inv]
  have hvy' : vm ⬝ᵥ (Li *ᵥ sd.ym) ≠ 0 := by
    intro h0
    have h1 := hlm' (Li *ᵥ sd.ym)
    rw [hvmε, smul_dotProduct, h0, smul_zero, hLLiv] at h1
    exact mul_ne_zero hκm (ellM_ym_ne_zero hskew0 hup0 hconn0 hwild0 sd) h1.symm
  obtain ⟨r', hr0', hrv'⟩ := echelon_adj_ratio (toReal ci) hs2 hym
    (hLi0 _ (vec_ne_zero_of_pos hn0 sd.ym_pos)) hvmT hvy' hk1
  exact ⟨{
    B0 := B0, sd := sd, L := L, hskew0 := hskew0, hup0 := hup0, hconn0 := hconn0, hwild0 := hwild0,
    hL := ⟨hgram, hroots, hgenL⟩, vp := vp, vm := vm', κp := κp, κm := κm, hκ := hκ,
    hvpL := hlp', hvmL := hlm', hvT := hvT, hψ := beaconOfR_eq (companionAt B σ) s vp vm, hugen := hsgen,
    k0 := k0, k1 := k1, hk0 := hk0, hk1 := hk1', r := r, r' := r', ε := ε, hε := hε,
    hadj0 := hr0, hvp_adj := hrv, hadj1 := hr0',
    hvm_adj := fun j => by rw [hvmε, Pi.smul_apply, smul_eq_mul, hrv' j]; rfl }⟩

end QuiverMutation.UserImpl
