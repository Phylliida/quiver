import QuiverMutation.CertStage
import QuiverMutation.SpecBounds.ExpBound
import QuiverMutation.McMullen.Main
import QuiverMutation.WildGap

/-!
# The certificate stage with the endpoint threshold (R15.3, "Exponent")

`CertStage.cert_stage` proves that the certificate passes at every exponent `m` with `cCⁿ ρ² < ρ^{2m}`; the least
such `m` is `Θ(n³ log β / log ρ)` (`cC ≈ Hⁿ`), bounded by `820 (n+1)³ (size β + 1)` (`least_thr_le_mGap`).
Here the threshold is replaced by the endpoint threshold `H^{3n} < ρ^{2m}`, `H = n!(2(βin+1))ⁿ`
(`Endpoint.endpoint_ratio`, Mahler measure), which is met at `m ≤ 7 n ⌈log₂ H⌉ ≤ 7 n² (size n + size βin + 1)`
by McMullen's bound `ρ ≥ λ_L` (and at `m ≤ 241 n ⌈log₂ H⌉` by the classification-free gap `ρ ≥ 1 + 1/231`).

* `cert_stage_E`: `cert_stage` with `CertFactsE` (threshold `H^{3n} < ρ^{2m}`);
* `cert_exp`: **some `m₀ ≤ 7 n ⌈log₂ H⌉` (also `≤ 241 n ⌈log₂ H⌉`) such that, under the `λ₊` test, the certificate
  at every exponent `m ≥ m₀` passes, and under the `λ₋` test, the one at every `−m`, `m ≥ m₀`, passes**;
* `least_cert_exp`: the least passing exponent (`λ₊` test: `m`; `λ₋` test: `−m`) is `≤ 7 n ⌈log₂ H⌉`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace CertStage

/-- **`CertFacts` with the endpoint threshold**: as `CertStage.CertFacts`, but the certificate passes at every
`m` with `H^{3n} < ρ^{2m}` (`H = Endpoint.Hb n βin`) instead of `Cⁿ ρ² < ρ^{2m}`. -/
def CertFactsE (U : Mat n) (hU : IsUnitri U) (ρ H Rb : ℝ) (lamP lamM : Fin n → ℝ) (Γ : Fin n → Vec n) :
    Prop :=
  ∃ π' : Equiv.Perm (Fin n),
    IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) ∧
    (∀ a b, a < b → ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) a b ≤ 0) ∧
    (∀ (m : ℤ) (k i : Fin n),
      |((((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| ≤ ρ ^ m.natAbs * Rb) ∧
    ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ (lamP k))) →
      ∀ m : ℕ, H ^ (3 * n) < ρ ^ (2 * m) →
        ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
          (cert U (colMat (Γ ∘ π')) hU g' m τ).check (Uᵀ - U) = true) ∧
    ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ (lamM k))) →
      ∀ m : ℕ, H ^ (3 * n) < ρ ^ (2 * m) →
        ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
          (cert U (colMat (Γ ∘ π')) hU g' (-(m : ℤ)) τ).check (Uᵀ - U) = true)

/-! ### The certificate stage -/

/-- **The certificate stage with the endpoint threshold (R15.3).** `CertStage.cert_stage` with `CertFacts`
replaced by `CertFactsE`: the certificates pass at every exponent `m` with `H^{3n} < ρ^{2m}`, where
`H = n!(2(βin+1))ⁿ`. The proof is that of `cert_stage`; only the two sign comparisons `|λ₋(e_k)| < s²ρ^{2m}|λ₊(e_k)|`
and `s²|λ₊(e_k)| < ρ^{2m}|λ₋(e_k)|` now use the endpoint bound `Endpoint.endpoint_ratio` (`≤ H^{3n−2}`) and
`ρ ≤ H` (`Endpoint.norm_root_le_Hb`) instead of `|λ±| ∈ [cC^{1−n}, cC]`. -/
theorem cert_stage_E {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * mStar n βin) ∧
    (∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 * (Caps.BnC n βin : ℝ) ≤ Rc n βin) ∧
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∀ (O' : Accel.Oracle ((σ : ℝ) •
          Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t))
        {X E Ub : ℕ}, Caps.BnC n βin ≤ 2 ^ X →
        Caps.BnC n βin * (n.factorial * (max 1 (Caps.BnC n βin)) ^ n) ≤ E →
        (∀ r < n, Accel.ubd r (Caps.BnC n βin) ≤ Ub) →
        ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
          (∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
          (c : ℝ) ≤ n * Real.logb 2 (Caps.BnC n βin) +
            n * (Accel.ubd n (Caps.BnC n βin) + 1) * (n * Real.logb 2 (Caps.BnC n βin) + 1) ∧
          (∀ budget, c ≤ budget →
            (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (Accel.capOK E) E Ub
              budget Finset.univ (fun a => normPos ((σ : ℝ) •
                Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t)
                  (simple a))).val.map Subtype.val = some (Γ'', budget - c)) ∧
          CertFactsE U hU sd.ρ (Endpoint.Hb n βin) (Caps.BnC n βin)
            (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k)
            (fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k) Γ'' := by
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
      sd.ρ ^ m0 * (Caps.BnC n βin : ℝ) ≤ Rc n βin := by
    obtain ⟨m0, hm0le, hm0thr, hm0bd⟩ := exists_small_thr hρ1 hΛ hC1 hthr
    refine ⟨m0, hm0le, hm0thr, ?_⟩
    unfold Rc; push_cast; rw [← cC_eq]
    have : (0 : ℝ) ≤ Caps.BnC n βin := Nat.cast_nonneg _
    calc sd.ρ ^ m0 * (Caps.BnC n βin : ℝ) ≤ ((Caps.LamN n βin : ℝ) ^ 2 * cC n βin ^ n) * Caps.BnC n βin := by
          gcongr
      _ = _ := by ring
  refine ⟨hthr, hsmall, ?_⟩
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
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨Γ'', c, ⟨π, hπ⟩, hc, hrun⟩ := Accel.accel_input_affineF_at hskew hup hconn hwild sd i0 hgram hU
    hroots hgenL hη hu hδ hgood (hψall j) hH0 hH le_rfl hw0 hP0 hsimple0 O' hX hE hUb
  refine ⟨w0, Γ'', c, ⟨π, hπ⟩, hc, hrun, ?_⟩
  -- the chamber basis in a triangular order
  have hugen : ∀ x, tu sd x ≠ A / (t ^ j) ^ 2 := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  obtain ⟨π', hG1, hG2, hRR⟩ := chamber_order hskew hup hconn hwild sd hu hugen hw0 hP0 hgram hU hroots hπ
  -- the adjugate rows and the functional `ψ_g = θ λ₊' + λ₋'`
  obtain ⟨lamP, hlamP⟩ : ∃ f : Fin n → ℝ,
      f = fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k := ⟨_, rfl⟩
  obtain ⟨lamM, hlamM⟩ : ∃ f : Fin n → ℝ,
      f = fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k := ⟨_, rfl⟩
  rw [← hlamP, ← hlamM]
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
  -- the endpoint bounds (R15.3)
  have hH1 := Endpoint.one_le_Hb_real n βin
  have hHρ : sd.ρ ≤ (Endpoint.Hb n βin : ℝ) :=
    (le_abs_self _).trans ((le_max_right _ _).trans (Endpoint.norm_root_le_Hb hU hβin hdet1))
  have hratM : ∀ k, |lamM k| ≤ (Endpoint.Hb n βin : ℝ) ^ (3 * n) * |lamP k| := fun k => by
    have h : |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k| ≤
        (Endpoint.Hb n βin : ℝ) ^ (3 * n - 2) *
          |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k| :=
      Endpoint.endpoint_ratio hU hβin hdet1 hdet2 rp rm k
        (fun h0 => (hlamPpos k).ne' (by rw [← hlamPk]; exact abs_eq_zero.2 h0))
    rw [hlamPk, hlamMk] at h
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH1 (by omega)) (abs_nonneg _))
  have hratP : ∀ k, sd.ρ ^ 2 * |lamP k| ≤ (Endpoint.Hb n βin : ℝ) ^ (3 * n) * |lamM k| := fun k => by
    have h : |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k| ≤
        (Endpoint.Hb n βin : ℝ) ^ (3 * n - 2) *
          |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k| :=
      Endpoint.endpoint_ratio hU hβin hdet2 hdet1 rm rp k
        (fun h0 => (hlamMpos k).ne' (by rw [← hlamMk]; exact abs_eq_zero.2 h0))
    rw [hlamPk, hlamMk] at h
    have hρ2 : sd.ρ ^ 2 ≤ (Endpoint.Hb n βin : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hHρ 2
    calc sd.ρ ^ 2 * |lamP k| ≤ (Endpoint.Hb n βin : ℝ) ^ 2 *
          ((Endpoint.Hb n βin : ℝ) ^ (3 * n - 2) * |lamM k|) :=
          mul_le_mul hρ2 h (abs_nonneg _) (by positivity)
      _ = (Endpoint.Hb n βin : ℝ) ^ (3 * n) * |lamM k| := by
          rw [← mul_assoc, ← pow_add]; congr 2; omega
  refine ⟨π', hG1, hG2, hEnt, ?_, ?_⟩
  · -- the `λ₊` test
    rintro ⟨g, hg, hst⟩ m hthrm
    have hgσ : g * σ = 1 ∨ g * σ = -1 := by
      rcases hg with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
    have hbig : ∀ k, |lm k| < s ^ 2 * sd.ρ ^ (2 * (m : ℤ)) * |lp k| := by
      intro k
      rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, habs1, habs2]
      have hθ1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
      have hp := hlamPpos k
      calc |lamM k| ≤ (Endpoint.Hb n βin : ℝ) ^ (3 * n) * |lamP k| := hratM k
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
    obtain ⟨τ, hτ⟩ := check_of_signs hU hG1 hG2 hRR m (g * σ) hgσ (fun k => (hgs m k).2.2.2.1)
      (fun k => (hgs m k).2.2.1) hst'
    exact ⟨g * σ, τ, hgσ, hτ⟩
  · -- the `λ₋` test, at the exponent `-m`
    rintro ⟨g, hg, hst⟩ m hthrm
    have hgσ : g * (σ * ε) = 1 ∨ g * (σ * ε) = -1 := by
      rcases hg with rfl | rfl <;> rcases hσεpm with h | h <;> rw [h] <;> simp
    have hsmall : ∀ k, s ^ 2 * sd.ρ ^ (2 * (-(m : ℤ))) * |lp k| < |lm k| := by
      intro k
      have hz : sd.ρ ^ (2 * (-(m : ℤ))) = (sd.ρ ^ (2 * m))⁻¹ := by
        rw [show 2 * (-(m : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
      rw [hz, habs1, habs2]
      have hpow : 0 < sd.ρ ^ (2 * m) := by positivity
      have hθρ : s ^ 2 ≤ sd.ρ ^ 2 := pow_le_pow_left₀ hs0.le hsρ 2
      have hq := hlamMpos k
      have key : s ^ 2 * |lamP k| < sd.ρ ^ (2 * m) * |lamM k| := by
        calc s ^ 2 * |lamP k| ≤ sd.ρ ^ 2 * |lamP k| := by gcongr
          _ ≤ (Endpoint.Hb n βin : ℝ) ^ (3 * n) * |lamM k| := hratP k
          _ < sd.ρ ^ (2 * m) * |lamM k| := mul_lt_mul_of_pos_right hthrm hq
      calc s ^ 2 * (sd.ρ ^ (2 * m))⁻¹ * |lamP k| = (s ^ 2 * |lamP k|) / sd.ρ ^ (2 * m) := by
            field_simp
        _ < |lamM k| := by rw [div_lt_iff₀ hpow]; linarith
    have hpat : (fun k => if Nonneg ((g * (σ * ε)) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ
        (coxPow hU (-(m : ℤ)) *ᵥ simple k))) then (1 : ℤ) else -1) = fun k => g * sgnZ (lamM k) := by
      funext k
      obtain ⟨-, h2, h3, h4, -⟩ := hgs (-(m : ℤ)) k
      rw [pattern_smul h4 h3 hgσ h2]
      have hlam0 : lamM k ≠ 0 := abs_pos.1 (hlamMpos k)
      have ht0 : 0 ≤ s ^ 2 * sd.ρ ^ (2 * (-(m : ℤ))) := by positivity
      have e1 : (if 0 < s ^ 2 * sd.ρ ^ (2 * (-(m : ℤ))) * lp k + lm k then (1 : ℤ) else -1) =
          if 0 < ((σ * ε : ℤ) : ℝ) * lamM k then 1 else -1 := by
        rw [← hlmk]
        by_cases h : 0 < lm k
        · rw [if_pos ((pos_iff_of_small ht0 (hsmall k)).2 h), if_pos h]
        · rw [if_neg (fun h' => h ((pos_iff_of_small ht0 (hsmall k)).1 h')), if_neg h]
      rw [e1, mul_assoc, sigma_sgn hσεpm hlam0]
    have hst' : StOk U (fun k => if Nonneg ((g * (σ * ε)) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ
        (coxPow hU (-(m : ℤ)) *ᵥ simple k))) then (1 : ℤ) else -1) := by rw [hpat]; exact hst
    obtain ⟨τ, hτ⟩ := check_of_signs hU hG1 hG2 hRR (-(m : ℤ)) (g * (σ * ε)) hgσ
      (fun k => (hgs (-(m : ℤ)) k).2.2.2.1) (fun k => (hgs (-(m : ℤ)) k).2.2.1) hst'
    exact ⟨g * (σ * ε), τ, hgσ, hτ⟩

/-- **The certificate exponent (R15.3, "Exponent"; RESULTS "Polynomial certificate exponent").** In the setting
of `cert_stage` (wild connected acyclic `B`, seed order `U` with `|U_{ik}| ≤ βin`, `t^{2n+1} = ρ`), there is
`m₀ ≤ 7 n ⌈log₂ H⌉`, `H = n!(2(βin+1))ⁿ` (also `m₀ ≤ 241 n ⌈log₂ H⌉`, and `7 n ⌈log₂ H⌉ ≤ 7 n² (size n +
size βin + 1)`), such that for the run's output `Γ''` and an order `π'` with triangular obtuse Gram matrix:
under the `λ₊` test the certificate at every exponent `m ≥ m₀` passes `Certificate.check (Uᵀ - U)`, and under
the `λ₋` test the certificate at every exponent `−m`, `m ≥ m₀`, passes. -/
theorem cert_exp {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    ∃ m₀ : ℕ, m₀ ≤ 7 * n * Endpoint.bH n βin ∧ m₀ ≤ 241 * n * Endpoint.bH n βin ∧
      7 * n * Endpoint.bH n βin ≤ 7 * n ^ 2 * (Nat.size n + Nat.size βin + 1) ∧
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∀ (O' : Accel.Oracle ((σ : ℝ) •
          Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t))
        {X E Ub : ℕ}, Caps.BnC n βin ≤ 2 ^ X →
        Caps.BnC n βin * (n.factorial * (max 1 (Caps.BnC n βin)) ^ n) ≤ E →
        (∀ r < n, Accel.ubd r (Caps.BnC n βin) ≤ Ub) →
        ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
          (∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
          (c : ℝ) ≤ n * Real.logb 2 (Caps.BnC n βin) +
            n * (Accel.ubd n (Caps.BnC n βin) + 1) * (n * Real.logb 2 (Caps.BnC n βin) + 1) ∧
          (∀ budget, c ≤ budget →
            (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (Accel.capOK E) E Ub
              budget Finset.univ (fun a => normPos ((σ : ℝ) •
                Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t)
                  (simple a))).val.map Subtype.val = some (Γ'', budget - c)) ∧
          ∃ π' : Equiv.Perm (Fin n),
            IsUnitri ((colMat (Γ'' ∘ π'))ᵀ * U * colMat (Γ'' ∘ π')) ∧
            (∀ a b, a < b → ((colMat (Γ'' ∘ π'))ᵀ * U * colMat (Γ'' ∘ π')) a b ≤ 0) ∧
            ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ
                (adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k))) →
              ∀ m : ℕ, m₀ ≤ m → ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' m τ).check (Uᵀ - U) = true) ∧
            ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ
                (adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k))) →
              ∀ m : ℕ, m₀ ≤ m → ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' (-(m : ℤ)) τ).check (Uᵀ - U) = true) := by
  classical
  have hn : 1 ≤ n := pos_of_spectralData sd
  have hL : (1.1762 : ℝ) < sd.ρ :=
    McMullen.lehmer_bounds.1.trans_le (McMullen.SpectralData.rho_ge_lehmer hskew hup sd)
  have hG : 1 + 1 / 231 ≤ sd.ρ := SpectralData.rho_ge_gap hskew hup sd
  obtain ⟨hex, hle⟩ := Endpoint.least_ethr_le_poly (β := βin) hL hn
  obtain ⟨hex', hle'⟩ := Endpoint.least_ethr_le_gap (β := βin) hG hn
  have hmono : ∀ m, Nat.find hex ≤ m → (Endpoint.Hb n βin : ℝ) ^ (3 * n) < sd.ρ ^ (2 * m) := fun m hm =>
    (Nat.find_spec hex).trans_le (pow_le_pow_right₀ sd.one_lt.le (by omega))
  refine ⟨Nat.find hex, hle.1, hle', hle.2, ?_⟩
  obtain ⟨-, -, rp, rm, σ, ε, j, hσ, hε, hj, hrun⟩ :=
    cert_stage_E hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨w0, Γ'', c, hπ, hc, hrun', π', hG1, hG2, -, hplus, hminus⟩ := hrun O' hX hE hUb
  exact ⟨w0, Γ'', c, hπ, hc, hrun', π', hG1, hG2, fun htest m hm => hplus htest m (hmono m hm),
    fun htest m hm => hminus htest m (hmono m hm)⟩

/-- **The least certificate exponent is `≤ 7 n ⌈log₂ H⌉`** (`H = n!(2(βin+1))ⁿ`; `≤ 7 n² (size n + size βin + 1)`).
In the setting of `cert_stage`: for the run's output and a triangular obtuse order `π'`, under the `λ₊` test some
exponent `m` gives a passing certificate, and the least such `m` is `≤ 7 n ⌈log₂ H⌉`; under the `λ₋` test the
least `m` whose certificate at `−m` passes is `≤ 7 n ⌈log₂ H⌉`. -/
theorem least_cert_exp {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∀ (O' : Accel.Oracle ((σ : ℝ) •
          Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t))
        {X E Ub : ℕ}, Caps.BnC n βin ≤ 2 ^ X →
        Caps.BnC n βin * (n.factorial * (max 1 (Caps.BnC n βin)) ^ n) ≤ E →
        (∀ r < n, Accel.ubd r (Caps.BnC n βin) ≤ Ub) →
        ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
          (∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
          (∀ budget, c ≤ budget →
            (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (Accel.capOK E) E Ub
              budget Finset.univ (fun a => normPos ((σ : ℝ) •
                Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t)
                  (simple a))).val.map Subtype.val = some (Γ'', budget - c)) ∧
          ∃ π' : Equiv.Perm (Fin n),
            IsUnitri ((colMat (Γ'' ∘ π'))ᵀ * U * colMat (Γ'' ∘ π')) ∧
            (∀ a b, a < b → ((colMat (Γ'' ∘ π'))ᵀ * U * colMat (Γ'' ∘ π')) a b ≤ 0) ∧
            ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ
                (adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k))) →
              ∃ m : ℕ, m ≤ 7 * n * Endpoint.bH n βin ∧
                (∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                  (cert U (colMat (Γ'' ∘ π')) hU g' m τ).check (Uᵀ - U) = true) ∧
                ∀ m' < m, ¬ ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                  (cert U (colMat (Γ'' ∘ π')) hU g' m' τ).check (Uᵀ - U) = true) ∧
            ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ
                (adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k))) →
              ∃ m : ℕ, m ≤ 7 * n * Endpoint.bH n βin ∧
                (∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                  (cert U (colMat (Γ'' ∘ π')) hU g' (-(m : ℤ)) τ).check (Uᵀ - U) = true) ∧
                ∀ m' < m, ¬ ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                  (cert U (colMat (Γ'' ∘ π')) hU g' (-(m' : ℤ)) τ).check (Uᵀ - U) = true) := by
  classical
  obtain ⟨m₀, hm₀, -, -, rp, rm, σ, ε, j, hσ, hε, hj, hrun⟩ :=
    cert_exp hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨w0, Γ'', c, hπ, -, hrun', π', hG1, hG2, hplus, hminus⟩ := hrun O' hX hE hUb
  refine ⟨w0, Γ'', c, hπ, hrun', π', hG1, hG2, fun htest => ?_, fun htest => ?_⟩
  · have h := hplus htest m₀ le_rfl
    have hex : ∃ m : ℕ, ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
        (cert U (colMat (Γ'' ∘ π')) hU g' m τ).check (Uᵀ - U) = true := ⟨m₀, h⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex h).trans hm₀, Nat.find_spec hex,
      fun m' hm' => Nat.find_min hex hm'⟩
  · have h := hminus htest m₀ le_rfl
    have hex : ∃ m : ℕ, ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
        (cert U (colMat (Γ'' ∘ π')) hU g' (-(m : ℤ)) τ).check (Uᵀ - U) = true := ⟨m₀, h⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex h).trans hm₀, Nat.find_spec hex,
      fun m' hm' => Nat.find_min hex hm'⟩

end CertStage

end QuiverMutation
