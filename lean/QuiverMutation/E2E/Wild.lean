import QuiverMutation.DecideWildCert
import QuiverMutation.E2E.Transport

/-!
# E2E-LINN, part 3: the n⁵ descent on connected wild inputs, in the input frame

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §1, step 3. The proof of `DecideW.cert_stage_alg` with ACCEL-R replaced by the
batched strategy `GStep` run in the input frame `(U + Uᵀ, ψ)`:

* `startU ψ = normPos ψ ∘ e` (the normalized standard basis) and the intrinsic height floor
  `hminU n β ψ = (Σ_a |ψ(e_a)|) / (n · BnC n β)`;
* `WildRunFacts`: some run of `GStep (U + Uᵀ) ψ (hminU …)` from `ginit (startU ψ)` halts, and every run makes at most
  `3·10⁷ n⁵ (log₂(n · BnC n β) + 1)` counted steps and, if halted, ends at a basis with the certificate facts
  `DecideW.CertFactsAlg`;
* `wild_core`: in the setting of `cert_stage_alg`, the exponent facts and a grid beacon with `WildRunFacts`.

The descent is `LinN.linN_main` / `LinN.linN_every_run_init` in the target frame `(cartan B₀, η • φ_u)`, transported
by `gstep_tr_iff` (`η = 1`) and lifted by `gstep_lift`; the caps (`Accel.caps_height`) and the chamber (`gstar`) give
the `Setting` with `h_min = hminU`.
-/

namespace QuiverMutation.E2E

open Matrix Kac LinN CertStage DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- The start of the descent in the input frame: the normalized standard basis. -/
noncomputable def startU (ψ : Fin n → ℝ) : Fin n → Vec n := fun a => normPos ψ (simple a)

/-- The height floor of the descent in the input frame. -/
noncomputable def hminU (n β : ℕ) (ψ : Fin n → ℝ) : ℝ := (∑ a, |ev ψ (simple a)|) / (n * Caps.BnC n β)

/-- **The facts of the descent at a beacon `ψ`** (input frame `U + Uᵀ`, height floor `hminU n β ψ`). -/
def WildRunFacts (U : Mat n) (hU : IsUnitri U) (β : ℕ) (ρ : ℝ) (lamP ψ : Fin n → ℝ) : Prop :=
  (∃ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) ∧ GRun (U + Uᵀ) ψ (hminU n β ψ) g T ∧
      GHalted (U + Uᵀ) ψ (hminU n β ψ) (g T)) ∧
    ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = ginit (startU ψ) → GRun (U + Uᵀ) ψ (hminU n β ψ) g T →
      (gcount (U + Uᵀ) ψ (hminU n β ψ) g T : ℝ) ≤
          3 * 10 ^ 7 * (n : ℝ) ^ 5 * (Real.logb 2 ((n : ℝ) * (Caps.BnC n β : ℝ)) + 1) ∧
        (GHalted (U + Uᵀ) ψ (hminU n β ψ) (g T) → CertFactsAlg U hU ρ (cC n β) (Caps.BnC n β) lamP (g T).st)

lemma raw_inj {B : Mat n} {φ : Fin n → ℝ} {c c' : CfgN B φ} (h : raw c = raw c') : c = c' := by
  obtain ⟨⟨s, hs⟩, a, b, d, e, f⟩ := c
  obtain ⟨⟨s', hs'⟩, a', b', d', e', f'⟩ := c'
  simp only [raw, GCfg.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

set_option maxHeartbeats 1600000 in
/-- **The n⁵ descent on a connected wild seed, in the input frame.** In the setting of `cert_stage_alg`: the
exponent facts, and rows `r±`, signs `σ, ε` and a grid index `j ≤ 2n` such that the beacon
`ψ = σ • psiF (adjC Φ) r₊ r₋ ε (2n+1) j t` satisfies `WildRunFacts`. -/
theorem wild_core {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    (∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 ≤ (Caps.LamN n βin : ℝ) ^ 2 * (cCN n βin : ℝ) ^ n) ∧
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      (∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0) ∧
      WildRunFacts U hU βin sd.ρ (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k)
        ((σ : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t) := by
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
  have hugen : ∀ x, tu sd x ≠ A / (t ^ j) ^ 2 := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  -- the certificate facts for every chamber basis (the second half of `cert_stage_alg`)
  have hcert : ∀ (Γ'' : Fin n → Vec n) (π : Equiv.Perm (Fin n)), (∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) →
      CertFactsAlg U hU sd.ρ (cC n βin) (Caps.BnC n βin)
        (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k) Γ'' := by
    intro Γ'' π hπ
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
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, hp0, ?_⟩
  -- the beacon, the target functional `φ_t = η • φ_u` and the frame change with `η = 1`
  set ψ := (σ : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t
    with hψdef
  set φt : Fin n → ℝ := (t ^ j * κ) • phiU sd (A / (t ^ j) ^ 2) with hφt
  have hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v) := fun v => by rw [hψall j v, hφt, ev_smul_fun]
  have hgenφ := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hPt : PosSys B φt = PosSys B (phiU sd (A / (t ^ j) ^ 2)) := by
    ext v
    simp only [PosSys, Set.mem_setOf_eq, hφt, ev_smul_fun]
    exact and_congr Iff.rfl (mul_pos_iff_of_pos_left hη)
  have hP' : PosSys B φt = WPos B w0 := hPt.trans hP0
  -- the caps: `|ψ(e_a)| ≤ η √u g B`, and the simple roots of the chamber have height `≥ η √u g`
  set gg := min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
    Real.sqrt (nuLow n (wT n (wT n βin)) * |ellP sd ⬝ᵥ sd.yp|) with hgg
  have hnu : 0 < nuLow n (wT n (wT n βin)) := nuLow_pos n _ hn
  have hly : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
  have hggpos : 0 < gg := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos hnu hly))
  have hsu : 0 < Real.sqrt (A / (t ^ j) ^ 2) := Real.sqrt_pos.2 hu
  have hX : 0 < t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) := by positivity
  have hBpos : (0 : ℝ) < Caps.BnC n βin := by
    by_contra hcon
    push Not at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hX.le hcon
    linarith
  set S := ∑ a, |ev ψ (simple a)| with hSdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hS_le : S ≤ n * (t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) * Caps.BnC n βin) := by
    calc S ≤ ∑ _a : Fin n, t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) * Caps.BnC n βin :=
          Finset.sum_le_sum fun a _ => hH a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hψ0 : ev ψ (simple i0) ≠ 0 := by
    rw [hfn, hφt, ev_smul_fun]
    exact mul_ne_zero hη.ne' (hgenφ _ (hroots i0))
  have hSpos : 0 < S :=
    lt_of_lt_of_le (abs_pos.2 hψ0) (Finset.single_le_sum (f := fun a => |ev ψ (simple a)|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ i0))
  set hm := hminU n βin ψ with hmdef
  have hm_eq : hm = S / (n * Caps.BnC n βin) := rfl
  have hmpos : 0 < hm := by rw [hm_eq]; positivity
  have hsimple' : ∀ i, hm ≤ ev φt (w0 *ᵥ simple i) := by
    intro i
    have h1 : hm ≤ t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) := by
      rw [hm_eq, div_le_iff₀ (by positivity)]
      exact hS_le.trans (le_of_eq (by ring))
    have h2 := hsimple0 i
    rw [le_div_iff₀ hsu] at h2
    rw [hφt, ev_smul_fun]
    calc hm ≤ t ^ j * κ * (Real.sqrt (A / (t ^ j) ^ 2) * gg) := h1
      _ ≤ t ^ j * κ * ev (phiU sd (A / (t ^ j) ^ 2)) (w0 *ᵥ simple i) := by
          apply mul_le_mul_of_nonneg_left _ hη.le; linarith [mul_comm gg (Real.sqrt (A / (t ^ j) ^ 2))]
  have hs : Lin28.Setting B φt w0 hm :=
    ⟨hskew, hw0, hP', hmpos, by rw [hP']; exact Accel.height_ge_of_simple hskew hmpos.le hsimple'⟩
  -- the start state
  have hd0 := TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgenL hη hu hugen (hψall j)
  have hd0' : DInv B φt (fun a => L *ᵥ normPos ψ (simple a)) :=
    ⟨fun a => by rw [hPt]; exact hd0.pos a, hd0.unimod, hd0.gen⟩
  set Γ0 : Accel.St B φt := ⟨fun a => L *ᵥ normPos ψ (simple a), hd0'⟩ with hΓ0
  have hH0' : ∀ k, ev φt (Γ0.1 k) ≤ S := by
    intro k
    show ev φt (L *ᵥ normPos ψ (simple k)) ≤ S
    rw [← hfn, ev_normPos]
    exact Finset.single_le_sum (f := fun a => |ev ψ (simple a)|) (fun a _ => abs_nonneg _) (Finset.mem_univ k)
  have hlog : Real.logb 2 (S / hm) = Real.logb 2 ((n : ℝ) * (Caps.BnC n βin : ℝ)) := by
    congr 1; rw [hm_eq]; field_simp
  -- the frame change `L`
  have hdetL : IsUnit L.det := by
    have h1 : U.det = 1 := det_eq_one_of_unitri hU
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
  have hLL' : L⁻¹ * L = 1 := nonsing_inv_mul L hdetL
  have hinj : Function.Injective (L *ᵥ · : Vec n → Vec n) := fun x y h => by
    have := congrArg (L⁻¹ *ᵥ ·) h
    simpa only [mulVec_mulVec, hLL', one_mulVec] using this
  have hgramC : Lᵀ * cartan B * L = U + Uᵀ := by
    have e : Lᵀ * (companion B)ᵀ * L = Uᵀ := by
      rw [← hgram]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram, e]
  have hT : ∀ c c' : GCfg n, GStep (U + Uᵀ) ψ hm c c' ↔ GStep (cartan B) φt hm (trC L c) (trC L c') :=
    fun c c' => (gstep_tr_iff hm hgramC hfn hinj c c').symm
  have hTc : ∀ c c' : GCfg n,
      GCounted (U + Uᵀ) ψ hm c c' ↔ GCounted (cartan B) φt hm (trC L c) (trC L c') :=
    fun c c' => (gcounted_tr_iff hm hgramC hfn hinj c c').symm
  have hback : ∀ c : GCfg n, trC L (trC L⁻¹ c) = c := fun c => by rw [trC_trC, hLL, trC_one]
  have hn1 : 1 ≤ n := hn
  refine ⟨?_, ?_⟩
  · -- some run halts (`linN_main`, transported)
    obtain ⟨T, g, hg0, hrun, hstop, -, -⟩ := linN_main hs hn1 Γ0 hH0'
    refine ⟨T, fun t => trC L⁻¹ (raw (g t)), ?_, fun t ht => ?_, fun c' h => ?_⟩
    · show trC L⁻¹ (raw (g 0)) = ginit (startU ψ)
      rw [hg0, raw_initN, trC_ginit]
      congr 1
      funext a
      simp only [tr_apply, hΓ0, mulVec_mulVec, hLL', one_mulVec, startU]
    · rw [hT, hback, hback]
      exact (gstep_raw_iff _ _).2 (hrun t ht)
    · rw [hT, hback] at h
      obtain ⟨c'', -, hc''⟩ := gstep_lift hs (g T) h
      exact hstop c'' hc''
  · -- every run
    classical
    intro T gU hgU0 hrunU
    have hinv : ∀ t ≤ T, DInv B φt (trC L (gU t)).st := by
      intro t
      induction t with
      | zero => intro _; rw [hgU0]; exact hd0'
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have hs1 := (hT _ _).1 (hrunU t (by omega))
        have e : trC L (gU t) = raw (mkCfg (trC L (gU t)) h1) := rfl
        rw [e] at hs1
        exact gstep_valid hs _ hs1
    let g : ℕ → CfgN B φt := fun t =>
      if h : t ≤ T then mkCfg (trC L (gU t)) (hinv t h) else mkCfg (trC L (gU T)) (hinv T le_rfl)
    have hgraw : ∀ t ≤ T, raw (g t) = trC L (gU t) := fun t h => by
      simp only [g, dif_pos h, raw_mkCfg]
    have hrunN : RunN hm g T := fun t ht =>
      (gstep_raw_iff _ _).1 (by rw [hgraw t ht.le, hgraw (t + 1) ht]; exact (hT _ _).1 (hrunU t ht))
    have hg0' : g 0 = initN Γ0 := raw_inj (by rw [hgraw 0 (Nat.zero_le _), hgU0, raw_initN]; rfl)
    have hcnt := linN_every_run_init hs hn1 Γ0 hH0' hg0' hrunN
    have hceq : gcount (U + Uᵀ) ψ hm gU T = ({t ∈ Finset.range T | CountedN hm (g t) (g (t + 1))}).card := by
      unfold gcount
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      refine and_congr_right fun ht => ?_
      rw [← gcounted_raw_iff, hgraw t ht.le, hgraw (t + 1) ht, ← hTc]
    refine ⟨by rw [hceq, ← hlog]; exact hcnt, fun hhalt => ?_⟩
    have hstop' : ∀ c', ¬ LStepN hm (g T) c' := by
      intro c' h
      have h1 := (gstep_raw_iff _ _).2 h
      rw [hgraw T le_rfl, ← hback (raw c')] at h1
      exact hhalt _ ((hT _ _).2 h1)
    obtain ⟨π, hπ⟩ := halt_piN hs (g T) hstop'
    refine hcert (gU T).st π fun i => ?_
    have e2 : (g T).st.1 i = L *ᵥ (gU T).st i := by
      have := congrArg (fun c => c.st i) (hgraw T le_rfl)
      simpa using this
    rw [← e2]; exact hπ i

end QuiverMutation.E2E
