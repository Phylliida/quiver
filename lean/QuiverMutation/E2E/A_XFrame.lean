import QuiverMutation.E2E.A_XHeight3

/-!
# E2E (A9): Theorem X′ (`caps_X`, `wild_frame_X`)

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A9). Statements fixed in the blueprint section "(A9) Theorem X′ interface".

* `xi_le`: the explicit constant `Ξ = nβ (s + s⁻¹) √(n! (2β)^n (ρ(1+ρ))^{n−1}) · 2ρ^{n−1} J (1+T)^n / min(δ,2) ≤ 2^{XN n β}`
  (`ρ ≤ Λ = n(1+β)^n`, `(ρ−1)(Λ+1)^{n−1} ≥ 1`, `log ρ ≥ 1 − ρ⁻¹`, `T = wT n β`);
* **`caps_X`**: at the balanced grid functional with maximizing rows, some signs and grid index give
  `ψ = κ · φ_u ∘ L` with `u` `δ`-good, and every start height is `≤ 2^{XN n β}` times every simple height of the
  chamber `w₀` of `φ_u`;
* **`wild_frame_X`**: the drop-in replacement for `wild_frame_rows`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

lemma two_pow_size_ge (m : ℕ) : (m : ℝ) + 1 ≤ 2 ^ Nat.size m := by
  have := Nat.lt_size_self m
  have h : m + 1 ≤ 2 ^ Nat.size m := this
  exact_mod_cast h

set_option maxHeartbeats 800000 in
/-- **The explicit constant of Theorem X′.** -/
lemma xi_le {n β : ℕ} (hn : 1 ≤ n) (hβ1 : 1 ≤ β) {ρ s : ℝ} (hρ1 : 1 < ρ) (hΛ : ρ ≤ (Caps.LamN n β : ℝ))
    (hρm1 : 1 ≤ (ρ - 1) * ((Caps.LamN n β : ℝ) + 1) ^ (n - 1)) (hs1 : 1 ≤ s) (hsρ : s ≤ ρ) :
    ((n : ℝ) * β) * (s + s⁻¹) * Real.sqrt (n.factorial * (2 * β) ^ n * (ρ * (1 + ρ)) ^ (n - 1)) *
      (2 * ρ ^ (n - 1) * ((1 + Real.log ρ / (2 * (2 * n + 1))) / (Real.log ρ / (2 * (2 * n + 1)))) *
        (1 + (wT n β : ℝ)) ^ n) / min (Real.log ρ / (2 * (2 * n + 1))) 2 ≤ 2 ^ XN n β := by
  set sn := Nat.size n with hsn
  set sb := Nat.size β with hsb
  set E := sn + n * sb with hE
  set L1 : ℝ := (Caps.LamN n β : ℝ) + 1 with hL1
  set δ := Real.log ρ / (2 * (2 * n + 1)) with hδ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hβR : (1 : ℝ) ≤ β := by exact_mod_cast hβ1
  have hρ0 : 0 < ρ := by linarith
  -- `L1 ≤ 2^E`
  have hn2 : (n : ℝ) + 1 ≤ 2 ^ sn := two_pow_size_ge n
  have hb2 : (β : ℝ) + 1 ≤ 2 ^ sb := two_pow_size_ge β
  have hLam : (Caps.LamN n β : ℝ) = n * (1 + β) ^ n := by simp [Caps.LamN]
  have hpow1 : (1 : ℝ) ≤ (1 + β) ^ n := one_le_pow₀ (by linarith)
  have hL1E : L1 ≤ 2 ^ E := by
    rw [hL1, hLam, hE, pow_add, pow_mul']
    have h1 : ((1 : ℝ) + β) ^ n ≤ (2 ^ sb) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h2 : (n : ℝ) * (1 + β) ^ n + 1 ≤ (n + 1) * (1 + β) ^ n := by nlinarith
    calc (n : ℝ) * (1 + β) ^ n + 1 ≤ (n + 1) * (1 + β) ^ n := h2
      _ ≤ 2 ^ sn * (2 ^ sb) ^ n := mul_le_mul hn2 h1 (by positivity) (by positivity)
  have hL1_2 : 2 ≤ L1 := by rw [hL1, hLam]; nlinarith
  have hL1_1 : 1 ≤ L1 := by linarith
  have hρL : 1 + ρ ≤ L1 := by rw [hL1]; linarith
  -- `δ⁻¹ ≤ (4n+2) L1^n`
  have hlog : (ρ - 1) / ρ ≤ Real.log ρ := by
    have := Real.one_sub_inv_le_log_of_pos hρ0
    rw [show (ρ - 1) / ρ = 1 - ρ⁻¹ by field_simp]; exact this
  have hlogpos : 0 < Real.log ρ := Real.log_pos hρ1
  have hpn1 : L1 ^ (n - 1) * L1 = L1 ^ n := by
    rw [← pow_succ]; congr 1; omega
  have hlog2 : 1 ≤ Real.log ρ * L1 ^ n := by
    have h1 : 1 ≤ (ρ - 1) * L1 ^ (n - 1) := hρm1
    have h2 : (ρ - 1) ≤ Real.log ρ * ρ := by
      have := mul_le_mul_of_nonneg_right hlog hρ0.le
      rwa [div_mul_cancel₀ _ hρ0.ne'] at this
    have h3 : ρ ≤ L1 := by linarith
    have hp0 : 0 ≤ L1 ^ (n - 1) := by positivity
    calc (1 : ℝ) ≤ (ρ - 1) * L1 ^ (n - 1) := h1
      _ ≤ Real.log ρ * ρ * L1 ^ (n - 1) := mul_le_mul_of_nonneg_right h2 hp0
      _ ≤ Real.log ρ * L1 * L1 ^ (n - 1) := by
          apply mul_le_mul_of_nonneg_right _ hp0
          exact mul_le_mul_of_nonneg_left h3 hlogpos.le
      _ = Real.log ρ * L1 ^ n := by rw [mul_assoc, mul_comm L1, hpn1]
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδinv : δ⁻¹ ≤ (4 * n + 2) * L1 ^ n := by
    rw [hδ, inv_div]
    rw [div_le_iff₀ hlogpos]
    nlinarith
  have hJ : (1 + δ) / δ ≤ (4 * n + 3) * L1 ^ n := by
    rw [add_div, div_self hδ0.ne', one_div]
    have : (1 : ℝ) ≤ L1 ^ n := one_le_pow₀ hL1_1
    nlinarith
  have hminv : (min δ 2)⁻¹ ≤ (4 * n + 2) * L1 ^ n := by
    rcases min_choice δ 2 with h | h
    · rw [h]; exact hδinv
    · rw [h]
      have : (1 : ℝ) ≤ L1 ^ n := one_le_pow₀ hL1_1
      nlinarith
  -- the square root
  have hX0 : (1 : ℝ) ≤ n.factorial * (2 * β) ^ n * (ρ * (1 + ρ)) ^ (n - 1) := by
    have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : (1 : ℝ) ≤ (2 * β) ^ n := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (ρ * (1 + ρ)) ^ (n - 1) := one_le_pow₀ (by nlinarith)
    have := mul_le_mul h1 h2 zero_le_one (by positivity)
    have := mul_le_mul this h3 zero_le_one (by positivity)
    linarith
  have hsq : Real.sqrt (n.factorial * (2 * β) ^ n * (ρ * (1 + ρ)) ^ (n - 1)) ≤
      (2 ^ (1 + sn + sb)) ^ n * L1 ^ (2 * n) := by
    have hsqX : Real.sqrt (n.factorial * (2 * β) ^ n * (ρ * (1 + ρ)) ^ (n - 1)) ≤
        n.factorial * (2 * β) ^ n * (ρ * (1 + ρ)) ^ (n - 1) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    refine hsqX.trans ?_
    have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h2nb : 2 * (n : ℝ) * β ≤ 2 ^ (1 + sn + sb) := by
      have : (n : ℝ) * β ≤ 2 ^ sn * 2 ^ sb := mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)
      calc 2 * (n : ℝ) * β = 2 * ((n : ℝ) * β) := by ring
        _ ≤ 2 * (2 ^ sn * 2 ^ sb) := by linarith
        _ = 2 ^ (1 + sn + sb) := by rw [pow_add, pow_add, pow_one]; ring
    have hrr : (ρ * (1 + ρ)) ^ (n - 1) ≤ L1 ^ (2 * n) := by
      calc (ρ * (1 + ρ)) ^ (n - 1) ≤ (L1 * L1) ^ (n - 1) :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul (by linarith) hρL (by positivity) (by positivity)) _
        _ = L1 ^ (2 * (n - 1)) := by rw [← sq, ← pow_mul]
        _ ≤ L1 ^ (2 * n) := pow_le_pow_right₀ hL1_1 (by omega)
    calc (n.factorial : ℝ) * (2 * β) ^ n * (ρ * (1 + ρ)) ^ (n - 1) ≤
        (n : ℝ) ^ n * (2 * β) ^ n * L1 ^ (2 * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity)) hrr (by positivity) (by positivity)
      _ = (2 * n * β) ^ n * L1 ^ (2 * n) := by rw [← mul_pow]; ring
      _ ≤ (2 ^ (1 + sn + sb)) ^ n * L1 ^ (2 * n) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2nb n) (by positivity)
  -- the remaining factors
  have hF1 : (n : ℝ) * β ≤ 2 ^ (sn + sb) := by
    rw [pow_add]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hF2 : s + s⁻¹ ≤ L1 := by
    have : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    linarith
  have hF4 : ρ ^ (n - 1) ≤ L1 ^ n :=
    (pow_le_pow_left₀ hρ0.le (by linarith) _).trans (pow_le_pow_right₀ hL1_1 (by omega))
  have hwT : (1 : ℝ) + (wT n β : ℝ) ≤ (n + 1) * L1 := by
    have : (wT n β : ℝ) = n + Caps.LamN n β := by simp [wT, Caps.LamN]
    rw [this, hL1]; nlinarith [Nat.cast_nonneg (α := ℝ) (Caps.LamN n β)]
  have hF6 : (1 + (wT n β : ℝ)) ^ n ≤ (2 ^ sn) ^ n * L1 ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hwT.trans (mul_le_mul_of_nonneg_right hn2 (by linarith))) _
  have h4 : (2 : ℝ) ^ (sn + 2) = 4 * 2 ^ sn := by rw [pow_add]; norm_num; ring
  have h43 : (4 : ℝ) * n + 3 ≤ 2 ^ (sn + 2) := by rw [h4]; linarith
  have h42 : (4 : ℝ) * n + 2 ≤ 2 ^ (sn + 2) := by rw [h4]; linarith
  -- assembling
  have hXi : ((n : ℝ) * β) * (s + s⁻¹) * Real.sqrt (n.factorial * (2 * β) ^ n * (ρ * (1 + ρ)) ^ (n - 1)) *
      (2 * ρ ^ (n - 1) * ((1 + δ) / δ) * (1 + (wT n β : ℝ)) ^ n) / min δ 2 ≤
      2 ^ (sn + sb) * L1 * ((2 ^ (1 + sn + sb)) ^ n * L1 ^ (2 * n)) *
        (2 * L1 ^ n * ((4 * n + 3) * L1 ^ n) * ((2 ^ sn) ^ n * L1 ^ n)) * ((4 * n + 2) * L1 ^ n) := by
    rw [div_eq_mul_inv]
    have hJ0 : 0 ≤ (1 + δ) / δ := by positivity
    gcongr
  have hP : (2 : ℝ) ^ (sn + sb) * L1 * ((2 ^ (1 + sn + sb)) ^ n * L1 ^ (2 * n)) *
        (2 * L1 ^ n * ((4 * n + 3) * L1 ^ n) * ((2 ^ sn) ^ n * L1 ^ n)) * ((4 * n + 2) * L1 ^ n) ≤
      2 ^ (sn + sb) * (2 ^ (1 + sn + sb)) ^ n * 2 * 2 ^ (sn + 2) * (2 ^ sn) ^ n * 2 ^ (sn + 2) *
        (2 ^ E) ^ (6 * n + 1) := by
    have e1 : (2 : ℝ) ^ (sn + sb) * L1 * ((2 ^ (1 + sn + sb)) ^ n * L1 ^ (2 * n)) *
        (2 * L1 ^ n * ((4 * n + 3) * L1 ^ n) * ((2 ^ sn) ^ n * L1 ^ n)) * ((4 * n + 2) * L1 ^ n) =
        2 ^ (sn + sb) * (2 ^ (1 + sn + sb)) ^ n * 2 * (4 * n + 3) * (2 ^ sn) ^ n * (4 * n + 2) *
          L1 ^ (6 * n + 1) := by ring
    rw [e1]
    gcongr
  have hexp : sn + sb + (1 + sn + sb) * n + 1 + (sn + 2) + sn * n + (sn + 2) + E * (6 * n + 1) ≤ XN n β := by
    simp only [XN, hE, hsn, hsb]
    nlinarith [Nat.zero_le (Nat.size n), Nat.zero_le (Nat.size β), Nat.zero_le (n * Nat.size n),
      Nat.zero_le (n * Nat.size β), Nat.zero_le (n * n * Nat.size β), Nat.zero_le (n * n * Nat.size n)]
  have e2 : (2 : ℝ) ^ (sn + sb) * (2 ^ (1 + sn + sb)) ^ n * 2 * 2 ^ (sn + 2) * (2 ^ sn) ^ n * 2 ^ (sn + 2) *
      (2 ^ E) ^ (6 * n + 1) =
      2 ^ (sn + sb + (1 + sn + sb) * n + 1 + (sn + 2) + sn * n + (sn + 2) + E * (6 * n + 1)) := by
    simp only [← pow_mul, ← pow_succ, ← pow_add]
  calc _ ≤ _ := hXi
    _ ≤ _ := hP
    _ = _ := e2
    _ ≤ 2 ^ XN n β := pow_le_pow_right₀ (by norm_num) hexp

section Main

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

set_option maxHeartbeats 800000 in
/-- **Theorem X′, the cap.** At the balanced grid functional with maximizing rows `r₊, r₋`, some signs `σ, ε` and
grid index `j ≤ 2n` give `ψ = κ · φ_u ∘ L` with `u` `δ`-good (`δ = log ρ/(2(2n+1))`), and for the chamber `w₀` of
`φ_u`, every start height is `≤ 2^{XN n β}` times every simple height: `|ψ(e_a)| ≤ 2^{XN} κ φ_u(w₀ e_i)`. -/
theorem caps_X {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {β : ℕ} (hβ : ∀ i k, |U i k| ≤ β)
    {rp rm : Fin n}
    (hpmax : ∀ r a, |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a|)
    (hmmax : ∀ r a, |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a|)
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) :
    ∃ (σ ε : ℤ) (j : ℕ) (κ u : ℝ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧ 0 < κ ∧ 0 < u ∧
      (∀ x, Real.log sd.ρ / (2 * (2 * n + 1)) ≤ |Real.log u - Real.log (tu sd x)|) ∧
      (∀ v, ev (psiX U rp rm σ ε j t) v = κ * ev (phiU sd u) (L *ᵥ v)) ∧
      ∃ w0 : Mat n, IsW (cartan B) w0 ∧ PosSys B (phiU sd u) = WPos B w0 ∧
        ∀ a i, |ev (psiX U rp rm σ ε j t) (simple a)| ≤
          2 ^ XN n β * (κ * ev (phiU sd u) (w0 *ᵥ simple i)) := by
  have hn := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hβ1 : 1 ≤ β := by
    have h := hβ ⟨0, hn⟩ ⟨0, hn⟩
    rw [hU.diag] at h
    simpa using h
  obtain ⟨-, -, hΛ, hρm1, -, -⟩ := rows_facts hskew hup hconn hwild sd hgram hU hcox hroots hβ hp0 hm0
  obtain ⟨D, -, hD⟩ := adjM0 hskew hup hconn hwild sd
  obtain ⟨hD0, hx0, hw0, hxmax, hwmax⟩ := max_rows_X hgram hU sd hD hpmax hmmax hp0 hm0
  obtain ⟨σ, ε, hσ, hε, hψ⟩ := psiX_phiU hgram hU sd hD hD0 hx0 hw0 ht htq
  set a' := |xX sd L rp| with ha'def
  set b := |wX sd L rm| with hbdef
  have ha' : 0 < a' := abs_pos.2 hx0
  have hb : 0 < b := abs_pos.2 hw0
  obtain ⟨j, hj, hgood⟩ := exists_good_grid hskew hup sd (div_pos hb ha') ht htq
  set s := t ^ j with hsdef
  set u := b / a' / s ^ 2 with hudef
  have hs0 : 0 < s := pow_pos ht j
  have hu : 0 < u := by positivity
  have ht1 : 1 < t := by
    by_contra h; push Not at h
    have := pow_le_one₀ ht.le h (n := 2 * n + 1); linarith
  have hs1 : 1 ≤ s := one_le_pow₀ ht1.le
  have hsρ : s ≤ sd.ρ := by rw [← htq]; exact pow_le_pow_right₀ ht1.le (by omega)
  set δ := Real.log sd.ρ / (2 * (2 * n + 1)) with hδdef
  have hδ : 0 < δ := by have := Real.log_pos hρ1; positivity
  set κ := sd.ρ ^ (n - 1) * |D| * s * a' with hκdef
  have hκ : 0 < κ := by have := abs_pos.2 hD0; positivity
  -- the seed weights
  have hwt : ∀ i k, |B i k| ≤ (wT n β : ℤ) := by
    set c := reflProd (U + Uᵀ) simple with hc
    set Q' := quiverOfGram U with hQ'
    have hcU : companion Q' = U := companion_quiverOfGram hU
    have hβ' : ∀ i k, |Q' i k| ≤ β := Caps.quiverOfGram_abs_le hβ
    have hcQ : reflProd (companion Q' + (companion Q')ᵀ) simple = c := by rw [hcU]
    have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B) hU hgram
    have hcharp : (coxeter B).charpoly = c.charpoly := charpoly_eq_of_conj hdetL hcox
    have htr : trace c ≤ n * (1 + β) ^ n := by
      simp only [Matrix.trace, Matrix.diag]
      calc ∑ i, c i i ≤ ∑ i, |c i i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ _i : Fin n, ((1 + β) ^ n : ℤ) := Finset.sum_le_sum fun i _ => by
            have := cox_abs_le hβ' i i; rwa [hcQ] at this
        _ = n * (1 + β) ^ n := by simp
    have hsum := sum_sq_le_trace hskew hup
    rw [trace_eq_of_charpoly_eq hcharp] at hsum
    exact weights_le hskew (by unfold wT; push_cast; linarith)
  obtain ⟨w0, hw0', hP0, hheight⟩ := heights_X hskew hup hconn hwild sd hwt hu hδ hgood
  have hψ' : ∀ v, ev (psiX U rp rm σ ε j t) v = κ * ev (phiU sd u) (L *ᵥ v) := by
    intro v; rw [hψ j v, hudef, div_div]
  refine ⟨σ, ε, j, κ, u, hσ, hε, hj, hκ, hu, hgood, hψ', w0, hw0', hP0, fun e i => ?_⟩
  -- the lower bound of `D`
  set r : Fin n := ⟨0, hn⟩
  set yy := sd.ym r * sd.yp r with hyydef
  have hyy : 0 < yy := mul_pos (sd.ym_pos r) (sd.yp_pos r)
  have hDiag := adjM0_diag_ge hskew hup sd hconn r
  rw [hD] at hDiag
  set W := (sd.ρ⁻¹ / (1 + sd.ρ)) ^ (n - 1) with hWdef
  have hW : 0 < W := by positivity
  have hDy : W ≤ D * yy := by rw [hyydef, ← mul_assoc]; exact hDiag
  have hDpos : 0 < D := by
    by_contra h; push Not at h
    have : D * yy ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hyy.le
    linarith
  have hWinv : W⁻¹ = (sd.ρ * (1 + sd.ρ)) ^ (n - 1) := by
    rw [hWdef, ← inv_pow]; congr 1; field_simp
  -- Leibniz: `|D| b a' ≤ n! (2β)^n`
  have hLeib : D * (b * a') ≤ n.factorial * (2 * β) ^ n := by
    have h := abs_adj_MUX_le hρ1.le hβ1 hβ rm rp (U := U)
    rw [adjMU hgram hU sd hD, abs_mul, abs_mul, abs_of_pos hDpos] at h
    rw [ha'def, hbdef]; linarith
  -- `a' b ≤ X₀ · yy`
  set X0 := (n.factorial : ℝ) * (2 * β) ^ n * (sd.ρ * (1 + sd.ρ)) ^ (n - 1) with hX0
  have hab : a' * b ≤ X0 * yy := by
    have h1 : a' * b ≤ n.factorial * (2 * β) ^ n / D := by
      rw [le_div_iff₀ hDpos]; linarith
    have h2 : (n.factorial : ℝ) * (2 * β) ^ n / D ≤ X0 * yy := by
      rw [div_le_iff₀ hDpos, hX0, ← hWinv]
      have hfb : 0 ≤ (n.factorial : ℝ) * (2 * β) ^ n := by positivity
      have : (n.factorial : ℝ) * (2 * β) ^ n * W⁻¹ * yy * D =
          (n.factorial : ℝ) * (2 * β) ^ n * (W⁻¹ * (D * yy)) := by ring
      rw [this]
      have h3 : 1 ≤ W⁻¹ * (D * yy) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hW, one_mul]; exact hDy
      nlinarith
    linarith
  -- the start height
  obtain ⟨hl1, hl2⟩ := ell_L_le hgram hU sd hβ (a := a') (b := b) hxmax hwmax e
  have hphi_le : |ev (phiU sd u) (L *ᵥ simple e)| ≤ n * β * (b + u * a') := by
    have hev : ev (phiU sd u) (L *ᵥ simple e) =
        ev (ellP sd) (L *ᵥ simple e) - u * ev (ellM sd) (L *ᵥ simple e) := by
      rw [ev_phiU, ev_qF_eq hskew hup hconn hwild sd, ev_pF_eq hskew hup hconn hwild sd]; ring
    rw [hev]
    calc |ev (ellP sd) (L *ᵥ simple e) - u * ev (ellM sd) (L *ᵥ simple e)|
        ≤ |ev (ellP sd) (L *ᵥ simple e)| + u * |ev (ellM sd) (L *ᵥ simple e)| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos hu]
      _ ≤ n * β * b + u * (n * β * a') := by gcongr
      _ = n * β * (b + u * a') := by ring
  -- `b + u a' = √u √(a' b) (s + s⁻¹)`
  have hsq : Real.sqrt u * Real.sqrt (a' * b) = b / s := by
    rw [← Real.sqrt_mul hu.le]
    have : u * (a' * b) = (b / s) ^ 2 := by rw [hudef]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have hid : b + u * a' = Real.sqrt u * Real.sqrt (a' * b) * (s + s⁻¹) := by
    rw [hsq, hudef]; field_simp
  have hsqab : Real.sqrt (a' * b) ≤ Real.sqrt X0 * Real.sqrt yy := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hab
  -- the height of the chamber
  have hhe := hheight r i
  set m := min δ 2 with hm
  have hm0 : 0 < m := lt_min hδ (by norm_num)
  set C1 := 2 * sd.ρ ^ (n - 1) * ((1 + δ) / δ) * (1 + (wT n β : ℝ)) ^ n with hC1
  set hi := ev (phiU sd u) (w0 *ᵥ simple i) with hhi
  have hxi := xi_le hn hβ1 hρ1 hΛ hρm1 hs1 hsρ
  rw [← hδdef, ← hm, ← hX0] at hxi
  have hmain : |ev (phiU sd u) (L *ᵥ simple e)| ≤ 2 ^ XN n β * hi := by
    have hnb : 0 ≤ (n : ℝ) * β := by positivity
    have hss : 0 ≤ s + s⁻¹ := by positivity
    have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
    have hY : Real.sqrt u * Real.sqrt yy ≤ C1 * hi / m := by
      rw [le_div_iff₀ hm0]
      calc Real.sqrt u * Real.sqrt yy * m = Real.sqrt u * m * Real.sqrt yy := by ring
        _ ≤ C1 * hi := by rw [hC1]; exact hhe
    have hhi0 : 0 ≤ hi := by
      have hpos : 0 < Real.sqrt u * m * Real.sqrt yy := by
        have := Real.sqrt_pos.2 hu; have := Real.sqrt_pos.2 hyy; positivity
      have hC10 : 0 < C1 := by rw [hC1]; positivity
      by_contra h; push Not at h
      have : C1 * hi < 0 := mul_neg_of_pos_of_neg hC10 h
      linarith [hhe]
    calc |ev (phiU sd u) (L *ᵥ simple e)| ≤ n * β * (b + u * a') := hphi_le
      _ = (n * β) * (s + s⁻¹) * (Real.sqrt u * Real.sqrt (a' * b)) := by rw [hid]; ring
      _ ≤ (n * β) * (s + s⁻¹) * (Real.sqrt u * (Real.sqrt X0 * Real.sqrt yy)) := by gcongr
      _ = (n * β) * (s + s⁻¹) * Real.sqrt X0 * (Real.sqrt u * Real.sqrt yy) := by ring
      _ ≤ (n * β) * (s + s⁻¹) * Real.sqrt X0 * (C1 * hi / m) := by gcongr
      _ = (n * β) * (s + s⁻¹) * Real.sqrt X0 * C1 / m * hi := by ring
      _ ≤ 2 ^ XN n β * hi := mul_le_mul_of_nonneg_right hxi hhi0
  rw [hψ' (simple e), abs_mul, abs_of_pos hκ]
  calc κ * |ev (phiU sd u) (L *ᵥ simple e)| ≤ κ * (2 ^ XN n β * hi) := mul_le_mul_of_nonneg_left hmain hκ.le
    _ = 2 ^ XN n β * (κ * hi) := by ring

/-- **Theorem X′: the drop-in replacement for `wild_frame_rows`.** At the balanced grid functional `psiX` with
maximizing rows, some signs and grid index give a target chamber `w₀` and functional `φ_t` with the descent setting
at the height floor `hminX β ψ = Σ_a |ψ(e_a)| / (n · 2^{XN n β})`, `ψ = φ_t ∘ L`, a valid start, and the triangular
obtuse order of every chamber basis (`chamber_order`). -/
theorem wild_frame_X (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {β : ℕ} (hβ : ∀ i k, |U i k| ≤ β)
    {rp rm : Fin n}
    (hpmax : ∀ r a, |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a|)
    (hmmax : ∀ r a, |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) r a| ≤
      |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a|)
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) :
    ∃ (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∃ (w0 : Mat n) (φt : Fin n → ℝ), Lin28.Setting B φt w0 (hminX β (psiX U rp rm σ ε j t)) ∧
        (∀ v, ev (psiX U rp rm σ ε j t) v = ev φt (L *ᵥ v)) ∧
        DInv B φt (tr L (startU (psiX U rp rm σ ε j t))) ∧
        ∀ (Γ : Fin n → Vec n) (π : Equiv.Perm (Fin n)), (∀ i, L *ᵥ Γ i = w0 *ᵥ simple (π i)) →
          ∃ π' : Equiv.Perm (Fin n),
            IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) ∧
            (∀ a b, a < b → ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) a b ≤ 0) ∧
            ∀ v, IsRealRoot (U + Uᵀ) v →
              IsRealRoot (cartan (quiverOfGram ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π'))))
                ((colMat (Γ ∘ π'))⁻¹ *ᵥ v) := by
  have hn := pos_of_spectralData sd
  obtain ⟨σ, ε, j, κ, u, hσ, hε, hj, hκ, hu, hgood, hψ, w0, hw0, hP0, hcap⟩ :=
    caps_X hskew hup hconn hwild sd hgram hU hcox hroots ht htq hβ hpmax hmmax hp0 hm0
  refine ⟨σ, ε, j, hσ, hε, hj, ?_⟩
  set ψ := psiX U rp rm σ ε j t with hψdef
  set φt : Fin n → ℝ := κ • phiU sd u with hφt
  have hfn : ∀ v, ev ψ v = ev φt (L *ᵥ v) := fun v => by rw [hψ v, hφt, ev_smul_fun]
  have hδ : 0 < Real.log sd.ρ / (2 * (2 * n + 1)) := by have := Real.log_pos sd.one_lt; positivity
  have hugen : ∀ x, tu sd x ≠ u := by
    intro x h; have := hgood x; rw [h, sub_self, abs_zero] at this; linarith
  have hgenφ := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hPt : PosSys B φt = PosSys B (phiU sd u) := by
    ext v
    simp only [PosSys, Set.mem_setOf_eq, hφt, ev_smul_fun]
    exact and_congr Iff.rfl (mul_pos_iff_of_pos_left hκ)
  have hP' : PosSys B φt = WPos B w0 := hPt.trans hP0
  set S := ∑ a, |ev ψ (simple a)| with hSdef
  have hψ0 : ev ψ (simple i0) ≠ 0 := by
    rw [hfn, hφt, ev_smul_fun]
    exact mul_ne_zero hκ.ne' (hgenφ _ (hroots i0))
  have hSpos : 0 < S :=
    lt_of_lt_of_le (abs_pos.2 hψ0) (Finset.single_le_sum (f := fun a => |ev ψ (simple a)|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ i0))
  set hm := hminX β ψ with hmdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_eq : hm = S / ((n : ℝ) * 2 ^ XN n β) := rfl
  have hmpos : 0 < hm := by rw [hm_eq]; positivity
  have hsimple' : ∀ i, hm ≤ ev φt (w0 *ᵥ simple i) := by
    intro i
    rw [hm_eq, div_le_iff₀ (by positivity), hφt, ev_smul_fun]
    calc S ≤ ∑ _a : Fin n, 2 ^ XN n β * (κ * ev (phiU sd u) (w0 *ᵥ simple i)) :=
          Finset.sum_le_sum fun a _ => hcap a i
      _ = κ * ev (phiU sd u) (w0 *ᵥ simple i) * (n * 2 ^ XN n β) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hs : Lin28.Setting B φt w0 hm :=
    ⟨hskew, hw0, hP', hmpos, by rw [hP']; exact Accel.height_ge_of_simple hskew hmpos.le hsimple'⟩
  have hd0 := TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgenL hκ hu hugen hψ
  have hd0' : DInv B φt (fun a => L *ᵥ normPos ψ (simple a)) :=
    ⟨fun a => by rw [hPt]; exact hd0.pos a, hd0.unimod, hd0.gen⟩
  exact ⟨w0, φt, hs, hfn, hd0', fun Γ π hΓ =>
    chamber_order hskew hup hconn hwild sd hu hugen hw0 hP0 hgram hU hroots hΓ⟩

end Main

end QuiverMutation.E2E.A
