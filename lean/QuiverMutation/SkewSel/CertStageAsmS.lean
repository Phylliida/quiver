import QuiverMutation.SkewSel.CapsClosedS
import QuiverMutation.SkewSel.GsetS

/-!
# The certificate facts at a species seed order (species `CertStage.CertFacts` / `cert_stage`)

Setting of `select_stageS` and of `caps_closedS`, with the slice-chamber frame `w₀` of a section `k` of `B0`
(`SecFrameS d0 B0 k w₀`, e.g. from `gstarS`) whose simple roots have `φ_u`-heights at least `√u · g₀`,
`g₀ = min(δ,2) √(KgS n (wT n β) D · |ℓ⁺·y⁺|)`, and input-frame vectors `Γ` with `L Γ_i = w₀ e_{π i}`.

`cert_factsS`: for the order `π'` of `chamber_orderS` and `P = colMat (Γ ∘ π')`,
* the Gram matrix is acyclic, `det P = ±1`, and every `P⁻¹ Φ_in^m e_k` is a real root of the Gram quiver;
* (entry caps) `|(P⁻¹ Φ_in^m e_k)_i| ≤ ρ^{|m|} · BnCS n β D` for all `m ∈ ℤ`;
* (signs) at every `m ∈ ℕ` with `cCⁿ ρ² < ρ^{2m}` the sign pattern of the coordinates `P⁻¹ Φ_in^m e_k` is the
  sign pattern of `ℓ⁺(L e_k)` (the pattern certified by `select_stageS`).
These are the hypotheses `hG'`, `hdet`, `hcap`, `hroots`, `hst` (with `g = 1`) of `certStageCS_complete`.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ}

/-- **The certificate facts at a species seed order.** -/
theorem cert_factsS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (hd : IsSymz d B') (hprod : ∏ i, d i = ∏ i, d0 i)
    (hS : SeedHypsS d0 d B0 B' σ L) {β D : ℕ}
    (hβ : ∀ i j, |B' i j| ≤ β) (hD : ∀ i, d i ≤ D) {Bs : List (Matrix (Fin n) (Fin n) ℤ)}
    (hBs : ∀ (μ : ℝ) (i k : Fin n), adjugate (scalar (Fin n) μ - toReal (coxeterAtS B' σ)) i k =
      ∑ m ∈ Finset.range Bs.length, ((Bs.getD m 0) i k : ℝ) * μ ^ m)
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {rp rm : Fin n}
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)) rm a ≠ 0)
    {σs ε : ℤ} {κ A : ℝ} (hσ : σs = 1 ∨ σs = -1) (hε : ε = 1 ∨ ε = -1) (hκ : 0 < κ) (hA : 0 < A)
    (hψ : ∀ (j : ℕ) (v : Vec n), ev ((σs : ℝ) • Exact.psiF Bs rp rm ε (2 * n + 1) j t) v =
      (t ^ j * κ) * ev (phiUS d0 sd (A / (t ^ j) ^ 2)) (L *ᵥ v))
    {j : ℕ} (hj : j ≤ 2 * n) {k : Fin n → ℤ} {w0 : Mat n} (hk : IsSection B0 k) (hw0 : SecFrameS d0 B0 k w0)
    (hh : ∀ v, min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
        Real.sqrt (KgS n (wT n β) D * |ellPS d0 sd ⬝ᵥ sd.yp|) ≤
      ev (phiUS d0 sd (A / (t ^ j) ^ 2)) (w0 *ᵥ simple v) / Real.sqrt (A / (t ^ j) ^ 2))
    {Γ : Fin n → Vec n} {π : Equiv.Perm (Fin n)} (hΓ : ∀ i, L *ᵥ Γ i = w0 *ᵥ simple (π i)) :
    ∃ π' : Equiv.Perm (Fin n),
      IsAcyclicGramS (fun a => gramAt (companionAtS d B' σ) Γ π' a a) (gramAt (companionAtS d B' σ) Γ π') ∧
      IsUnit (colMat (Γ ∘ π')).det ∧
      (∀ (m : ℤ) (k' : Fin n), IsRealRoot (cartan (quiverOfGramS
          (fun a => gramAt (companionAtS d B' σ) Γ π' a a) (gramAt (companionAtS d B' σ) Γ π')))
        ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPowS (relabel σ B') m *ᵥ simple k'))) ∧
      (∀ (m : ℤ) (k' i : Fin n),
        |((((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPowS (relabel σ B') m *ᵥ simple k')) i : ℤ) : ℝ)| ≤
          sd.ρ ^ m.natAbs * BnCS n β D) ∧
      ∀ m : ℕ, cC n β ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m) →
        (fun k' => if Nonneg ((1 : ℤ) • ((colMat (Γ ∘ π'))⁻¹ *ᵥ
            (coxPowS (relabel σ B') (m : ℤ) *ᵥ simple k'))) then (1 : ℤ) else -1) =
          fun k' => if 0 < ev (ellPS d0 sd) (L *ᵥ simple k') then 1 else -1 := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  obtain ⟨π', hG', hdetP, hroots⟩ := chamber_orderS h0 hup hd hprod hS hk hw0 hΓ
  obtain ⟨hsep, hne, hcapk⟩ := caps_closedS h0 hup hconn hwild sd hS hd hβ hD hBs ht htq hp0 hm0 hσ hε hκ hA hψ hj
  obtain ⟨-, hΛ, hρm1, hbdP⟩ := rows_factsS h0 hup hconn hwild sd hS hβ hp0
  obtain ⟨-, hbdM⟩ := rows_facts_minusS h0 hup hconn hwild sd hS hβ hm0
  refine ⟨π', hG', hdetP, hroots, ?_⟩
  set P := colMat (Γ ∘ π') with hPdef
  set lamP : Fin n → ℝ := fun k => adjugate (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)) rp k
  set lamM : Fin n → ℝ := fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)) rm k
  set lp : Fin n → ℝ := fun k => (σs : ℝ) * lamP k with hlpdef
  set lm : Fin n → ℝ := fun k => ((σs * ε : ℤ) : ℝ) * lamM k with hlmdef
  have hlpk : ∀ k, lp k = κ * ev (ellPS d0 sd) (L *ᵥ simple k) := fun k => (hsep k).1
  have hlmk : ∀ k, lm k = -(κ * A * ev (ellMS d0 sd) (L *ᵥ simple k)) := fun k => (hsep k).2
  have hevp : ∀ v, ev lp v = κ * ev (ellPS d0 sd) (L *ᵥ v) := fun v => by
    rw [Caps.ev_mulVec_expand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hlpk]; ring
  have hevm : ∀ v, ev lm v = -(κ * A) * ev (ellMS d0 sd) (L *ᵥ v) := fun v => by
    rw [Caps.ev_mulVec_expand, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hlmk]; ring
  have hcoxL : ∀ v, L *ᵥ ((coxUnitS (relabel σ B')).val *ᵥ v) = coxeter B0 *ᵥ (L *ᵥ v) := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, hS.coxeter]; rfl
  have hlp : ∀ v, ev lp ((coxUnitS (relabel σ B')).val *ᵥ v) = sd.ρ * ev lp v := fun v => by
    rw [hevp, hevp, hcoxL, ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec, ellPS_coxeter h0 hup sd]
    ring
  have hlm : ∀ v, ev lm ((coxUnitS (relabel σ B')).val *ᵥ v) = sd.ρ⁻¹ * ev lm v := fun v => by
    rw [hevm, hevm, hcoxL, ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec, ellMS_coxeter h0 hup sd]
    ring
  -- the grid point and the height floor
  have ht1 : 1 < t := by
    by_contra h'; push Not at h'
    have : t ^ (2 * n + 1) ≤ 1 := pow_le_one₀ ht.le h'
    linarith
  set s := t ^ j with hsdef
  have hs1 : 1 ≤ s := one_le_pow₀ ht1.le
  have hsρ : s ≤ sd.ρ := by rw [← htq]; exact pow_le_pow_right₀ ht1.le (by omega)
  have hs0 : 0 < s := by linarith
  set u := A / s ^ 2 with hudef
  have hu : 0 < u := by positivity
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  set E := |ellPS d0 sd ⬝ᵥ sd.yp| with hEdef
  have hE : 0 < E := abs_pos.2 (axisFactsS h0 hup hconn hwild sd).ellP_yp.ne'
  set δ := Real.log sd.ρ / (2 * (2 * n + 1)) with hδdef
  have hδ : 0 < δ := by have := Real.log_pos hρ1; positivity
  set g0 := min δ 2 * Real.sqrt (KgS n (wT n β) D * E) with hg0
  have hg0pos : 0 < g0 := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos (KgS_pos n _ D hn) hE))
  set hmin := s ^ 2 * κ * (Real.sqrt u * g0) with hhmin
  have hmin0 : 0 < hmin := by positivity
  have hψg : ∀ v : Vec n, s ^ 2 * ev lp v + ev lm v = s ^ 2 * κ * ev (phiUS d0 sd u) (L *ᵥ v) := by
    intro v
    rw [hevp, hevm, ev_phiUS_split, hudef]
    field_simp
    ring
  have hpos : ∀ a, hmin ≤ s ^ 2 * ev lp (P *ᵥ simple a) + ev lm (P *ᵥ simple a) := by
    intro a
    rw [hψg, colMat_mulVec_simple, Function.comp_apply, hΓ]
    have h1 := hh (π (π' a))
    rw [le_div_iff₀ hsu] at h1
    rw [hhmin]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_comm g0 (Real.sqrt u)]
  have hpos' : ∀ a, 0 < s ^ 2 * ev lp (P *ᵥ simple a) + ev lm (P *ᵥ simple a) :=
    fun a => lt_of_lt_of_le hmin0 (hpos a)
  have hsym := quiverOfGram_isSymzS hG'
  have hgs := fun (m : ℤ) k' => gset_coreS hdetP hsym hρ0 hlp hlm hmin0.le hpos hpos' m k' (hroots m k')
  have hσabs : |(σs : ℝ)| = 1 := by rcases hσ with h' | h' <;> simp [h']
  have hσεabs : |((σs * ε : ℤ) : ℝ)| = 1 := by
    rcases hσ with h' | h' <;> rcases hε with h'' | h'' <;> simp [h', h'']
  have habs1 : ∀ k', |lp k'| = |lamP k'| := fun k' => by
    simp only [lp]; rw [abs_mul, hσabs, one_mul]
  have habs2 : ∀ k', |lm k'| = |lamM k'| := fun k' => by
    simp only [lm]; rw [abs_mul, hσεabs, one_mul]
  constructor
  · -- the entry caps
    intro m k' i
    have hx := (hgs m k').2.2.2.2 i
    have hρm : sd.ρ ^ m ≤ sd.ρ ^ m.natAbs := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hρ1.le Int.le_natAbs
    have hρm' : sd.ρ ^ (-m) ≤ sd.ρ ^ m.natAbs := by
      rw [← zpow_natCast, ← Int.natAbs_neg]; exact zpow_le_zpow_right₀ hρ1.le Int.le_natAbs
    have hzp : 0 < sd.ρ ^ m := zpow_pos hρ0 m
    have hzm : 0 < sd.ρ ^ (-m) := zpow_pos hρ0 (-m)
    have hs2 : 0 < s ^ 2 := by positivity
    have htri : |s ^ 2 * sd.ρ ^ m * lp k' + sd.ρ ^ (-m) * lm k'| ≤
        sd.ρ ^ m.natAbs * (s ^ 2 * |lp k'| + |lm k'|) := by
      calc |s ^ 2 * sd.ρ ^ m * lp k' + sd.ρ ^ (-m) * lm k'|
          ≤ |s ^ 2 * sd.ρ ^ m * lp k'| + |sd.ρ ^ (-m) * lm k'| := abs_add_le _ _
        _ = s ^ 2 * sd.ρ ^ m * |lp k'| + sd.ρ ^ (-m) * |lm k'| := by
            rw [abs_mul (s ^ 2 * sd.ρ ^ m), abs_mul (sd.ρ ^ (-m)), abs_of_pos (mul_pos hs2 hzp),
              abs_of_pos hzm]
        _ ≤ s ^ 2 * sd.ρ ^ m.natAbs * |lp k'| + sd.ρ ^ m.natAbs * |lm k'| := by gcongr
        _ = _ := by ring
    have hcap : s ^ 2 * |lp k'| + |lm k'| ≤ hmin * BnCS n β D := by
      have hid : s ^ 2 * |lp k'| + |lm k'| = s ^ 2 * κ *
          (|ev (ellPS d0 sd) (L *ᵥ simple k')| + u * |ev (ellMS d0 sd) (L *ᵥ simple k')|) := by
        rw [hlpk, hlmk, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hA, hudef]
        field_simp
      have hk' := hcapk k'
      rw [hid, hhmin]
      calc s ^ 2 * κ * (|ev (ellPS d0 sd) (L *ᵥ simple k')| + u * |ev (ellMS d0 sd) (L *ᵥ simple k')|)
          ≤ s ^ 2 * κ * (Real.sqrt u * g0 * BnCS n β D) := by
            gcongr
            calc _ ≤ _ := hk'
              _ = Real.sqrt u * g0 * BnCS n β D := by
                rw [hg0, Real.sqrt_mul (KgS_pos n _ D hn).le]; ring
        _ = s ^ 2 * κ * (Real.sqrt u * g0) * BnCS n β D := by ring
    have hfin : |((((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPowS (relabel σ B') m *ᵥ simple k')) i : ℤ) : ℝ)| * hmin ≤
        sd.ρ ^ m.natAbs * BnCS n β D * hmin := by
      calc _ ≤ _ := hx
        _ ≤ sd.ρ ^ m.natAbs * (s ^ 2 * |lp k'| + |lm k'|) := htri
        _ ≤ sd.ρ ^ m.natAbs * (hmin * BnCS n β D) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right hfin hmin0
  · -- the signs
    intro m hthr
    have hpat := signs_gsetS hdetP hsym hρ0 hlp hlm hpos' (m : ℤ) (fun k' => hroots m k') (g := 1) (Or.inl rfl)
    rw [hpat]
    funext k'
    have hC1 : 1 ≤ cC n β := by
      unfold cC
      have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
      have h2 : (1 : ℝ) ≤ cBound n β ^ n := one_le_pow₀ (one_le_cBound n β)
      nlinarith
    have hC0 : 0 < cC n β := by linarith
    have hlamP0 : 0 < |lamP k'| := by
      by_contra h'; push Not at h'
      have h0' : |lamP k'| = 0 := le_antisymm h' (abs_nonneg _)
      have := (hbdP k').1; simp only [lamP] at h0'; rw [h0', zero_mul] at this; linarith
    have hbig : |lm k'| < s ^ 2 * sd.ρ ^ (2 * (m : ℤ)) * |lp k'| := by
      rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, habs1, habs2]
      obtain ⟨hl1, -⟩ := hbdP k'
      obtain ⟨-, hu2⟩ := hbdM k'
      have hCn : cC n β ^ n = cC n β * cC n β ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hρ2 : 1 ≤ sd.ρ ^ 2 := one_le_pow₀ hρ1.le
      have hθ1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
      calc |lamM k'| ≤ cC n β := hu2
        _ ≤ cC n β * (|lamP k'| * cC n β ^ (n - 1)) := le_mul_of_one_le_right hC0.le hl1
        _ = cC n β ^ n * |lamP k'| := by rw [hCn]; ring
        _ ≤ cC n β ^ n * sd.ρ ^ 2 * |lamP k'| := by
            have h' := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ cC n β ^ n * |lamP k'|)
            linarith
        _ < sd.ρ ^ (2 * m) * |lamP k'| := mul_lt_mul_of_pos_right hthr hlamP0
        _ ≤ s ^ 2 * sd.ρ ^ (2 * m) * |lamP k'| := by
            have : 0 ≤ sd.ρ ^ (2 * m) * |lamP k'| := by positivity
            rw [mul_assoc]; exact le_mul_of_one_le_left this hθ1
    have hiff := pos_iff_of_big hbig
    rw [one_mul]
    by_cases hc : 0 < ev (ellPS d0 sd) (L *ᵥ simple k')
    · rw [if_pos hc, if_pos (hiff.2 (by rw [hlpk]; exact mul_pos hκ hc))]
    · rw [if_neg hc, if_neg (fun h' => hc (by
        have := hiff.1 h'; rw [hlpk] at this; exact pos_of_mul_pos_right this hκ.le))]

/-! ### The certificate stage -/

/-- The cap of the certificate search. -/
def XcS (n β D : ℕ) : ℕ := (Caps.LamN n β ^ 2 * cCN n β ^ n) ^ 2 * BnCS n β D

/-- The number of doubling rounds of the certificate search. -/
def fuelS (n β : ℕ) : ℕ := Nat.size (CertStage.mStar n β)

/-- **The certificate stage at a species seed order** (species `CertStage.cert_stage`). In the setting of
`select_stageS` (seed hypotheses at the order `σ`, input entries `≤ β`, both symmetrizers `≤ D`) with
`t^{2n+1} = ρ`, there are adjugate rows `r₊, r₋`, signs `σs, ε` and a grid index `j ≤ 2n` such that, for
`ψ = σs ψ_j` (`Exact.psiF` with the computed adjugate coefficients `LinAlg.adjC`):
* (ACCEL-R input) `ψ = η φ_u ∘ L` with `η, u > 0`, `φ_u` generic, its chamber is `w₀Δ⁺`, the heights of the simple
  roots `w₀ e_v` are at least `hh > 0`, and `|ψ(e_a)| ≤ η hh BnCS n β D` (the hypotheses of `accel_input_good_atS`);
* (certificate) if the order passes the `λ₊` test of `select_stageS` (`StOk` of the signs of `ℓ⁺(L e_a)`), then
  for every `Γ` with `L Γ_i = w₀ e_{π i}` (the simple system returned by ACCEL-R, in input coordinates) the
  certificate stage `certStageCS d B' σ Φ_in (XcS n β D) (fuelS n β) Γ` returns `true`. -/
theorem cert_stageS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (hd : IsSymz d B') (hprod : ∏ i, d i = ∏ i, d0 i)
    (hS : SeedHypsS d0 d B0 B' σ L) {β D : ℕ} (hβ : ∀ i j, |B' i j| ≤ β) (hD : ∀ i, d i ≤ D)
    (hD0 : ∀ i, d0 i ≤ D) {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) :
    ∃ (rp rm : Fin n) (σs ε : ℤ) (j : ℕ) (w0 : Mat n), (σs = 1 ∨ σs = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      (∃ η u hh : ℝ, 0 < η ∧ 0 < u ∧ 0 < hh ∧
        (∀ v : Vec n, ev ((σs : ℝ) • Exact.psiF (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (2 * n + 1) j t) v =
          η * ev (phiUS d0 sd u) (L *ᵥ v)) ∧
        Generic B0 (phiUS d0 sd u) ∧ IsW (cartan B0) w0 ∧ PosSys B0 (phiUS d0 sd u) = WPos B0 w0 ∧
        (∀ v, hh ≤ ev (phiUS d0 sd u) (w0 *ᵥ simple v)) ∧
        ∀ a, |ev ((σs : ℝ) • Exact.psiF (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (2 * n + 1) j t)
          (simple a)| ≤ η * hh * BnCS n β D) ∧
      (StOk (companionAtS d B' σ) (fun a => if 0 < ev (ellPS d0 sd) (L *ᵥ simple a) then 1 else -1) →
        ∀ (Γ : Fin n → Vec n) (π : Equiv.Perm (Fin n)), (∀ i, L *ᵥ Γ i = w0 *ᵥ simple (π i)) →
          (certStageCS d B' σ (coxeterAtS B' σ) (XcS n β D) (fuelS n β) Γ).val = true) := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hBs := fun μ i k => adjugate_scalar_sub_eq (coxeterAtS B' σ) μ i k
  obtain ⟨⟨rp, hp0⟩, ⟨rm, hm0⟩⟩ := exists_nonzero_rowsS h0 hup sd hconn hwild hS.det hS.coxeter
  obtain ⟨σs, ε, κ, A, hσ, hε, hκ, hA, hψ⟩ :=
    psiF_phiUS h0 hup hconn hwild sd hS.det hS.coxeter hBs ht htq hp0 hm0
  obtain ⟨j, hj, hgood⟩ := exists_good_gridS h0 hup sd hA ht htq
  have hβ0 := seed_weightsS h0 hup hS hβ
  set u := A / (t ^ j) ^ 2 with hudef
  have hu : 0 < u := by positivity
  set δ := Real.log sd.ρ / (2 * (2 * n + 1)) with hδdef
  have hδ : 0 < δ := by have := Real.log_pos hρ1; positivity
  obtain ⟨k, w0, hk, hw0, hPos, hheights⟩ := gstarS h0 hup hconn hwild sd hβ0 hD0 hu hδ hgood
  obtain ⟨hsep, hne, hcapk⟩ := caps_closedS h0 hup hconn hwild sd hS hd hβ hD hBs ht htq hp0 hm0 hσ hε hκ hA
    hψ hj
  have hugen : ∀ x, tuS d0 sd x ≠ u := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  set E := |ellPS d0 sd ⬝ᵥ sd.yp| with hEdef
  have hE : 0 < E := abs_pos.2 (axisFactsS h0 hup hconn hwild sd).ellP_yp.ne'
  set g0 := min δ 2 * Real.sqrt (KgS n (wT n β) D * E) with hg0
  have hg0pos : 0 < g0 := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos (KgS_pos n _ D hn) hE))
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hη : 0 < t ^ j * κ := by positivity
  refine ⟨rp, rm, σs, ε, j, w0, hσ, hε, hj, ⟨t ^ j * κ, u, Real.sqrt u * g0, hη, hu, mul_pos hsu hg0pos,
    hψ j, generic_phiUS h0 hup sd (axisFactsS h0 hup hconn hwild sd) hu hugen, hw0.1, hPos, fun v => ?_,
    fun a => ?_⟩, ?_⟩
  · have := hheights v
    rw [le_div_iff₀ hsu] at this; linarith [mul_comm g0 (Real.sqrt u)]
  · rw [hψ j, ev_phiUS_split, abs_mul, abs_of_pos hη]
    have h1 : |ev (ellPS d0 sd) (L *ᵥ simple a) - u * ev (ellMS d0 sd) (L *ᵥ simple a)| ≤
        |ev (ellPS d0 sd) (L *ᵥ simple a)| + u * |ev (ellMS d0 sd) (L *ᵥ simple a)| := by
      calc _ ≤ |ev (ellPS d0 sd) (L *ᵥ simple a)| + |u * ev (ellMS d0 sd) (L *ᵥ simple a)| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_of_pos hu]
    have h2 := hcapk a
    have h3 : Real.sqrt u * Real.sqrt E * (min δ 2 * Real.sqrt (KgS n (wT n β) D) * (BnCS n β D : ℝ)) =
        Real.sqrt u * g0 * BnCS n β D := by
      rw [hg0, Real.sqrt_mul (KgS_pos n _ D hn).le]; ring
    rw [h3] at h2
    calc t ^ j * κ * |ev (ellPS d0 sd) (L *ᵥ simple a) - u * ev (ellMS d0 sd) (L *ᵥ simple a)|
        ≤ t ^ j * κ * (Real.sqrt u * g0 * BnCS n β D) := by gcongr; exact h1.trans h2
      _ = _ := by ring
  · intro hst Γ π hΓ
    have hh : ∀ v, min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
        Real.sqrt (KgS n (wT n β) D * |ellPS d0 sd ⬝ᵥ sd.yp|) ≤
        ev (phiUS d0 sd (A / (t ^ j) ^ 2)) (w0 *ᵥ simple v) / Real.sqrt (A / (t ^ j) ^ 2) := hheights
    obtain ⟨π', hG', hdetP, hroots, hEnt, hsigns⟩ := cert_factsS h0 hup hconn hwild sd hd hprod hS hβ hD hBs
      ht htq hp0 hm0 hσ hε hκ hA hψ hj hk hw0 hh hΓ
    -- the threshold
    obtain ⟨-, hΛ, hρm1, -⟩ := rows_factsS h0 hup hconn hwild sd hS hβ hp0
    have hC1 : 1 ≤ cC n β := by
      unfold cC
      have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
      have h2 : (1 : ℝ) ≤ cBound n β ^ n := one_le_pow₀ (one_le_cBound n β)
      nlinarith
    have hthr : cC n β ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * CertStage.mStar n β) := by
      have hΛ0 : (0 : ℝ) ≤ Caps.LamN n β := Nat.cast_nonneg _
      have := CertStage.thr_of_ge (M := cCN n β ^ n * (Caps.LamN n β + 1) ^ (n - 1)) hρ1 hC1 hΛ0 hρm1
        (by rw [cC_eq]; push_cast; exact le_rfl)
      unfold CertStage.mStar; exact this
    obtain ⟨m0, hm0le, hm0thr, hm0bd⟩ := CertStage.exists_small_thr hρ1 hΛ hC1 hthr
    have hm0pos : 1 ≤ m0 := by
      rcases Nat.eq_zero_or_pos m0 with h' | h'
      · exfalso
        rw [h', mul_zero, pow_zero] at hm0thr
        have : 1 ≤ cC n β ^ n * sd.ρ ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1)
          (one_le_pow₀ hρ1.le)
        linarith
      · exact h'
    -- the level
    have hex : ∃ i : ℕ, m0 ≤ 2 ^ i := ⟨Nat.size m0, (Nat.lt_size_self m0).le⟩
    classical
    set i := Nat.find hex with hidef
    have hi1 : m0 ≤ 2 ^ i := Nat.find_spec hex
    have hile : i ≤ Nat.size m0 := Nat.find_min' hex (Nat.lt_size_self m0).le
    have hi2 : 2 ^ i ≤ 2 * m0 := by
      rcases Nat.eq_zero_or_pos i with h' | h'
      · rw [h', pow_zero]; omega
      · have := Nat.find_min hex (show i - 1 < i by omega)
        push Not at this
        have e : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
        omega
    have hifuel : i ≤ fuelS n β := hile.trans (Nat.size_le_size hm0le)
    have hthri : cC n β ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * 2 ^ i) :=
      lt_of_lt_of_le hm0thr (pow_le_pow_right₀ hρ1.le (by omega))
    refine certStageCS_complete hd σ hG' hdetP hifuel ?_ (g := 1) (Or.inl rfl) (fun k' => hroots _ k') ?_
    · intro i' hi' a b
      rw [mul_apply]
      have hx : ∑ c, ((colMat (Γ ∘ π'))⁻¹) a c * coxPowS (relabel σ B') ((2 ^ i' : ℕ) : ℤ) c b =
          ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPowS (relabel σ B') ((2 ^ i' : ℕ) : ℤ) *ᵥ simple b)) a := by
        rw [mulVec_mulVec, ← mul_apply]
        simp [mulVec, dotProduct, simple, Pi.single_apply]
      rw [hx]
      have he := hEnt ((2 ^ i' : ℕ) : ℤ) b a
      rw [Int.natAbs_natCast] at he
      have hρle : sd.ρ ^ (2 ^ i') ≤ (Caps.LamN n β ^ 2 * cCN n β ^ n : ℝ) ^ 2 := by
        calc sd.ρ ^ (2 ^ i') ≤ sd.ρ ^ (2 * m0) :=
              pow_le_pow_right₀ hρ1.le ((Nat.pow_le_pow_right (by norm_num) hi').trans hi2)
          _ = (sd.ρ ^ m0) ^ 2 := by rw [← pow_mul, mul_comm]
          _ ≤ (Caps.LamN n β ^ 2 * cC n β ^ n : ℝ) ^ 2 := by gcongr
          _ = _ := by rw [cC_eq]
      have hfin : |((((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPowS (relabel σ B') ((2 ^ i' : ℕ) : ℤ) *ᵥ simple b)) a :
          ℤ) : ℝ)| ≤ (XcS n β D : ℝ) := by
        unfold XcS; push_cast
        calc _ ≤ sd.ρ ^ (2 ^ i') * (BnCS n β D : ℝ) := he
          _ ≤ (Caps.LamN n β ^ 2 * cCN n β ^ n : ℝ) ^ 2 * BnCS n β D := by gcongr
      exact_mod_cast hfin
    · rw [hsigns (2 ^ i) hthri]; exact hst

end QuiverMutation.SkewSel
