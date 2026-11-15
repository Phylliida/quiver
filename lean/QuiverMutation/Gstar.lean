import QuiverMutation.SmallWild
import QuiverMutation.NuTransport
import QuiverMutation.GenPSet

/-!
# Lemma `gstar`: heights of simple roots on the axis are bounded below

Let `B` be upper labelled, connected and wild with weights `≤ β`, and let `u` be `δ`-good. The
chamber of `φ_u` is a slice chamber (Corollary `slicechamber`) with simple roots `w e_v`, and

  `φ_u(w e_v) / √u ≥ min(δ, 2) · √(νlow(n, T) · |ℓ⁺·y⁺|)`,  `T = n + n(1+β)ⁿ`.

So `g_* = inf_u g(u) > 0` with an explicit bound (writeup Lemma `gstar` and the second part of
Lemma `heights`). The proof combines Lemma `heights`, the invariance of `ν` under slice transport,
Lemma `lower`(d) for the slice quiver, and the trace bound for its weights.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

namespace TF

/-- **Lemma `heights`** (first part). If `u` is `δ`-good (`|log u - log u(X)| ≥ δ` for all
`X ∈ T`), every positive root `β` of the chamber of `φ_u` (in particular every simple root) has
`φ_u(β)/√u ≥ min(δ, 2) √|p(β) q(β)|`. -/
theorem heights (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {u δ : ℝ} (hu : 0 < u)
    (hδ : 0 < δ) (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|) {β : Vec n}
    (hβ : β ∈ PosSys B (phiU sd u)) :
    min δ 2 * Real.sqrt |ev (pF sd) β * ev (qF sd) β| ≤ ev (phiU sd u) β / Real.sqrt u := by
  have hgen : ∀ x, tu sd x ≠ u := by
    intro x h
    have := hgood x
    rw [h, sub_self, abs_zero] at this; linarith
  have hβP := hβ
  rw [posSys_phiU' hskew hup hconn hwild sd hu hgen] at hβP
  obtain ⟨hr, hpos⟩ := hβ
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  -- on `±[X]`, `X ∈ T`: `√|pq| = q √u(X)`
  have hT : ∀ x, Real.sqrt |ev (pF sd) (tclass B x.1 x.2) * ev (qF sd) (tclass B x.1 x.2)| =
      ev (qF sd) (tclass B x.1 x.2) * Real.sqrt (tu sd x) := by
    intro x
    have hq : 0 < ev (qF sd) (tclass B x.1 x.2) := qF_tclass_pos hskew hup sd x.1 x.2
    have hpu : ev (pF sd) (tclass B x.1 x.2) = tu sd x * ev (qF sd) (tclass B x.1 x.2) := by
      simp only [tu, uval]; field_simp
    rw [hpu, show tu sd x * ev (qF sd) (tclass B x.1 x.2) * ev (qF sd) (tclass B x.1 x.2) =
      tu sd x * ev (qF sd) (tclass B x.1 x.2) ^ 2 by ring,
      abs_of_nonneg (by have := tu_pos hskew hup sd x; positivity),
      Real.sqrt_mul (tu_pos hskew hup sd x).le, Real.sqrt_sq hq.le, mul_comm]
  have hβP' : (∃ x : ℤ × Fin n, β = tclass B x.1 x.2) ∨ (∃ x : ℤ × Fin n, β = -tclass B x.1 x.2) ∨
      (PosRoot B β ∧ (∀ x : ℤ × Fin n, β ≠ tclass B x.1 x.2) ∧
        (∀ x : ℤ × Fin n, β ≠ -tclass B x.1 x.2)) := by
    rcases hβP with ⟨x, -, h⟩ | h | ⟨x, -, h⟩
    exacts [Or.inl ⟨x, h⟩, Or.inr (Or.inr h), Or.inr (Or.inl ⟨x, h⟩)]
  rcases hβP' with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨hpr, hT1, hT2⟩
  · -- `β = [X]` with `u(X) < u`
    have hq : 0 < ev (qF sd) (tclass B x.1 x.2) := qF_tclass_pos hskew hup sd x.1 x.2
    have hφ := ev_phiU_tclass hskew hup sd u x.1 x.2
    rw [hφ] at hpos ⊢
    have hux : tu sd x < u := by nlinarith
    have hux0 := tu_pos hskew hup sd x
    have hlog : δ ≤ Real.log u - Real.log (tu sd x) := by
      have := hgood x
      rwa [abs_of_nonneg (by linarith [Real.log_lt_log hux0 hux])] at this
    have key := le_trans hlog (log_sub_le_div_sqrt hux0 hux.le)
    rw [hT x]
    have hsx := Real.sqrt_pos.2 hux0
    have h1 : δ * Real.sqrt (tu sd x) ≤ (u - tu sd x) / Real.sqrt u := by
      rw [le_div_iff₀ (mul_pos hsu hsx)] at key
      rw [le_div_iff₀ hsu]; nlinarith
    calc min δ 2 * (ev (qF sd) (tclass B x.1 x.2) * Real.sqrt (tu sd x))
        ≤ δ * (ev (qF sd) (tclass B x.1 x.2) * Real.sqrt (tu sd x)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ev (qF sd) (tclass B x.1 x.2) * (δ * Real.sqrt (tu sd x)) := by ring
      _ ≤ ev (qF sd) (tclass B x.1 x.2) * ((u - tu sd x) / Real.sqrt u) :=
          mul_le_mul_of_nonneg_left h1 hq.le
      _ = ev (qF sd) (tclass B x.1 x.2) * (u - tu sd x) / Real.sqrt u := by ring
  · -- `β = -[X]` with `u(X) > u`
    have hq : 0 < ev (qF sd) (tclass B x.1 x.2) := qF_tclass_pos hskew hup sd x.1 x.2
    have hφ := ev_phiU_tclass hskew hup sd u x.1 x.2
    rw [ev_neg, hφ] at hpos
    simp only [ev_neg]
    rw [hφ, neg_mul_neg]
    have hux : u < tu sd x := by nlinarith
    have hux0 := tu_pos hskew hup sd x
    have hlog : δ ≤ Real.log (tu sd x) - Real.log u := by
      have := hgood x
      rwa [abs_of_nonpos (by linarith [Real.log_lt_log hu hux]), neg_sub] at this
    have key := le_trans hlog (log_sub_le_div_sqrt hu hux.le)
    rw [hT x]
    have hsx := Real.sqrt_pos.2 hux0
    have h1 : δ * Real.sqrt (tu sd x) ≤ (tu sd x - u) / Real.sqrt u := by
      rw [le_div_iff₀ (mul_pos hsx hsu)] at key
      rw [le_div_iff₀ hsu]
      have hsq : Real.sqrt (tu sd x) * Real.sqrt (tu sd x) = tu sd x :=
        Real.mul_self_sqrt hux0.le
      nlinarith
    calc min δ 2 * (ev (qF sd) (tclass B x.1 x.2) * Real.sqrt (tu sd x))
        ≤ δ * (ev (qF sd) (tclass B x.1 x.2) * Real.sqrt (tu sd x)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ev (qF sd) (tclass B x.1 x.2) * (δ * Real.sqrt (tu sd x)) := by ring
      _ ≤ ev (qF sd) (tclass B x.1 x.2) * ((tu sd x - u) / Real.sqrt u) :=
          mul_le_mul_of_nonneg_left h1 hq.le
      _ = -(ev (qF sd) (tclass B x.1 x.2) * (u - tu sd x)) / Real.sqrt u := by ring
  · -- `β = [R]`, `R` regular: AM-GM
    obtain ⟨hp, hq⟩ := perron_regular' hskew hup hconn hwild sd hpr hT1 hT2
    rw [ev_phiU]
    set P := ev (pF sd) β
    set Q := ev (qF sd) β
    have habs : |P * Q| = (Real.sqrt u * Q) * (-P / Real.sqrt u) := by
      rw [abs_of_neg (mul_neg_of_neg_of_pos hp hq)]; field_simp
    have hx : 0 ≤ Real.sqrt u * Q := by positivity
    have hy : 0 ≤ -P / Real.sqrt u := div_nonneg (by linarith) hsu.le
    have hamgm : 2 * Real.sqrt |P * Q| ≤ Real.sqrt u * Q + -P / Real.sqrt u := by
      rw [habs, Real.sqrt_mul hx]
      nlinarith [sq_nonneg (Real.sqrt (Real.sqrt u * Q) - Real.sqrt (-P / Real.sqrt u)),
        Real.sq_sqrt hx, Real.sq_sqrt hy]
    have he : (u * Q - P) / Real.sqrt u = Real.sqrt u * Q + -P / Real.sqrt u := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
      field_simp; nlinarith [hsq]
    rw [he]
    calc min δ 2 * Real.sqrt |P * Q| ≤ 2 * Real.sqrt |P * Q| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ _ := hamgm


end TF

/-- **Lemma `gstar`** (explicit form). -/
theorem gstar (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|) :
    ∃ w : Mat n, IsW (cartan B) w ∧ PosSys B (phiU sd u) = WPos B w ∧ ∀ v,
      min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|) ≤
        ev (phiU sd u) (w *ᵥ simple v) / Real.sqrt u := by
  have hgen : ∀ x, tu sd x ≠ u := by
    intro x h
    have := hgood x
    rw [h, sub_self, abs_zero] at this; linarith
  obtain ⟨k, w, hk, -, hwf, -, hPos, -⟩ := axis_chamber hskew hup hconn hwild sd hu hgen
  set σs := Tuple.sort (secKey k)
  obtain ⟨⟨hw, hG1, hG2, ksQ, πQ, hmut⟩, -⟩ := hwf.sliceChamber hskew hup hk
  set P := colMat fun a => w *ᵥ simple (σs a)
  set G := Pᵀ * companion B * P with hGdef
  have hQskew := quiverOfGram_isSkew G
  have hQup := quiverOfGram_upper hG2
  have hQconn := isConnected_of_mutateSeq_eq hconn hmut
  have hcompQ := companion_quiverOfGram hG1
  have hcox : coxeter B * P = P * coxeter (quiverOfGram G) := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hG1 rfl
    show reflProd (cartan B) simple * _ = _ * reflProd (cartan (quiverOfGram G)) simple
    rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hQskew hQup, hcompQ]
  have hdetP := det_isUnit_of_gram (companion_isUnitri B) hG1 rfl
  have hcp := charpoly_eq_of_conj hdetP hcox
  have hQwild := isWild_of_coxPoly_eq (coxPoly_eq_of_charpoly hcp ℂ) hwild
  obtain ⟨sd'⟩ := spectralData_nonempty hQskew hQup hQconn hQwild
  -- weights of the slice quiver
  have htr : trace (coxeter B) ≤ n * (1 + β) ^ n := by
    have hΦ : coxeter B = reflProd (companion B + (companion B)ᵀ) simple := by
      show reflProd (cartan B) simple = _; rw [cartan_eq_companion_add hskew hup]
    simp only [Matrix.trace, Matrix.diag]
    calc ∑ i, coxeter B i i ≤ ∑ i, |coxeter B i i| := Finset.sum_le_sum fun i _ => le_abs_self _
      _ ≤ ∑ _i : Fin n, ((1 + β) ^ n : ℤ) := Finset.sum_le_sum fun i _ => by
          rw [hΦ]; exact cox_abs_le hβ i i
      _ = n * (1 + β) ^ n := by simp
  have hsum := sum_sq_le_trace hQskew hQup
  rw [← trace_eq_of_charpoly_eq hcp] at hsum
  have hT : ∀ i j, |quiverOfGram G i j| ≤ (wT n β : ℤ) :=
    weights_le hQskew (by unfold wT; push_cast; linarith)
  refine ⟨w, hw, hPos, fun v => ?_⟩
  set a := σs.symm v
  have hPa : P *ᵥ simple a = w *ᵥ simple v := by
    rw [colMat_mulVec_simple]; simp [a]
  have hmem : w *ᵥ simple v ∈ PosSys B (phiU sd u) := by
    rw [hPos]
    exact ⟨simple v, ⟨IsRealRoot.simple v, fun i => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, rfl⟩
  have hh := TF.heights hskew hup hconn hwild sd hu hδ hgood hmem
  -- `ν` at `w e_v` is `ν` of the slice quiver at `e_a`
  have htrans := nuF_transport hskew hup sd hGdef.symm hG1 hG2 sd' (simple a)
  rw [hPa] at htrans
  have hpq := pq_ne_zero hQskew hQup hQconn hQwild sd' (IsRealRoot.simple (S := cartan (quiverOfGram G)) a)
  have hlow := nu_lower_of hQskew hQup hQconn hQwild sd' hT a
    (fun h => hpq.1 (by rw [ev_simple, pF, Pi.neg_apply, h, neg_zero]))
    (fun h => hpq.2 (by rw [ev_simple, qF, Pi.neg_apply, h, neg_zero]))
  have hvRs : vR (simple a : Vec n) = Pi.single a 1 := by
    ext i; simp [vR, simple, Pi.single_apply]
  have hnu' : nuF sd' (simple a) = ellP sd' a * ellM sd' a / (ellP sd' ⬝ᵥ sd'.yp) := by
    simp only [nuF, hvRs, dotProduct_single, mul_one]
  have hE : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_ne_zero hskew hup hconn hwild sd)
  have hkey : nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp| ≤
      |ev (pF sd) (w *ᵥ simple v) * ev (qF sd) (w *ᵥ simple v)| := by
    have h1 : nuLow n (wT n β) ≤ |nuF sd (w *ᵥ simple v)| := by
      rw [htrans, hnu', abs_div, abs_mul]; rw [abs_mul] at hlow; exact hlow
    have h2 : |nuF sd (w *ᵥ simple v)| * |ellP sd ⬝ᵥ sd.yp| =
        |ev (pF sd) (w *ᵥ simple v) * ev (qF sd) (w *ᵥ simple v)| := by
      simp only [nuF, pF, qF, ev_eq_dotProduct, neg_dotProduct, abs_div, abs_mul, abs_neg]
      field_simp
    rw [← h2]
    exact mul_le_mul_of_nonneg_right h1 hE.le
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkey) (le_min hδ.le (by norm_num))

end QuiverMutation
