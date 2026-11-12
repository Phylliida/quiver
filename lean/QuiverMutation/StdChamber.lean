import QuiverMutation.PsiBound
import QuiverMutation.Bounds
import QuiverMutation.CoxInv
import QuiverMutation.Intermediate
import QuiverMutation.Walk

/-!
# The standard chamber is wide

Let `B` be upper labelled, connected and wild, with weights `≤ β`, and suppose its standard chamber
is an axis chamber: `u(τ^m P_i) < u₁ ⟺ m ≤ 0`. Its walls are `a₀ = max_i u(P_i)` and
`b₀ = min_i u(τP_i)`. The ratio `b₀/a₀ - 1 = Ψ(W₁ - W₂)/Ψ(W₂)` is a quotient of normalization-free
Perron quantities of integer matrices, so it is at least `etaW n β > 0` (Liouville). Hence
`u = √(a₀b₀)` is `δ`-good with `δ ≥ etaW/(2(1 + etaW))`, a real root is positive iff `φ_u` is
positive on it, and the simple roots have `φ_u`-heights bounded below (Lemma `heights` and
Lemma `lower`(d)).
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ} {B : Mat n}

/-- Entry bound for `[P_i]` and `Φ[P_i]`. -/
noncomputable def vB (n β : ℕ) : ℝ := n * (1 + β) ^ (2 * n)

/-- Bound for `Σ |W|` with `W = (Uz) xᵀ`, `x, z` entries `≤ vB`. -/
noncomputable def wB (n β : ℕ) : ℝ := n ^ 3 * (1 + β) * vB n β ^ 2

/-- `n! cⁿ`. -/
noncomputable def cC (n β : ℕ) : ℝ := n.factorial * cBound n β ^ n

/-- The lower bound for `b₀/a₀ - 1`. -/
noncomputable def etaW (n β : ℕ) : ℝ :=
  (1 / ((max 1 (2 * wB n β * cC n β)) ^ (n - 1) * (n * cC n β))) /
    (wB n β * cC n β * (max 1 (n * cC n β)) ^ (n - 1))

lemma cC_pos (n β : ℕ) : 0 < cC n β := by
  unfold cC; have := one_le_cBound n β; positivity

lemma etaW_pos (n β : ℕ) (hn : 0 < n) : 0 < etaW n β := by
  unfold etaW wB vB
  have := cC_pos n β
  have h1 : (0 : ℝ) < max 1 (2 * (n ^ 3 * (1 + β) * (n * (1 + β) ^ (2 * n)) ^ 2) * cC n β) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 : (0 : ℝ) < max 1 (n * cC n β) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma sumAbs_rank1_le {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) {V : ℝ} (hV : 0 ≤ V) (x z : Vec n)
    (hx : ∀ a, (|x a| : ℝ) ≤ V) (hz : ∀ l, (|z l| : ℝ) ≤ V) :
    (∑ i, ∑ a, (|(Matrix.of fun i a => (companion B *ᵥ z) i * x a : Mat n) i a| : ℝ)) ≤
      n ^ 3 * (1 + β) * V ^ 2 := by
  have hUz : ∀ i, (|(companion B *ᵥ z) i| : ℝ) ≤ n * (1 + β) * V := by
    intro i
    simp only [mulVec, dotProduct]
    push_cast
    calc |∑ l, (companion B i l : ℝ) * z l| ≤ ∑ l, |(companion B i l : ℝ) * z l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin n, (1 + β) * V := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul]
          have h1 : (|(companion B i l : ℝ)|) ≤ 1 + β := by
            have := companion_abs_le hβ i l; exact_mod_cast this
          exact mul_le_mul h1 (hz l) (abs_nonneg _) (by positivity)
      _ = n * (1 + β) * V := by simp; ring
  simp only [Matrix.of_apply, Int.cast_abs, Int.cast_mul, abs_mul]
  calc (∑ i, ∑ a, |((companion B *ᵥ z) i : ℝ)| * |(x a : ℝ)|)
      ≤ ∑ _i : Fin n, ∑ _a : Fin n, (n * (1 + β) * V) * V := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
        have := hUz i
        push_cast at this
        exact mul_le_mul this (hx a) (abs_nonneg _) (by positivity)
    _ = n ^ 3 * (1 + β) * V ^ 2 := by simp; ring

lemma log_one_add_ge {η : ℝ} (hη : 0 ≤ η) : η / (1 + η) ≤ Real.log (1 + η) := by
  have h1 : 0 < 1 + η := by linarith
  have := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [Real.log_inv] at this
  have e : (1 + η)⁻¹ - 1 = -(η / (1 + η)) := by field_simp; ring
  linarith

namespace DerivedModel

variable (D : DerivedModel B)

section Std

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
include hskew hup hconn hwild hβ

/-- The walls of the standard chamber, and the Liouville bound for its width. -/
theorem std_width {u1 : ℝ} (hstd : ∀ x, D.uT sd x < u1 ↔ x.1 ≤ 0) :
    ∃ a0 b0 : ℝ, 0 < a0 ∧ a0 < b0 ∧ (∀ x, x.1 ≤ 0 → D.uT sd x ≤ a0) ∧
      (∀ x, 1 ≤ x.1 → b0 ≤ D.uT sd x) ∧ etaW n β ≤ b0 / a0 - 1 := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => D.uT sd (0, i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => D.uT sd (1, i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set a0 := D.uT sd (0, i)
  set b0 := D.uT sd (1, j)
  have ha0 : 0 < a0 := D.uT_pos sd hskew hup _
  have hle0 : ∀ x : ℤ × Fin n, x.1 ≤ 0 → D.uT sd x ≤ a0 := fun x hx =>
    (D.uT_mono sd hskew hup hx x.2).trans (hi x.2 (Finset.mem_univ _))
  have hge1 : ∀ x : ℤ × Fin n, 1 ≤ x.1 → b0 ≤ D.uT sd x := fun x hx =>
    (hj x.2 (Finset.mem_univ _)).trans (D.uT_mono sd hskew hup hx x.2)
  have hau : a0 < u1 := (hstd (0, i)).2 le_rfl
  have hub : u1 ≤ b0 := by
    by_contra h; push Not at h; have := (hstd (1, j)).1 h; simp at this
  refine ⟨a0, b0, ha0, hau.trans_le hub, hle0, hge1, ?_⟩
  -- the classes
  have hΦeq : (coxeter B) = reflProd (companion B + (companion B)ᵀ) simple := by
    show reflProd (cartan B) simple = _; rw [cartan_eq_companion_add hskew hup]
  set c0 := tclass B 0 i
  set c1 := tclass B 1 j
  have hc0 : c0 = projClass B i := by simp [c0, tclass, coxPow]
  have hc1 : c1 = coxeter B *ᵥ projClass B j := by
    simp only [c1, tclass]; rw [show ((1 : ℤ)) = ((1 : ℕ) : ℤ) by rfl]
    rw [coxPow, zpow_natCast, pow_one]; simp [coxUnit, coxeter, cartan_eq_companion_add hskew hup]
  have hproj : ∀ k l, (|projClass B k l| : ℝ) ≤ (1 + β) ^ (n - 1) := by
    intro k l
    have : projClass B k l = companionInv B k l := by
      simp [projClass, mulVec, dotProduct, simple, Pi.single_apply, transpose_apply]
    rw [this]; have := companionInv_abs_le' hβ k l; exact_mod_cast this
  have h1β : (1 : ℝ) ≤ 1 + β := by have : (0 : ℝ) ≤ β := Nat.cast_nonneg _; linarith
  have hv1 : (1 + β : ℝ) ^ (n - 1) ≤ vB n β := by
    unfold vB
    calc (1 + β : ℝ) ^ (n - 1) ≤ (1 + β) ^ (2 * n) := pow_le_pow_right₀ h1β (by omega)
      _ ≤ n * (1 + β) ^ (2 * n) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)
  have hbc0 : ∀ l, (|c0 l| : ℝ) ≤ vB n β := fun l => by rw [hc0]; exact (hproj i l).trans hv1
  have hbc1 : ∀ l, (|c1 l| : ℝ) ≤ vB n β := by
    intro l
    rw [hc1]
    simp only [mulVec, dotProduct]
    push_cast
    calc |∑ k, (coxeter B l k : ℝ) * projClass B j k|
        ≤ ∑ k, |(coxeter B l k : ℝ) * projClass B j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (1 + β : ℝ) ^ n * (1 + β) ^ (n - 1) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have h1 : (|(coxeter B l k : ℝ)|) ≤ (1 + β) ^ n := by
            have := cox_abs_le hβ l k; rw [← hΦeq] at this; exact_mod_cast this
          exact mul_le_mul h1 (hproj j k) (abs_nonneg _) (by positivity)
      _ = n * ((1 + β : ℝ) ^ n * (1 + β) ^ (n - 1)) := by simp
      _ ≤ vB n β := by
          unfold vB
          rw [← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1β (by omega)) (by positivity)
  have hvB0 : 0 ≤ vB n β := by unfold vB; positivity
  -- Perron values as dot products
  have hcl : ∀ x : ℤ × Fin n, D.cls (D.tobj x) = tclass B x.1 x.2 := D.cls_tobj hskew hup
  have hpv : ∀ x : ℤ × Fin n, D.pv sd (D.tobj x) = -(ellP sd ⬝ᵥ vR (tclass B x.1 x.2)) := by
    intro x; rw [pv, hcl, ev_eq_dotProduct, pF, neg_dotProduct]
  have hqv : ∀ x : ℤ × Fin n, D.qv sd (D.tobj x) = -(ellM sd ⬝ᵥ vR (tclass B x.1 x.2)) := by
    intro x; rw [qv, hcl, ev_eq_dotProduct, qF, neg_dotProduct]
  set P0 := ellP sd ⬝ᵥ vR c0
  set M0 := ellM sd ⬝ᵥ vR c0
  set P1 := ellP sd ⬝ᵥ vR c1
  set M1 := ellM sd ⬝ᵥ vR c1
  have hP0 : P0 < 0 := by
    have := D.pv_tobj_pos sd hskew hup (0, i); rw [hpv] at this; linarith
  have hM1 : M1 < 0 := by
    have := D.qv_tobj_pos sd hskew hup (1, j); rw [hqv] at this; linarith
  have hM0 : M0 < 0 := by
    have := D.qv_tobj_pos sd hskew hup (0, i); rw [hqv] at this; linarith
  have ha0e : a0 = P0 / M0 := by
    simp only [a0, uT, hpv, hqv]; rw [neg_div_neg_eq]
  have hb0e : b0 = P1 / M1 := by
    simp only [b0, uT, hpv, hqv]; rw [neg_div_neg_eq]
  set W1 : Mat n := Matrix.of fun r a => (companion B *ᵥ c0) r * c1 a
  set W2 : Mat n := Matrix.of fun r a => (companion B *ᵥ c1) r * c0 a
  have hy := ellP_yp_ne_zero hskew hup hconn hwild sd
  have hψ1 : psiW sd W1 = P1 * M0 / (ellP sd ⬝ᵥ sd.yp) := psiW_rank1 sd c1 c0
  have hψ2 : psiW sd W2 = P0 * M1 / (ellP sd ⬝ᵥ sd.yp) := psiW_rank1 sd c0 c1
  have hψ2ne : psiW sd W2 ≠ 0 := by
    rw [hψ2]; exact div_ne_zero (mul_ne_zero hP0.ne hM1.ne) hy
  have hratio : b0 / a0 - 1 = psiW sd (W1 - W2) / psiW sd W2 := by
    rw [psiW_sub, hψ1, hψ2, ha0e, hb0e]
    have := hP0.ne; have := hM1.ne; have := hM0.ne
    field_simp
  have hpos : 0 < b0 / a0 - 1 := by
    rw [sub_pos, one_lt_div ha0]; exact hau.trans_le hub
  have hnum0 : psiW sd (W1 - W2) ≠ 0 := by
    intro h; rw [hratio, h, zero_div] at hpos; exact lt_irrefl _ hpos
  have hratio' : b0 / a0 - 1 = |psiW sd (W1 - W2)| / |psiW sd W2| := by
    rw [← abs_div, ← hratio, abs_of_pos hpos]
  -- the two bounds
  have hW1 : (∑ r, ∑ a, (|W1 r a| : ℝ)) ≤ wB n β := sumAbs_rank1_le hβ hvB0 c1 c0 hbc1 hbc0
  have hW2 : (∑ r, ∑ a, (|W2 r a| : ℝ)) ≤ wB n β := sumAbs_rank1_le hβ hvB0 c0 c1 hbc0 hbc1
  have hW12 : (∑ r, ∑ a, (|(W1 - W2) r a| : ℝ)) ≤ 2 * wB n β := by
    calc (∑ r, ∑ a, (|(W1 - W2) r a| : ℝ)) ≤ ∑ r, ∑ a, ((|W1 r a| : ℝ) + (|W2 r a| : ℝ)) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun a _ => ?_
          simp only [Matrix.sub_apply, Int.cast_sub]
          exact abs_sub _ _
      _ = (∑ r, ∑ a, (|W1 r a| : ℝ)) + ∑ r, ∑ a, (|W2 r a| : ℝ) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => Finset.sum_add_distrib
      _ ≤ 2 * wB n β := by linarith
  have hlow := psiW_ge hskew hup hconn hwild sd hβ (W1 - W2) hnum0
  have hup' := psiW_le hskew hup hconn hwild sd hβ W2
  have hC := cC_pos n β
  have hlow' : 1 / ((max 1 (2 * wB n β * cC n β)) ^ (n - 1) * (n * cC n β)) ≤
      |psiW sd (W1 - W2)| := by
    refine le_trans ?_ hlow
    have hm : max 1 ((∑ r, ∑ a, (|(W1 - W2) r a| : ℝ)) * (n.factorial * cBound n β ^ n)) ≤
        max 1 (2 * wB n β * cC n β) :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_right hW12 hC.le)
    have hm0 : 0 < max 1 ((∑ r, ∑ a, (|(W1 - W2) r a| : ℝ)) * (n.factorial * cBound n β ^ n)) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have hnC : (0 : ℝ) < n * cC n β := by have : (0 : ℝ) < n := by exact_mod_cast hn
                                          positivity
    apply one_div_le_one_div_of_le (mul_pos (pow_pos hm0 _) hnC)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0.le hm _) hnC.le
  have hup'' : |psiW sd W2| ≤ wB n β * cC n β * (max 1 (n * cC n β)) ^ (n - 1) := by
    refine hup'.trans ?_
    have hX : 0 ≤ (max 1 (n * cC n β)) ^ (n - 1) :=
      pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW2 hC.le) hX
  rw [hratio']
  unfold etaW
  have hd0 : 0 < |psiW sd W2| := abs_pos.2 hψ2ne
  calc (1 / ((max 1 (2 * wB n β * cC n β)) ^ (n - 1) * (n * cC n β))) /
        (wB n β * cC n β * (max 1 (n * cC n β)) ^ (n - 1))
      ≤ |psiW sd (W1 - W2)| / (wB n β * cC n β * (max 1 (n * cC n β)) ^ (n - 1)) :=
        div_le_div_of_nonneg_right hlow' (hd0.le.trans hup'')
    _ ≤ |psiW sd (W1 - W2)| / |psiW sd W2| :=
        div_le_div_of_nonneg_left (abs_nonneg _) hd0 hup''

/-- **The standard chamber at a good point.** -/
theorem std_chamber {u1 : ℝ} (hstd : ∀ x, D.uT sd x < u1 ↔ x.1 ≤ 0) :
    ∃ u δ : ℝ, 0 < u ∧ etaW n β / (2 * (1 + etaW n β)) ≤ δ ∧
      (∀ x, δ ≤ |Real.log u - Real.log (D.uT sd x)|) ∧ (∀ x, D.uT sd x < u ↔ x.1 ≤ 0) := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨a0, b0, ha0, hab, hle0, hge1, hη⟩ := D.std_width hskew hup hconn hwild sd hβ hstd
  have hb0 : 0 < b0 := ha0.trans hab
  set u := Real.sqrt (a0 * b0)
  set δ := (Real.log b0 - Real.log a0) / 2
  have hu : 0 < u := Real.sqrt_pos.2 (mul_pos ha0 hb0)
  have hlogu : Real.log u = (Real.log a0 + Real.log b0) / 2 := by
    rw [Real.log_sqrt (mul_pos ha0 hb0).le, Real.log_mul ha0.ne' hb0.ne']
  have hlogab : Real.log a0 < Real.log b0 := Real.log_lt_log ha0 hab
  have hδ0 : 0 < δ := by simp only [δ]; linarith
  refine ⟨u, δ, hu, ?_, ?_, ?_⟩
  · have hη0 := etaW_pos n β hn
    have h1 : etaW n β / (1 + etaW n β) ≤ Real.log (1 + etaW n β) := log_one_add_ge hη0.le
    have h2 : Real.log (1 + etaW n β) ≤ Real.log (b0 / a0) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_div hb0.ne' ha0.ne'] at h2
    have e : etaW n β / (2 * (1 + etaW n β)) = (etaW n β / (1 + etaW n β)) / 2 := by
      field_simp
    rw [e]; simp only [δ]; linarith
  · intro x
    have hx0 := D.uT_pos sd hskew hup x
    rcases le_or_gt x.1 0 with h | h
    · have := Real.log_le_log hx0 (hle0 x h)
      rw [abs_of_nonneg (by rw [hlogu]; linarith)]; rw [hlogu]; simp only [δ]; linarith
    · have := Real.log_le_log hb0 (hge1 x h)
      rw [abs_of_nonpos (by rw [hlogu]; linarith)]; rw [hlogu]; simp only [δ]; linarith
  · intro x
    have hx0 := D.uT_pos sd hskew hup x
    constructor
    · intro hx; by_contra h; push Not at h
      have h1 := Real.log_le_log hb0 (hge1 x h)
      have h2 := Real.log_lt_log hx0 hx
      rw [hlogu] at h2; linarith
    · intro h
      have h1 := Real.log_le_log hx0 (hle0 x h)
      have h2 : Real.log (D.uT sd x) < Real.log u := by rw [hlogu]; linarith
      exact (Real.log_lt_log_iff hx0 hu).1 h2

include i0 in
omit hβ in
/-- In the standard chamber, a real root is positive iff `φ_u` is positive on it. -/
theorem std_sign {u : ℝ} (hu : 0 < u) (hgen : ∀ x, D.uT sd x ≠ u)
    (hlev : ∀ x, D.uT sd x < u ↔ x.1 ≤ 0) {y : Vec n} (hy : IsRealRoot (cartan B) y) :
    ev (phiU sd u) y ≠ 0 ∧ (0 < ev (phiU sd u) y ↔ Nonneg y) := by
  have hP : PosSys B (phiU sd u) = WPos B 1 := by
    rw [D.posSys_phiU_pset sd hskew hup hconn hwild hu i0 hgen,
      show {x : ℤ × Fin n | D.uT sd x < u} = {x | x.1 ≤ 0} from Set.ext hlev,
      D.pset_standard hskew hup]
  refine ⟨D.phiU_generic hskew hup hconn hwild sd hu i0 hgen y hy, fun hpos => ?_, fun hnn => ?_⟩
  · have hmem : y ∈ PosSys B (phiU sd u) := ⟨hy, hpos⟩
    rw [hP] at hmem
    obtain ⟨v, ⟨-, hv⟩, rfl⟩ := hmem
    rw [one_mulVec]; exact hv
  · have hmem : y ∈ WPos B 1 := ⟨y, ⟨hy, hnn⟩, (one_mulVec y).symm⟩
    rw [← hP] at hmem
    exact hmem.2

include i0 in
/-- Heights of the simple roots at a good point of the standard chamber. -/
theorem std_height {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (D.uT sd x)|)
    (hlev : ∀ x, D.uT sd x < u ↔ x.1 ≤ 0) (v : Fin n) :
    min δ 2 * Real.sqrt (nuLow n β * |ellP sd ⬝ᵥ sd.yp|) ≤
      ev (phiU sd u) (simple v) / Real.sqrt u := by
  have hgen : ∀ x, D.uT sd x ≠ u := by
    intro x h
    have := hgood x
    rw [h, sub_self, abs_zero] at this; linarith
  have hmem : simple v ∈ PosSys B (phiU sd u) :=
    ⟨IsRealRoot.simple v, (D.std_sign hskew hup hconn hwild sd i0 hu hgen hlev
      (IsRealRoot.simple v)).2.2 (fun i => by simp [simple, Pi.single_apply]; split_ifs <;> norm_num)⟩
  have hh := D.heights hskew hup hconn hwild sd i0 hu hgood hmem
  rw [ev_simple, ev_simple] at hh
  have e : |pF sd v * qF sd v| = |ellP sd v * ellM sd v| := by
    simp [pF, qF]
  rw [e] at hh
  have hnu := D.nu_lower hskew hup hconn hwild sd i0 hβ v
  have hy := ellP_yp_ne_zero hskew hup hconn hwild sd
  have hnu' : nuLow n β * |ellP sd ⬝ᵥ sd.yp| ≤ |ellP sd v * ellM sd v| := by
    rwa [le_div_iff₀ (abs_pos.2 hy)] at hnu
  refine le_trans ?_ hh
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnu') (le_min hδ.le (by norm_num))

end Std

end DerivedModel

end QuiverMutation
