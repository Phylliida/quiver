import QuiverMutation.PsiBound
import QuiverMutation.Bounds
import QuiverMutation.CoxInv
import QuiverMutation.Intermediate
import QuiverMutation.Walk
import QuiverMutation.ArrowIneq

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

/-! ### The axis values of the transjective classes -/

/-- `u(τ^m P_i) = p/q` at the class `Φ^m [P_i]`, computed from the classes alone. -/
noncomputable def tu (sd : SpectralData B) (x : ℤ × Fin n) : ℝ := uval sd (tclass B x.1 x.2)

/-- The model's `uT` is `tu`. -/
lemma DerivedModel.uT_eq_tu (D : DerivedModel B) (hskew : IsSkew B) (hup : UpperLabelled B)
    (sd : SpectralData B) (x : ℤ × Fin n) : D.uT sd x = tu sd x := by
  simp only [DerivedModel.uT, DerivedModel.pv, DerivedModel.qv, D.cls_tobj hskew hup]; rfl

section Std

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)

include hskew hup in
lemma tu_pos (x : ℤ × Fin n) : 0 < tu sd x := uval_tclass_pos hskew hup sd x.1 x.2

include hskew hup in
lemma tu_mono {m m' : ℤ} (h : m ≤ m') (i : Fin n) : tu sd (m, i) ≤ tu sd (m', i) := by
  simp only [tu]
  rw [uval_tclass hskew hup sd m i, uval_tclass hskew hup sd m' i]
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ sd.one_lt.le (by omega))
    (uval_tclass_pos hskew hup sd 0 i).le

include hskew hup in
lemma tu_zero (i : Fin n) : tu sd (0, i) = (sd.ρ ^ 2)⁻¹ * (sd.ym i / sd.yp i) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have := sd.yp_pos i
  simp only [tu, uval, pF_tclass hskew hup, qF_tclass hskew hup, zpow_zero, neg_zero, one_mul]
  field_simp

include hskew hup in
lemma tu_one (i : Fin n) : tu sd (1, i) = sd.ym i / sd.yp i := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have := sd.yp_pos i
  simp only [tu, uval, pF_tclass hskew hup, qF_tclass hskew hup, zpow_one, _root_.zpow_neg]
  field_simp

include hskew hup hconn hwild hβ

/-- The walls of the standard chamber, and the Liouville bound for its width. -/
theorem std_width {u1 : ℝ} (hstd : ∀ x, tu sd x < u1 ↔ x.1 ≤ 0) :
    ∃ a0 b0 : ℝ, 0 < a0 ∧ a0 < b0 ∧ (∀ x, x.1 ≤ 0 → tu sd x ≤ a0) ∧
      (∀ x, 1 ≤ x.1 → b0 ≤ tu sd x) ∧ etaW n β ≤ b0 / a0 - 1 := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => tu sd (0, i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => tu sd (1, i))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set a0 := tu sd (0, i)
  set b0 := tu sd (1, j)
  have ha0 : 0 < a0 := tu_pos hskew hup sd _
  have hle0 : ∀ x : ℤ × Fin n, x.1 ≤ 0 → tu sd x ≤ a0 := fun x hx =>
    (tu_mono hskew hup sd hx x.2).trans (hi x.2 (Finset.mem_univ _))
  have hge1 : ∀ x : ℤ × Fin n, 1 ≤ x.1 → b0 ≤ tu sd x := fun x hx =>
    (hj x.2 (Finset.mem_univ _)).trans (tu_mono hskew hup sd hx x.2)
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
  have hpv : ∀ (m : ℤ) (k : Fin n), ev (pF sd) (tclass B m k) = -(ellP sd ⬝ᵥ vR (tclass B m k)) := by
    intro m k; rw [ev_eq_dotProduct, pF, neg_dotProduct]
  have hqv : ∀ (m : ℤ) (k : Fin n), ev (qF sd) (tclass B m k) = -(ellM sd ⬝ᵥ vR (tclass B m k)) := by
    intro m k; rw [ev_eq_dotProduct, qF, neg_dotProduct]
  set P0 := ellP sd ⬝ᵥ vR c0
  set M0 := ellM sd ⬝ᵥ vR c0
  set P1 := ellP sd ⬝ᵥ vR c1
  set M1 := ellM sd ⬝ᵥ vR c1
  have hP0 : P0 < 0 := by
    have := pF_tclass_pos hskew hup sd 0 i; rw [hpv] at this; linarith
  have hM1 : M1 < 0 := by
    have := qF_tclass_pos hskew hup sd 1 j; rw [hqv] at this; linarith
  have hM0 : M0 < 0 := by
    have := qF_tclass_pos hskew hup sd 0 i; rw [hqv] at this; linarith
  have ha0e : a0 = P0 / M0 := by
    simp only [a0, tu, uval, hpv, hqv]; rw [neg_div_neg_eq]
  have hb0e : b0 = P1 / M1 := by
    simp only [b0, tu, uval, hpv, hqv]; rw [neg_div_neg_eq]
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
theorem std_chamber {u1 : ℝ} (hstd : ∀ x, tu sd x < u1 ↔ x.1 ≤ 0) :
    ∃ u δ : ℝ, 0 < u ∧ etaW n β / (2 * (1 + etaW n β)) ≤ δ ∧
      (∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|) ∧ (∀ x, tu sd x < u ↔ x.1 ≤ 0) := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨a0, b0, ha0, hab, hle0, hge1, hη⟩ := std_width hskew hup hconn hwild sd hβ hstd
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
    have hx0 := tu_pos hskew hup sd x
    rcases le_or_gt x.1 0 with h | h
    · have := Real.log_le_log hx0 (hle0 x h)
      rw [abs_of_nonneg (by rw [hlogu]; linarith)]; rw [hlogu]; simp only [δ]; linarith
    · have := Real.log_le_log hb0 (hge1 x h)
      rw [abs_of_nonpos (by rw [hlogu]; linarith)]; rw [hlogu]; simp only [δ]; linarith
  · intro x
    have hx0 := tu_pos hskew hup sd x
    constructor
    · intro hx; by_contra h; push Not at h
      have h1 := Real.log_le_log hb0 (hge1 x h)
      have h2 := Real.log_lt_log hx0 hx
      rw [hlogu] at h2; linarith
    · intro h
      have h1 := Real.log_le_log hx0 (hle0 x h)
      have h2 : Real.log (tu sd x) < Real.log u := by rw [hlogu]; linarith
      exact (Real.log_lt_log_iff hx0 hu).1 h2

end Std

section StdComb

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)

/-! ### The standard chamber without representation theory

`docs/combinatorial-M/PROOF.md`, Theorem 2 at the projective section: the simple roots `e_k` are
`p_k - Σ_{k→l} b p_l = -Φp_k + Σ_{i→k} b Φp_i`, so `f_k(t) = φ_t(e_k)` is affine in `t` and
nonnegative at the walls `t = u(P_k)` and `t = u(τP_k)` (by the arrow inequality), and positive
at one of them. -/

include hskew hup in
lemma qF_simple (k : Fin n) : qF sd k = ∑ i, ppR (B i k) * sd.yp i - sd.yp k := by
  have hU : ∀ i j, toReal (companion B) i j = (if i = j then 1 else 0) - ppR (B i j) := by
    intro i j; simp only [toReal, map_apply, Int.coe_castRingHom]; exact companion_real hskew hup i j
  simp only [qF, ellM, Pi.neg_apply, vecMul, dotProduct, hU, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [neg_sub]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

include hskew hup in
lemma pF_simple (k : Fin n) : pF sd k = ∑ i, ppR (B i k) * sd.ym i - sd.ym k := by
  have hU : ∀ i j, toReal (companion B) i j = (if i = j then 1 else 0) - ppR (B i j) := by
    intro i j; simp only [toReal, map_apply, Int.coe_castRingHom]; exact companion_real hskew hup i j
  simp only [pF, ellP, Pi.neg_apply, vecMul, dotProduct, hU, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [neg_sub]; congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

include hskew hup in
/-- `f_k` at the wall `u(P_k)`: a sum over the arrows leaving `k`. -/
lemma phi_wall_zero (k : Fin n) :
    tu sd (0, k) * qF sd k - pF sd k =
      ∑ l, ppR (B k l) * (sd.ρ⁻¹ * sd.yp l * (sd.ym l / sd.yp l - sd.ym k / sd.yp k)) := by
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  have hEa : EigEq B sd.ρ sd.yp := (eigEq_iff_coxeter hskew hup _ _).2 sd.yp_eig
  have hEc : EigEq B sd.ρ⁻¹ sd.ym := (eigEq_iff_coxeter hskew hup _ _).2 sd.ym_eig
  have h1 := hEa k
  have h2 := hEc k
  have hrk : sd.ym k / sd.yp k * sd.yp k = sd.ym k := div_mul_cancel₀ _ (sd.yp_pos k).ne'
  have hR : ∑ l, ppR (B k l) * (sd.ρ⁻¹ * sd.yp l * (sd.ym l / sd.yp l - sd.ym k / sd.yp k)) =
      sd.ρ⁻¹ * ∑ l, ppR (B k l) * sd.ym l - sd.ρ⁻¹ * (sd.ym k / sd.yp k) *
        ∑ l, ppR (B k l) * sd.yp l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (sd.yp_pos l).ne'
    field_simp
  have hinv : sd.ρ * sd.ρ⁻¹ = 1 := mul_inv_cancel₀ hρ0
  rw [hR, tu_zero hskew hup sd, qF_simple hskew hup sd, pF_simple hskew hup sd]
  linear_combination (-(sd.ρ ^ 2)⁻¹ * (sd.ym k / sd.yp k)) * h1 + h2 + sd.ρ⁻¹ * hrk +
    (-(sd.ρ⁻¹ * (sd.ym k / sd.yp k) * (∑ j, ppR (B k j) * sd.yp j - sd.yp k))) * hinv

include hskew hup in
/-- `f_k` at the wall `u(τP_k)`: a sum over the arrows entering `k`. -/
lemma phi_wall_one (k : Fin n) :
    tu sd (1, k) * qF sd k - pF sd k =
      ∑ i, ppR (B i k) * (sd.yp i * (sd.ym k / sd.yp k - sd.ym i / sd.yp i)) := by
  have hrk : sd.ym k / sd.yp k * sd.yp k = sd.ym k := div_mul_cancel₀ _ (sd.yp_pos k).ne'
  have hR : ∑ i, ppR (B i k) * (sd.yp i * (sd.ym k / sd.yp k - sd.ym i / sd.yp i)) =
      sd.ym k / sd.yp k * ∑ i, ppR (B i k) * sd.yp i - ∑ i, ppR (B i k) * sd.ym i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (sd.yp_pos i).ne'
    field_simp
  rw [hR, tu_one hskew hup sd, qF_simple hskew hup sd, pF_simple hskew hup sd]
  linear_combination (-1 : ℝ) * hrk

include hskew hup hconn hwild in
/-- **Theorem 2 at the projective section**: `f_k(t) = φ_t(e_k)` is nonnegative at both walls
and positive at one of them. -/
lemma phi_simple_ends (k : Fin n) :
    0 ≤ tu sd (0, k) * qF sd k - pF sd k ∧ 0 ≤ tu sd (1, k) * qF sd k - pF sd k ∧
    (0 < tu sd (0, k) * qF sd k - pF sd k ∨ 0 < tu sd (1, k) * qF sd k - pF sd k) := by
  have hρ0 : 0 < sd.ρ⁻¹ := inv_pos.2 (by linarith [sd.one_lt])
  have hA : ∀ l, 0 ≤ ppR (B k l) * (sd.ρ⁻¹ * sd.yp l * (sd.ym l / sd.yp l - sd.ym k / sd.yp k)) := by
    intro l
    by_cases h : 0 < B k l
    · have := (arrow_ineq hskew hup hconn hwild sd h).1
      exact mul_nonneg (ppR_nonneg _) (mul_nonneg (mul_nonneg hρ0.le (sd.yp_pos l).le) (by linarith))
    · rw [ppR_of_nonpos (not_lt.1 h), zero_mul]
  have hB : ∀ i, 0 ≤ ppR (B i k) * (sd.yp i * (sd.ym k / sd.yp k - sd.ym i / sd.yp i)) := by
    intro i
    by_cases h : 0 < B i k
    · have := (arrow_ineq hskew hup hconn hwild sd h).1
      exact mul_nonneg (ppR_nonneg _) (mul_nonneg (sd.yp_pos i).le (by linarith))
    · rw [ppR_of_nonpos (not_lt.1 h), zero_mul]
  rw [phi_wall_zero hskew hup sd, phi_wall_one hskew hup sd]
  refine ⟨Finset.sum_nonneg fun l _ => hA l, Finset.sum_nonneg fun i _ => hB i, ?_⟩
  -- `k` has a neighbour
  obtain ⟨z, hz⟩ := wild_deg3 hskew hup hwild
  obtain ⟨x, hx⟩ : ∃ x, B z x ≠ 0 := by
    by_contra h; push Not at h; simp [h] at hz
  have hzx : z ≠ x := fun h => by subst h; exact hx (by have := hskew z z; omega)
  obtain ⟨w, hw⟩ : ∃ w, w ≠ k := by
    by_cases h : z = k
    · exact ⟨x, fun h' => hzx (h.trans h'.symm)⟩
    · exact ⟨z, h⟩
  obtain ⟨c, hkc⟩ : ∃ c, B k c ≠ 0 := by
    rcases Relation.ReflTransGen.cases_head (hconn k w) with h | ⟨c, hc, -⟩
    · exact absurd h.symm hw
    · exact ⟨c, hc⟩
  rcases lt_or_gt_of_ne hkc with h | h
  · right
    have hck : 0 < B c k := by linarith [hskew c k, hskew k c]
    refine Finset.sum_pos' (fun i _ => hB i) ⟨c, Finset.mem_univ _, ?_⟩
    have := (arrow_ineq hskew hup hconn hwild sd hck).1
    rw [ppR_of_nonneg hck.le]
    exact mul_pos (by exact_mod_cast hck) (mul_pos (sd.yp_pos c) (by linarith))
  · left
    refine Finset.sum_pos' (fun l _ => hA l) ⟨c, Finset.mem_univ _, ?_⟩
    have := (arrow_ineq hskew hup hconn hwild sd h).1
    rw [ppR_of_nonneg h.le]
    exact mul_pos (by exact_mod_cast h) (mul_pos (mul_pos hρ0 (sd.yp_pos c)) (by linarith))

include hskew hup hconn hwild in
/-- In the standard chamber `φ_u` is positive on the simple roots. -/
lemma phi_simple_pos {u : ℝ} (hgen : ∀ x, tu sd x ≠ u) (hlev : ∀ x, tu sd x < u ↔ x.1 ≤ 0)
    (k : Fin n) : 0 < ev (phiU sd u) (simple k) := by
  obtain ⟨h0, h1, h01⟩ := phi_simple_ends hskew hup hconn hwild sd k
  set A := tu sd (0, k)
  set C := tu sd (1, k)
  have hA : A < u := (hlev (0, k)).2 le_rfl
  have hC : u < C := by
    have h := (hlev (1, k)).not.2 (by norm_num)
    exact lt_of_le_of_ne (not_lt.1 h) (hgen (1, k)).symm
  rw [ev_phiU, ev_simple, ev_simple]
  have key : (u * qF sd k - pF sd k) * (C - A) =
      (C - u) * (A * qF sd k - pF sd k) + (u - A) * (C * qF sd k - pF sd k) := by ring
  have hCA : 0 < C - A := by linarith
  have : 0 < (C - u) * (A * qF sd k - pF sd k) + (u - A) * (C * qF sd k - pF sd k) := by
    rcases h01 with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg (by linarith) h1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h0) (mul_pos (by linarith) h)
  rw [← key] at this
  exact pos_of_mul_pos_left this hCA.le

omit hskew hup in
lemma sum_ge_of_nonneg {φs : Fin n → ℝ} (hpos : ∀ i, 0 < φs i) {v : Vec n} (hv : Nonneg v)
    {i1 : Fin n} (hi1 : v i1 ≠ 0) : φs i1 ≤ ∑ i, (v i : ℝ) * φs i := by
  have h1 : (1 : ℝ) ≤ v i1 := by
    have : 1 ≤ v i1 := lt_of_le_of_ne (hv i1) (Ne.symm hi1)
    exact_mod_cast this
  calc φs i1 ≤ (v i1 : ℝ) * φs i1 := le_mul_of_one_le_left (hpos i1).le h1
    _ ≤ ∑ i, (v i : ℝ) * φs i := Finset.single_le_sum (f := fun i => (v i : ℝ) * φs i)
        (fun i _ => mul_nonneg (by exact_mod_cast hv i) (hpos i).le) (Finset.mem_univ i1)

include hskew hup hconn hwild in
/-- In the standard chamber, a real root is positive iff `φ_u` is positive on it, and
`|φ_u| ≥ min_k φ_u(e_k)` on real roots. -/
theorem std_sign {u : ℝ} (hgen : ∀ x, tu sd x ≠ u) (hlev : ∀ x, tu sd x < u ↔ x.1 ≤ 0)
    {y : Vec n} (hy : IsRealRoot (cartan B) y) :
    ev (phiU sd u) y ≠ 0 ∧ (0 < ev (phiU sd u) y ↔ Nonneg y) ∧
      ∀ k, (∀ k', ev (phiU sd u) (simple k) ≤ ev (phiU sd u) (simple k')) →
        ev (phiU sd u) (simple k) ≤ |ev (phiU sd u) y| := by
  have hpos := phi_simple_pos hskew hup hconn hwild sd hgen hlev
  have hne := realRoot_ne_zero hskew hy
  have hsum : ∀ v : Vec n, ev (phiU sd u) v = ∑ i, (v i : ℝ) * ev (phiU sd u) (simple i) := by
    intro v; rw [ev_eq_sum_simple]; simp only [ev_simple]
  obtain ⟨i1, hi1⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  rcases realRoot_nonneg_or_nonpos _ hskew hy with hnn | hnp
  · have hge := sum_ge_of_nonneg hpos hnn hi1
    rw [← hsum] at hge
    have hval : 0 < ev (phiU sd u) y := lt_of_lt_of_le (hpos i1) hge
    refine ⟨hval.ne', ⟨fun _ => hnn, fun _ => hval⟩, fun k hk => ?_⟩
    rw [abs_of_pos hval]; exact (hk i1).trans hge
  · have hnn' : Nonneg (-y) := fun i => by simp only [Pi.neg_apply]; linarith [hnp i]
    have hi1' : (-y) i1 ≠ 0 := by simp only [Pi.neg_apply]; exact neg_ne_zero.2 hi1
    have hge := sum_ge_of_nonneg hpos hnn' hi1'
    rw [← hsum, ev_neg] at hge
    have hval : ev (phiU sd u) y < 0 := by linarith [hpos i1]
    refine ⟨hval.ne, ⟨fun h => absurd h (not_lt.2 hval.le), fun h => ?_⟩, fun k hk => ?_⟩
    · exact absurd (le_antisymm (hnp i1) (h i1)) hi1
    · rw [abs_of_neg hval]; exact (hk i1).trans hge


include hskew hup hconn hwild in
/-- **Corollary 2.3** (for a quiver whose standard chamber is an axis chamber): `p` and `q` do
not vanish on real roots. If `q(β) = 0`, then `φ_u(Φ^m β) = -ρ^m p(β) → 0` as `m → -∞`, against
`|φ_u| ≥ min_k φ_u(e_k)` on real roots; similarly for `p`. -/
theorem std_nonvanishing {u : ℝ} (hu : 0 < u) (hgen : ∀ x, tu sd x ≠ u)
    (hlev : ∀ x, tu sd x < u ↔ x.1 ≤ 0) {y : Vec n} (hy : IsRealRoot (cartan B) y) :
    ev (pF sd) y ≠ 0 ∧ ev (qF sd) y ≠ 0 := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun k => ev (phiU sd u) (simple k))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hh : 0 < ev (phiU sd u) (simple k) := phi_simple_pos hskew hup hconn hwild sd hgen hlev k
  have hcart : cartan B = companion B + (companion B)ᵀ := cartan_eq_companion_add hskew hup
  have hroot : ∀ m : ℤ, IsRealRoot (cartan B) (coxPow (companion_isUnitri B) m *ᵥ y) := by
    intro m
    have := isW_coxPow (companion_isUnitri B) m
    rw [← hcart] at this
    exact this.isRealRoot hy
  have hlow : ∀ m : ℤ, ev (phiU sd u) (simple k) ≤
      |ev (phiU sd u) (coxPow (companion_isUnitri B) m *ᵥ y)| := fun m =>
    (std_sign hskew hup hconn hwild sd hgen hlev (hroot m)).2.2 k
      (fun k' => hk k' (Finset.mem_univ _))
  have hval : ∀ m : ℤ, ev (phiU sd u) (coxPow (companion_isUnitri B) m *ᵥ y) =
      u * (sd.ρ ^ (-m) * ev (qF sd) y) - sd.ρ ^ m * ev (pF sd) y := by
    intro m; rw [ev_phiU, ev_qF_coxPow hskew hup, ev_pF_coxPow hskew hup]
  have hy0 := (std_sign hskew hup hconn hwild sd hgen hlev hy).1
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hinv : sd.ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hpowinv : ∀ N : ℕ, sd.ρ ^ (-(N : ℤ)) = sd.ρ⁻¹ ^ N := fun N => by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  constructor
  · intro hp
    have hq : ev (qF sd) y ≠ 0 := by
      intro hq; apply hy0; rw [ev_phiU, hp, hq]; ring
    have hqa : 0 < |ev (qF sd) y| := abs_pos.2 hq
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
      (div_pos hh (mul_pos hu hqa)) hinv
    have h1 := hlow N
    rw [hval, hp, mul_zero, sub_zero] at h1
    have e : |u * (sd.ρ ^ (-(N : ℤ)) * ev (qF sd) y)| = sd.ρ⁻¹ ^ N * (u * |ev (qF sd) y|) := by
      rw [hpowinv, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (pow_pos (inv_pos.2 hρ0) N)]; ring
    rw [e] at h1
    rw [lt_div_iff₀ (mul_pos hu hqa)] at hN
    linarith
  · intro hq
    have hp : ev (pF sd) y ≠ 0 := by
      intro hp; apply hy0; rw [ev_phiU, hp, hq]; ring
    have hpa : 0 < |ev (pF sd) y| := abs_pos.2 hp
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hh hpa) hinv
    have h1 := hlow (-(N : ℤ))
    rw [hval, hq, mul_zero, mul_zero, zero_sub, abs_neg, abs_mul, hpowinv,
      abs_of_pos (pow_pos (inv_pos.2 hρ0) N)] at h1
    rw [lt_div_iff₀ hpa] at hN
    linarith

include hskew hup hconn hwild in
/-- **Heights of the simple roots** (Lemma `heights` at the standard chamber, without the
classification of real roots): the zero `t = p/q` of `f_k` lies outside the walls `u(P_k)`,
`u(τP_k)`, which are values of `u` on `T`, so `δ`-goodness applies to them. -/
theorem std_height_simple {u δ : ℝ} (hu : 0 < u)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|) (hgen : ∀ x, tu sd x ≠ u)
    (hlev : ∀ x, tu sd x < u ↔ x.1 ≤ 0) (k : Fin n) :
    min δ 2 * Real.sqrt |pF sd k * qF sd k| ≤ ev (phiU sd u) (simple k) / Real.sqrt u := by
  obtain ⟨h0, h1, -⟩ := phi_simple_ends hskew hup hconn hwild sd k
  have hφ := phi_simple_pos hskew hup hconn hwild sd hgen hlev k
  have hA : tu sd (0, k) < u := (hlev (0, k)).2 le_rfl
  have hC : u < tu sd (1, k) := by
    have h := (hlev (1, k)).not.2 (by norm_num)
    exact lt_of_le_of_ne (not_lt.1 h) (hgen (1, k)).symm
  have hA0 : 0 < tu sd (0, k) := tu_pos hskew hup sd _
  have hgA : δ ≤ Real.log u - Real.log (tu sd (0, k)) := by
    have := hgood (0, k)
    rwa [abs_of_nonneg (by linarith [Real.log_lt_log hA0 hA])] at this
  have hgC : δ ≤ Real.log (tu sd (1, k)) - Real.log u := by
    have := hgood (1, k)
    rwa [abs_of_nonpos (by linarith [Real.log_lt_log hu hC]), neg_sub] at this
  rw [ev_phiU, ev_simple, ev_simple] at hφ ⊢
  set p := pF sd k
  set q := qF sd k
  set A := tu sd (0, k)
  set C := tu sd (1, k)
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  rcases lt_trichotomy q 0 with hq | hq | hq
  · -- `q < 0`: the zero `t = p/q` is beyond the upper wall
    have hp : p < 0 := by nlinarith
    set t := p / q
    have ht0 : 0 < t := div_pos_of_neg_of_neg hp hq
    have hCt : C ≤ t := by rw [le_div_iff_of_neg hq]; linarith
    have hut : u ≤ t := hC.le.trans hCt
    have hpt : p = t * q := (div_mul_cancel₀ p hq.ne).symm
    have e1 : u * q - p = (-q) * (t - u) := by rw [hpt]; ring
    have e2 : Real.sqrt |p * q| = (-q) * Real.sqrt t := by
      have : |p * q| = (-q) ^ 2 * t := by
        rw [abs_of_pos (mul_pos_of_neg_of_neg hp hq), hpt]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hlog : δ ≤ Real.log t - Real.log u := by
      have := Real.log_le_log (hu.trans hC) hCt; linarith
    have key := le_trans hlog (log_sub_le_div_sqrt hu hut)
    have hst := Real.sqrt_pos.2 ht0
    have hk1 : δ * Real.sqrt t ≤ (t - u) / Real.sqrt u := by
      rw [le_div_iff₀ (mul_pos hst hsu)] at key
      rw [le_div_iff₀ hsu]; nlinarith
    rw [e1, e2]
    calc min δ 2 * ((-q) * Real.sqrt t) ≤ δ * ((-q) * Real.sqrt t) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by nlinarith)
      _ = (-q) * (δ * Real.sqrt t) := by ring
      _ ≤ (-q) * ((t - u) / Real.sqrt u) := mul_le_mul_of_nonneg_left hk1 (by linarith)
      _ = (-q) * (t - u) / Real.sqrt u := by ring
  · -- `q = 0`
    rw [hq, mul_zero, abs_zero, Real.sqrt_zero, mul_zero]
    rw [hq] at hφ
    exact div_nonneg (by linarith) hsu.le
  · rcases le_or_gt p 0 with hp | hp
    · -- `p ≤ 0 < q`: AM–GM
      set a := Real.sqrt (u * q)
      set b := Real.sqrt (-p)
      have ha2 : a ^ 2 = u * q := Real.sq_sqrt (mul_pos hu hq).le
      have hb2 : b ^ 2 = -p := Real.sq_sqrt (by linarith)
      have hab : 2 * (a * b) ≤ u * q - p := by nlinarith [sq_nonneg (a - b)]
      have e : a * b = Real.sqrt u * Real.sqrt |p * q| := by
        have : |p * q| = q * (-p) := by
          rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hp hq.le)]; ring
        rw [this, Real.sqrt_mul hq.le, ← mul_assoc, ← Real.sqrt_mul hu.le]
      rw [e] at hab
      have h2 : 2 * Real.sqrt |p * q| ≤ (u * q - p) / Real.sqrt u := by
        rw [le_div_iff₀ hsu]; linarith
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)) h2
    · -- `0 < p, q`: the zero `t = p/q` is below the lower wall
      set t := p / q
      have ht0 : 0 < t := div_pos hp hq
      have htA : t ≤ A := by rw [div_le_iff₀ hq]; linarith
      have htu : t ≤ u := htA.trans hA.le
      have hpt : p = t * q := (div_mul_cancel₀ p hq.ne').symm
      have e1 : u * q - p = q * (u - t) := by rw [hpt]; ring
      have e2 : Real.sqrt |p * q| = q * Real.sqrt t := by
        have : |p * q| = q ^ 2 * t := by
          rw [abs_of_pos (mul_pos hp hq), hpt]; ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]
      have hlog : δ ≤ Real.log u - Real.log t := by
        have := Real.log_le_log ht0 htA; linarith
      have key := le_trans hlog (log_sub_le_div_sqrt ht0 htu)
      have hst := Real.sqrt_pos.2 ht0
      have hk1 : δ * Real.sqrt t ≤ (u - t) / Real.sqrt u := by
        rw [le_div_iff₀ (mul_pos hsu hst)] at key
        rw [le_div_iff₀ hsu]; nlinarith
      rw [e1, e2]
      calc min δ 2 * (q * Real.sqrt t) ≤ δ * (q * Real.sqrt t) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = q * (δ * Real.sqrt t) := by ring
        _ ≤ q * ((u - t) / Real.sqrt u) := mul_le_mul_of_nonneg_left hk1 hq.le
        _ = q * (u - t) / Real.sqrt u := by ring

include hskew hup hconn hwild hβ in
/-- Heights of the simple roots at a good point of the standard chamber. -/
theorem std_height {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hlev : ∀ x, tu sd x < u ↔ x.1 ≤ 0) (v : Fin n) :
    min δ 2 * Real.sqrt (nuLow n β * |ellP sd ⬝ᵥ sd.yp|) ≤
      ev (phiU sd u) (simple v) / Real.sqrt u := by
  have hgen : ∀ x, tu sd x ≠ u := by
    intro x h
    have := hgood x
    rw [h, sub_self, abs_zero] at this; linarith
  have hh := std_height_simple hskew hup hconn hwild sd hu hgood hgen hlev v
  have e : |pF sd v * qF sd v| = |ellP sd v * ellM sd v| := by simp [pF, qF]
  rw [e] at hh
  obtain ⟨hp0, hq0⟩ := std_nonvanishing hskew hup hconn hwild sd hu hgen hlev (IsRealRoot.simple v)
  have hPv : ellP sd v ≠ 0 := by rw [ev_simple] at hp0; simpa [pF] using hp0
  have hMv : ellM sd v ≠ 0 := by rw [ev_simple] at hq0; simpa [qF] using hq0
  have hnu := nu_lower_of hskew hup hconn hwild sd hβ v hPv hMv
  have hy := ellP_yp_ne_zero hskew hup hconn hwild sd
  have hnu' : nuLow n β * |ellP sd ⬝ᵥ sd.yp| ≤ |ellP sd v * ellM sd v| := by
    rwa [le_div_iff₀ (abs_pos.2 hy)] at hnu
  exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnu') (le_min hδ.le (by norm_num))) hh

end StdComb

end QuiverMutation
