import QuiverMutation.BBH.SlicesC

/-!
# Beineke–Brüstle–Hille, Lemma 4.1 c): a fundamental domain for `z > 2`, `C < z²`

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Lemma 4.1 c): "For the restricted
action we have a fundamental domain."

**`bbh_lemma_4_1c_fd`**: for `z > 2` and `C < z²`, the chamber
`D = {x > 0, zy ≥ 2x, zx ≥ 2y} ∪ {x < 0, zy ≤ 2x, zx ≤ 2y}` meets every orbit of the restricted action
on `V(C)_z` in exactly one point. (On each component the two generators act as reflections; `D` is the
arc between their fixed points.) Uniqueness: descent tree; existence: a non-terminal descent step lowers
`x + y` by at least `m(z² − 4)/z`, `m = √(4(z² − C)/(z² − 4))`.
-/

namespace QuiverMutation.BBH

open Set

/-- Change of `x` under `m₁`. -/
def sd1 (z : ℝ) (p : ℝ × ℝ) : ℝ := z * p.2 - 2 * p.1
/-- Change of `y` under `m₂`. -/
def sd2 (z : ℝ) (p : ℝ × ℝ) : ℝ := z * p.1 - 2 * p.2

/-- The chamber `D`. -/
def Dc (z : ℝ) : Set (ℝ × ℝ) :=
  {q | (0 < q.1 ∧ 0 ≤ sd1 z q ∧ 0 ≤ sd2 z q) ∨ (q.1 < 0 ∧ sd1 z q ≤ 0 ∧ sd2 z q ≤ 0)}

/-- Descent step on the positive component. -/
def SD (z : ℝ) (p q : ℝ × ℝ) : Prop := (sd1 z p < 0 ∧ q = m1 z p) ∨ (sd2 z p < 0 ∧ q = m2 z p)

/-- The chamber condition on the positive component. -/
def SM (z : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ sd1 z p ∧ 0 ≤ sd2 z p

lemma sd1_m1 (z : ℝ) (p : ℝ × ℝ) : sd1 z (m1 z p) = -sd1 z p := by simp [sd1, m1]; ring
lemma sd2_m2 (z : ℝ) (p : ℝ × ℝ) : sd2 z (m2 z p) = -sd2 z p := by simp [sd2, m2]; ring

lemma m1_eq_self {z : ℝ} {p : ℝ × ℝ} (h : sd1 z p = 0) : m1 z p = p := by
  simp only [sd1] at h; ext <;> simp [m1] <;> linarith
lemma m2_eq_self {z : ℝ} {p : ℝ × ℝ} (h : sd2 z p = 0) : m2 z p = p := by
  simp only [sd2] at h; ext <;> simp [m2] <;> linarith

variable {z C : ℝ}

lemma Apos_m1 (hz : 2 < z) (hC : C < z ^ 2) {p : ℝ × ℝ} (hp : p ∈ Apos C z) : m1 z p ∈ Apos C z := by
  obtain ⟨hV, hx, hy⟩ := hp
  refine ⟨by simp only [VS, mem_setOf_eq] at hV ⊢; rw [fz_m1]; exact hV, ?_, by simpa [m1] using hy⟩
  simp only [VS, mem_setOf_eq, fz] at hV
  simp only [m1]
  have : p.1 * (z * p.2 - p.1) = p.2 ^ 2 + z ^ 2 - C := by nlinarith
  by_contra h; push Not at h
  have : p.1 * (z * p.2 - p.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.le h
  nlinarith [sq_nonneg p.2]

lemma Apos_m2 (hz : 2 < z) (hC : C < z ^ 2) {p : ℝ × ℝ} (hp : p ∈ Apos C z) : m2 z p ∈ Apos C z := by
  obtain ⟨hV, hx, hy⟩ := hp
  refine ⟨by simp only [VS, mem_setOf_eq] at hV ⊢; rw [fz_m2]; exact hV, by simpa [m2] using hx, ?_⟩
  simp only [VS, mem_setOf_eq, fz] at hV
  simp only [m2]
  have : p.2 * (z * p.1 - p.2) = p.1 ^ 2 + z ^ 2 - C := by nlinarith
  by_contra h; push Not at h
  have : p.2 * (z * p.1 - p.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.le h
  nlinarith [sq_nonneg p.1]

lemma Apos_orbit (hz : 2 < z) (hC : C < z ^ 2) {p q : ℝ × ℝ} (hp : p ∈ Apos C z)
    (h : SOrbit z p q) : q ∈ Apos C z := by
  induction h with
  | refl => exact hp
  | tail _ hs ih => rcases hs with rfl | rfl
                    · exact Apos_m1 hz hC ih
                    · exact Apos_m2 hz hC ih

/-- On `A₊`, if one generator strictly decreases, the other strictly increases. -/
lemma sup_of_down (hz : 2 < z) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    (sd1 z p < 0 → 0 < sd2 z p) ∧ (sd2 z p < 0 → 0 < sd1 z p) := by
  simp only [sd1, sd2]
  constructor
  · intro h; by_contra h'; push Not at h'
    have h1 : z * p.2 * (z * p.1) < 2 * p.1 * (2 * p.2) := by
      have : 0 < z * p.1 := by positivity
      have := mul_lt_mul_of_pos_right (show z * p.2 < 2 * p.1 by linarith) this
      nlinarith
    nlinarith [mul_pos hx hy]
  · intro h; by_contra h'; push Not at h'
    have h1 : z * p.1 * (z * p.2) < 2 * p.2 * (2 * p.1) := by
      have : 0 < z * p.2 := by positivity
      have := mul_lt_mul_of_pos_right (show z * p.1 < 2 * p.2 by linarith) this
      nlinarith
    nlinarith [mul_pos hx hy]

/-- **Descent tree** on `A₊`. -/
lemma sorbit_sub_descent (hz : 2 < z) (hC : C < z ^ 2) {m : ℝ × ℝ} (hm : m ∈ Apos C z)
    (hM : SM z m) {u : ℝ × ℝ} (ho : SOrbit z m u) : Relation.ReflTransGen (SD z) u m := by
  induction ho with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hs ih =>
    have hb := Apos_orbit hz hC hm hab
    rcases Relation.ReflTransGen.cases_head ih with hbm | ⟨b1, hb1, hb1m⟩
    · subst hbm
      rcases hs with rfl | rfl
      · rcases hM.1.lt_or_eq with h | h
        · exact Relation.ReflTransGen.single (Or.inl ⟨by rw [sd1_m1]; linarith, (m1_m1 z b).symm⟩)
        · rw [m1_eq_self h.symm]
      · rcases hM.2.lt_or_eq with h | h
        · exact Relation.ReflTransGen.single (Or.inr ⟨by rw [sd2_m2]; linarith, (m2_m2 z b).symm⟩)
        · rw [m2_eq_self h.symm]
    · have hsup := sup_of_down hz hb.2.1 hb.2.2
      rcases hs with rfl | rfl <;> rcases hb1 with ⟨hj, rfl⟩ | ⟨hj, rfl⟩
      · exact hb1m
      · have : 0 < sd1 z b := hsup.2 hj
        exact Relation.ReflTransGen.head (Or.inl ⟨by rw [sd1_m1]; linarith, (m1_m1 z b).symm⟩) ih
      · have : 0 < sd2 z b := hsup.1 hj
        exact Relation.ReflTransGen.head (Or.inr ⟨by rw [sd2_m2]; linarith, (m2_m2 z b).symm⟩) ih
      · exact hb1m

lemma sm_no_step {p q : ℝ × ℝ} (hM : SM z p) (h : SD z p q) : False := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · linarith [hM.1]
  · linarith [hM.2]

/-- Lower bound on the coordinates of `A₊`. -/
lemma Apos_lower (hz : 2 < z) (hC : C < z ^ 2) {p : ℝ × ℝ} (hp : p ∈ Apos C z) :
    Real.sqrt (4 * (z ^ 2 - C) / (z ^ 2 - 4)) ≤ p.1 ∧
      Real.sqrt (4 * (z ^ 2 - C) / (z ^ 2 - 4)) ≤ p.2 := by
  obtain ⟨hV, hx, hy⟩ := hp
  simp only [VS, mem_setOf_eq, fz] at hV
  have hz4 : 0 < z ^ 2 - 4 := by nlinarith
  constructor
  · rw [Real.sqrt_le_left hx.le, div_le_iff₀ hz4]
    -- discriminant in `y`
    nlinarith [sq_nonneg (2 * p.2 - z * p.1)]
  · rw [Real.sqrt_le_left hy.le, div_le_iff₀ hz4]
    nlinarith [sq_nonneg (2 * p.1 - z * p.2)]

/-- **Termination on `A₊`.** -/
lemma Apos_descent (hz : 2 < z) (hC : C < z ^ 2) :
    ∀ N : ℕ, ∀ p ∈ Apos C z,
      p.1 + p.2 ≤ N * (Real.sqrt (4 * (z ^ 2 - C) / (z ^ 2 - 4)) * (z ^ 2 - 4) / z) →
      ∃ q, SM z q ∧ Relation.ReflTransGen (SD z) p q := by
  set mm := Real.sqrt (4 * (z ^ 2 - C) / (z ^ 2 - 4)) with hmm
  have hz4 : 0 < z ^ 2 - 4 := by nlinarith
  have hmpos : 0 < mm := Real.sqrt_pos.2 (div_pos (by linarith) hz4)
  have hc : 0 < mm * (z ^ 2 - 4) / z := by positivity
  intro N
  induction N with
  | zero =>
    intro p hp hs
    have := hp.2.1; have := hp.2.2; simp at hs; linarith
  | succ N ih =>
    intro p hp hs
    by_cases hM : SM z p
    · exact ⟨p, hM, Relation.ReflTransGen.refl⟩
    · have hsup := sup_of_down hz hp.2.1 hp.2.2
      have hM' : sd1 z p < 0 ∨ sd2 z p < 0 := by
        by_contra h; push Not at h; exact hM ⟨h.1, h.2⟩
      rcases hM' with h1 | h2
      · set q := m1 z p
        have hq : q ∈ Apos C z := Apos_m1 hz hC hp
        have hstep : SD z p q := Or.inl ⟨h1, rfl⟩
        by_cases hMq : SM z q
        · exact ⟨q, hMq, Relation.ReflTransGen.single hstep⟩
        · -- non-terminal: the next step is `m₂`, so `x + y` drops by at least `c`
          have hd2 : sd2 z q < 0 := by
            by_contra h; push Not at h
            exact hMq ⟨by simp only [q]; rw [sd1_m1]; linarith, h⟩
          have hlow := (Apos_lower hz hC hp).2
          have hdrop : mm * (z ^ 2 - 4) / z ≤ p.1 - q.1 := by
            simp only [q, m1, sd1, sd2] at hd2 h1 ⊢
            rw [div_le_iff₀ (by linarith)]
            have hzy : 0 < p.2 := hp.2.2
            nlinarith
          have hs' : q.1 + q.2 ≤ N * (mm * (z ^ 2 - 4) / z) := by
            have : q.2 = p.2 := rfl
            push_cast at hs; linarith
          obtain ⟨r, hr, hd⟩ := ih q hq hs'
          exact ⟨r, hr, Relation.ReflTransGen.head hstep hd⟩
      · set q := m2 z p
        have hq : q ∈ Apos C z := Apos_m2 hz hC hp
        have hstep : SD z p q := Or.inr ⟨h2, rfl⟩
        by_cases hMq : SM z q
        · exact ⟨q, hMq, Relation.ReflTransGen.single hstep⟩
        · have hd1 : sd1 z q < 0 := by
            by_contra h; push Not at h
            exact hMq ⟨h, by simp only [q]; rw [sd2_m2]; linarith⟩
          have hlow := (Apos_lower hz hC hp).1
          have hdrop : mm * (z ^ 2 - 4) / z ≤ p.2 - q.2 := by
            simp only [q, m2, sd1, sd2] at hd1 h2 ⊢
            rw [div_le_iff₀ (by linarith)]
            have hzx : 0 < p.1 := hp.2.1
            nlinarith
          have hs' : q.1 + q.2 ≤ N * (mm * (z ^ 2 - 4) / z) := by
            have : q.1 = p.1 := rfl
            push_cast at hs; linarith
          obtain ⟨r, hr, hd⟩ := ih q hq hs'
          exact ⟨r, hr, Relation.ReflTransGen.head hstep hd⟩

lemma rtc_sd_sorbit {p q : ℝ × ℝ} (h : Relation.ReflTransGen (SD z) p q) : SOrbit z p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
                    · exact ih.tail (Or.inl rfl)
                    · exact ih.tail (Or.inr rfl)

lemma sorbit_neg {p q : ℝ × ℝ} (h : SOrbit z p q) : SOrbit z (-p) (-q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    rcases hs with rfl | rfl
    · refine ih.tail (Or.inl ?_); ext <;> simp [m1]; ring
    · refine ih.tail (Or.inr ?_); ext <;> simp [m2]; ring

/-- Existence and uniqueness on `A₊`. -/
lemma Apos_exists_unique (hz : 2 < z) (hC : C < z ^ 2) {p : ℝ × ℝ} (hp : p ∈ Apos C z) :
    ∃! q, (q ∈ Apos C z ∧ SM z q) ∧ SOrbit z p q := by
  set mm := Real.sqrt (4 * (z ^ 2 - C) / (z ^ 2 - 4))
  have hz4 : 0 < z ^ 2 - 4 := by nlinarith
  have hc : 0 < mm * (z ^ 2 - 4) / z := by
    have : 0 < mm := Real.sqrt_pos.2 (div_pos (by linarith) hz4)
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((p.1 + p.2) / (mm * (z ^ 2 - 4) / z))
  rw [div_lt_iff₀ hc] at hN
  obtain ⟨q, hq, hd⟩ := Apos_descent hz hC N p hp hN.le
  have hqo := rtc_sd_sorbit hd
  have hqA := Apos_orbit hz hC hp hqo
  refine ⟨q, ⟨⟨hqA, hq⟩, hqo⟩, fun r ⟨⟨hrA, hr⟩, hro⟩ => ?_⟩
  have h := sorbit_sub_descent hz hC hqA hq (hqo.symm.trans hro)
  rcases Relation.ReflTransGen.cases_head h with h' | ⟨c, hc', -⟩
  · exact h'
  · exact (sm_no_step hr hc').elim

/-- **BBH Lemma 4.1 c), fundamental domain.** For `z > 2` and `C < z²`, every orbit of the restricted
action on `V(C)_z` meets the chamber `D` in exactly one point. -/
theorem bbh_lemma_4_1c_fd (hz : 2 < z) (hC : C < z ^ 2) :
    ∀ p ∈ VS C z, ∃! q, q ∈ Dc z ∧ SOrbit z p q := by
  intro p hp
  have hcomp := (bbh_lemma_4_1c_components hz hC).1
  rw [hcomp] at hp
  rcases hp with hp | hp
  · obtain ⟨q, ⟨⟨hqA, hq⟩, hqo⟩, hu⟩ := Apos_exists_unique hz hC hp
    refine ⟨q, ⟨Or.inl ⟨hqA.2.1, hq⟩, hqo⟩, fun r ⟨hrD, hro⟩ => ?_⟩
    have hrA := Apos_orbit hz hC hp hro
    rcases hrD with hr | hr
    · exact hu r ⟨⟨hrA, hr.2⟩, hro⟩
    · linarith [hrA.2.1, hr.1]
  · -- negate into `A₊`
    have hnp : -p ∈ Apos C z := by
      obtain ⟨hV, h1, h2⟩ := hp
      exact ⟨by simp only [VS, mem_setOf_eq] at hV ⊢; rw [fz_neg]; exact hV,
        by simp; linarith, by simp; linarith⟩
    obtain ⟨q, ⟨⟨hqA, hq⟩, hqo⟩, hu⟩ := Apos_exists_unique hz hC hnp
    have hqo' : SOrbit z p (-q) := by have := sorbit_neg hqo; simpa using this
    refine ⟨-q, ⟨Or.inr ⟨by simp; linarith [hqA.2.1], ?_, ?_⟩, hqo'⟩, fun r ⟨hrD, hro⟩ => ?_⟩
    · have h1 := hq.1; simp only [sd1] at h1 ⊢; simp only [Prod.fst_neg, Prod.snd_neg]; linarith
    · have h2 := hq.2; simp only [sd2] at h2 ⊢; simp only [Prod.fst_neg, Prod.snd_neg]; linarith
    · have hro' : SOrbit z (-p) (-r) := sorbit_neg hro
      have hrA := Apos_orbit hz hC hnp hro'
      rcases hrD with hr | hr
      · have := hrA.2.1; simp only [Prod.fst_neg] at this; linarith [hr.1]
      · have : -r = q := hu (-r) ⟨⟨hrA, by
          simp only [SM, sd1, sd2, Prod.fst_neg, Prod.snd_neg]
          simp only [sd1, sd2] at hr
          constructor <;> linarith [hr.2.1, hr.2.2]⟩, hro'⟩
        rw [← this, neg_neg]

end QuiverMutation.BBH
