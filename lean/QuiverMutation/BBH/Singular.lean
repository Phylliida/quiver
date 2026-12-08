import QuiverMutation.BBH.RealBasic

/-!
# Beineke–Brüstle–Hille, Theorem 4.2 a): smoothness and singular points of `V(C)`

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Thm 4.2 a).

"`V(C)` is a smooth manifold for all `C ≠ 4`, and for `C = 4` it has four cone singularities."

* `hasStrictFDerivAt_fM` — `f` is strictly differentiable with derivative `dM p` (gradient `gradM p`).
* `gradM_eq_zero_iff` — the critical points of `f` are `0, (2,2,2), (2,−2,−2), (−2,2,−2), (−2,−2,2)`.
* `origin_isolated_VC0` — `0` is an isolated point of `V(0)` (the paper: "not a singular point over `ℝ`").
* **`bbh_thm_4_2a_smooth`** — for `C ≠ 4` every point of `V(C)` other than the isolated point
  `0 ∈ V(0)` has a chart straightening `f` (implicit function theorem), i.e. `V(C)` is a
  2-dimensional `C¹` submanifold there.
* **`bbh_thm_4_2a_cone`** — the singular points of `V(4)` are exactly the four points above; at each of
  them `f − 4 = Q + (cubic)` with `Q` a non-degenerate indefinite quadratic form (a cone point).
-/

namespace QuiverMutation.BBH

open ContinuousLinearMap

/-- The gradient of `f`. -/
def gradM (p : R3) : R3 :=
  (2 * p.1 - p.2.1 * p.2.2, 2 * p.2.1 - p.1 * p.2.2, 2 * p.2.2 - p.1 * p.2.1)

/-- The derivative of `f` at `p`. -/
noncomputable def dM (p : R3) : R3 →L[ℝ] ℝ :=
  (2 * p.1 - p.2.1 * p.2.2) • fst ℝ ℝ (ℝ × ℝ) +
  (2 * p.2.1 - p.1 * p.2.2) • ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) +
  (2 * p.2.2 - p.1 * p.2.1) • ((snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))

lemma dM_apply (p v : R3) : dM p v = (2 * p.1 - p.2.1 * p.2.2) * v.1 +
    (2 * p.2.1 - p.1 * p.2.2) * v.2.1 + (2 * p.2.2 - p.1 * p.2.1) * v.2.2 := by
  simp [dM]

lemma hasStrictFDerivAt_fM (p : R3) : HasStrictFDerivAt fM (dM p) p := by
  have h1 : HasStrictFDerivAt (fun q : R3 => q.1) (fst ℝ ℝ (ℝ × ℝ)) p := hasStrictFDerivAt_fst
  have h2 : HasStrictFDerivAt (fun q : R3 => q.2.1) ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) p :=
    hasStrictFDerivAt_snd.fst
  have h3 : HasStrictFDerivAt (fun q : R3 => q.2.2) ((snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) p :=
    hasStrictFDerivAt_snd.snd
  have h := (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).sub ((h1.mul h2).mul h3)
  have hf : fM = fun q : R3 => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 - q.1 * q.2.1 * q.2.2 := rfl
  rw [hf]
  convert h using 1
  ext v <;> simp [dM] <;> ring

lemma dM_eq_zero_iff (p : R3) : dM p = 0 ↔ gradM p = 0 := by
  constructor
  · intro h
    have e1 := congrArg (fun L => L (1, 0, 0)) h
    have e2 := congrArg (fun L => L (0, 1, 0)) h
    have e3 := congrArg (fun L => L (0, 0, 1)) h
    simp only [dM_apply, zero_apply] at e1 e2 e3
    simp only [gradM, Prod.mk_eq_zero]
    refine ⟨by linarith, by linarith, by linarith⟩
  · intro h
    simp only [gradM, Prod.mk_eq_zero] at h
    ext v <;> simp [dM_apply, h.1, h.2.1, h.2.2]

/-- The five critical points of `f`. -/
def critSet : Set R3 := {0, (2, 2, 2), (2, -2, -2), (-2, 2, -2), (-2, -2, 2)}

/-- The four singular points of `V(4)`. -/
def singSet : Set R3 := {(2, 2, 2), (2, -2, -2), (-2, 2, -2), (-2, -2, 2)}

/-- **Critical points of `f`.** -/
theorem gradM_eq_zero_iff (p : R3) : gradM p = 0 ↔ p ∈ critSet := by
  obtain ⟨x, y, z⟩ := p
  simp only [gradM, critSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, Prod.zero_eq_mk]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' : 2 * x = y * z := by linarith
    have h2' : 2 * y = x * z := by linarith
    have h3' : 2 * z = x * y := by linarith
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by linarith
      have hz : z = 0 := by linarith
      left; exact ⟨rfl, hy, hz⟩
    · have hy : y ≠ 0 := by rintro rfl; apply hx; linarith
      have hz : z ≠ 0 := by rintro rfl; apply hx; linarith
      have ex : y * z * (x ^ 2 - 4) = 0 := by linear_combination (-x * y) * h2' + (-2 * y) * h3'
      have ey : x * z * (y ^ 2 - 4) = 0 := by linear_combination (-x * y) * h1' + (-2 * x) * h3'
      have ez : x * y * (z ^ 2 - 4) = 0 := by linear_combination (-x * z) * h1' + (-2 * x) * h2'
      have hx2 : (x - 2) * (x + 2) = 0 := by
        have := (mul_eq_zero.1 ex).resolve_left (mul_ne_zero hy hz); linarith
      have hy2 : (y - 2) * (y + 2) = 0 := by
        have := (mul_eq_zero.1 ey).resolve_left (mul_ne_zero hx hz); linarith
      have hz2 : (z - 2) * (z + 2) = 0 := by
        have := (mul_eq_zero.1 ez).resolve_left (mul_ne_zero hx hy); linarith
      have hx' : x = 2 ∨ x = -2 := by
        rcases mul_eq_zero.1 hx2 with h | h
        · left; linarith
        · right; linarith
      have hy' : y = 2 ∨ y = -2 := by
        rcases mul_eq_zero.1 hy2 with h | h
        · left; linarith
        · right; linarith
      have hz' : z = 2 ∨ z = -2 := by
        rcases mul_eq_zero.1 hz2 with h | h
        · left; linarith
        · right; linarith
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
        first | (norm_num at h1'; done) | norm_num
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩) <;> norm_num

lemma fM_of_mem_singSet {p : R3} (hp : p ∈ singSet) : fM p = 4 := by
  simp only [singSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

/-- **`0` is an isolated point of `V(0)`**: no other point of `V(0)` has sup-norm `< 1`. -/
theorem origin_isolated_VC0 {p : R3} (hp : p ∈ VC 0) (hn : ‖p‖ < 1) : p = 0 := by
  obtain ⟨x, y, z⟩ := p
  simp only [VC, Set.mem_setOf_eq, fM_mk] at hp
  have hx : |x| < 1 := by
    have := norm_fst_le ((x, y, z) : R3); rw [Real.norm_eq_abs] at this; linarith
  have hy : |y| < 1 := by
    have h1 := norm_snd_le ((x, y, z) : R3)
    have h2 := norm_fst_le ((y, z) : ℝ × ℝ)
    simp only [Real.norm_eq_abs] at h2
    linarith
  have hz : |z| < 1 := by
    have h1 := norm_snd_le ((x, y, z) : R3)
    have h2 := norm_snd_le ((y, z) : ℝ × ℝ)
    simp only [Real.norm_eq_abs] at h2
    linarith
  have hxyz : x * y * z ≤ |x| * |y| * |z| := by
    rw [← abs_mul, ← abs_mul]; exact le_abs_self _
  have hab : 0 ≤ |x| * |y| := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have hc : |x| * |y| * |z| ≤ |x| * |y| := by nlinarith [abs_nonneg z]
  have sx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have sy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have sz : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  have key : |x| ^ 2 + |y| ^ 2 + 2 * |z| ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (|x| - |y|)]
  have ax : |x| = 0 := by nlinarith [sq_nonneg (|x|), sq_nonneg (|y|), sq_nonneg (|z|), abs_nonneg x]
  have ay : |y| = 0 := by nlinarith [sq_nonneg (|x|), sq_nonneg (|y|), sq_nonneg (|z|), abs_nonneg y]
  have az : |z| = 0 := by nlinarith [sq_nonneg (|x|), sq_nonneg (|y|), sq_nonneg (|z|), abs_nonneg z]
  simp only [abs_eq_zero] at ax ay az
  simp [ax, ay, az]

/-- On `V(C)`: the gradient vanishes iff `C = 4` and `p` is one of the four points, or `C = 0` and
`p = 0`. -/
theorem gradM_eq_zero_iff_of_mem {C : ℝ} {p : R3} (hp : p ∈ VC C) :
    gradM p = 0 ↔ (C = 4 ∧ p ∈ singSet) ∨ (C = 0 ∧ p = 0) := by
  rw [gradM_eq_zero_iff]
  simp only [VC, Set.mem_setOf_eq] at hp
  constructor
  · intro h
    simp only [critSet, Set.mem_insert_iff] at h
    rcases h with rfl | h
    · right; refine ⟨?_, rfl⟩; rw [← hp]; simp [fM]
    · left; refine ⟨?_, h⟩; rw [← hp]; exact fM_of_mem_singSet h
  · rintro (⟨-, h⟩ | ⟨-, rfl⟩)
    · exact Or.inr h
    · exact Or.inl rfl

lemma range_dM_eq_top {p : R3} (hp : gradM p ≠ 0) : LinearMap.range (dM p : R3 →ₗ[ℝ] ℝ) = ⊤ := by
  have hne : dM p ≠ 0 := fun h => hp ((dM_eq_zero_iff p).1 h)
  obtain ⟨v, hv⟩ : ∃ v, dM p v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (ContinuousLinearMap.ext hc)
  rw [LinearMap.range_eq_top]
  intro r
  refine ⟨(r / dM p v) • v, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
  field_simp

lemma finrank_ker_dM {p : R3} (hp : gradM p ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (dM p : R3 →ₗ[ℝ] ℝ)) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (dM p : R3 →ₗ[ℝ] ℝ)
  rw [range_dM_eq_top hp, finrank_top] at h
  simp only [Module.finrank_self, Module.finrank_prod] at h
  omega

/-- **Charts at regular points (implicit function theorem).** If `∇f(p) ≠ 0`, there is an open
partial homeomorphism `e` of `ℝ³` onto an open subset of `ℝ × K`, `K` a 2-dimensional real space, with
`p ∈ source e` and first coordinate `f`: near `p`, `V(f p)` corresponds to the plane `{f p} × K`. -/
theorem chart_of_regular {p : R3} (hp : gradM p ≠ 0) :
    ∃ e : OpenPartialHomeomorph R3 (ℝ × LinearMap.ker (dM p : R3 →ₗ[ℝ] ℝ)),
      p ∈ e.source ∧ (∀ q ∈ e.source, (e q).1 = fM q) ∧
      Module.finrank ℝ (LinearMap.ker (dM p : R3 →ₗ[ℝ] ℝ)) = 2 := by
  have hf := hasStrictFDerivAt_fM p
  have hr := range_dM_eq_top hp
  refine ⟨hf.implicitToOpenPartialHomeomorph fM (dM p) hr,
    hf.mem_implicitToOpenPartialHomeomorph_source hr, fun q _ => ?_, finrank_ker_dM hp⟩
  exact hf.implicitToOpenPartialHomeomorph_fst hr q

/-- **BBH Theorem 4.2 a), smooth part.** For `C ≠ 4`, `V(C)` is a smooth surface: every point
`p ∈ V(C)` is a regular point of `f` (so `V(C)` is a 2-dimensional `C¹` submanifold near `p`, with a
chart straightening `f`), except the point `p = 0` of `V(0)`, which is an isolated point of `V(0)`. -/
theorem bbh_thm_4_2a_smooth {C : ℝ} (hC : C ≠ 4) {p : R3} (hp : p ∈ VC C) :
    (C = 0 ∧ p = 0 ∧ ∀ q ∈ VC 0, ‖q‖ < 1 → q = 0) ∨
    (gradM p ≠ 0 ∧ ∃ e : OpenPartialHomeomorph R3 (ℝ × LinearMap.ker (dM p : R3 →ₗ[ℝ] ℝ)),
      p ∈ e.source ∧ (∀ q ∈ e.source, (e q).1 = fM q) ∧
      Module.finrank ℝ (LinearMap.ker (dM p : R3 →ₗ[ℝ] ℝ)) = 2) := by
  by_cases hg : gradM p = 0
  · rcases (gradM_eq_zero_iff_of_mem hp).1 hg with ⟨h4, -⟩ | ⟨h0, h⟩
    · exact absurd h4 hC
    · exact Or.inl ⟨h0, h, fun q hq hn => origin_isolated_VC0 hq hn⟩
  · exact Or.inr ⟨hg, chart_of_regular hg⟩

/-- The quadratic part of `f` at `p`: `f(p + v) = f(p) + df_p(v) + Q_p(v) − v₁v₂v₃`. -/
def QM (p v : R3) : ℝ :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 - p.2.2 * v.1 * v.2.1 - p.2.1 * v.1 * v.2.2 - p.1 * v.2.1 * v.2.2

/-- The Hessian of `f` at `p` (`Q_p(v) = ½ vᵀ H_p v`). -/
def hessM (p : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, -p.2.2, -p.2.1; -p.2.2, 2, -p.1; -p.2.1, -p.1, 2]

/-- Exact Taylor expansion of `f`. -/
lemma fM_add (p v : R3) : fM (p + v) = fM p + dM p v + QM p v - v.1 * v.2.1 * v.2.2 := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨a, b, c⟩ := v
  simp only [Prod.mk_add_mk, fM_mk, dM_apply, QM]
  ring

lemma QM_eq_hess (p v : R3) :
    QM p v = (1 / 2) * (![v.1, v.2.1, v.2.2] ⬝ᵥ (hessM p).mulVec ![v.1, v.2.1, v.2.2]) := by
  simp [QM, hessM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **BBH Theorem 4.2 a), singular part.** The singular points of `V(4)` (points where `∇f = 0`) are
exactly `(2,2,2), (2,−2,−2), (−2,2,−2), (−2,−2,2)`, and each is a cone point: `f(p + v) − 4 = Q_p(v) −
v₁v₂v₃` with `Q_p` a non-degenerate (`det H_p = −32`) indefinite quadratic form. -/
theorem bbh_thm_4_2a_cone :
    {p ∈ VC 4 | gradM p = 0} = singSet ∧
    ∀ p ∈ singSet, (∀ v : R3, fM (p + v) - 4 = QM p v - v.1 * v.2.1 * v.2.2) ∧
      (hessM p).det = -32 ∧ (∃ v, 0 < QM p v) ∧ (∃ w, QM p w < 0) := by
  refine ⟨?_, fun p hp => ?_⟩
  · ext p
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hp, hg⟩
      rcases (gradM_eq_zero_iff_of_mem hp).1 hg with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · norm_num at h
    · intro h
      refine ⟨fM_of_mem_singSet h, (gradM_eq_zero_iff p).2 ?_⟩
      simp only [singSet, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      simp only [critSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  · have h4 := fM_of_mem_singSet hp
    have hg : gradM p = 0 := (gradM_eq_zero_iff p).2 (by
      simp only [singSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      simp only [critSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto)
    have hd : dM p = 0 := (dM_eq_zero_iff p).2 hg
    refine ⟨fun v => ?_, ?_, ?_⟩
    · rw [fM_add, hd, h4, ContinuousLinearMap.zero_apply]; ring
    · simp only [singSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        simp [hessM, Matrix.det_fin_three] <;> norm_num
    · simp only [singSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨⟨(1, -1, 0), by norm_num [QM]⟩, ⟨(1, 1, 1), by norm_num [QM]⟩⟩
      · exact ⟨⟨(0, 1, -1), by norm_num [QM]⟩, ⟨(1, -1, -1), by norm_num [QM]⟩⟩
      · exact ⟨⟨(1, 0, -1), by norm_num [QM]⟩, ⟨(-1, 1, -1), by norm_num [QM]⟩⟩
      · exact ⟨⟨(1, -1, 0), by norm_num [QM]⟩, ⟨(-1, -1, 1), by norm_num [QM]⟩⟩

end QuiverMutation.BBH
