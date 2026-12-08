import QuiverMutation.BBH.Thm42b
import QuiverMutation.BBH.SlicesDense

/-!
# Tools for BBH Theorem 4.2 c) (counting connected components of `V(C)`)

* `disc_xz` etc. — `(2y − xz)² = (x² − 4)(z² − 4) − 4(4 − f)`; hence on `V(C)`, `C < 4`, either all
  `|xᵢ| < 2` or all `|xᵢ| > 2` (`dichotomy_lt4`), and for `C = 4` either all `≤ 2` or all `≥ 2`.
* `card_components_of_label` — a continuous surjective "label" map to a finite discrete type with
  preconnected fibres counts the connected components.
* `ellipse_preconnected`, `branch_preconnected` — slices at height `z` (`|z| < 2`: ellipse,
  `z > 2`, `C < z²`: the positive hyperbola branch) are connected.
* sign changes `sgA`, `sgB`, `sgC` and the rotation `rot3` preserve `f`.
-/

namespace QuiverMutation.BBH

open Set

/-! ### Discriminants -/

lemma disc_y (x y z : ℝ) :
    (2 * y - x * z) ^ 2 = (x ^ 2 - 4) * (z ^ 2 - 4) - 4 * (4 - fM (x, y, z)) := by
  simp [fM]; ring
lemma disc_x (x y z : ℝ) :
    (2 * x - y * z) ^ 2 = (y ^ 2 - 4) * (z ^ 2 - 4) - 4 * (4 - fM (x, y, z)) := by
  simp [fM]; ring
lemma disc_z (x y z : ℝ) :
    (2 * z - x * y) ^ 2 = (x ^ 2 - 4) * (y ^ 2 - 4) - 4 * (4 - fM (x, y, z)) := by
  simp [fM]; ring

lemma sq_lt_four_iff {a : ℝ} : a ^ 2 < 4 ↔ |a| < 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma four_lt_sq_iff {a : ℝ} : 4 < a ^ 2 ↔ 2 < |a| := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- **Dichotomy for `C < 4`.** -/
lemma dichotomy_lt4 {C : ℝ} (hC : C < 4) {p : R3} (hp : p ∈ VC C) :
    (|p.1| < 2 ∧ |p.2.1| < 2 ∧ |p.2.2| < 2) ∨ (2 < |p.1| ∧ 2 < |p.2.1| ∧ 2 < |p.2.2|) := by
  obtain ⟨x, y, z⟩ := p
  simp only [VC, mem_setOf_eq] at hp
  have h1 := disc_y x y z; have h2 := disc_x x y z; have h3 := disc_z x y z
  rw [hp] at h1 h2 h3
  have p1 : 0 < (x ^ 2 - 4) * (z ^ 2 - 4) := by nlinarith [sq_nonneg (2 * y - x * z)]
  have p2 : 0 < (y ^ 2 - 4) * (z ^ 2 - 4) := by nlinarith [sq_nonneg (2 * x - y * z)]
  have p3 : 0 < (x ^ 2 - 4) * (y ^ 2 - 4) := by nlinarith [sq_nonneg (2 * z - x * y)]
  simp only [← sq_lt_four_iff, ← four_lt_sq_iff]
  rcases lt_or_gt_of_ne (show x ^ 2 - 4 ≠ 0 by intro h; rw [h, zero_mul] at p1; exact lt_irrefl _ p1)
    with hx | hx
  · left
    have hz : z ^ 2 - 4 < 0 := by
      by_contra h; push Not at h; nlinarith
    have hy : y ^ 2 - 4 < 0 := by
      by_contra h; push Not at h; nlinarith
    exact ⟨by linarith, by linarith, by linarith⟩
  · right
    have hz : 0 < z ^ 2 - 4 := by
      by_contra h; push Not at h; nlinarith
    have hy : 0 < y ^ 2 - 4 := by
      by_contra h; push Not at h; nlinarith
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Dichotomy for `C = 4`.** -/
lemma dichotomy_eq4 {p : R3} (hp : p ∈ VC 4) :
    (|p.1| ≤ 2 ∧ |p.2.1| ≤ 2 ∧ |p.2.2| ≤ 2) ∨ (2 ≤ |p.1| ∧ 2 ≤ |p.2.1| ∧ 2 ≤ |p.2.2|) := by
  obtain ⟨x, y, z⟩ := p
  simp only [VC, mem_setOf_eq] at hp
  have h1 := disc_y x y z; have h2 := disc_x x y z; have h3 := disc_z x y z
  rw [hp] at h1 h2 h3
  have p1 : 0 ≤ (x ^ 2 - 4) * (z ^ 2 - 4) := by nlinarith [sq_nonneg (2 * y - x * z)]
  have p2 : 0 ≤ (y ^ 2 - 4) * (z ^ 2 - 4) := by nlinarith [sq_nonneg (2 * x - y * z)]
  have p3 : 0 ≤ (x ^ 2 - 4) * (y ^ 2 - 4) := by nlinarith [sq_nonneg (2 * z - x * y)]
  have e : ∀ a : ℝ, (|a| ≤ 2 ↔ a ^ 2 ≤ 4) ∧ (2 ≤ |a| ↔ 4 ≤ a ^ 2) := fun a => by
    constructor
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp only [(e _).1, (e _).2]
  by_cases hx : x ^ 2 < 4
  · left
    have hz : z ^ 2 ≤ 4 := by by_contra h; push Not at h; nlinarith
    have hy : y ^ 2 ≤ 4 := by by_contra h; push Not at h; nlinarith
    exact ⟨hx.le, hy, hz⟩
  · push Not at hx
    rcases eq_or_lt_of_le hx with hx | hx
    · -- `x² = 4`: decided by `y, z`
      by_cases hy : y ^ 2 < 4
      · left
        have hz : z ^ 2 ≤ 4 := by by_contra h; push Not at h; nlinarith
        exact ⟨hx.symm.le, hy.le, hz⟩
      · right; push Not at hy
        have hz : 4 ≤ z ^ 2 := by
          by_contra h; push Not at h
          rcases eq_or_lt_of_le hy with hy | hy
          · -- `x² = y² = 4`
            have : (2 * z - x * y) ^ 2 = 0 := by rw [h3, ← hx, ← hy]; ring
            have hz' : 2 * z = x * y := by nlinarith [sq_nonneg (2 * z - x * y)]
            have : 4 * z ^ 2 = 16 := by nlinarith
            linarith
          · nlinarith
        exact ⟨hx.le, hy, hz⟩
    · right
      have hz : 4 ≤ z ^ 2 := by by_contra h; push Not at h; nlinarith
      have hy : 4 ≤ y ^ 2 := by by_contra h; push Not at h; nlinarith
      exact ⟨hx.le, hy, hz⟩

/-- On the unbounded part (`C ≤ 4`, all `|xᵢ| ≥ 2`), `xyz > 0`. -/
lemma xyz_pos {C : ℝ} (hC : C ≤ 4) {p : R3} (hp : p ∈ VC C)
    (h : 2 ≤ |p.1| ∧ 2 ≤ |p.2.1| ∧ 2 ≤ |p.2.2|) : 0 < p.1 * p.2.1 * p.2.2 := by
  obtain ⟨x, y, z⟩ := p
  simp only [VC, mem_setOf_eq, fM_mk] at hp
  obtain ⟨hx, hy, hz⟩ := h
  simp only at hx hy hz
  have : 4 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  have : 4 ≤ y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have : 4 ≤ z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  nlinarith

/-! ### Symmetries -/

/-- `(x, y, z) ↦ (x, −y, −z)`. -/
def sgA (p : R3) : R3 := (p.1, -p.2.1, -p.2.2)
/-- `(x, y, z) ↦ (−x, y, −z)`. -/
def sgB (p : R3) : R3 := (-p.1, p.2.1, -p.2.2)
/-- `(x, y, z) ↦ (−x, −y, z)`. -/
def sgC (p : R3) : R3 := (-p.1, -p.2.1, p.2.2)

lemma fM_sgA (p : R3) : fM (sgA p) = fM p := by obtain ⟨x, y, z⟩ := p; simp [sgA]
lemma fM_sgB (p : R3) : fM (sgB p) = fM p := by obtain ⟨x, y, z⟩ := p; simp [sgB]
lemma fM_sgC (p : R3) : fM (sgC p) = fM p := by obtain ⟨x, y, z⟩ := p; simp [sgC]

lemma continuous_sgA : Continuous sgA := by unfold sgA; fun_prop
lemma continuous_sgB : Continuous sgB := by unfold sgB; fun_prop
lemma continuous_sgC : Continuous sgC := by unfold sgC; fun_prop

@[simp] lemma sgA_sgA (p : R3) : sgA (sgA p) = p := by simp [sgA]
@[simp] lemma sgB_sgB (p : R3) : sgB (sgB p) = p := by simp [sgB]
@[simp] lemma sgC_sgC (p : R3) : sgC (sgC p) = p := by simp [sgC]

lemma sgA_singSet {p : R3} (h : p ∈ singSet) : sgA p ∈ singSet := by
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [sgA]
lemma sgB_singSet {p : R3} (h : p ∈ singSet) : sgB p ∈ singSet := by
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [sgB]
lemma sgC_singSet {p : R3} (h : p ∈ singSet) : sgC p ∈ singSet := by
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [sgC]

/-- The inverse rotation `(x, y, z) ↦ (z, x, y)`. -/
def rot3i (p : R3) : R3 := (p.2.2, p.1, p.2.1)

lemma fM_rot3i (p : R3) : fM (rot3i p) = fM p := by obtain ⟨x, y, z⟩ := p; simp [rot3i]; ring
lemma continuous_rot3i : Continuous rot3i := by unfold rot3i; fun_prop
@[simp] lemma rot3_rot3i (p : R3) : rot3 (rot3i p) = p := rfl
@[simp] lemma rot3i_rot3 (p : R3) : rot3i (rot3 p) = p := rfl

lemma rot3_singSet {p : R3} (h : p ∈ singSet) : rot3 p ∈ singSet := by
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [rot3]
lemma rot3i_singSet {p : R3} (h : p ∈ singSet) : rot3i p ∈ singSet := by
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [rot3i]

lemma mem_singSet_abs {p : R3} (h : p ∈ singSet) : |p.1| = 2 ∧ |p.2.1| = 2 ∧ |p.2.2| = 2 := by
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

/-! ### Counting components by a label map -/

/-- **Counting connected components.** -/
theorem card_components_of_label {X ι : Type*} [TopologicalSpace X] [TopologicalSpace ι]
    [DiscreteTopology ι] [Fintype ι] (ℓ : X → ι) (hc : Continuous ℓ) (hs : Function.Surjective ℓ)
    (hf : ∀ i, IsPreconnected (ℓ ⁻¹' {i})) : Nat.card (ConnectedComponents X) = Fintype.card ι := by
  have hbij : Function.Bijective hc.connectedComponentsLift := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      simp only [Continuous.connectedComponentsLift_apply_coe] at hab
      rw [ConnectedComponents.coe_eq_coe]
      have hy : y ∈ ℓ ⁻¹' {ℓ x} := by simp [hab]
      have := (hf (ℓ x)).subset_connectedComponent (show x ∈ ℓ ⁻¹' {ℓ x} by simp) hy
      exact connectedComponent_eq this
    · intro i
      obtain ⟨x, rfl⟩ := hs i
      exact ⟨x, by simp⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card]

/-- Preconnectedness of a subset of a subtype, from the ambient set. -/
lemma isPreconnected_subtype_of {S T : Set R3} (hT : T ⊆ S) (h : IsPreconnected T) :
    IsPreconnected {x : S | (x : R3) ∈ T} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  convert h
  ext y; simp only [mem_image, mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨⟨y, hT hy⟩, hy, rfl⟩

/-! ### Connected slices -/

/-- The slice at height `z`. -/
def emb (z : ℝ) (q : ℝ × ℝ) : R3 := (q.1, q.2, z)

lemma continuous_emb (z : ℝ) : Continuous (emb z) := by unfold emb; fun_prop

lemma emb_mem_VC {C z : ℝ} {q : ℝ × ℝ} : emb z q ∈ VC C ↔ q ∈ VS C z := by
  simp only [emb, VC, VS, mem_setOf_eq, fM_mk, fz]

lemma Phi_PhiInv {z : ℝ} (hz : |z| < 2) (w : ℝ × ℝ) : Phi z (PhiInv z w) = w := by
  have hs := (sin_th_pos hz).ne'
  ext <;> simp [PhiInv, Phi] <;> field_simp <;> ring

/-- **The ellipse slices are connected.** For `|z| < 2`, `V(C)_z` is connected. -/
lemma ellipse_preconnected {z : ℝ} (hz : |z| < 2) (C : ℝ) : IsPreconnected (VS C z) := by
  by_cases hC : C < z ^ 2
  · rw [(slice_empty_iff hz C).2 hC]; exact isPreconnected_empty
  push Not at hC
  set r := Real.sqrt (C - z ^ 2)
  have hr2 : r ^ 2 = C - z ^ 2 := Real.sq_sqrt (by linarith)
  have heq : VS C z = range (fun t : ℝ => PhiInv z (r * Real.cos t, r * Real.sin t)) := by
    ext q
    simp only [VS, mem_setOf_eq, mem_range]
    constructor
    · intro hq
      have hn : (Phi z q).1 ^ 2 + (Phi z q).2 ^ 2 = (r, (0 : ℝ)).1 ^ 2 + (r, (0 : ℝ)).2 ^ 2 := by
        rw [normsq_Phi hz, hq]; simp [hr2]
      obtain ⟨ψ, hψ⟩ := exists_rot_eq hn.symm
      refine ⟨ψ, ?_⟩
      rw [← PhiInv_Phi hz q, ← hψ]; simp [rotA]
    · rintro ⟨t, rfl⟩
      have := normsq_Phi hz (PhiInv z (r * Real.cos t, r * Real.sin t))
      rw [Phi_PhiInv hz] at this
      simp only at this
      have hcs := Real.sin_sq_add_cos_sq t
      nlinarith
  rw [heq]
  apply isPreconnected_range
  unfold PhiInv
  have := (sin_th_pos hz).ne'
  fun_prop (disch := assumption)

/-- The positive hyperbola branches are connected (`z > 2`, `C < z²`). -/
lemma branch_preconnected {z C : ℝ} (hz : 2 < z) (hC : C < z ^ 2) : IsPreconnected (Apos C z) := by
  have h := (bbh_lemma_4_1c_components hz hC)
  obtain ⟨p, hp⟩ := h.2.1
  rw [← h.2.2.2.1 p hp]; exact isPreconnected_connectedComponentIn

lemma emb_image_preconnected {S : Set (ℝ × ℝ)} (z : ℝ) (h : IsPreconnected S) :
    IsPreconnected (emb z '' S) := h.image _ (continuous_emb z).continuousOn

/-- Points of `VC` at height `z` lie in the embedded slice. -/
lemma mem_emb_slice {C : ℝ} {p : R3} (hp : p ∈ VC C) : p ∈ emb p.2.2 '' VS C p.2.2 := by
  obtain ⟨x, y, z⟩ := p
  exact ⟨(x, y), emb_mem_VC.1 hp, rfl⟩

lemma emb_slice_sub {C z : ℝ} : emb z '' VS C z ⊆ VC C := by
  rintro _ ⟨q, hq, rfl⟩; exact emb_mem_VC.2 hq

/-- Union of two preconnected sets sharing a point. -/
lemma union_preconnected {A B : Set R3} {x : R3} (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hxA : x ∈ A) (hxB : x ∈ B) : IsPreconnected (A ∪ B) := hA.union x hxA hxB hB

end QuiverMutation.BBH
