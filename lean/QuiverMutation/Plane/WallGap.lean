import QuiverMutation.Plane.Schedule

/-! The gap at a wall. The dihedral argument of DyadicDescent.Gap needs
strict positivity only on the *two* vectors, not on all simple roots.
This also avoids any appeal to limits when comparing masses. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {B : Mat n} (hB : IsSkew B)
section Weak
include hB
lemma nn_of_pos {ψ : Fin n → ℝ} (hψ : ∀ k, 0 ≤ ψ k) {x : Vec n} (hx : IsRealRoot (cartan B) x)
    (h : 0 < ev ψ x) : Nonneg x := by
  rcases QuiverMutation.ST.realRoot_nonneg_or_nonpos hB hx with hn | hn
  · exact hn
  · exfalso
    have : ev ψ x ≤ 0 := by
      rw [ev_eq_sum_simple]
      apply Finset.sum_nonpos
      intro i _
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn i) (hψ i)
    linarith

/-- **The strict gap (1).** -/
theorem wall_gap {u v : Vec n} (hu : IsRealRoot (cartan B) u) (hv : IsRealRoot (cartan B) v)
    {ψ : Fin n → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (hA : 0 < ev ψ u) (hB' : 0 < ev ψ v)
    (hc : 0 < bil (cartan B) u v) (hind : ∀ a b : ℤ, a • v + b • u = 0 → b = 0) :
    (bil (cartan B) u v : ℝ) * ev ψ u * ev ψ v < ev ψ u ^ 2 + ev ψ v ^ 2 := by
  have hS := isCartanLike_cartan hB
  set c := bil (cartan B) u v with hcdef
  set A := ev ψ u
  set Bv := ev ψ v
  by_cases hc1 : c = 1
  · rw [hc1]; push_cast; nlinarith [sq_nonneg (A - Bv), mul_pos hA hB']
  have hc2 : 2 ≤ c := by omega
  by_contra hQ
  push Not at hQ
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  -- the two sequences
  set F := dihF c u v
  set G : ℕ → Vec n := dihF c (c • v - u) v
  have hFrec : ∀ j, F (j + 2) = c • F (j + 1) - F j := fun j => rfl
  have hGrec : ∀ j, G (j + 2) = c • G (j + 1) - G j := fun j => rfl
  have hvv := IsRealRoot.bil_self hS hv
  have huu := IsRealRoot.bil_self hS hu
  have hvu : bil (cartan B) v u = c := by rw [bil_comm hS]
  -- `f_{-1} = c v - u` is a real root: `-(s_v u)`
  have hw : IsRealRoot (cartan B) (c • v - u) := by
    have := (realRoot_reflect hS hv hu).neg hS
    rw [reflMat_mulVec, hvu] at this
    convert this using 1; abel
  have hww : bil (cartan B) (c • v - u) (c • v - u) = 2 := IsRealRoot.bil_self hS hw
  have hvw : bil (cartan B) v (c • v - u) = c := by
    rw [show c • v - u = c • v + (-1 : ℤ) • u by simp [sub_eq_add_neg], bil_lin2r, hvv, hvu]; ring
  have hFb := dih_bil hB F c hFrec hvv huu hvu
  have hGb := dih_bil hB G c hGrec hvv hww hvw
  have hFr := dih_root hB F c hFrec (fun j => by rw [bil_comm hS]; exact (hFb j).2.2) hv hu
  have hGr := dih_root hB G c hGrec (fun j => by rw [bil_comm hS]; exact (hGb j).2.2) hv hw
  -- heights
  have hFh : ∀ j, ev ψ (F (j + 2)) = c * ev ψ (F (j + 1)) - ev ψ (F j) := fun j => by
    rw [hFrec, sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
  have hGh : ∀ j, ev ψ (G (j + 2)) = c * ev ψ (G (j + 1)) - ev ψ (G j) := fun j => by
    rw [hGrec, sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
  have hG1 : ev ψ (G 1) = c * Bv - A := by
    show ev ψ (c • v - u) = _
    rw [sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
  have hG1pos : 0 < ev ψ (G 1) := by
    rw [hG1]
    have : A * (c * Bv - A) = Bv ^ 2 - (A ^ 2 + Bv ^ 2 - c * A * Bv) := by ring
    nlinarith
  have hFpos := dih_pos (fun j => ev ψ (F j)) c hFh hB' hA (by
    show Bv ^ 2 + A ^ 2 - c * Bv * A ≤ 0; nlinarith)
  have hGpos := dih_pos (fun j => ev ψ (G j)) c hGh hB' hG1pos (by
    show Bv ^ 2 + ev ψ (G 1) ^ 2 - c * Bv * ev ψ (G 1) ≤ 0
    rw [hG1]; nlinarith)
  -- `s_v f_j = -f_{-j}`
  have hrefl : ∀ j, reflMat (cartan B) v *ᵥ F j = -G j ∧
      reflMat (cartan B) v *ᵥ F (j + 1) = -G (j + 1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · show reflMat (cartan B) v *ᵥ v = -v
        rw [reflMat_mulVec, hvv]; ext i; simp; ring
      · show reflMat (cartan B) v *ᵥ u = -(c • v - u)
        rw [reflMat_mulVec, hvu]; abel
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      show reflMat (cartan B) v *ᵥ F (j + 2) = -G (j + 2)
      rw [hFrec, hGrec, mulVec_sub, mulVec_smul, ih.1, ih.2]; ext i; simp; ring
  -- the inversion set of `s_v` is infinite
  have hW : IsW (cartan B) (reflMat (cartan B) v) := IsRealRoot.reflMat_isW hS hv
  have hfin := invW_finite hB hW
  apply Set.infinite_of_injective_forall_mem (f := fun j => F (j + 1)) _ _ hfin
  · intro j k hjk
    simp only at hjk
    have e1 := dihF_eq c u v (j + 1)
    have e2 := dihF_eq c u v (k + 1)
    have : (dihA c (j + 1) - dihA c (k + 1)) • v + (dihB c (j + 1) - dihB c (k + 1)) • u = 0 := by
      have h' : F (j + 1) - F (k + 1) = 0 := by rw [hjk, sub_self]
      simp only [F] at h'
      rw [e1, e2] at h'
      rw [← h']; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hb := hind _ _ this
    have := (dihB_strictMono hc2).injective (show dihB c (j + 1) = dihB c (k + 1) by omega)
    omega
  · intro j
    simp only [Set.mem_setOf_eq]
    have hrj := (hFr (j + 1)).1
    refine ⟨⟨hrj, nn_of_pos hB hψ hrj (hFpos (j + 1)).1⟩, ?_⟩
    rw [(hrefl (j + 1)).1]
    intro hnn
    have hGj := (hGr (j + 1)).1
    have hGn := nn_of_pos hB hψ hGj (hGpos (j + 1)).1
    exact realRoot_ne_zero hB hGj (funext fun i => le_antisymm (by
      have := hnn i; simp at this; exact this) (hGn i))

end Weak

def mass (v : Vec n) : ℤ := ∑ i, v i

lemma mass_pos {v : Vec n} (h : Nonneg v) (nz : v ≠ 0) : 0 < mass v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact Finset.sum_pos' (fun i _ => h i) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (h i) (Ne.symm hi)⟩

lemma ev_tilt (ψ : Fin n → ℝ) (r : ℝ) (x : Vec n) :
    ev (fun i => 1+r*ψ i) x = (mass x:ℝ) + r*ev ψ x := by
  simp only [ev,mass,Int.cast_sum,add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

lemma tilt_order {ψ : Fin n → ℝ} (hp : ∀ i, 0 ≤ ψ i) {u v : Vec n}
    (h : ev ψ u < ev ψ v) : ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ ev p u < ev p v := by
  let r := |(mass u : ℝ) - mass v| / (ev ψ v - ev ψ u) + 1
  have hd := sub_pos.mpr h
  have pos : 0 < r := by unfold r; positivity
  refine ⟨fun i => 1+r*ψ i,fun i => by have := hp i; positivity,?_⟩
  rw [ev_tilt, ev_tilt]
  have e : r * (ev ψ v - ev ψ u) = |(mass u : ℝ) - mass v| + (ev ψ v - ev ψ u) := by
    unfold r; rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul]
  linarith [le_abs_self ((mass u:ℝ)-mass v)]

lemma mass_order {Q : Mat n} (sk : IsSkew Q) {ψ : Fin n → ℝ} (hp : ∀ i, 0 ≤ ψ i)
    {u v : Vec n} (ru : IsRealRoot (cartan Q) u) (rv : IsRealRoot (cartan Q) v)
    (nu : Nonneg u) (nv : Nonneg v) (h : ev ψ u < ev ψ v)
    (hc : 2 ≤ bil (cartan Q) u v) (ind : ∀ a b : ℤ, a • v + b • u = 0 → b = 0) :
    mass u ≤ mass v := by
  by_contra! hrev
  let r := ((mass u:ℝ) - mass v) / (ev ψ v - ev ψ u)
  have hr : 0 < r := div_pos (sub_pos.mpr (by exact_mod_cast hrev)) (sub_pos.mpr h)
  let p := fun i => 1+r*ψ i
  have pp (i) : 0 < p i := by unfold p; have := hp i; positivity
  have eq : ev p u = ev p v := by
    unfold p; rw [ev_tilt,ev_tilt]
    have : r * (ev ψ v - ev ψ u) = (mass u:ℝ) - mass v := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    linarith
  have a := QuiverMutation.ev_pos_of_nonneg pp nu (realRoot_ne_zero sk ru)
  have b := QuiverMutation.ev_pos_of_nonneg pp nv (realRoot_ne_zero sk rv)
  have gap := strict_gap sk ru rv pp a b (by omega) ind
  rw [eq] at gap
  have hc' : (2:ℝ) ≤ bil (cartan Q) u v := by exact_mod_cast hc
  nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg (ev p v))]

end QuiverMutation.Plane
