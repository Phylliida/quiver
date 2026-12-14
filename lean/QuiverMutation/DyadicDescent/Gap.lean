import QuiverMutation.NoStuck
import QuiverMutation.DyadicDescent.Ghost

/-!
# The strict gap (`DESCENT-PROOF.md` Lemma 5.1)

For positive real roots `u, v` of `cartan B` (`B` skew) with `c = (u, v) > 0`, independent in the sense
`a v + b u = 0 → b = 0`, and a covector `ψ` positive on the simple roots, with `A = ψ(u)`, `B = ψ(v)`:
`A² + B² - c A B > 0` (`strict_gap`).

Proof for `c ≥ 2`: the dihedral sequences `F` (`f_0 = v, f_1 = u, f_{j+2} = c f_{j+1} - f_j`) and `Bk`
(`f_0, f_{-1}, f_{-2}, …`) consist of real roots; if the gap failed, all their heights would be positive, so all
`f_j` would be positive roots and `s_v f_j = -f_{-j}` negative for every `j`: an infinite inversion set of
`s_v`, contradicting `invW_finite`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ}

/-- The forward dihedral sequence `f_0 = v`, `f_1 = u`, `f_{j+2} = c f_{j+1} - f_j`. -/
def dihF (c : ℤ) (u v : Vec n) : ℕ → Vec n
  | 0 => v
  | 1 => u
  | j + 2 => c • dihF c u v (j + 1) - dihF c u v j

/-- The coefficient of `u` in `dihF`. -/
def dihB (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | j + 2 => c * dihB c (j + 1) - dihB c j

/-- The coefficient of `v` in `dihF`. -/
def dihA (c : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | j + 2 => c * dihA c (j + 1) - dihA c j

lemma dihF_eq (c : ℤ) (u v : Vec n) : ∀ j, dihF c u v j = dihA c j • v + dihB c j • u
  | 0 => by simp [dihF, dihA, dihB]
  | 1 => by simp [dihF, dihA, dihB]
  | j + 2 => by
    rw [dihF, dihF_eq c u v (j + 1), dihF_eq c u v j, dihA, dihB]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma dihB_mono {c : ℤ} (hc : 2 ≤ c) : ∀ j, 0 ≤ dihB c j ∧ dihB c j + 1 ≤ dihB c (j + 1)
  | 0 => by simp [dihB]
  | j + 1 => by
    obtain ⟨h0, h1⟩ := dihB_mono hc j
    refine ⟨by omega, ?_⟩
    rw [dihB]
    nlinarith

lemma dihB_strictMono {c : ℤ} (hc : 2 ≤ c) : StrictMono (dihB c) :=
  strictMono_nat_of_lt_succ fun j => by have := (dihB_mono hc j).2; omega

section Gap

variable {B : Mat n} (hB : IsSkew B)
include hB

/-- Bilinear facts along a dihedral sequence: `(f_j, f_j) = 2`, `(f_j, f_{j+1}) = c`. -/
lemma dih_bil (f : ℕ → Vec n) (c : ℤ) (hrec : ∀ j, f (j + 2) = c • f (j + 1) - f j)
    (h0 : bil (cartan B) (f 0) (f 0) = 2) (h1 : bil (cartan B) (f 1) (f 1) = 2)
    (h01 : bil (cartan B) (f 0) (f 1) = c) :
    ∀ j, bil (cartan B) (f j) (f j) = 2 ∧ bil (cartan B) (f (j + 1)) (f (j + 1)) = 2 ∧
      bil (cartan B) (f j) (f (j + 1)) = c := by
  have hS := isCartanLike_cartan hB
  intro j
  induction j with
  | zero => exact ⟨h0, h1, h01⟩
  | succ j ih =>
    obtain ⟨a, b, d⟩ := ih
    have d' : bil (cartan B) (f (j + 1)) (f j) = c := by rw [bil_comm hS]; exact d
    have e : f (j + 1 + 1) = c • f (j + 1) + (-1 : ℤ) • f j := by
      rw [hrec]; simp [sub_eq_add_neg]
    refine ⟨b, ?_, ?_⟩
    · rw [e, bil_lin2l, bil_lin2r, bil_lin2r, b, a, d, d']; ring
    · rw [e, bil_lin2r, b, d']; ring

/-- A dihedral sequence of real roots: `f_{j+2} = -s_{f_{j+1}} f_j`. -/
lemma dih_root (f : ℕ → Vec n) (c : ℤ) (hrec : ∀ j, f (j + 2) = c • f (j + 1) - f j)
    (hb : ∀ j, bil (cartan B) (f (j + 1)) (f j) = c)
    (h0 : IsRealRoot (cartan B) (f 0)) (h1 : IsRealRoot (cartan B) (f 1)) :
    ∀ j, IsRealRoot (cartan B) (f j) ∧ IsRealRoot (cartan B) (f (j + 1)) := by
  have hS := isCartanLike_cartan hB
  intro j
  induction j with
  | zero => exact ⟨h0, h1⟩
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    have hr := realRoot_reflect hS ih.2 ih.1
    rw [reflMat_mulVec, hb j] at hr
    have e : f (j + 1 + 1) = -(f j - c • f (j + 1)) := by rw [hrec]; abel
    rw [e]; exact hr.neg hS

omit hB in
/-- Heights along a dihedral sequence stay positive if the quadratic invariant is `≤ 0`. -/
lemma dih_pos (h : ℕ → ℝ) (c : ℝ) (hrec : ∀ j, h (j + 2) = c * h (j + 1) - h j)
    (h0 : 0 < h 0) (h1 : 0 < h 1) (hQ : h 0 ^ 2 + h 1 ^ 2 - c * h 0 * h 1 ≤ 0) :
    ∀ j, 0 < h j ∧ 0 < h (j + 1) ∧ h j ^ 2 + h (j + 1) ^ 2 - c * h j * h (j + 1) ≤ 0 := by
  intro j
  induction j with
  | zero => exact ⟨h0, h1, hQ⟩
  | succ j ih =>
    obtain ⟨a, b, q⟩ := ih
    have e := hrec j
    have hprod : h (j + 2) * h j = h (j + 1) ^ 2 - (h j ^ 2 + h (j + 1) ^ 2 - c * h j * h (j + 1)) := by
      rw [e]; ring
    have hpos : 0 < h (j + 2) := by
      by_contra hn; push Not at hn
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (le_of_lt a)]
    refine ⟨b, hpos, ?_⟩
    have : h (j + 1) ^ 2 + h (j + 1 + 1) ^ 2 - c * h (j + 1) * h (j + 1 + 1) =
        h j ^ 2 + h (j + 1) ^ 2 - c * h j * h (j + 1) := by
      show h (j + 1) ^ 2 + h (j + 2) ^ 2 - c * h (j + 1) * h (j + 2) = _
      rw [e]; ring
    rw [this]; exact q

lemma nonneg_of_ev_pos {ψ : Fin n → ℝ} (hψ : ∀ k, 0 < ψ k) {x : Vec n} (hx : IsRealRoot (cartan B) x)
    (h : 0 < ev ψ x) : Nonneg x := by
  rcases QuiverMutation.ST.realRoot_nonneg_or_nonpos hB hx with hn | hn
  · exact hn
  · exfalso
    have : ev ψ x ≤ 0 := by
      rw [ev_eq_sum_simple]
      apply Finset.sum_nonpos
      intro i _
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn i) (le_of_lt (hψ i))
    linarith

/-- **The strict gap (1).** -/
theorem strict_gap {u v : Vec n} (hu : IsRealRoot (cartan B) u) (hv : IsRealRoot (cartan B) v)
    {ψ : Fin n → ℝ} (hψ : ∀ k, 0 < ψ k) (hA : 0 < ev ψ u) (hB' : 0 < ev ψ v)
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
    refine ⟨⟨hrj, nonneg_of_ev_pos hB hψ hrj (hFpos (j + 1)).1⟩, ?_⟩
    rw [(hrefl (j + 1)).1]
    intro hnn
    have hGj := (hGr (j + 1)).1
    have hGn := nonneg_of_ev_pos hB hψ hGj (hGpos (j + 1)).1
    exact realRoot_ne_zero hB hGj (funext fun i => le_antisymm (by
      have := hnn i; simp at this; exact this) (hGn i))

end Gap

end QuiverMutation.DyadicDescent
