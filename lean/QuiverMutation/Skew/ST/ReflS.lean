import QuiverMutation.Skew.ST.PrelimS
import QuiverMutation.Skew.UnfoldS

/-!
# Reflections in real roots of a symmetrizable GCM (rep-free API for the species port of ST)

For `IsSymz d B` and real roots `x, y` of `cartan B` (`reflMatS` = reflection with coroot):
* `realRoot_primitive`: real roots are primitive integer vectors;
* `reflMatS_reflMatS_mulVec_self`, `reflMatS_mul_self` (`s_x² = 1`), `reflMatS_conj`
  (`s_{s_x y} = s_x s_y s_x`), `reflMatS_neg` (`s_{-x} = s_x`);
* `eq_or_eq_neg_of_reflMatS_eq`: `s_x = s_y ⇒ x = ±y` (uses primitivity);
* `reflSimple_nonneg_of_neS`, `realRoot_nonneg_xorS`: positivity facts (from `realRootS_sign`).
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

lemma dvd_mulVec_apply (M : Mat n) {x : Vec n} {m : ℤ} (hm : ∀ i, m ∣ x i) (i : Fin n) :
    m ∣ (M *ᵥ x) i := by
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hm j) _

/-- **Real roots are primitive vectors**: if `m` divides every coordinate of a real root then `m = ±1`. -/
lemma realRoot_primitive {v : Vec n} (hv : IsRealRoot (cartan B) v) {m : ℤ} (hm : ∀ i, m ∣ v i) :
    m = 1 ∨ m = -1 := by
  induction hv with
  | simple i =>
    have h1 := hm i
    simp only [simple, Pi.single_eq_same] at h1
    exact Int.isUnit_iff.1 (isUnit_of_dvd_one h1)
  | @reflect j w hw ih =>
    apply ih
    intro i
    have e : rS B j *ᵥ (rS B j *ᵥ w) = w := rS_rS B j w
    rw [← e]
    exact dvd_mulVec_apply _ hm i

lemma realRoot_pos (h : IsSymz d B) {x : Vec n} (hx : IsRealRoot (cartan B) x) : 0 < rootLen d B x :=
  realRoot_rootLen_pos h hx

/-- `s_x (s_x y) = y`. -/
lemma reflMatS_reflMatS_mulVec_self (h : IsSymz d B) {x : Vec n} (hx : IsRealRoot (cartan B) x)
    (y : Vec n) : reflMatS d B x *ᵥ (reflMatS d B x *ᵥ y) = y := by
  obtain ⟨q, hq⟩ := realRoot_rootLen_dvd h hx y
  have hxx := realRoot_bil_self h hx
  have hpos := realRoot_rootLen_pos h hx
  rw [reflMatS_mulVec h hx y, hq, Int.mul_ediv_cancel_left _ hpos.ne', reflMatS_mulVec h hx]
  have e : bil (symz d B) x (y - q • x) = rootLen d B x * (-q) := by
    simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq hxx ⊢
    rw [hq, hxx]; ring
  rw [e, Int.mul_ediv_cancel_left _ hpos.ne']
  ext i; simp

/-- `s_x² = 1`. -/
lemma reflMatS_mul_self (h : IsSymz d B) {x : Vec n} (hx : IsRealRoot (cartan B) x) :
    reflMatS d B x * reflMatS d B x = 1 := by
  rw [ext_iff_mulVec]; intro y
  rw [← mulVec_mulVec, reflMatS_reflMatS_mulVec_self h hx, one_mulVec]

lemma rootLen_reflMatS (h : IsSymz d B) {x : Vec n} (hx : IsRealRoot (cartan B) x) (y : Vec n) :
    rootLen d B (reflMatS d B x *ᵥ y) = rootLen d B y := by
  rw [rootLen, rootLen, bil_symz_reflMatS h hx]

/-- Conjugation: `s_{s_x y} = s_x s_y s_x`. -/
lemma reflMatS_conj (h : IsSymz d B) {x y : Vec n} (hx : IsRealRoot (cartan B) x)
    (hy : IsRealRoot (cartan B) y) :
    reflMatS d B (reflMatS d B x *ᵥ y) = reflMatS d B x * reflMatS d B y * reflMatS d B x := by
  have hxy := realRoot_reflMatS h hx hy
  rw [ext_iff_mulVec]; intro z
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMatS_mulVec h hxy, reflMatS_mulVec h hy, mulVec_sub,
    mulVec_smul, reflMatS_reflMatS_mulVec_self h hx, rootLen_reflMatS h hx]
  congr 3
  rw [← bil_symz_reflMatS h hx y (reflMatS d B x *ᵥ z), reflMatS_reflMatS_mulVec_self h hx]

lemma rootLen_neg (v : Vec n) : rootLen d B (-v) = rootLen d B v := by
  simp [rootLen, bil, mulVec_neg]

/-- `s_{-x} = s_x`. -/
lemma reflMatS_neg (h : IsSymz d B) {x : Vec n} (hx : IsRealRoot (cartan B) x) :
    reflMatS d B (-x) = reflMatS d B x := by
  rw [ext_iff_mulVec]; intro z
  rw [reflMatS_mulVec h (realRoot_neg h hx), reflMatS_mulVec h hx, rootLen_neg]
  have hb : bil (symz d B) (-x) z = -bil (symz d B) x z := by simp [bil]
  rw [hb, Int.neg_ediv_of_dvd (realRoot_rootLen_dvd h hx z), neg_smul_neg]

/-- **A real root is determined up to sign by its reflection.** -/
lemma eq_or_eq_neg_of_reflMatS_eq (h : IsSymz d B) {v v' : Vec n} (hv : IsRealRoot (cartan B) v)
    (hv' : IsRealRoot (cartan B) v') (heq : reflMatS d B v = reflMatS d B v') : v = v' ∨ v = -v' := by
  have e1 : reflMatS d B v' *ᵥ v = -v := by rw [← heq]; exact reflMatS_self h hv
  rw [reflMatS_mulVec h hv'] at e1
  set c := bil (symz d B) v' v / rootLen d B v'
  have h2 : ∀ i, 2 * v i = c * v' i := fun i => by
    have := congrFun e1 i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at this
    linarith
  rcases Int.emod_two_eq_zero_or_one c with hc | hc
  · obtain ⟨c0, hc0⟩ : 2 ∣ c := Int.dvd_of_emod_eq_zero hc
    have h3 : ∀ i, v i = c0 * v' i := fun i => by have := h2 i; rw [hc0] at this; linarith
    rcases realRoot_primitive hv (m := c0) (fun i => ⟨v' i, h3 i⟩) with h1 | h1
    · left; ext i; rw [h3 i, h1, one_mul]
    · right; ext i; rw [h3 i, h1]; simp
  · exfalso
    have hdv : ∀ i, (2 : ℤ) ∣ v' i := fun i => by
      have h22 : (2 : ℤ) ∣ c * v' i := ⟨v i, (h2 i).symm⟩
      rcases (Int.prime_two.dvd_mul).1 h22 with h' | h'
      · exfalso; omega
      · exact h'
    rcases realRoot_primitive hv' hdv with h1 | h1 <;> omega

/-- A positive real root other than `e_i` stays positive under `s_i`. -/
lemma reflSimple_nonneg_of_neS (h : IsSymz d B) {i : Fin n} {v : Vec n}
    (hr : IsRealRoot (cartan B) v) (hv : Nonneg v) (hne : v ≠ simple i) :
    Nonneg (reflMat (cartan B) (simple i) *ᵥ v) := by
  have hcoord : ∀ j, (reflMat (cartan B) (simple i) *ᵥ v) j =
      v j - (cartan B *ᵥ v) i * simple i j := by
    intro j
    have := congrFun (rS_mulVec B i v) j
    simpa using this
  rcases realRootS_sign h (hr.reflect i) with h' | h'
  · exact h'
  · exfalso
    have hz : ∀ j, j ≠ i → v j = 0 := fun j hj => by
      have := h' j; rw [hcoord j] at this; simp [simple, hj] at this
      exact le_antisymm this (hv j)
    have hvi : ∀ j, v i ∣ v j := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · rw [hz j hj]; exact dvd_zero _
    have hv1 : v i = 1 := by
      rcases realRoot_primitive hr hvi with h1 | h1
      · exact h1
      · have := hv i; omega
    exact hne (by
      ext j; by_cases hj : j = i
      · subst hj; simp [simple, hv1]
      · simp [simple, hj, hz j hj])

/-- Every real root is positive or negative, and not both. -/
lemma realRoot_nonneg_xorS (h : IsSymz d B) {v : Vec n} (hr : IsRealRoot (cartan B) v) :
    (Nonneg v ∨ Nonpos v) ∧ ¬ (Nonneg v ∧ Nonpos v) := by
  refine ⟨realRootS_sign h hr, fun ⟨h1, h2⟩ => ?_⟩
  have h0 : v = 0 := funext fun i => le_antisymm (h2 i) (h1 i)
  exact realRoot_ne_zero h hr h0

end QuiverMutation.Skew
