import QuiverMutation.Kac
import QuiverMutation.SignCohSym.Sym

/-!
# Symmetrizable root data (SKEW, milestone M0)

`docs/formalization-survey/skew/BLUEPRINT.md` §1. Let `B` be skew-symmetrizable with symmetrizer `d`
(`IsSymz d B`: `d i > 0`, `d i * B i j = -(d j * B j i)`). The generalized Cartan matrix is the library's
`cartan B` (`2` on the diagonal, `-|b_ij|` off it), which is no longer symmetric. We use:

* `symz d B = D · cartan B`, symmetric (`symz_symm`), with `2 d_i` on the diagonal and `d_i ∣ (symz d B) i j`;
  the form `(x, y) = bil (symz d B) x y`;
* the simple reflections `Kac.r (cartan B) i = reflMat (cartan B) (simple i)`, `x ↦ x - (A x)_i e_i`: these are
  the simple reflections of the symmetrizable root system, so `IsRealRoot (cartan B)` is its set of real roots.
  They are involutions (`r_mul_r_S`) and preserve the form (`bil_symz_r`);
* `IsRealRoot.symz`: a real root `v` has `(v, v) = 2 d_i` for some `i`, and `d_i ∣ (v, x)` for every `x`
  (integrality of the coroot);
* `rootLen d B v = (v, v)/2`, `corow d B v = (v ᵥ* symz d B) / rootLen` (the coroot functional) and the reflection
  `reflMatS d B v = 1 - v ⊗ corow`, so `s_v x = x - ((v, x) / (v, v)/2) v` (`reflMatS_mulVec`);
* `reflMatS_eq_prod`: for a real root `v`, `s_v` is a product of simple reflections, hence maps real roots to real
  roots (`IsRealRoot.reflMatS`).
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### The symmetrized Cartan matrix -/

/-- `D · cartan B`: the symmetrized generalized Cartan matrix. -/
def symz (d : Fin n → ℤ) (B : Mat n) : Mat n := fun i j => d i * cartan B i j

lemma symz_apply (d : Fin n → ℤ) (B : Mat n) (i j : Fin n) : symz d B i j = d i * cartan B i j := rfl

lemma symz_diag (d : Fin n → ℤ) (B : Mat n) (i : Fin n) : symz d B i i = 2 * d i := by
  simp [symz, cartan, mul_comm]

lemma dvd_symz (d : Fin n → ℤ) (B : Mat n) (i j : Fin n) : d i ∣ symz d B i j := Dvd.intro _ rfl

lemma abs_mul_of_pos {c : ℤ} (hc : 0 < c) (x : ℤ) : c * |x| = |c * x| := by
  rw [abs_mul, abs_of_pos hc]

/-- `D · cartan B` is symmetric. -/
lemma symz_symm (h : IsSymz d B) (i j : Fin n) : symz d B j i = symz d B i j := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [symz, cartan, if_neg hij, if_neg hji, mul_neg]
    rw [abs_mul_of_pos (h.pos j), abs_mul_of_pos (h.pos i), h.2 i j, abs_neg]

lemma symz_transpose (h : IsSymz d B) : (symz d B)ᵀ = symz d B := by
  ext i j; rw [transpose_apply]; exact symz_symm h i j

lemma bil_symz_comm (h : IsSymz d B) (x y : Vec n) : bil (symz d B) x y = bil (symz d B) y x := by
  unfold bil
  rw [dotProduct_mulVec, ← mulVec_transpose, symz_transpose h, dotProduct_comm]

lemma symz_mulVec_apply (d : Fin n → ℤ) (B : Mat n) (x : Vec n) (i : Fin n) :
    (symz d B *ᵥ x) i = d i * (cartan B *ᵥ x) i := by
  simp only [mulVec, dotProduct, symz, Finset.mul_sum, mul_assoc]

lemma bil_symz_simple_left (d : Fin n → ℤ) (B : Mat n) (i : Fin n) (x : Vec n) :
    bil (symz d B) (simple i) x = d i * (cartan B *ᵥ x) i := by
  rw [bil_simple_left, symz_mulVec_apply]

lemma bil_symz_simple_right (h : IsSymz d B) (i : Fin n) (x : Vec n) :
    bil (symz d B) x (simple i) = d i * (cartan B *ᵥ x) i := by
  rw [bil_symz_comm h, bil_symz_simple_left]

/-! ### Simple reflections -/

/-- The simple reflection `s_i x = x - (A x)_i e_i` of `A = cartan B`. -/
abbrev rS (B : Mat n) (i : Fin n) : Mat n := Kac.r (cartan B) i

lemma rS_mulVec (B : Mat n) (i : Fin n) (x : Vec n) :
    rS B i *ᵥ x = x - (cartan B *ᵥ x) i • simple i := Kac.r_mulVec i x

lemma cartan_mulVec_simple_self (B : Mat n) (i : Fin n) : (cartan B *ᵥ simple i) i = 2 := by
  simp [mulVec, dotProduct, simple, Pi.single_apply, cartan]

lemma rS_rS (B : Mat n) (i : Fin n) (x : Vec n) : rS B i *ᵥ (rS B i *ᵥ x) = x := by
  have hc : (cartan B *ᵥ (x - (cartan B *ᵥ x) i • simple i)) i = -(cartan B *ᵥ x) i := by
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, cartan_mulVec_simple_self, smul_eq_mul]
    ring
  rw [rS_mulVec, rS_mulVec, hc]
  ext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma r_mul_r_S (B : Mat n) (i : Fin n) : rS B i * rS B i = 1 := by
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, rS_rS, one_mulVec]

/-- Simple reflections preserve the symmetrized form. -/
lemma bil_symz_r (h : IsSymz d B) (i : Fin n) (x y : Vec n) :
    bil (symz d B) (rS B i *ᵥ x) (rS B i *ᵥ y) = bil (symz d B) x y := by
  rw [rS_mulVec, rS_mulVec, bil_sub_smul_left, bil_sub_smul_right, bil_sub_smul_right,
    bil_symz_simple_right h, bil_symz_simple_left, bil_symz_simple_left, cartan_mulVec_simple_self]
  ring

/-- Simple reflections are self-adjoint for the symmetrized form. -/
lemma bil_symz_r_left (h : IsSymz d B) (i : Fin n) (x y : Vec n) :
    bil (symz d B) (rS B i *ᵥ x) y = bil (symz d B) x (rS B i *ᵥ y) := by
  conv_lhs => rw [← rS_rS B i y]
  exact bil_symz_r h i x (rS B i *ᵥ y)

/-! ### Real roots: length and coroot integrality -/

/-- Real roots have norm `2 d_i` for some `i`, and their coroot pairing `(v, x)/d_i` is integral. -/
theorem realRoot_symz (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    ∃ i, bil (symz d B) v v = 2 * d i ∧ ∀ x, d i ∣ bil (symz d B) v x := by
  induction hv with
  | simple i =>
    refine ⟨i, ?_, fun x => ?_⟩
    · rw [bil_symz_simple_left, cartan_mulVec_simple_self]; ring
    · rw [bil_symz_simple_left]; exact Dvd.intro _ rfl
  | reflect j hv ih =>
    obtain ⟨i, h1, h2⟩ := ih
    refine ⟨i, ?_, fun x => ?_⟩
    · change bil (symz d B) (rS B j *ᵥ _) (rS B j *ᵥ _) = _
      rw [bil_symz_r h, h1]
    · change d i ∣ bil (symz d B) (rS B j *ᵥ _) x
      rw [bil_symz_r_left h]; exact h2 _

/-- Half the norm of a vector: `d(v) = (v, v)/2`. -/
def rootLen (d : Fin n → ℤ) (B : Mat n) (v : Vec n) : ℤ := bil (symz d B) v v / 2

lemma realRoot_rootLen (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    ∃ i, rootLen d B v = d i ∧ ∀ x, d i ∣ bil (symz d B) v x := by
  obtain ⟨i, h1, h2⟩ := realRoot_symz h hv
  exact ⟨i, by rw [rootLen, h1]; omega, h2⟩

lemma realRoot_rootLen_pos (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    0 < rootLen d B v := by
  obtain ⟨i, h1, -⟩ := realRoot_rootLen h hv
  rw [h1]; exact h.pos i

lemma realRoot_rootLen_dvd (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) (x : Vec n) :
    rootLen d B v ∣ bil (symz d B) v x := by
  obtain ⟨i, h1, h2⟩ := realRoot_rootLen h hv
  rw [h1]; exact h2 x

lemma realRoot_bil_self (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    bil (symz d B) v v = 2 * rootLen d B v := by
  obtain ⟨i, h1, -⟩ := realRoot_symz h hv
  rw [rootLen, h1]; omega

/-! ### Reflections in real roots -/

/-- The coroot functional of `v`: `x ↦ (v, x) / d(v)` is `corow d B v ⬝ᵥ x` for a real root `v`. -/
def corow (d : Fin n → ℤ) (B : Mat n) (v : Vec n) : Vec n := fun j => (v ᵥ* symz d B) j / rootLen d B v

/-- The reflection in `v`: `s_v = 1 - v ⊗ v^∨`. -/
def reflMatS (d : Fin n → ℤ) (B : Mat n) (v : Vec n) : Mat n := 1 - vecMulVec v (corow d B v)

lemma vecMul_symz_apply (v : Vec n) (j : Fin n) :
    (v ᵥ* symz d B) j = bil (symz d B) v (simple j) := by
  simp [bil, vecMul, mulVec, dotProduct, simple, Pi.single_apply]

lemma corow_dotProduct (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) (x : Vec n) :
    corow d B v ⬝ᵥ x = bil (symz d B) v x / rootLen d B v := by
  have hdv : ∀ j, rootLen d B v ∣ (v ᵥ* symz d B) j := fun j => by
    rw [vecMul_symz_apply]; exact realRoot_rootLen_dvd h hv _
  have hpos := realRoot_rootLen_pos h hv
  have key : bil (symz d B) v x = rootLen d B v * (corow d B v ⬝ᵥ x) := by
    rw [bil, dotProduct_mulVec, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [corow]
    rw [← mul_assoc, Int.mul_ediv_cancel' (hdv j)]
  rw [key, Int.mul_ediv_cancel_left _ hpos.ne']

/-- `s_v x = x - ((v, x)/d(v)) v`. -/
lemma reflMatS_mulVec (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) (x : Vec n) :
    reflMatS d B v *ᵥ x = x - (bil (symz d B) v x / rootLen d B v) • v := by
  rw [reflMatS, sub_mulVec, one_mulVec, vecMulVec_mulVec, corow_dotProduct h hv]
  ext i; simp [mul_comm]

lemma rootLen_simple (d : Fin n → ℤ) (B : Mat n) (i : Fin n) : rootLen d B (simple i) = d i := by
  rw [rootLen, bil_symz_simple_left, cartan_mulVec_simple_self]; omega

/-- The reflection in a simple root is the simple reflection. -/
lemma reflMatS_simple (h : IsSymz d B) (i : Fin n) : reflMatS d B (simple i) = rS B i := by
  rw [ext_iff_mulVec]; intro x
  rw [reflMatS_mulVec h (IsRealRoot.simple i), rS_mulVec, rootLen_simple, bil_symz_simple_left,
    Int.mul_ediv_cancel_left _ (h.pos i).ne']

lemma rootLen_rS (h : IsSymz d B) (j : Fin n) (v : Vec n) :
    rootLen d B (rS B j *ᵥ v) = rootLen d B v := by
  rw [rootLen, rootLen, bil_symz_r h]

/-- Conjugating the reflection in a real root by a simple reflection. -/
lemma rS_mul_reflMatS_mul_rS (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) (j : Fin n) :
    rS B j * reflMatS d B v * rS B j = reflMatS d B (rS B j *ᵥ v) := by
  have hv' : IsRealRoot (cartan B) (rS B j *ᵥ v) := IsRealRoot.reflect j hv
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMatS_mulVec h hv, reflMatS_mulVec h hv', mulVec_sub,
    mulVec_smul, rS_rS, rootLen_rS h, ← bil_symz_r_left h]

/-- The reflection in a real root is a product of simple reflections. -/
theorem reflMatS_eq_prod (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    ∃ l : List (Fin n), reflMatS d B v = Kac.prod (cartan B) l := by
  induction hv with
  | simple i => exact ⟨[i], by rw [reflMatS_simple h]; simp [Kac.prod]⟩
  | reflect j hv ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨[j] ++ l ++ [j], ?_⟩
    change reflMatS d B (rS B j *ᵥ _) = _
    rw [← rS_mul_reflMatS_mul_rS h hv, hl, Kac.prod_append, Kac.prod_append]
    simp [Kac.prod]

/-- Products of simple reflections map real roots to real roots. -/
lemma realRoot_prod (l : List (Fin n)) {u : Vec n} (hu : IsRealRoot (cartan B) u) :
    IsRealRoot (cartan B) (Kac.prod (cartan B) l *ᵥ u) := by
  induction l with
  | nil => simpa [Kac.prod] using hu
  | cons a l ih =>
    rw [Kac.prod_cons, ← mulVec_mulVec]
    exact IsRealRoot.reflect a ih

/-- Reflections in real roots map real roots to real roots. -/
theorem realRoot_reflMatS (h : IsSymz d B) {v u : Vec n} (hv : IsRealRoot (cartan B) v)
    (hu : IsRealRoot (cartan B) u) : IsRealRoot (cartan B) (reflMatS d B v *ᵥ u) := by
  obtain ⟨l, hl⟩ := reflMatS_eq_prod h hv
  rw [hl]; exact realRoot_prod l hu

/-- Products of simple reflections preserve the symmetrized form. -/
lemma bil_symz_prod (h : IsSymz d B) (l : List (Fin n)) (x y : Vec n) :
    bil (symz d B) (Kac.prod (cartan B) l *ᵥ x) (Kac.prod (cartan B) l *ᵥ y) = bil (symz d B) x y := by
  induction l generalizing x y with
  | nil => simp [Kac.prod]
  | cons a l ih => rw [Kac.prod_cons, ← mulVec_mulVec, ← mulVec_mulVec, bil_symz_r h, ih]

/-- Reflections in real roots preserve the symmetrized form. -/
lemma bil_symz_reflMatS (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) (x y : Vec n) :
    bil (symz d B) (reflMatS d B v *ᵥ x) (reflMatS d B v *ᵥ y) = bil (symz d B) x y := by
  obtain ⟨l, hl⟩ := reflMatS_eq_prod h hv
  rw [hl]; exact bil_symz_prod h l x y

lemma reflMatS_self (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    reflMatS d B v *ᵥ v = -v := by
  rw [reflMatS_mulVec h hv, realRoot_bil_self h hv, Int.mul_ediv_cancel _ (realRoot_rootLen_pos h hv).ne']
  ext i; simp; ring

/-- Real roots are nonzero. -/
lemma realRoot_ne_zero (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) : v ≠ 0 := by
  intro h0
  have := realRoot_rootLen_pos h hv
  rw [h0, rootLen] at this
  simp [bil] at this

lemma realRoot_neg (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    IsRealRoot (cartan B) (-v) := by
  have := realRoot_reflMatS h hv hv
  rwa [reflMatS_self h hv] at this

end QuiverMutation.Skew
