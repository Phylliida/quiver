import QuiverMutation.RootTest.Math
import QuiverMutation.Affine.Complete7

/-!
# The root test in the frame of the fueled affine macro

The fold of the small set `T` is a play of one vector against the simple roots `e_σ`, `σ ∈ T`. We run it with
`Affine.affMacroF` in a **compressed frame**, so that the macro's cost does not depend on the entries of `B`:

* the height functional is `φ = (1, …, 1)` (`one n`), with the exact integer oracle `oneO n`;
* `y ∉ T` is a free index; the `y`-vector is `compress T y x` (`x` on `T`, `1` at `y`, `0` elsewhere) and the other
  vectors are the simple roots (`frameV`);
* the pairing matrix is `cmat A T y x`: `A` on `T × T`, `c_σ = Σ_{k ∉ T} A σ k x k` in row and column `y`.

Then the pairing of the `y`-vector with `e_σ` is `(A z)_σ` (`cmat_pair`), the Gram matrix of `T` is `A_T`, and
firing `σ` is the simple reflection `s_σ` (`frame_fire`). `reach_frame` translates legal plays of the macro into
sequences of simple reflections; `abs_cmat_le` bounds the entries of `cmat` by `3X + 2` on every input.
-/

namespace QuiverMutation

namespace RootTest

open Matrix Accel Affine

variable {n : ℕ}

/-! ### The functional `φ = (1, …, 1)` and its oracle -/

/-- The height functional `φ = (1, …, 1)`. -/
def one (n : ℕ) : Fin n → ℝ := fun _ => 1

lemma ev_one (v : Vec n) : ev (one n) v = ((∑ i, v i : ℤ) : ℝ) := by
  simp [ev, one]

/-- The sign of an integer (computable). -/
def isign (s : ℤ) : SignType := if 0 < s then .pos else if s < 0 then .neg else .zero

lemma isign_eq (s : ℤ) : isign s = SignType.sign s := by
  unfold isign
  rcases lt_trichotomy s 0 with h | h | h
  · rw [if_neg (by omega), if_pos h, sign_neg h]; rfl
  · subst h; simp
  · rw [if_pos h, sign_pos h]; rfl

/-- The integer oracle for `φ = (1, …, 1)` (computable): a sum of `n` entries and a sign (`n + 1` steps); the
quadratic query: four sums, two products, a difference and a sign. -/
def oneR (n : ℕ) : RawO n where
  lin v := ⟨isign (∑ i, v i), n + 1⟩
  quad x y a b := ⟨isign ((∑ i, x i) * (∑ i, y i) - 2 * ((∑ i, a i) * (∑ i, b i))), 4 * n + 4⟩

/-- `oneR` is an exact oracle for `φ = (1, …, 1)`. -/
noncomputable def oneO (n : ℕ) : Oracle (one n) where
  toRawO := oneR n
  lin_spec v := by simp only [oneR, isign_eq, ev_one, sign_intCast]
  quad_spec x y a b := by
    simp only [oneR, isign_eq, ev_one]
    rw [show ((∑ i, x i : ℤ) : ℝ) * ((∑ i, y i : ℤ) : ℝ) - 2 * (((∑ i, a i : ℤ) : ℝ) * ((∑ i, b i : ℤ) : ℝ)) =
      (((∑ i, x i) * (∑ i, y i) - 2 * ((∑ i, a i) * (∑ i, b i)) : ℤ) : ℝ) by push_cast; ring, sign_intCast]

@[simp] lemma cost_oneR_lin (v : Vec n) : ((oneR n).lin v).cost = n + 1 := rfl

lemma oneO_toRawO (n : ℕ) : (oneO n).toRawO = oneR n := rfl

lemma ev_one_simple (σ : Fin n) : ev (one n) (simple σ) = 1 := by
  rw [ev_one]; simp [simple]

/-! ### The compressed frame -/

/-- `z` on `T`, `1` at `y`, `0` elsewhere. -/
def compress (T : Finset (Fin n)) (y : Fin n) (z : Vec n) : Vec n :=
  fun j => if j ∈ T then z j else if j = y then 1 else 0

/-- `c_i = Σ_{k ∉ T} A_ik x_k`. -/
def cvec (A : Mat n) (T : Finset (Fin n)) (x : Vec n) (i : Fin n) : ℤ :=
  ∑ k, if k ∈ T then 0 else A i k * x k

/-- The compressed pairing matrix. -/
def cmat (A : Mat n) (T : Finset (Fin n)) (y : Fin n) (x : Vec n) : Mat n := fun i j =>
  if i ∈ T ∧ j ∈ T then A i j
  else if i ∈ T ∧ j = y then cvec A T x i
  else if i = y ∧ j ∈ T then cvec A T x j
  else if i = j then 2 else 0

/-- The frame: `u` at `y`, the simple roots elsewhere. -/
def frameV (y : Fin n) (u : Vec n) : Fin n → Vec n := fun τ => if τ = y then u else simple τ

/-- Back from the compressed `y`-vector: `u` on `T`, `x` elsewhere. -/
def expand (T : Finset (Fin n)) (x u : Vec n) : Vec n := fun j => if j ∈ T then u j else x j

lemma mulVec_simple (M : Mat n) (σ i : Fin n) : (M *ᵥ simple σ) i = M i σ := by
  simp [mulVec, dotProduct, simple, Pi.single_apply]

lemma frameV_y (y : Fin n) (u : Vec n) : frameV y u y = u := by simp [frameV]

lemma frameV_ne {y τ : Fin n} (u : Vec n) (h : τ ≠ y) : frameV y u τ = simple τ := by
  simp [frameV, h]

section Frame

variable {A : Mat n} {T : Finset (Fin n)} {y : Fin n} {x : Vec n}

/-- **The pairing in the compressed frame** is the pairing `(z, e_σ)`. -/
lemma cmat_pair (hS : IsCartanLike A) (hyT : y ∉ T) {z : Vec n} (hz : ∀ j, j ∉ T → z j = x j)
    {σ : Fin n} (hσ : σ ∈ T) : bil (cmat A T y x) (compress T y z) (simple σ) = (A *ᵥ z) σ := by
  rw [bil_eq]
  simp only [mulVec_simple]
  have e1 : ∀ i, compress T y z i * cmat A T y x i σ =
      (if i ∈ T then z i * A i σ else 0) + (if i = y then cvec A T x σ else 0) := by
    intro i
    by_cases hi : i ∈ T
    · have hiy : i ≠ y := fun h => hyT (h ▸ hi)
      simp [compress, cmat, hi, hσ, hiy]
    · by_cases hiy : i = y
      · subst hiy; simp [compress, cmat, hi, hσ]
      · simp [compress, hi, hiy]
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [mulVec_eq, cvec]
  have e2 : ∀ k, A σ k * z k = (if k ∈ T then z k * A k σ else 0) + (if k ∈ T then 0 else A σ k * x k) := by
    intro k
    by_cases hk : k ∈ T
    · simp [hk, hS.symm σ k]; ring
    · simp [hk, hz k hk]
  rw [Finset.sum_congr rfl fun k _ => e2 k, Finset.sum_add_distrib]

lemma cmat_gram {σ τ : Fin n} (hσ : σ ∈ T) (hτ : τ ∈ T) :
    bil (cmat A T y x) (simple σ) (simple τ) = A σ τ := by
  rw [bil_simple_left, mulVec_simple]; simp [cmat, hσ, hτ]

/-- **Firing in the compressed frame** is the simple reflection. -/
lemma frame_fire (hS : IsCartanLike A) (hyT : y ∉ T) {z : Vec n} (hz : ∀ j, j ∉ T → z j = x j)
    {σ : Fin n} (hσ : σ ∈ T) :
    fireAt (cmat A T y x) (frameV y (compress T y z)) y σ =
      frameV y (compress T y (reflMat A (simple σ) *ᵥ z)) := by
  have hσy : σ ≠ y := fun h => hyT (h ▸ hσ)
  have hp : posR (cmat A T y x) (frameV y (compress T y z)) y σ = (A *ᵥ z) σ := by
    unfold posR; rw [frameV_y, frameV_ne _ hσy]; exact cmat_pair hS hyT hz hσ
  have hv : compress T y z - posR (cmat A T y x) (frameV y (compress T y z)) y σ • simple σ =
      compress T y (reflMat A (simple σ) *ᵥ z) := by
    rw [hp]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, compress, reflSimple_apply]
    by_cases hj : j ∈ T
    · simp only [if_pos hj]
    · have hjσ : j ≠ σ := fun h => hj (h ▸ hσ)
      simp only [if_neg hj, simple_apply_ne hjσ, mul_zero, sub_zero]
  unfold fireAt
  rw [frameV_y, frameV_ne _ hσy, hv]
  funext τ
  by_cases hτ : τ = y
  · subst hτ; simp [frameV]
  · simp [frameV, hτ]

end Frame

/-! ### Legal plays are sequences of simple reflections -/

/-- **Legal plays of the macro in the compressed frame** are sequences of simple reflections `s_σ`, `σ ∈ T`, each
lowering one coordinate. -/
theorem reach_frame {B : Mat n} (hB : IsSkew B) {T : Finset (Fin n)} {y : Fin n} (hyT : y ∉ T) {x : Vec n}
    {φ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} (h : Affine.Reach (cmat (cartan B) T y x) φ T y T Γ Γ') :
    ∀ z, Γ = frameV y (compress T y z) → (∀ j, j ∉ T → z j = x j) →
    ∃ z', Γ' = frameV y (compress T y z') ∧ (∀ j, j ∉ T → z' j = x j) ∧ (∀ j, z' j ≤ z j) ∧
      (IsRealRoot (cartan B) z' ↔ IsRealRoot (cartan B) z) ∧ bil (cartan B) z' z' = bil (cartan B) z z := by
  have hS := isCartanLike_cartan hB
  induction h with
  | refl Γ =>
    intro z hΓ hz
    exact ⟨z, hΓ, hz, fun _ => le_rfl, Iff.rfl, rfl⟩
  | step σ _ hσ hp _ ih =>
    rename_i Γ0 Γ1
    intro z hΓ hz
    subst hΓ
    have hσy : σ ≠ y := fun h => hyT (h ▸ hσ)
    have hpz : 0 < (cartan B *ᵥ z) σ := by
      unfold posR at hp; rw [frameV_y, frameV_ne _ hσy, cmat_pair hS hyT hz hσ] at hp; exact hp
    set z1 := reflMat (cartan B) (simple σ) *ᵥ z with hz1
    have hz1x : ∀ j, j ∉ T → z1 j = x j := fun j hj => by
      have hjσ : j ≠ σ := fun h => hj (h ▸ hσ)
      rw [hz1, reflSimple_apply, simple_apply_ne hjσ, mul_zero, sub_zero, hz j hj]
    obtain ⟨z', h1, h2, h3, h4, h5⟩ := ih z1 (frame_fire hS hyT hz hσ) hz1x
    refine ⟨z', h1, h2, fun j => (h3 j).trans ?_, ?_, ?_⟩
    · rw [hz1, reflSimple_apply]
      by_cases hj : j = σ
      · subst hj; rw [simple_apply_self]; linarith
      · rw [simple_apply_ne hj]; simp
    · rw [h4]; exact ⟨fun h => h.of_reflect hS, fun h => h.reflect σ⟩
    · rw [h5, hz1, bil_reflSimple hS]

/-! ### The hypotheses of the macro -/

/-- The compressed frame is a frame. -/
lemma frame_ok {B : Mat n} (hB : IsSkew B) {T : Finset (Fin n)} {y : Fin n} (hyT : y ∉ T) (x u : Vec n) :
    Frame (cmat (cartan B) T y x) (one n) T y (frameV y u) := by
  have hS := isCartanLike_cartan hB
  have hne : ∀ σ ∈ T, σ ≠ y := fun σ hσ h => hyT (h ▸ hσ)
  refine ⟨hyT, ?_, ?_, ?_, ?_⟩
  · intro σ hσ τ hτ
    rw [frameV_ne _ (hne σ hσ), frameV_ne _ (hne τ hτ), cmat_gram hσ hτ, cmat_gram hτ hσ, hS.symm]
  · intro σ hσ
    rw [frameV_ne _ (hne σ hσ), cmat_gram hσ hσ, cartan_diag]
  · intro σ hσ τ hτ hστ
    rw [frameV_ne _ (hne σ hσ), frameV_ne _ (hne τ hτ), cmat_gram hσ hτ]
    exact cartan_off_le B hστ
  · intro σ hσ
    rw [frameV_ne _ (hne σ hσ), ev_one_simple]; norm_num

/-- Positive semidefiniteness of `cartan B` on `T` gives the macro's `PsdSpan`. -/
lemma psdSpan_frame {B : Mat n} {T : Finset (Fin n)} {y : Fin n} (hyT : y ∉ T) (x u : Vec n)
    (h : UGStrategy.PSDon (cartan B) T) : PsdSpan (cmat (cartan B) T y x) (frameV y u) T := by
  intro w hw
  have hwy : w y = 0 := hw y hyT
  have hsum : ∑ i, w i • frameV y u i = w := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j = y
      · subst hj; rw [hwy, zero_mul]
      · rw [frameV_ne _ hj, simple_apply_self, mul_one]
    · intro i _ hij
      by_cases hi : i = y
      · subst hi; rw [hwy, zero_mul]
      · rw [frameV_ne _ hi, simple_apply_ne (Ne.symm hij), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ j) h'
  rw [hsum]
  have e : bil (cmat (cartan B) T y x) w w = bil (cartan B) w w := by
    simp only [bil_eq, mulVec_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · simp [cmat, hi, hj]
      · rw [hw j hj]; ring
    · rw [hw i hi]; ring
  rw [e]; exact psd_bil h hw

lemma sum_compress {T : Finset (Fin n)} {y : Fin n} (hyT : y ∉ T) (z : Vec n) :
    ∑ j, compress T y z j = ∑ j ∈ T, z j + 1 := by
  have e : ∀ j, compress T y z j = (if j ∈ T then z j else 0) + (if j = y then 1 else 0) := by
    intro j
    by_cases hj : j ∈ T
    · have : j ≠ y := fun h => hyT (h ▸ hj)
      simp [compress, hj, this]
    · simp [compress, hj]
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_ite_eq']
  simp

lemma ev_compress {T : Finset (Fin n)} {y : Fin n} (hyT : y ∉ T) (z : Vec n) :
    ev (one n) (compress T y z) = ((∑ j ∈ T, z j + 1 : ℤ) : ℝ) := by
  rw [ev_one, sum_compress hyT]

lemma expand_compress {T : Finset (Fin n)} {x z : Vec n} (y : Fin n) (hz : ∀ j, j ∉ T → z j = x j) :
    expand T x (compress T y z) = z := by
  ext j
  by_cases hj : j ∈ T
  · simp [expand, compress, hj]
  · simp [expand, hj, hz j hj]

/-! ### Entries of the compressed matrix -/

/-- `Σ_{k ≠ i} |b_ik| x_k = 2 x_i − (A x)_i`. -/
lemma offsum_eq (B : Mat n) (x : Vec n) (i : Fin n) :
    ∑ k, (if k = i then 0 else |B i k| * x k) = 2 * x i - (cartan B *ᵥ x) i := by
  rw [mulVec_eq, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  have e : ∀ k, (if k = i then 0 else |B i k| * x k) + cartan B i k * x k = if k = i then 2 * x i else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp [cartan_diag]
    · simp [hk, cartan_off B (Ne.symm hk)]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_ite_eq']
  simp

/-- **The entries of the compressed matrix are `≤ 3X + 2`** on every input with `0 ≤ x ≤ X` and `T` inside the small
set (any `B`). -/
lemma abs_cmat_le (B : Mat n) {T : Finset (Fin n)} (y : Fin n) {x : Vec n} {X : ℕ} (hx : Nonneg x)
    (hX : ∀ i, x i ≤ X) (hT : ∀ i ∈ T, 0 < x i ∧ -1000 * (cartan B *ᵥ x) i ≤ x i) (i j : Fin n) :
    |cmat (cartan B) T y x i j| ≤ 3 * X + 2 := by
  -- the off-diagonal row sums on `T`
  have hR : ∀ i ∈ T, ∑ k, (if k = i then 0 else |B i k| * x k) ≤ 3 * X := by
    intro i hi
    rw [offsum_eq]
    have := (hT i hi).2; have := hX i
    omega
  have hterm : ∀ i k, 0 ≤ (if k = i then 0 else |B i k| * x k) := by
    intro i k; split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (hx k)
  have hcv : ∀ i ∈ T, |cvec (cartan B) T x i| ≤ 3 * X := by
    intro i hi
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (hR i hi))
    by_cases hk : k ∈ T
    · simp only [if_pos hk, abs_zero]; exact hterm i k
    · have hki : k ≠ i := fun h => hk (h ▸ hi)
      simp only [if_neg hk, if_neg hki, cartan_off B (Ne.symm hki), abs_mul, abs_neg, abs_abs,
        abs_of_nonneg (hx k)]
      exact le_rfl
  have hA : ∀ i ∈ T, ∀ j ∈ T, |cartan B i j| ≤ 3 * X + 2 := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij; rw [cartan_diag]; norm_num
    · rw [cartan_off B hij, abs_neg, abs_abs]
      have h1 : |B i j| * x j ≤ ∑ k, (if k = i then 0 else |B i k| * x k) := by
        have := Finset.single_le_sum (fun k _ => hterm i k) (Finset.mem_univ j)
        simpa [Ne.symm hij] using this
      have h2 := hR i hi
      have h3 : 1 ≤ x j := (hT j hj).1
      have h4 : |B i j| ≤ |B i j| * x j := le_mul_of_one_le_right (abs_nonneg _) h3
      linarith
  unfold cmat
  split_ifs with h1 h2 h3 h4
  · exact hA i h1.1 j h1.2
  · linarith [hcv i h2.1]
  · linarith [hcv j h3.2]
  · have : (0:ℤ) ≤ X := by positivity
    simp only [abs_two]; linarith
  · simp only [abs_zero]; positivity

end RootTest

end QuiverMutation
