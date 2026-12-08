import QuiverMutation.CKFin.Transport
import QuiverMutation.CKFin.Finite
import QuiverMutation.Axioms.Dyer
import QuiverMutation.UnitBase
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# The frame of an acyclic quiver of the class is a simple system (CKFin)

Let `Q₀` be upper labelled, connected, with positive semidefinite `cartan Q₀`, and `L` transport data
from `Q₀` to an upper labelled connected `Q₁` (`Lᵀ U(Q₀) L = U(Q₁)`, columns real roots generating
`W`). Then the columns of `±L` are `w e_{π a}` for some `w ∈ W` (Deodhar–Dyer, `dyer_simple_system`),
hence `cartan Q₁ = π · cartan Q₀`: **the underlying weighted graphs agree** (`same_graph`). No
classification of positive semidefinite graphs is used.

The functional is `φ(v) = Σ_a (L⁻¹v)_a τ^a` with `τ` Liouville's number (transcendental), so it
vanishes on no nonzero integer vector. Its inversion set is finite: in the positive definite case
because only finitely many vectors have norm `2` (`finite_of_posDefOn`); in the affine case through the
positive radical vector `δ`, after choosing the sign of `L` so that `L⁻¹δ > 0`.
-/

namespace QuiverMutation

namespace CKFin

open Matrix Polynomial

variable {n : ℕ}

/-! ### A transcendental weight -/

/-- Liouville's number `Σ 2^{-k!}`. -/
noncomputable def tau : ℝ := liouvilleNumber 2

lemma tau_pos : 0 < tau := by
  unfold tau liouvilleNumber
  have hs : Summable fun i : ℕ => 1 / (2 : ℝ) ^ i.factorial :=
    LiouvilleNumber.summable (by norm_num)
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2 ^ (0 : ℕ).factorial) ?_
  exact hs.le_tsum 0 (fun i _ => by positivity)

lemma tau_transcendental : Transcendental ℤ tau := by
  have := transcendental_liouvilleNumber (m := 2) le_rfl
  simpa [tau] using this

/-- `Σ_a y_a τ^a ≠ 0` for a nonzero integer vector `y`. -/
lemma sum_tau_ne_zero {y : Vec n} (hy : y ≠ 0) : ∑ a, (y a : ℝ) * tau ^ (a : ℕ) ≠ 0 := by
  classical
  set p : ℤ[X] := ∑ a, C (y a) * X ^ (a : ℕ) with hp
  have hcoeff : ∀ a : Fin n, p.coeff (a : ℕ) = y a := by
    intro a
    rw [hp, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm))])
      (by simp)]
    simp
  have hp0 : p ≠ 0 := by
    intro h
    apply hy
    funext a
    rw [← hcoeff a, h, coeff_zero, Pi.zero_apply]
  have hval : aeval tau p = ∑ a, (y a : ℝ) * tau ^ (a : ℕ) := by
    simp [hp, map_sum, aeval_X_pow]
  rw [← hval]
  intro h
  exact tau_transcendental ⟨p, hp0, h⟩

/-- The functional `v ↦ Σ_a (M v)_a τ^a`. -/
noncomputable def phiOf (M : Mat n) : Fin n → ℝ := fun j => ∑ a, (M a j : ℝ) * tau ^ (a : ℕ)

lemma ev_phiOf (M : Mat n) (v : Vec n) : ev (phiOf M) v = ∑ a, ((M *ᵥ v) a : ℝ) * tau ^ (a : ℕ) := by
  simp only [ev, phiOf, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

lemma ev_phiOf_ne_zero {M : Mat n} (hM : IsUnit M.det) {v : Vec n} (hv : v ≠ 0) :
    ev (phiOf M) v ≠ 0 := by
  rw [ev_phiOf]
  refine sum_tau_ne_zero fun h => hv ?_
  have := congrArg (M⁻¹ *ᵥ ·) h
  simpa [mulVec_mulVec, nonsing_inv_mul M hM] using this

lemma ev_phiOf_simple_image {M L : Mat n} (hML : M * L = 1) (a : Fin n) :
    ev (phiOf M) (L *ᵥ simple a) = tau ^ (a : ℕ) := by
  rw [ev_phiOf, mulVec_mulVec, hML, one_mulVec]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [simple, Pi.single_apply, hb]) (by simp)]
  simp [simple]

/-! ### Basic facts on transport data -/

lemma gram_cartan_of_transport {Q0 Q1 L : Mat n} (h0s : IsSkew Q0) (h0u : UpperLabelled Q0)
    (h1s : IsSkew Q1) (h1u : UpperLabelled Q1) (hL : Lᵀ * companion Q0 * L = companion Q1) :
    Lᵀ * cartan Q0 * L = cartan Q1 := by
  rw [cartan_eq_companion_add h0s h0u, cartan_eq_companion_add h1s h1u, ← hL]
  simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

lemma isUnit_det_of_transport {Q0 Q1 L : Mat n} (hL : Lᵀ * companion Q0 * L = companion Q1) :
    IsUnit L.det := by
  have h1 := congrArg det hL
  rw [det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri Q0),
    det_eq_one_of_unitri (companion_isUnitri Q1), mul_one] at h1
  exact IsUnit.of_mul_eq_one _ h1

lemma bil_simple_simple'' (S : Mat n) (a b : Fin n) : bil S (simple a) (simple b) = S a b := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-! ### The Dyer step, given a finite inversion set -/

/-- If the functional of `L` has a finite inversion set, the columns of `L` are a simple system
`w e_{π a}`, and the Cartan matrices agree up to `π`. -/
theorem graph_eq_of_finite {Q0 Q1 L : Mat n} (h0s : IsSkew Q0)
    (hgram : Lᵀ * cartan Q0 * L = cartan Q1) (hdet : IsUnit L.det)
    (hroot : ∀ a, IsRealRoot (cartan Q0) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan Q0) (fun a => L *ᵥ simple a) (reflMat (cartan Q0) (simple k)))
    (hfin : (InvSet Q0 (phiOf L⁻¹)).Finite) :
    ∃ π : Equiv.Perm (Fin n), ∀ a b, cartan Q1 a b = cartan Q0 (π a) (π b) := by
  have hS := isCartanLike_cartan h0s
  have hLL : L⁻¹ * L = 1 := nonsing_inv_mul L hdet
  have hLdet : IsUnit (L⁻¹).det := by
    have := congrArg det hLL; rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  set φ := phiOf L⁻¹
  have hgeneric : Generic Q0 φ := fun v hv => ev_phiOf_ne_zero hLdet (realRoot_ne_zero h0s hv)
  obtain ⟨w, hw, -, hP⟩ := tits h0s _ φ hgeneric hfin rfl
  set Γ : Fin n → Vec n := fun a => L *ᵥ simple a
  have hbil : ∀ a b, bil (cartan Q0) (Γ a) (Γ b) = cartan Q1 a b := by
    intro a b
    simp only [Γ]; rw [bil_mulVec_mulVec, hgram, bil_simple_simple'']
  have hpos : ∀ a, Γ a ∈ WPos Q0 w := by
    intro a
    rw [← hP]
    refine ⟨hroot a, ?_⟩
    simp only [Γ, φ]
    rw [ev_phiOf_simple_image hLL]
    exact pow_pos tau_pos _
  have hobt : ∀ a b, a ≠ b → bil (cartan Q0) (Γ a) (Γ b) ≤ 0 := by
    intro a b hab
    rw [hbil]
    -- `cartan Q1` has nonpositive off-diagonal entries
    have := congrFun (congrFun hgram a) b
    have hcart : cartan Q1 a b = -|Q1 a b| := by simp [cartan, hab]
    rw [hcart]; exact neg_nonpos.2 (abs_nonneg _)
  have hcol : colMat Γ = L := by
    ext i a; simp [Γ, colMat, mulVec, dotProduct, simple, Pi.single_apply]
  obtain ⟨π, hπ⟩ := dyer_simple_system h0s hw Γ hroot hpos hobt hgen (by rw [hcol]; exact hdet)
  refine ⟨π, fun a b => ?_⟩
  rw [← hbil, hπ a, hπ b, hw.bil_mulVec hS, bil_simple_simple'']

/-! ### Finite inversion sets -/

/-- Positive definite case: only finitely many vectors have norm `2`. -/
lemma invSet_finite_pd {Q0 : Mat n} (h0s : IsSkew Q0)
    (hPD : ∀ x : Vec n, x ≠ 0 → 0 < bil (cartan Q0) x x) (φ : Fin n → ℝ) :
    (InvSet Q0 φ).Finite := by
  have hS := isCartanLike_cartan h0s
  refine (finite_of_posDefOn Finset.univ (cartan Q0) (cartan_symm h0s)
    (fun x _ hx => hPD x hx) 2).subset ?_
  rintro v ⟨⟨hv, -⟩, -⟩
  exact ⟨fun i hi => absurd (Finset.mem_univ i) hi, (hv.bil_self hS).le⟩

lemma bil_add_add (S : Mat n) (x y u v : Vec n) :
    bil S (x + y) (u + v) = bil S x u + bil S x v + bil S y u + bil S y v := by
  simp only [bil, mulVec_add, dotProduct_add, add_dotProduct]; ring

lemma bil_smul_left (S : Mat n) (c : ℤ) (x y : Vec n) : bil S (c • x) y = c * bil S x y := by
  unfold bil; rw [smul_dotProduct, smul_eq_mul]

lemma bil_smul_right (S : Mat n) (c : ℤ) (x y : Vec n) : bil S x (c • y) = c * bil S x y := by
  unfold bil; rw [mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Affine case: a positive radical vector `δ` with `φ(δ) > 0` and positive definiteness away from a
vertex make the inversion set finite. -/
lemma invSet_finite_affine {Q0 : Mat n} (h0s : IsSkew Q0) {δ : Vec n} (i0 : Fin n)
    (hδ : 0 < δ i0) (hrad : ∀ y, bil (cartan Q0) δ y = 0)
    (hpd : ∀ x : Vec n, x i0 = 0 → x ≠ 0 → 0 < bil (cartan Q0) x x)
    {φ : Fin n → ℝ} (hφδ : 0 < ev φ δ) : (InvSet Q0 φ).Finite := by
  classical
  have hS := isCartanLike_cartan h0s
  set S := cartan Q0
  set a := δ i0
  have hrad' : ∀ y, bil S y δ = 0 := fun y => by rw [bil_comm hS]; exact hrad y
  set F := {x : Vec n | SuppIn (Finset.univ.erase i0) x ∧ bil S x x ≤ 2 * (a * a)}
  have hF : F.Finite := finite_of_posDefOn (Finset.univ.erase i0) S (cartan_symm h0s)
    (fun x hx hne => hpd x (hx i0 (by simp)) hne) _
  set K : Vec n → ℕ := fun x => ⌈-ev φ x / ev φ δ⌉₊ + 1
  have hsub : InvSet Q0 φ ⊆ ⋃ x ∈ F, ⋃ b ∈ Finset.range (K x),
      {β : Vec n | a • β = x + (b : ℤ) • δ} := by
    rintro β ⟨⟨hβ, hnn⟩, hneg⟩
    set b := β i0
    have hb0 : 0 ≤ b := hnn i0
    set x := a • β - b • δ
    have hxdef : a • β = x + b • δ := by simp [x]
    have hxi0 : x i0 = 0 := by simp [x, a, b]; ring
    have hxF : x ∈ F := by
      refine ⟨fun i hi => ?_, ?_⟩
      · have : i = i0 := by simpa using hi
        rw [this, hxi0]
      · have hbb : bil S β β = 2 := hβ.bil_self hS
        have : bil S x x = a * a * 2 := by
          simp only [x, sub_eq_add_neg, bil_add_add, ← neg_smul, bil_smul_left, bil_smul_right,
            hrad, hrad', hbb]
          ring
        rw [this]; linarith
    have hev : (a : ℝ) * ev φ β = ev φ x + (b : ℝ) * ev φ δ := by
      rw [← ev_smul, hxdef, ev_add, ev_smul]
    have ha : (0 : ℝ) < a := by exact_mod_cast hδ
    have hbK : b < (K x : ℤ) := by
      have h1 : (b : ℝ) * ev φ δ < -ev φ x := by nlinarith
      have h2 : (b : ℝ) < -ev φ x / ev φ δ := by rw [lt_div_iff₀ hφδ]; linarith
      have h3 : -ev φ x / ev φ δ ≤ (⌈-ev φ x / ev φ δ⌉₊ : ℝ) := Nat.le_ceil _
      have h4 : (b : ℝ) < (⌈-ev φ x / ev φ δ⌉₊ : ℝ) + 1 := by linarith
      simp only [K]; push_cast
      exact_mod_cast h4
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range]
    refine ⟨x, hxF, b.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hb0]; exact hxdef
  refine Set.Finite.subset (hF.biUnion fun x _ => Set.Finite.biUnion (Finset.finite_toSet _)
    fun b _ => Set.Subsingleton.finite ?_) hsub
  intro β1 h1 β2 h2
  simp only [Set.mem_setOf_eq] at h1 h2
  have : a • β1 = a • β2 := h1.trans h2.symm
  funext i
  have := congrFun this i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hδ.ne' this

/-! ### The same graph -/

lemma bil_abs_le {Q : Mat n} (hQ : IsSkew Q) (x : Vec n) :
    bil (cartan Q) (fun i => |x i|) (fun i => |x i|) ≤ bil (cartan Q) x x := by
  rw [bil_eq_sum, bil_eq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [cartan]
  split_ifs with h
  · rw [h]; nlinarith [abs_mul_abs_self (x j)]
  · have h1 : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (Q i j))]

lemma isWgen_neg {S : Mat n} {Γ : Fin n → Vec n} {M : Mat n} (h : IsWgen S Γ M) :
    IsWgen S (fun a => -Γ a) M := by
  induction h with
  | one => exact .one
  | @mul i M _ ih =>
    have : reflMat S (Γ i) = reflMat S (-Γ i) := (reflMat_neg (Γ i)).symm
    rw [this]; exact .mul i ih

/-- **The underlying weighted graphs agree.** For transport data between connected upper labelled
`Q₀` (positive semidefinite) and `Q₁`, `cartan Q₁ = π · cartan Q₀`. -/
theorem same_graph {Q0 Q1 L : Mat n} (h0s : IsSkew Q0) (h0u : UpperLabelled Q0)
    (h0c : IsConnected Q0) (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan Q0) x x) (h1s : IsSkew Q1)
    (h1u : UpperLabelled Q1) (h1c : IsConnected Q1) (hL : IsTransport Q0 (companion Q1) L) :
    ∃ π : Equiv.Perm (Fin n), ∀ a b, cartan Q1 a b = cartan Q0 (π a) (π b) := by
  classical
  obtain ⟨hgram0, hroot, hgen⟩ := hL
  have hgram := gram_cartan_of_transport h0s h0u h1s h1u hgram0
  have hdet := isUnit_det_of_transport hgram0
  have hS0 := isCartanLike_cartan h0s
  by_cases hPD : ∀ x : Vec n, x ≠ 0 → 0 < bil (cartan Q0) x x
  · exact graph_eq_of_finite h0s hgram hdet hroot hgen (invSet_finite_pd h0s hPD _)
  push Not at hPD
  obtain ⟨x, hx0, hxle⟩ := hPD
  have hxx : bil (cartan Q0) x x = 0 := le_antisymm hxle (hpsd x)
  set δ : Vec n := fun i => |x i|
  have hδiso : bil (cartan Q0) δ δ = 0 :=
    le_antisymm ((bil_abs_le h0s x).trans hxx.le) (hpsd δ)
  have hδ0 : δ ≠ 0 := by
    intro h; apply hx0; funext i; have := congrFun h i; simpa [δ] using this
  have hδpos : ∀ i, 0 < δ i := fun i =>
    lt_of_le_of_ne (abs_nonneg _) (Ne.symm (isotropic_full_support h0s h0c hpsd hδ0 hδiso i))
  have hrad : ∀ y, bil (cartan Q0) δ y = 0 := isotropic_bil_zero (cartan_symm h0s) hpsd hδiso
  have hpd0 : ∀ i0 : Fin n, ∀ y : Vec n, y i0 = 0 → y ≠ 0 → 0 < bil (cartan Q0) y y := by
    intro i0 y hy hne
    refine lt_of_le_of_ne (hpsd y) (fun h => ?_)
    exact isotropic_full_support h0s h0c hpsd hne h.symm i0 hy
  -- the radical vector in the frame of `Q₁`
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hdet
  set d := L⁻¹ *ᵥ δ
  have hLd : L *ᵥ d = δ := by rw [mulVec_mulVec, hLL, one_mulVec]
  have hbil1 : ∀ u v, bil (cartan Q1) u v = bil (cartan Q0) (L *ᵥ u) (L *ᵥ v) := by
    intro u v; rw [bil_mulVec_mulVec, hgram]
  have hpsd1 : ∀ y : Vec n, 0 ≤ bil (cartan Q1) y y := fun y => by rw [hbil1]; exact hpsd _
  have hdiso : bil (cartan Q1) d d = 0 := by rw [hbil1, hLd, hδiso]
  have hd0 : d ≠ 0 := by intro h; apply hδ0; rw [← hLd, h, mulVec_zero]
  have hdfull := isotropic_full_support h1s h1c hpsd1 hd0 hdiso
  obtain ⟨i0⟩ : Nonempty (Fin n) := by
    by_contra h; rw [not_nonempty_iff] at h; exact hd0 (funext fun i => isEmptyElim i)
  -- `d` has one sign
  set e : Vec n := fun i => |d i|
  have heiso : bil (cartan Q1) e e = 0 :=
    le_antisymm ((bil_abs_le h1s d).trans hdiso.le) (hpsd1 e)
  have hradd := isotropic_bil_zero (cartan_symm h1s) hpsd1 hdiso
  have hrade := isotropic_bil_zero (cartan_symm h1s) hpsd1 heiso
  set r : Vec n := |d i0| • d - d i0 • e
  have hr : r = 0 := by
    by_contra hr0
    have hriso : bil (cartan Q1) r r = 0 := by
      simp only [r, sub_eq_add_neg, bil_add_add, ← neg_smul, bil_smul_left, bil_smul_right,
        hradd, hrade]; ring
    exact isotropic_full_support h1s h1c hpsd1 hr0 hriso i0 (by simp [r, e]; ring)
  have hsign : (∀ j, 0 < d j) ∨ (∀ j, d j < 0) := by
    rcases lt_or_gt_of_ne (hdfull i0) with hneg | hpos
    · right; intro j
      have := congrFun hr j
      simp only [r, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        abs_of_neg hneg] at this
      have hj := hdfull j
      rcases lt_or_gt_of_ne hj with h | h
      · exact h
      · rw [abs_of_pos h] at this; nlinarith
    · left; intro j
      have := congrFun hr j
      simp only [r, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        abs_of_pos hpos] at this
      have hj := hdfull j
      rcases lt_or_gt_of_ne hj with h | h
      · rw [abs_of_neg h] at this; nlinarith
      · exact h
  have hevpos : ∀ M : Mat n, (∀ j, 0 < (M *ᵥ δ) j) → 0 < ev (phiOf M) δ := by
    intro M hM
    rw [ev_phiOf]
    obtain ⟨j0⟩ : Nonempty (Fin n) := ⟨i0⟩
    exact Finset.sum_pos (fun j _ => mul_pos (by exact_mod_cast hM j) (pow_pos tau_pos _))
      ⟨j0, Finset.mem_univ _⟩
  rcases hsign with hdpos | hdneg
  · exact graph_eq_of_finite h0s hgram hdet hroot hgen
      (invSet_finite_affine h0s i0 (hδpos i0) hrad (hpd0 i0) (hevpos _ hdpos))
  · -- use `-L`
    have hgram' : (-L)ᵀ * cartan Q0 * (-L) = cartan Q1 := by
      simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hgram
    have hdet' : IsUnit (-L).det := by
      rw [det_neg]; exact (IsUnit.pow _ isUnit_one.neg).mul hdet
    have hroot' : ∀ a, IsRealRoot (cartan Q0) ((-L) *ᵥ simple a) := by
      intro a; rw [neg_mulVec]; exact (hroot a).neg hS0
    have hgen' : ∀ k, IsWgen (cartan Q0) (fun a => (-L) *ᵥ simple a) (reflMat (cartan Q0) (simple k)) := by
      intro k
      have := isWgen_neg (hgen k)
      simpa [neg_mulVec] using this
    have hinv : (-L)⁻¹ = -L⁻¹ := Matrix.inv_eq_right_inv (by rw [neg_mul_neg, hLL])
    have hpos' : ∀ j, 0 < ((-L)⁻¹ *ᵥ δ) j := by
      intro j; rw [hinv, neg_mulVec]; simp only [Pi.neg_apply]; linarith [hdneg j]
    exact graph_eq_of_finite h0s hgram' hdet' hroot' hgen'
      (invSet_finite_affine h0s i0 (hδpos i0) hrad (hpd0 i0) (hevpos _ hpos'))

end CKFin

end QuiverMutation
