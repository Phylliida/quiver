import QuiverMutation.Skew.ST.ReflS

/-!
# The root estimate for the species descent (P4, step 3)

Rep-free root combinatorics for a symmetrizable generalized Cartan matrix `cartan B` (`IsSymz d B`),
following `docs/prover-prompts-2026-12-08/P4-RESPONSE.md` (step 3 and "Packaging for Lean").

For real roots `x, y` let `T = s_y s_x` (a unit of the matrix ring, `rot`), `u_j = Tʲ x`, `v_j = Tʲ y`
(`j ∈ ℤ`). With `p = (x, y)/d(x)` and `q = (y, x)/d(y)` (coroot pairings):
`u_{j+1} + u_j = q v_j` and `v_{j-1} + v_j = p u_j`.

* `no_nonnegOrbit`: if `x ≠ y`, the orbit `{u_j, v_j}` is never entirely nonnegative (strong induction on
  `ht x`: no orbit element is simple, by primitivity; a simple reflection `s_i` with `(A x)_i > 0` conjugates
  the configuration to one of smaller height).
* `root_estimate`: if `x, y ≥ 0` are distinct real roots with `(x, y) > 0` and
  `d(y) ht(x)² ≤ d(x) ht(y)²`, then `p · ht x < 2 ht y`.
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

namespace ChainS

/-! ### Heights -/

/-- The height `ht v = Σ_i v_i`. -/
def htS (v : Vec n) : ℤ := ∑ i, v i

lemma htS_add (v w : Vec n) : htS (v + w) = htS v + htS w := by
  simp [htS, Finset.sum_add_distrib]

lemma htS_sub (v w : Vec n) : htS (v - w) = htS v - htS w := by
  simp [htS, Finset.sum_sub_distrib]

lemma htS_neg (v : Vec n) : htS (-v) = -htS v := by
  simp [htS]

lemma htS_smul (c : ℤ) (v : Vec n) : htS (c • v) = c * htS v := by
  simp [htS, Finset.mul_sum]

lemma htS_simple (i : Fin n) : htS (simple i) = 1 := by
  simp [htS, simple]

lemma htS_pos {v : Vec n} (hv : Nonneg v) (h0 : v ≠ 0) : 0 < htS v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  exact Finset.sum_pos' (fun j _ => hv j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hv i) (Ne.symm hi)⟩

lemma htS_nonpos {v : Vec n} (hv : Nonpos v) : htS v ≤ 0 :=
  Finset.sum_nonpos fun j _ => hv j

/-- A real root of positive height is nonnegative. -/
lemma nonneg_of_htS_pos (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) (hp : 0 < htS v) :
    Nonneg v := by
  rcases realRootS_sign h hv with h1 | h1
  · exact h1
  · have := htS_nonpos h1; omega

/-! ### Reflections as units, the rotation `T = s_y s_x` -/

/-- The reflection `s_v` in a real root, as a unit of the matrix ring. -/
def reflU (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) : (Mat n)ˣ :=
  ⟨reflMatS d B v, reflMatS d B v, reflMatS_mul_self h hv, reflMatS_mul_self h hv⟩

lemma reflU_inv (h : IsSymz d B) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    (reflU h hv)⁻¹ = reflU h hv := Units.ext rfl

/-- `T = s_y s_x`. -/
def rot (h : IsSymz d B) {x y : Vec n} (hx : IsRealRoot (cartan B) x) (hy : IsRealRoot (cartan B) y) :
    (Mat n)ˣ :=
  reflU h hy * reflU h hx

section Rot

variable (h : IsSymz d B) {x y : Vec n} (hx : IsRealRoot (cartan B) x) (hy : IsRealRoot (cartan B) y)

lemma rot_mulVec (w : Vec n) :
    ((rot h hx hy : (Mat n)ˣ) : Mat n) *ᵥ w = reflMatS d B y *ᵥ (reflMatS d B x *ᵥ w) := by
  rw [rot, Units.val_mul, ← mulVec_mulVec]; rfl

lemma rot_inv_mulVec (w : Vec n) :
    (((rot h hx hy)⁻¹ : (Mat n)ˣ) : Mat n) *ᵥ w = reflMatS d B x *ᵥ (reflMatS d B y *ᵥ w) := by
  rw [rot, _root_.mul_inv_rev, reflU_inv, reflU_inv, Units.val_mul, ← mulVec_mulVec]; rfl

/-- `T x = q y - x`. -/
lemma rot_mulVec_left :
    ((rot h hx hy : (Mat n)ˣ) : Mat n) *ᵥ x = (bil (symz d B) y x / rootLen d B y) • y - x := by
  rw [rot_mulVec, reflMatS_self h hx, mulVec_neg, reflMatS_mulVec h hy, neg_sub]

/-- `T⁻¹ y = p x - y`. -/
lemma rot_inv_mulVec_right :
    (((rot h hx hy)⁻¹ : (Mat n)ˣ) : Mat n) *ᵥ y = (bil (symz d B) x y / rootLen d B x) • x - y := by
  rw [rot_inv_mulVec, reflMatS_self h hy, mulVec_neg, reflMatS_mulVec h hx, neg_sub]

/-- `u_{j+1} + u_j = q v_j`. -/
lemma orbit_left_succ (j : ℤ) :
    (((rot h hx hy ^ (j + 1) : (Mat n)ˣ) : Mat n) *ᵥ x) + (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ x) =
      (bil (symz d B) y x / rootLen d B y) • (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ y) := by
  rw [_root_.zpow_add_one, Units.val_mul, ← mulVec_mulVec, rot_mulVec_left h hx hy, ← mulVec_add, ← mulVec_smul,
    sub_add_cancel]

/-- `v_{j-1} + v_j = p u_j`. -/
lemma orbit_right_pred (j : ℤ) :
    (((rot h hx hy ^ (j - 1) : (Mat n)ˣ) : Mat n) *ᵥ y) + (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ y) =
      (bil (symz d B) x y / rootLen d B x) • (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ x) := by
  rw [_root_.zpow_sub_one, Units.val_mul, ← mulVec_mulVec, rot_inv_mulVec_right h hx hy, ← mulVec_add,
    ← mulVec_smul, sub_add_cancel]

end Rot

/-- A property of vectors stable under `u` and `u⁻¹` is stable under every `uʲ`, `j ∈ ℤ`. -/
lemma zpow_mulVec_closed (u : (Mat n)ˣ) (P : Vec n → Prop) (h1 : ∀ v, P v → P ((u : Mat n) *ᵥ v))
    (h2 : ∀ v, P v → P (((u⁻¹ : (Mat n)ˣ) : Mat n) *ᵥ v)) (j : ℤ) :
    ∀ v, P v → P (((u ^ j : (Mat n)ˣ) : Mat n) *ᵥ v) := by
  induction j using Int.induction_on with
  | zero => intro v hv; simpa using hv
  | succ m ih =>
    intro v hv; rw [_root_.zpow_add_one, Units.val_mul, ← mulVec_mulVec]; exact ih _ (h1 v hv)
  | pred m ih =>
    intro v hv; rw [_root_.zpow_sub_one, Units.val_mul, ← mulVec_mulVec]; exact ih _ (h2 v hv)

/-- `Tʲ` maps real roots to real roots. -/
lemma realRoot_rot_zpow (h : IsSymz d B) {x y : Vec n} (hx : IsRealRoot (cartan B) x)
    (hy : IsRealRoot (cartan B) y) (j : ℤ) {v : Vec n} (hv : IsRealRoot (cartan B) v) :
    IsRealRoot (cartan B) (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ v) :=
  zpow_mulVec_closed _ (IsRealRoot (cartan B))
    (fun w hw => by rw [rot_mulVec]; exact realRoot_reflMatS h hy (realRoot_reflMatS h hx hw))
    (fun w hw => by rw [rot_inv_mulVec]; exact realRoot_reflMatS h hx (realRoot_reflMatS h hy hw)) j v hv

/-- Units act injectively. -/
lemma units_mulVec_inj (u : (Mat n)ˣ) {v w : Vec n} (hvw : (u : Mat n) *ᵥ v = (u : Mat n) *ᵥ w) :
    v = w := by
  have := congrArg (fun z => (((u⁻¹ : (Mat n)ˣ) : Mat n)) *ᵥ z) hvw
  simpa [mulVec_mulVec] using this

/-! ### The orbit is never nonnegative -/

/-- All `u_j = Tʲ x` and `v_j = Tʲ y` are nonnegative. -/
def NonnegOrbit (h : IsSymz d B) {x y : Vec n} (hx : IsRealRoot (cartan B) x)
    (hy : IsRealRoot (cartan B) y) : Prop :=
  ∀ j : ℤ, Nonneg (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ x) ∧
    Nonneg (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ y)

/-- If a nonnegative real root `a` and a nonnegative `b` add up to a multiple of `e_i`, then `a = e_i`
(support plus primitivity). -/
lemma eq_simple_of_add {a b : Vec n} {c : ℤ} {i : Fin n} (ha : IsRealRoot (cartan B) a)
    (ha0 : Nonneg a) (hb0 : Nonneg b) (hab : a + b = c • simple i) : a = simple i := by
  have hz : ∀ j, j ≠ i → a j = 0 := fun j hj => by
    have h1 := congrFun hab j
    simp only [Pi.add_apply, Pi.smul_apply, simple, Pi.single_apply, hj, if_false, smul_zero] at h1
    have := ha0 j; have := hb0 j; omega
  have hvi : ∀ j, a i ∣ a j := fun j => by
    by_cases hj : j = i
    · rw [hj]
    · rw [hz j hj]; exact dvd_zero _
  have hv1 : a i = 1 := by
    rcases realRoot_primitive ha hvi with h1 | h1
    · exact h1
    · have := ha0 i; omega
  ext j
  by_cases hj : j = i
  · subst hj; simp [simple, hv1]
  · simp [simple, hj, hz j hj]

/-- No element of a nonnegative orbit (with `x ≠ y`) is a simple root. -/
lemma orbit_ne_simple (h : IsSymz d B) {x y : Vec n} (hx : IsRealRoot (cartan B) x)
    (hy : IsRealRoot (cartan B) y) (hne : x ≠ y) (hpos : NonnegOrbit h hx hy) (j : ℤ) (i : Fin n) :
    ((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ x ≠ simple i ∧
      ((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ y ≠ simple i := by
  constructor
  · intro hu
    have h1 := orbit_right_pred h hx hy j
    rw [hu, add_comm] at h1
    have hv := eq_simple_of_add (realRoot_rot_zpow h hx hy j hy) (hpos j).2 (hpos (j - 1)).2 h1
    exact hne (units_mulVec_inj _ (hu.trans hv.symm))
  · intro hv
    have h1 := orbit_left_succ h hx hy j
    rw [hv, add_comm] at h1
    have hu := eq_simple_of_add (realRoot_rot_zpow h hx hy j hx) (hpos j).1 (hpos (j + 1)).1 h1
    exact hne (units_mulVec_inj _ (hu.trans hv.symm))

/-- For a nonnegative real root `x` some `(A x)_i` is positive (`(x, x) = 2 d(x) > 0`). -/
lemma exists_cartan_pos (h : IsSymz d B) {x : Vec n} (hx : IsRealRoot (cartan B) x) (hx0 : Nonneg x) :
    ∃ i, 0 < (cartan B *ᵥ x) i := by
  by_contra hcon
  push Not at hcon
  have h2 := realRoot_bil_self h hx
  have h3 := realRoot_rootLen_pos h hx
  have h4 : bil (symz d B) x x ≤ 0 := by
    rw [bil, dotProduct]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [symz_mulVec_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (hx0 j) (mul_nonpos_of_nonneg_of_nonpos (h.pos j).le (hcon j))
  omega

/-- **Chain lemma** (P4 step 3, height-minimal reflection argument): for distinct real roots `x, y` the
`T`-orbit of `x` and `y` is not entirely nonnegative. -/
theorem no_nonnegOrbit (h : IsSymz d B) :
    ∀ (N : ℕ) {x y : Vec n} (hx : IsRealRoot (cartan B) x) (hy : IsRealRoot (cartan B) y),
      htS x = N → x ≠ y → ¬ NonnegOrbit h hx hy := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x y hx hy hN hne hpos
  have hx0 : Nonneg x := by simpa using (hpos 0).1
  obtain ⟨i, hi⟩ := exists_cartan_pos h hx hx0
  have hsi : IsRealRoot (cartan B) (simple i) := IsRealRoot.simple i
  set σ := reflU h hsi with hσ
  have hx' := realRoot_reflMatS h hsi hx
  have hy' := realRoot_reflMatS h hsi hy
  have hσσ : reflMatS d B (simple i) * reflMatS d B (simple i) = 1 := reflMatS_mul_self h hsi
  have hconj : rot h hx' hy' = σ * rot h hx hy * σ⁻¹ := by
    apply Units.ext
    rw [hσ, reflU_inv]
    simp only [rot, Units.val_mul]
    change reflMatS d B (reflMatS d B (simple i) *ᵥ y) * reflMatS d B (reflMatS d B (simple i) *ᵥ x) =
      reflMatS d B (simple i) * (reflMatS d B y * reflMatS d B x) * reflMatS d B (simple i)
    rw [reflMatS_conj h hsi hy, reflMatS_conj h hsi hx]
    calc reflMatS d B (simple i) * reflMatS d B y * reflMatS d B (simple i) *
          (reflMatS d B (simple i) * reflMatS d B x * reflMatS d B (simple i))
        = reflMatS d B (simple i) * reflMatS d B y *
            (reflMatS d B (simple i) * reflMatS d B (simple i)) * reflMatS d B x *
              reflMatS d B (simple i) := by simp only [mul_assoc]
      _ = _ := by rw [hσσ, mul_one]; simp only [mul_assoc]
  -- the conjugated orbit is `s_i` applied to the old one
  have horb : ∀ (j : ℤ) (w : Vec n),
      ((rot h hx' hy' ^ j : (Mat n)ˣ) : Mat n) *ᵥ (reflMatS d B (simple i) *ᵥ w) =
        reflMatS d B (simple i) *ᵥ (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ w) := by
    intro j w
    rw [hconj, conj_zpow, Units.val_mul, Units.val_mul, hσ, reflU_inv]
    change (reflMatS d B (simple i) * ((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) * reflMatS d B (simple i)) *ᵥ
      (reflMatS d B (simple i) *ᵥ w) = _
    rw [mulVec_mulVec, mul_assoc, hσσ, mul_one, ← mulVec_mulVec]
  have hns := orbit_ne_simple h hx hy hne hpos
  have hnn : ∀ w, IsRealRoot (cartan B) w → Nonneg w → w ≠ simple i →
      Nonneg (reflMatS d B (simple i) *ᵥ w) := fun w hw hw0 hwne => by
    rw [reflMatS_simple h]; exact reflSimple_nonneg_of_neS h hw hw0 hwne
  have hpos' : NonnegOrbit h hx' hy' := fun j => by
    rw [horb, horb]
    exact ⟨hnn _ (realRoot_rot_zpow h hx hy j hx) (hpos j).1 (hns j i).1,
      hnn _ (realRoot_rot_zpow h hx hy j hy) (hpos j).2 (hns j i).2⟩
  have hht : htS (reflMatS d B (simple i) *ᵥ x) = htS x - (cartan B *ᵥ x) i := by
    rw [reflMatS_simple h, rS_mulVec, htS_sub, htS_smul, htS_simple, mul_one]
  have hx'0 : Nonneg (reflMatS d B (simple i) *ᵥ x) := by simpa using (hpos' 0).1
  have hpos'' : 0 < htS (reflMatS d B (simple i) *ᵥ x) := htS_pos hx'0 (realRoot_ne_zero h hx')
  refine ih (htS (reflMatS d B (simple i) *ᵥ x)).toNat (by omega) hx' hy' (by omega)
    (fun he => hne (units_mulVec_inj σ he)) hpos'

/-! ### The root estimate -/

/-- **Root estimate** (P4 step 3). Let `x, y ≥ 0` be distinct real roots with `(x, y) > 0`, and put
`p = (x, y)/d(x)` (the coroot pairing `⟨x^∨, y⟩`). If `d(y) ht(x)² ≤ d(x) ht(y)²`, then
`p · ht x < 2 ht y`. (Otherwise every `Tʲ x`, `Tʲ y` has positive height, hence is a nonnegative real root,
contradicting `no_nonnegOrbit`.) -/
theorem root_estimate (h : IsSymz d B) {x y : Vec n} (hx : IsRealRoot (cartan B) x)
    (hy : IsRealRoot (cartan B) y) (hx0 : Nonneg x) (hy0 : Nonneg y) (hne : x ≠ y)
    (hxy : 0 < bil (symz d B) x y)
    (hmin : rootLen d B y * htS x ^ 2 ≤ rootLen d B x * htS y ^ 2) :
    bil (symz d B) x y / rootLen d B x * htS x < 2 * htS y := by
  by_contra hge
  push Not at hge
  have hyx : bil (symz d B) y x = bil (symz d B) x y := bil_symz_comm h y x
  have ha : 0 < rootLen d B x := realRoot_rootLen_pos h hx
  have hb : 0 < rootLen d B y := realRoot_rootLen_pos h hy
  have hpa : rootLen d B x * (bil (symz d B) x y / rootLen d B x) = bil (symz d B) x y :=
    Int.mul_ediv_cancel' (realRoot_rootLen_dvd h hx y)
  have hqb : rootLen d B y * (bil (symz d B) y x / rootLen d B y) = bil (symz d B) x y := by
    rw [Int.mul_ediv_cancel' (realRoot_rootLen_dvd h hy x), hyx]
  have hX : 0 < htS x := htS_pos hx0 (realRoot_ne_zero h hx)
  have hY : 0 < htS y := htS_pos hy0 (realRoot_ne_zero h hy)
  -- orbit heights
  obtain ⟨U, hU⟩ : ∃ U : ℤ → ℤ, ∀ j, U j = htS (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ x) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℤ → ℤ, ∀ j, W j = htS (((rot h hx hy ^ j : (Mat n)ˣ) : Mat n) *ᵥ y) :=
    ⟨_, fun _ => rfl⟩
  have hUW : ∀ j : ℤ, U (j + 1) + U j = (bil (symz d B) y x / rootLen d B y) * W j :=
    fun j => by rw [hU, hU, hW, ← htS_add, orbit_left_succ h hx hy j, htS_smul]
  have hWU : ∀ j : ℤ, W (j - 1) + W j = (bil (symz d B) x y / rootLen d B x) * U j :=
    fun j => by rw [hW, hW, hU, ← htS_add, orbit_right_pred h hx hy j, htS_smul]
  have hU0 : U 0 = htS x := by rw [hU]; simp
  have hW0 : W 0 = htS y := by rw [hW]; simp
  generalize bil (symz d B) x y / rootLen d B x = p at hpa hge hWU
  generalize bil (symz d B) y x / rootLen d B y = q at hqb hUW
  generalize bil (symz d B) x y = hh at hxy hpa hqb
  generalize rootLen d B x = a at ha hpa hmin
  generalize rootLen d B y = b at hb hqb hmin
  generalize htS x = X at hX hmin hge hU0
  generalize htS y = Y at hY hmin hge hW0
  have hp : 0 < p := by
    by_contra hp; push Not at hp; nlinarith
  have hq : 0 < q := by
    by_contra hq; push Not at hq; nlinarith
  -- `pq ≥ 4` and `2 X ≤ q Y`
  have h1 : 4 * Y ^ 2 ≤ p ^ 2 * X ^ 2 := by nlinarith
  have h2 : 4 * b * X ^ 2 ≤ a * p ^ 2 * X ^ 2 := by nlinarith
  have h3 : 4 * b ≤ a * p ^ 2 := le_of_mul_le_mul_right h2 (by positivity)
  have hpq : 4 ≤ p * q := by
    have : b * 4 ≤ b * (p * q) := by nlinarith
    exact le_of_mul_le_mul_left this hb
  have h4 : 4 * X ^ 2 ≤ q ^ 2 * Y ^ 2 := by
    have e0 : b * q = a * p := by rw [hqb, hpa]
    have e3 : q ^ 2 * (b * X ^ 2) = a * (p * q * X ^ 2) := by linear_combination (q * X ^ 2) * e0
    have e1 : a * (p * q * X ^ 2) ≤ a * (q ^ 2 * Y ^ 2) := by
      rw [← e3]; nlinarith [mul_le_mul_of_nonneg_left hmin (sq_nonneg q)]
    have e2 : p * q * X ^ 2 ≤ q ^ 2 * Y ^ 2 := le_of_mul_le_mul_left e1 ha
    nlinarith
  have h5 : 2 * X ≤ q * Y := by
    by_contra h6; push Not at h6
    have : 0 < q * Y := by positivity
    nlinarith [mul_pos (by linarith : (0 : ℤ) < 2 * X - q * Y) (by linarith : (0 : ℤ) < 2 * X + q * Y)]
  -- the recursion `U_{j+1} + U_{j-1} = (pq - 2) U_j`
  have hrec : ∀ j : ℤ, U (j + 1) + U (j - 1) = (p * q - 2) * U j := by
    intro j
    have e := hUW (j - 1)
    rw [sub_add_cancel] at e
    linear_combination hUW j + e + q * hWU j
  have hU1 : U 1 = q * Y - X := by have := hUW 0; simp only [zero_add] at this; rw [hU0, hW0] at this; linarith
  have hWm1 : W (-1) = p * X - Y := by have := hWU 0; simp only [zero_sub] at this; rw [hU0, hW0] at this; linarith
  have hUm1 : U (-1) = q * W (-1) - X := by
    have := hUW (-1); simp only [neg_add_cancel] at this; rw [hU0] at this; linarith
  have hc : 2 ≤ p * q - 2 := by linarith
  have hfwd : ∀ m : ℕ, 0 < U m ∧ U m ≤ U (m + 1) := by
    intro m
    induction m with
    | zero => simp only [Nat.cast_zero, zero_add]; rw [hU0, hU1]; exact ⟨hX, by linarith⟩
    | succ m ih =>
      push_cast
      have e := hrec ((m : ℤ) + 1)
      simp only [add_sub_cancel_right] at e
      have : 0 ≤ (p * q - 4) * U ((m : ℤ) + 1) := mul_nonneg (by linarith) (by linarith)
      exact ⟨by linarith, by nlinarith⟩
  have hbwd : ∀ m : ℕ, 0 < U (-(m : ℤ)) ∧ U (-(m : ℤ)) ≤ U (-(m : ℤ) - 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_sub]
      rw [hU0, hUm1, hWm1]
      refine ⟨hX, ?_⟩
      have e1 : q * (2 * Y) ≤ q * (p * X) := mul_le_mul_of_nonneg_left hge hq.le
      have e2 : 0 ≤ (p * q - 4) * X := mul_nonneg (by linarith) hX.le
      nlinarith
    | succ m ih =>
      have e0 : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by push_cast; ring
      rw [e0]
      have e := hrec (-(m : ℤ) - 1)
      simp only [sub_add_cancel] at e
      have : 0 ≤ (p * q - 4) * U (-(m : ℤ) - 1) := mul_nonneg (by linarith) (by linarith)
      exact ⟨by linarith, by nlinarith⟩
  have hUpos : ∀ j : ℤ, 0 < U j := by
    intro j
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · exact (hfwd m).1
    · exact (hbwd m).1
  have hWpos : ∀ j : ℤ, 0 < W j := by
    intro j
    have e := hUW j
    have := hUpos j; have := hUpos (j + 1)
    by_contra hw; push Not at hw
    nlinarith
  have hpos : NonnegOrbit h hx hy := fun j =>
    ⟨nonneg_of_htS_pos h (realRoot_rot_zpow h hx hy j hx) (by rw [← hU]; exact hUpos j),
      nonneg_of_htS_pos h (realRoot_rot_zpow h hx hy j hy) (by rw [← hW]; exact hWpos j)⟩
  exact no_nonnegOrbit h (htS x).toNat hx hy
    (by have := htS_pos hx0 (realRoot_ne_zero h hx); omega) hne hpos

end ChainS

end QuiverMutation.Skew
