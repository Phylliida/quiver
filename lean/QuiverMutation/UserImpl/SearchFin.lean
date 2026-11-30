import QuiverMutation.UserImpl.SearchConn

/-!
# Finitely many candidates survive time `0` (SEARCH-RULE-BLUEPRINT C4)

`cand0_finite`: on every input in the program's domain, the candidates compatible with the start family
`Γ₀ = initFamily ψ` form a finite set.
* `N` is bounded (`cand_N_le`), so it takes finitely many values.
* For fixed `N` fix one candidate `S₁`. For every candidate `S`, `S⁻¹ S₁ ∈ Aut(χ)`, so by Lemma P (`pen_aut`)
  `d = ψ S⁻¹ = (sκ) ℓ₊⁰ + (sκ)⁻¹ ℓ₋⁰` with `ℓ±⁰ = v± S₁⁻¹`. With `y` the positive right `ρ`-eigenvector of `c_B`
  (spectral data of the connected wild quiver `quivN N`, `ρ = λ₊`), `d·y = sκ (ℓ₊⁰·y)` and `ℓ₊⁰·y ≠ 0`, so `d`
  is a function of `d·y`.
* `J = ψU⁻¹ψᵀ = d B⁻¹ dᵀ ≤ (Σ B⁻¹) d_max²` bounds `d_max` below, so the row `q` of `T = S Γ₀` at an index of
  maximal `d` is bounded; and `d·y = (h·v_E) y_j / (q·v_E)` with `T v_E = S S₁⁻¹ y ∈ ℝ y`. So `d` takes finitely many
  values, and for each `d` the matrix `T`, hence `S`, is bounded.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-- The real cast of an integer vector. -/
def castV (x : Vec n) : Fin n → ℝ := fun i => (x i : ℝ)

lemma ev_eq_dot (φ : Fin n → ℝ) (x : Vec n) : ev φ x = φ ⬝ᵥ castV x := by
  simp [ev, dotProduct, castV]

lemma castV_mulVec (S : Mat n) (x : Vec n) : castV (S *ᵥ x) = toReal S *ᵥ castV x := by
  ext i; simp [castV, mulVec, dotProduct, toReal]

lemma ev_cand {U : Mat n} {ψ : Fin n → ℝ} {N S : Mat n} (h : IsCand U ψ N S) (x : Vec n) :
    ev ψ x = (ψ ᵥ* toReal S⁻¹) ⬝ᵥ castV (S *ᵥ x) := by
  rw [ev_eq_dot, castV_mulVec, dotProduct_mulVec, vecMul_vecMul, toReal_inv_mul h.2.2.1, vecMul_one]

/-- Nonnegative coordinates and positive `d`: each term of `d · (S x)` is at most the height. -/
lemma cand_coord_le {U : Mat n} {ψ : Fin n → ℝ} {N S : Mat n} (h : IsCand U ψ N S) {x : Vec n}
    (hx : ∀ i, 0 ≤ (S *ᵥ x) i) (i : Fin n) : (ψ ᵥ* toReal S⁻¹) i * ((S *ᵥ x) i : ℝ) ≤ ev ψ x := by
  rw [ev_cand h, dotProduct]
  exact Finset.single_le_sum (f := fun k => (ψ ᵥ* toReal S⁻¹) k * castV (S *ᵥ x) k)
    (fun k _ => mul_nonneg (h.2.2.2.2 k).le (by simp only [castV]; exact_mod_cast hx k)) (Finset.mem_univ i)

lemma vecbox_finite (c : Fin n → ℝ) : {q : Fin n → ℤ | ∀ k, 0 ≤ q k ∧ (q k : ℝ) ≤ c k}.Finite := by
  refine (Set.Finite.pi (t := fun k => Set.Icc (0 : ℤ) ⌈c k⌉) fun _ => Set.finite_Icc _ _).subset
    fun q hq => ?_
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  intro k
  refine ⟨(hq k).1, ?_⟩
  have := (hq k).2.trans (Int.le_ceil (c k))
  exact_mod_cast this

lemma fambox_finite (c : Fin n → Fin n → ℝ) :
    {F : Fin n → Vec n | ∀ k i, 0 ≤ F k i ∧ (F k i : ℝ) ≤ c k i}.Finite := by
  refine (Set.Finite.pi (t := fun k => {q : Fin n → ℤ | ∀ i, 0 ≤ q i ∧ (q i : ℝ) ≤ c k i})
    fun k => vecbox_finite (c k)).subset fun F hF => ?_
  simp only [Set.mem_univ_pi, Set.mem_setOf_eq]
  exact hF

lemma matbox_finite (E : ℤ) : {N : Mat n | ∀ i j, 0 ≤ N i j ∧ N i j ≤ E}.Finite := by
  have hb : {F : Fin n → Vec n | ∀ k i, 0 ≤ F k i ∧ (F k i : ℝ) ≤ E}.Finite := fambox_finite _
  refine (hb.image fun F => Matrix.of F).subset fun N hN => ⟨fun i j => N i j, fun i j => ⟨(hN i j).1, ?_⟩, ?_⟩
  · exact_mod_cast (hN i j).2
  · ext i j; rfl

lemma colMat_mulVec_fam (S : Mat n) (Γ : Fin n → Vec n) : colMat (fun k => S *ᵥ Γ k) = S * colMat Γ := by
  ext i k; simp [colMat, mul_apply, mulVec, dotProduct]

/-- The columns of `T = S Γ` applied to a real vector. -/
lemma colSum_eq (S : Mat n) (Γ : Fin n → Vec n) (v : Fin n → ℝ) :
    (fun i => ∑ k, ((S *ᵥ Γ k) i : ℝ) * v k) = toReal S *ᵥ (toReal (colMat Γ) *ᵥ v) := by
  ext i
  simp only [mulVec, dotProduct, toReal, Matrix.map_apply, Int.coe_castRingHom, colMat, Matrix.of_apply,
    Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

section Fin

variable {U : Mat n} {lp lm : ℝ} {vp vm : Fin n → ℝ} {s : ℝ} {ψ : Fin n → ℝ}

/-- `J = d B⁻¹ dᵀ` is positive. -/
lemma cand_J_pos {N S : Mat n} (h : IsCand U ψ N S) (i : Fin n) : 0 < jForm U ψ ψ := by
  rw [jForm_transport h]
  set d := ψ ᵥ* toReal S⁻¹
  set X := companionInv (quivN N)
  have hd := h.2.2.2.2
  have hX0 : ∀ a b, (0 : ℝ) ≤ toReal X a b := fun a b => by
    simp only [toReal, Matrix.map_apply, Int.coe_castRingHom]
    exact_mod_cast companionInv_nonneg (quivN_upper h) a b
  have hX1 : ∀ a, toReal X a a = 1 := fun a => by
    simp only [toReal, Matrix.map_apply, X, companionInv_diag]; simp
  simp only [dotProduct, mulVec, Finset.mul_sum]
  have hterm : ∀ a, d a * (toReal X a a * d a) ≤ ∑ b, d a * (toReal X a b * d b) := fun a =>
    Finset.single_le_sum (f := fun b => d a * (toReal X a b * d b))
      (fun b _ => mul_nonneg (hd a).le (mul_nonneg (hX0 a b) (hd b).le)) (Finset.mem_univ a)
  calc (0 : ℝ) < d i * (toReal X i i * d i) := by rw [hX1, one_mul]; exact mul_pos (hd i) (hd i)
    _ ≤ ∑ a, d a * (toReal X a a * d a) :=
        Finset.single_le_sum (f := fun a => d a * (toReal X a a * d a))
          (fun a _ => by simp only [hX1, one_mul]; exact mul_self_nonneg _) (Finset.mem_univ i)
    _ ≤ ∑ a, ∑ b, d a * (toReal X a b * d b) := Finset.sum_le_sum fun a _ => hterm a

/-- `J ≤ (Σ B⁻¹) d_j²` at an index `j` of maximal `d`. -/
lemma cand_J_le {N S : Mat n} (h : IsCand U ψ N S) {j : Fin n}
    (hj : ∀ a, (ψ ᵥ* toReal S⁻¹) a ≤ (ψ ᵥ* toReal S⁻¹) j) :
    jForm U ψ ψ ≤ (∑ a, ∑ b, toReal (companionInv (quivN N)) a b) * (ψ ᵥ* toReal S⁻¹) j ^ 2 := by
  rw [jForm_transport h]
  set d := ψ ᵥ* toReal S⁻¹
  set X := companionInv (quivN N)
  have hd := h.2.2.2.2
  have hX0 : ∀ a b, (0 : ℝ) ≤ toReal X a b := fun a b => by
    simp only [toReal, Matrix.map_apply, Int.coe_castRingHom]
    exact_mod_cast companionInv_nonneg (quivN_upper h) a b
  simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have h1 : d a * d b ≤ d j * d j := mul_le_mul (hj a) (hj b) (hd b).le (hd j).le
  have h2 := hX0 a b
  nlinarith

/-- **For fixed `N`, finitely many candidates are compatible with the start family.** -/
theorem candS_finite (hU : IsUnitri U) (he : EigenOK U lp lm vp vm) (hchk : EigenCheck U lp lm vp vm)
    (hs : 0 < s) (hψ : ψ = beaconOfR U s vp vm) (N : Mat n) :
    {S : Mat n | IsCand U ψ N S ∧ CandOK S (initFamily ψ)}.Finite := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact (Set.finite_singleton (0 : Mat 0)).subset fun S _ => by ext i; exact i.elim0
  obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hne : ∃ S₁, IsCand U ψ N S₁ ∧ CandOK S₁ (initFamily ψ)
  swap
  · push Not at hne
    exact Set.finite_empty.subset fun S hS => hne S hS.1 hS.2
  obtain ⟨S₁, h₁, -⟩ := hne
  obtain ⟨sd⟩ := spectralData_nonempty (quivN_skew N) (quivN_upper h₁)
    (cand_connected hU he hchk hs hψ h₁) (cand_wild hU h₁ he)
  have hρ := cand_rho hU h₁ he sd
  obtain ⟨hlp2, hlm2⟩ := eig_sq_ne_one hU he
  set y := sd.yp
  set cB := toReal (coxeter (quivN N))
  have hy : cB *ᵥ y = lp • y := by rw [← hρ]; exact sd.yp_eig
  have hy0 : y ≠ 0 := fun e => by have := sd.yp_pos i₀; rw [show sd.yp = y from rfl, e] at this; simp at this
  have hsimple : cB.charpoly.rootMultiplicity lp = 1 := by
    rw [← hρ]; have := sd.simple; rwa [coxPoly, ← Matrix.charpoly_map] at this
  set ℓp := vp ᵥ* toReal S₁⁻¹
  set ℓm := vmS U vp vm ᵥ* toReal S₁⁻¹
  have hℓp : ℓp ᵥ* cB = lp • ℓp := cand_left_eig hU h₁ (eigOK_vp hU he)
  have hℓm : ℓm ᵥ* cB = lm • ℓm := cand_left_eig hU h₁ (vmS_eig vp (eigOK_vm hU he))
  have hℓp0 : ℓp ≠ 0 := by
    intro e; apply he.1
    have := congrArg (· ᵥ* toReal S₁) e
    simpa [ℓp, vecMul_vecMul, toReal_inv_mul h₁.2.2.1] using this
  set L := ℓp ⬝ᵥ y
  have hL : L ≠ 0 := dot_left_right_ne_zero hsimple hy hy0
    (fun x => by rw [dotProduct_mulVec, hℓp, smul_dotProduct, smul_eq_mul]) hℓp0
  have hLm : ℓm ⬝ᵥ y = 0 := by
    have e1 : ℓm ⬝ᵥ (cB *ᵥ y) = lm * (ℓm ⬝ᵥ y) := by rw [dotProduct_mulVec, hℓm, smul_dotProduct, smul_eq_mul]
    rw [hy, dotProduct_smul, smul_eq_mul] at e1
    have hne := lp_ne_lm he
    have : (lp - lm) * (ℓm ⬝ᵥ y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd (by linarith) hne
    · exact h0
  -- `d` is on the pencil through `ℓ±`
  have hd : ∀ S, IsCand U ψ N S → ∃ κ : ℝ, ψ ᵥ* toReal S⁻¹ = (s * κ) • ℓp + (s * κ)⁻¹ • ℓm := by
    intro S hS
    have hM : IsAut U (S⁻¹ * S₁) := by
      unfold IsAut
      have hT : S⁻¹ᵀ * Sᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv S hS.2.2.1, transpose_one]
      calc (S⁻¹ * S₁)ᵀ * U * (S⁻¹ * S₁) = S₁ᵀ * ((S⁻¹ᵀ * Sᵀ) * (1 - N) * (S * S⁻¹)) * S₁ := by
            rw [← hS.2.2.2.1, transpose_mul]; simp only [Matrix.mul_assoc]
        _ = U := by
          rw [hT, mul_nonsing_inv S hS.2.2.1, Matrix.one_mul, Matrix.mul_one]
          exact h₁.2.2.2.1
    obtain ⟨κ, -, hκ⟩ := pen_aut hU hM he hchk.1 hchk.2 hlp2 hlm2
    refine ⟨κ, ?_⟩
    have e1 : toReal S⁻¹ = toReal (S⁻¹ * S₁) * toReal S₁⁻¹ := by
      rw [← toReal_mul, Matrix.mul_assoc, mul_nonsing_inv _ h₁.2.2.1, Matrix.mul_one]
    rw [e1, ← vecMul_vecMul, ← precomp_eq_vecMul ψ (S⁻¹ * S₁), hψ, beaconOfR_eq_pen, hκ, pen, add_vecMul,
      smul_vecMul, smul_vecMul]
  set G : ℝ → Fin n → ℝ := fun z => (z / L) • ℓp + (z / L)⁻¹ • ℓm
  have hG : ∀ S, IsCand U ψ N S → ψ ᵥ* toReal S⁻¹ = G ((ψ ᵥ* toReal S⁻¹) ⬝ᵥ y) := by
    intro S hS
    obtain ⟨κ, hκ⟩ := hd S hS
    have hdy : (ψ ᵥ* toReal S⁻¹) ⬝ᵥ y = s * κ * L := by
      rw [hκ, add_dotProduct, smul_dotProduct, smul_dotProduct, hLm, smul_eq_mul, smul_eq_mul, mul_zero,
        add_zero]
    have hz : (ψ ᵥ* toReal S⁻¹) ⬝ᵥ y / L = s * κ := by rw [hdy]; field_simp
    simp only [G]; rw [hz]; exact hκ
  -- the lower bound on `d_max`
  set J := jForm U ψ ψ
  have hJ : 0 < J := cand_J_pos h₁ i₀
  set Xs := ∑ a, ∑ b, toReal (companionInv (quivN N)) a b
  have hXs : 0 < Xs := by
    have hX0 : ∀ a b, (0 : ℝ) ≤ toReal (companionInv (quivN N)) a b := fun a b => by
      simp only [toReal, Matrix.map_apply, Int.coe_castRingHom]
      exact_mod_cast companionInv_nonneg (quivN_upper h₁) a b
    have h1 : toReal (companionInv (quivN N)) i₀ i₀ ≤ Xs :=
      (Finset.single_le_sum (f := fun b => toReal (companionInv (quivN N)) i₀ b) (fun b _ => hX0 i₀ b)
        (Finset.mem_univ i₀)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, toReal (companionInv (quivN N)) a b)
        (fun a _ => Finset.sum_nonneg fun b _ => hX0 a b) (Finset.mem_univ i₀))
    have h2 : toReal (companionInv (quivN N)) i₀ i₀ = 1 := by
      simp only [toReal, Matrix.map_apply, companionInv_diag]; simp
    linarith
  set δ := Real.sqrt (J / Xs)
  have hδ : 0 < δ := Real.sqrt_pos.2 (div_pos hJ hXs)
  have hδle : ∀ S, IsCand U ψ N S → ∀ j, (∀ a, (ψ ᵥ* toReal S⁻¹) a ≤ (ψ ᵥ* toReal S⁻¹) j) →
      δ ≤ (ψ ᵥ* toReal S⁻¹) j := by
    intro S hS j hj
    have h1 := cand_J_le hS hj
    have h2 : J / Xs ≤ (ψ ᵥ* toReal S⁻¹) j ^ 2 := by rw [div_le_iff₀ hXs]; linarith
    calc δ ≤ Real.sqrt ((ψ ᵥ* toReal S⁻¹) j ^ 2) := Real.sqrt_le_sqrt h2
      _ = (ψ ᵥ* toReal S⁻¹) j := Real.sqrt_sq (hS.2.2.2.2 j).le
  -- the data `(j, q)`
  set Γ0 := initFamily ψ
  set hgt : Fin n → ℝ := fun k => ev ψ (Γ0 k)
  set qset := {q : Fin n → ℤ | ∀ k, 0 ≤ q k ∧ (q k : ℝ) ≤ hgt k / δ}
  set vE := (toReal (colMat Γ0))⁻¹ *ᵥ (toReal S₁⁻¹ *ᵥ y)
  have hP0 : IsUnit (colMat Γ0).det := isUnit_det_colMat hU (isUnitri_gram_initFamily hU ψ)
  have hP0r : toReal (colMat Γ0) * (toReal (colMat Γ0))⁻¹ = 1 := by
    rw [← toReal_inv_of_unit hP0]; exact toReal_mul_inv hP0
  set gz : Fin n × (Fin n → ℤ) → ℝ := fun jq =>
    (∑ k, hgt k * vE k) * y jq.1 / ∑ k, (jq.2 k : ℝ) * vE k
  set Dset := (fun jq => G (gz jq)) '' (Set.univ ×ˢ qset)
  have hDset : Dset.Finite := ((Set.finite_univ).prod (vecbox_finite _)).image _
  have hdD : ∀ S, IsCand U ψ N S → CandOK S Γ0 → ψ ᵥ* toReal S⁻¹ ∈ Dset := by
    intro S hS hok
    set d := ψ ᵥ* toReal S⁻¹
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ d ⟨i₀, Finset.mem_univ _⟩
    have hj' : ∀ a, d a ≤ d j := fun a => hj a (Finset.mem_univ a)
    set q : Fin n → ℤ := fun k => (S *ᵥ Γ0 k) j
    have hq : q ∈ qset := fun k => by
      refine ⟨hok k j, ?_⟩
      rw [le_div_iff₀ hδ]
      have h1 := cand_coord_le hS (hok k) j
      have h2 := hδle S hS j hj'
      have h3 : (0 : ℝ) ≤ q k := by exact_mod_cast hok k j
      calc (q k : ℝ) * δ ≤ (q k : ℝ) * d j := mul_le_mul_of_nonneg_left h2 h3
        _ = d j * ((S *ᵥ Γ0 k) j : ℝ) := by ring
        _ ≤ hgt k := h1
    -- `T v_E = a y`
    have heig : cB *ᵥ (toReal S *ᵥ (toReal S₁⁻¹ *ᵥ y)) = lp • (toReal S *ᵥ (toReal S₁⁻¹ *ᵥ y)) := by
      have e1 : cB = toReal S * coxR U * toReal S⁻¹ := cand_conjR hU hS
      have e2 : cB = toReal S₁ * coxR U * toReal S₁⁻¹ := cand_conjR hU h₁
      have e3 : cB * (toReal S * toReal S₁⁻¹) = toReal S * toReal S₁⁻¹ * cB := by
        conv_lhs => rw [e1]
        conv_rhs => rw [e2]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (toReal S⁻¹), toReal_inv_mul hS.2.2.1, Matrix.one_mul,
          ← Matrix.mul_assoc (toReal S₁⁻¹), toReal_inv_mul h₁.2.2.1, Matrix.one_mul]
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, e3, ← mulVec_mulVec, hy, mulVec_smul]
    obtain ⟨a, ha⟩ := eq_smul_of_eigvec hsimple hy hy0 heig
    have hinv : ∀ v, toReal S₁ *ᵥ (toReal S⁻¹ *ᵥ (toReal S *ᵥ (toReal S₁⁻¹ *ᵥ v))) = v := by
      intro v
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (toReal S₁) (toReal S⁻¹) (toReal S),
        toReal_inv_mul hS.2.2.1, Matrix.mul_one, toReal_mul_inv h₁.2.2.1, one_mulVec]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      apply hy0
      rw [← hinv y, ha, mulVec_zero, mulVec_zero]
    have hT : (fun i => ∑ k, ((S *ᵥ Γ0 k) i : ℝ) * vE k) = a • y := by
      rw [colSum_eq, mulVec_mulVec]
      simp only [vE]
      rw [mulVec_mulVec, Matrix.mul_assoc (toReal S) (toReal (colMat Γ0)), hP0r, Matrix.mul_one, ha]
    have hrow : ∑ k, (q k : ℝ) * vE k = a * y j := by
      have := congrFun hT j; simpa [q] using this
    have hh : ∑ k, hgt k * vE k = a * (d ⬝ᵥ y) := by
      have e1 : ∀ k, hgt k = ∑ i, d i * ((S *ᵥ Γ0 k) i : ℝ) := fun k => by
        simp only [hgt]; rw [ev_cand hS, dotProduct]; rfl
      simp only [e1, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e2 : ∀ i, ∑ k, d i * ((S *ᵥ Γ0 k) i : ℝ) * vE k = d i * (a * y i) := fun i => by
        have := congrFun hT i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        rw [← this, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl fun i _ => e2 i, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hyj : 0 < y j := sd.yp_pos j
    have hdy : d ⬝ᵥ y = gz (j, q) := by
      simp only [gz]
      rw [hh, hrow]
      field_simp
    exact ⟨(j, q), ⟨Set.mem_univ _, hq⟩, by simp only; rw [← hdy, ← hG S hS]⟩
  -- each value of `d` allows finitely many `S`
  refine ((hDset.biUnion fun d₀ _ => fambox_finite fun k i => hgt k / d₀ i).image
    fun F => colMat F * (colMat Γ0)⁻¹).subset ?_
  intro S ⟨hS, hok⟩
  refine ⟨fun k => S *ᵥ Γ0 k, Set.mem_biUnion (hdD S hS hok) fun k i => ⟨hok k i, ?_⟩, ?_⟩
  · rw [le_div_iff₀ (hS.2.2.2.2 i), mul_comm]
    exact cand_coord_le hS (hok k) i
  · simp only
    rw [colMat_mulVec_fam, Matrix.mul_assoc, mul_nonsing_inv _ hP0, Matrix.mul_one]

/-- **C4: finitely many candidates are compatible with the start family.** -/
theorem cand0_finite (hU : IsUnitri U) (he : EigenOK U lp lm vp vm) (hchk : EigenCheck U lp lm vp vm)
    (hs : 0 < s) (hψ : ψ = beaconOfR U s vp vm) :
    {p : Mat n × Mat n | IsCand U ψ p.1 p.2 ∧ CandOK p.2 (initFamily ψ)}.Finite := by
  refine ((matbox_finite (n + trace (coxU U))).biUnion fun N _ =>
    (Set.finite_singleton N).prod (candS_finite hU he hchk hs hψ N)).subset ?_
  rintro ⟨N, S⟩ ⟨hc, hok⟩
  refine Set.mem_biUnion (x := N) (fun i j => ⟨hc.1 i j, cand_N_le hU hc i j⟩) ?_
  exact ⟨rfl, hc, hok⟩

end Fin

end QuiverMutation.UserImpl
