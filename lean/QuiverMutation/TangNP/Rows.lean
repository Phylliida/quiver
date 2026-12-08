import QuiverMutation.TangNP.Cube

/-!
# Data rows in the control and output cubes (Tang §9)

Tang (hexagon:2611.00163), §9, "The exact cover condition". A data row at the first principal base is
given by row data `ρ = (U, c, d)`: entry `-U_i` towards the control `u_i`, `c` towards each clone,
`d` towards `q` (so Tang's `U_i = -b_{r u_i}` and `T = b_{rp} + b_{rq} = 2c + d` before copying `p`).

* `MA h K S ρ δ`: the full matrix at the control subset `S` of the first cube; `gmutate_MA`.
* `MAO h S T ρ δ`: the full matrix of the output cube; `gmutate_MAO`, `MAO_empty`.
* `Psi h S`: the effect of a traversal on row data; `MAO_univ`: crossing the output cube lands in the
  second control cube, which is the negated first cube with row data `Psi h S ρ`.
* `ell h R ρ = 2c + d - 2hΣ_{i∈R} U_i` (Tang's `ℓ_R = T - aΣ_{i∈R}U_i`); `ell_Psi`: Tang's formula
  `ℓ'_R = ℓ_R + (a²(K - |R∩S|) - 2)ℓ_S`, with the sign of the second cube.
-/

namespace TangNP

open QuiverMutation Matrix Tang

variable {m : ℕ}

/-- Row data of a data vertex at a base. -/
structure RD (m : ℕ) where
  U : Fin m → ℤ
  c : ℤ
  d : ℤ

/-- The clone entry after mutating the controls `S`. -/
def cS (h : ℤ) (S : Finset (Fin m)) (ρ : RD m) : ℤ := ρ.c - h * ∑ i ∈ S, pos (ρ.U i)

/-- The `q` entry after mutating the controls `S`. -/
def QS (h : ℤ) (S : Finset (Fin m)) (ρ : RD m) : ℤ := ρ.d + 2 * h * ∑ i ∈ S, pos (-ρ.U i)

/-- The output entries after mutating the controls `S`. -/
def zA (h : ℤ) (S : Finset (Fin m)) (ρ : RD m) : Option (Fin 4) → ℤ
  | some _ => cS h S ρ
  | none => QS h S ρ

/-- The principal part of a data row after mutating the controls `S`. -/
def rowA (h : ℤ) (S : Finset (Fin m)) (ρ : RD m) : V m → ℤ
  | Sum.inl i => ρ.U i * sg S i
  | Sum.inr o => zA h S ρ o

/-- The principal part of a data row in the output cube. -/
def rowAO (h : ℤ) (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) (ρ : RD m) : V m → ℤ
  | Sum.inl i => ρ.U i * sg S i + ∑ o ∈ T, corr (zA h S ρ o) (-(oe h o * sg S i))
  | Sum.inr o => zA h S ρ o * tg T o

variable {D : Type*} [DecidableEq D]

/-- Old (non-triangle) vertices: principal vertices and data vertices. -/
abbrev Old (m : ℕ) (D : Type*) := V m ⊕ D

/-- The full matrix of the first control cube at `S`. -/
def MA (h : ℤ) (K : ℕ) (S : Finset (Fin m)) (ρ : D → RD m) (δ : Matrix D D ℤ) :
    Matrix (Old m D) (Old m D) ℤ := fun x y =>
  match x, y with
  | Sum.inl x, Sum.inl y => PA h K S x y
  | Sum.inr r, Sum.inl y => rowA h S (ρ r) y
  | Sum.inl x, Sum.inr r => -rowA h S (ρ r) x
  | Sum.inr r, Sum.inr r' => δ r r'

/-- The full matrix of the output cube at `S` after the outputs `T`. -/
def MAO (h : ℤ) (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) (ρ : D → RD m)
    (δ : Matrix D D ℤ) : Matrix (Old m D) (Old m D) ℤ := fun x y =>
  match x, y with
  | Sum.inl x, Sum.inl y => PAout h S T x y
  | Sum.inr r, Sum.inl y => rowAO h S T (ρ r) y
  | Sum.inl x, Sum.inr r => -rowAO h S T (ρ r) x
  | Sum.inr r, Sum.inr r' => δ r r'

/-! ### Helpers -/

lemma corr_nonneg_right (x : ℤ) {p : ℤ} (hp : 0 ≤ p) : corr x p = pos x * p := by
  simp [corr, pos_of_nonneg hp, pos_of_nonpos (neg_nonpos.2 hp)]

lemma corr_nonpos_right (x : ℤ) {p : ℤ} (hp : 0 ≤ p) : corr x (-p) = -(pos (-x) * p) := by
  simp [corr, pos_of_nonneg hp, pos_of_nonpos (neg_nonpos.2 hp)]

section Skew

variable {ι : Type*} [DecidableEq ι]

/-- The skew partner of an entry after mutation, from skewness at the three relevant entries. -/
lemma gmutate_skew_entry {M : Matrix ι ι ℤ} {k a b : ι} (ha : a ≠ k) (hb : b ≠ k)
    (hab : M a b = -M b a) (hak : M a k = -M k a) (hkb : M k b = -M b k) :
    gmutate k M a b = -gmutate k M b a := by
  rw [gmutate_apply_of_ne ha hb, gmutate_apply_of_ne hb ha, hab, hak, hkb, corr_neg_neg,
    corr_comm (M k a)]
  ring

end Skew

lemma prin_gmutate {M : Matrix (Old m D) (Old m D) ℤ} (k : V m) (x y : V m) :
    gmutate (Sum.inl k) M (Sum.inl x) (Sum.inl y) =
      gmutate k (M.submatrix Sum.inl Sum.inl) x y := by
  have := gmutate_submatrix (Function.Embedding.inl : V m ↪ Old m D) M k
  exact congrFun (congrFun this x) y

/-! ### Control mutations in the first cube -/

/-- The data-data correction of a control mutation. -/
def D1 (h : ℤ) (S : Finset (Fin m)) (ρ : D → RD m) (k : Fin m) : Matrix D D ℤ := fun r r' =>
  corr (rowA h S (ρ r) (Sum.inl k)) (-(rowA h S (ρ r') (Sum.inl k)))

lemma rowA_tog {h : ℤ} (hh : 0 ≤ h) (S : Finset (Fin m)) (ρ : RD m) (k : Fin m) (y : V m)
    (hy : y ≠ Sum.inl k) (K : ℕ) :
    rowA h S ρ y + corr (rowA h S ρ (Sum.inl k)) (PA h K S (Sum.inl k) y) = rowA h (tog S k) ρ y := by
  have h2 : (0 : ℤ) ≤ 2 * h := by linarith
  rcases y with i | o
  · have hi : i ≠ k := fun e => hy (by rw [e])
    simp [rowA, PA, sg_tog_ne hi]
  · rcases o with _ | j
    · simp only [rowA, zA, PA, oe, QS, sum_tog]
      by_cases hk : k ∈ S
      · simp only [sg, hk, if_true, mul_one, neg_mul]
        rw [corr_nonpos_right _ h2]; ring
      · simp only [sg, hk, if_false, mul_neg, mul_one, neg_mul, neg_neg]
        rw [corr_nonneg_right _ h2]; ring
    · simp only [rowA, zA, PA, oe, cS, sum_tog]
      by_cases hk : k ∈ S
      · simp only [sg, hk, if_true, mul_one]
        rw [corr_nonneg_right _ hh]; ring
      · simp only [sg, hk, if_false, mul_neg, mul_one]
        rw [corr_nonpos_right _ hh, neg_neg]; ring

/-- **Mutating a control** in the first cube toggles it in `S` (Tang: "mutating a control toggles its
membership in the subset"). -/
theorem gmutate_MA {h : ℤ} (hh : 0 ≤ h) (K : ℕ) (S : Finset (Fin m)) (ρ : D → RD m)
    (δ : Matrix D D ℤ) (k : Fin m) :
    gmutate (Sum.inl (Sum.inl k)) (MA h K S ρ δ) = MA h K (tog S k) ρ (δ + D1 h S ρ k) := by
  have hrow : ∀ (r : D) (y : V m), gmutate (Sum.inl (Sum.inl k)) (MA h K S ρ δ) (Sum.inr r) (Sum.inl y)
      = rowA h (tog S k) (ρ r) y := by
    intro r y
    by_cases hy : y = Sum.inl k
    · subst hy
      rw [gmutate_apply_right]
      simp [MA, rowA, sg_tog_self]
    · rw [gmutate_apply_of_ne (by simp) (by simpa using hy)]
      exact rowA_tog hh S (ρ r) k y hy K
  ext a b
  rcases a with x | r <;> rcases b with y | r'
  · rw [prin_gmutate]
    exact congrFun (congrFun (gmutate_PA hh K S k) x) y
  · by_cases hx : x = Sum.inl k
    · subst hx
      rw [gmutate_apply_left]
      simp [MA, rowA, sg_tog_self]
    · rw [gmutate_skew_entry (by simpa using hx) (by simp) rfl ?_ rfl, hrow]
      · rfl
      · exact PA_skew h K S _ _
  · exact hrow r y
  · rw [gmutate_apply_of_ne (by simp) (by simp)]
    rfl

/-! ### Output mutations in the output cube -/

/-- The data-data correction of an output mutation. -/
def D2 (h : ℤ) (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) (ρ : D → RD m)
    (o : Option (Fin 4)) : Matrix D D ℤ := fun r r' =>
  corr (rowAO h S T (ρ r) (Sum.inr o)) (-(rowAO h S T (ρ r') (Sum.inr o)))

/-- **Mutating an output** in the output cube toggles it in `T`. -/
theorem gmutate_MAO (h : ℤ) (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) (ρ : D → RD m)
    (δ : Matrix D D ℤ) (o : Option (Fin 4)) (hh : 0 ≤ h) :
    gmutate (Sum.inl (Sum.inr o)) (MAO h S T ρ δ) = MAO h S (tog T o) ρ (δ + D2 h S T ρ o) := by
  have hrow : ∀ (r : D) (y : V m), gmutate (Sum.inl (Sum.inr o)) (MAO h S T ρ δ) (Sum.inr r) (Sum.inl y)
      = rowAO h S (tog T o) (ρ r) y := by
    intro r y
    by_cases hy : y = Sum.inr o
    · subst hy
      rw [gmutate_apply_right]
      simp [MAO, rowAO, tg_tog_self]
    · rw [gmutate_apply_of_ne (by simp) (by simpa using hy)]
      rcases y with i | o'
      · simp only [MAO, rowAO, PAout, sum_tog]
        rcases tg_eq T o with ht | ht
        · have hoT : o ∉ T := by intro hm; simp [tg, hm] at ht
          rw [ht, if_neg hoT]; simp only [mul_one]; ring
        · have hoT : o ∈ T := by by_contra hm; simp [tg, hm] at ht
          rw [ht, if_pos hoT]
          have : corr (zA h S (ρ r) o * -1) (-(oe h o * sg S i * -1)) =
              -corr (zA h S (ρ r) o) (-(oe h o * sg S i)) := by
            rw [← corr_neg_neg]; congr 1 <;> ring
          rw [this]; ring
      · have ho' : o' ≠ o := fun e => hy (by rw [e])
        simp [MAO, rowAO, PAout, tg_tog_ne ho']
  ext a b
  rcases a with x | r <;> rcases b with y | r'
  · rw [prin_gmutate]
    exact congrFun (congrFun (gmutate_PAout hh S T o) x) y
  · by_cases hx : x = Sum.inr o
    · subst hx
      rw [gmutate_apply_left]
      simp [MAO, rowAO, tg_tog_self]
    · rw [gmutate_skew_entry (by simpa using hx) (by simp) rfl ?_ rfl, hrow]
      · rfl
      · exact PAout_skew h S T _ _
  · exact hrow r y
  · rw [gmutate_apply_of_ne (by simp) (by simp)]
    rfl

/-- At `|S| = K` the output cube starts at the control-cube state. -/
theorem MAO_empty (h : ℤ) {K : ℕ} {S : Finset (Fin m)} (hS : S.card = K) (ρ : D → RD m)
    (δ : Matrix D D ℤ) : MAO h S ∅ ρ δ = MA h K S ρ δ := by
  ext a b
  rcases a with x | r <;> rcases b with y | r'
  · exact congrFun (congrFun (PAout_empty h hS) x) y
  · rcases x with i | o <;> simp [MAO, MA, rowAO, rowA, tg]
  · rcases y with i | o <;> simp [MAO, MA, rowAO, rowA, tg]
  · rfl

/-! ### The traversal map `Ψ` -/

/-- Tang's `U'_i = U_i + aℓ_S 1_{i∈S} - ag` (with `P = 2c_S`, `Q = Q_S`, `g = [P]₊ - [-Q]₊`). -/
def Up (h : ℤ) (S : Finset (Fin m)) (ρ : RD m) (i : Fin m) : ℤ :=
  ρ.U i + 2 * h * (2 * cS h S ρ + QS h S ρ) * chi S i - 2 * h * (pos (2 * cS h S ρ) - pos (-QS h S ρ))

/-- The row data after one traversal of the output cube, read at the second control cube as the
negated first cube. -/
def Psi (h : ℤ) (S : Finset (Fin m)) (ρ : RD m) : RD m :=
  ⟨fun i => -Up h S ρ i, cS h S ρ + h * ∑ i ∈ S, pos (-Up h S ρ i),
    QS h S ρ - 2 * h * ∑ i ∈ S, pos (Up h S ρ i)⟩

lemma sum_univ_out (f : Option (Fin 4) → ℤ) :
    ∑ o, f o = f none + f (some 0) + f (some 1) + f (some 2) + f (some 3) := by
  rw [Fintype.sum_option, Fin.sum_univ_four]; ring

/-- **Crossing the output cube** (all five outputs mutated at `|S| = K`) gives the second control
cube, i.e. the negated first cube with row data `Psi`. -/
theorem MAO_univ {h : ℤ} (hh : 0 ≤ h) {K : ℕ} {S : Finset (Fin m)} (hS : S.card = K)
    (ρ : D → RD m) (δ : Matrix D D ℤ) :
    MAO h S Finset.univ ρ δ = -MA h K S (fun r => Psi h S (ρ r)) (-δ) := by
  have h2 : (0 : ℤ) ≤ 2 * h := by linarith
  have hrow : ∀ (ρ₀ : RD m) (y : V m), rowAO h S Finset.univ ρ₀ y = -rowA h S (Psi h S ρ₀) y := by
    intro ρ₀ y
    rcases y with i | o
    · simp only [rowAO, rowA, Psi, sum_univ_out, zA, oe]
      have e1 := pos_sub_pos_neg (cS h S ρ₀)
      have e2 := pos_sub_pos_neg (QS h S ρ₀)
      have e3 : pos (2 * cS h S ρ₀) = 2 * pos (cS h S ρ₀) := pos_mul_of_nonneg (by norm_num) _
      by_cases hi : i ∈ S
      · simp only [sg, hi, if_true, mul_one, Up, chi, neg_mul, neg_neg]
        rw [corr_nonpos_right _ hh, corr_nonneg_right _ h2]
        rw [e3]; linear_combination (4 * h) * e1 + (2 * h) * e2
      · simp only [sg, hi, if_false, mul_neg, mul_one, Up, chi, neg_mul, neg_neg, mul_zero,
          add_zero]
        rw [corr_nonneg_right _ hh, corr_nonpos_right _ h2]
        rw [e3]; ring
    · rcases o with _ | j
      · simp [rowAO, rowA, Psi, zA, QS, tg]
      · simp [rowAO, rowA, Psi, zA, cS, tg]
  ext a b
  rcases a with x | r <;> rcases b with y | r'
  · exact congrFun (congrFun (PAout_univ h hS) x) y
  · simp [MAO, MA, hrow]
  · simp [MAO, MA, hrow]
  · simp [MAO, MA]

/-! ### Tang's defect formula -/

/-- Tang's `ℓ_R = T - aΣ_{i∈R} U_i` with `T = 2c + d`, `a = 2h`. -/
def ell (h : ℤ) (R : Finset (Fin m)) (ρ : RD m) : ℤ := 2 * ρ.c + ρ.d - 2 * h * ∑ i ∈ R, ρ.U i

lemma ell_eq_cS_QS (h : ℤ) (S : Finset (Fin m)) (ρ : RD m) :
    2 * cS h S ρ + QS h S ρ = ell h S ρ := by
  simp only [cS, QS, ell]
  have : ∑ i ∈ S, ρ.U i = ∑ i ∈ S, pos (ρ.U i) - ∑ i ∈ S, pos (-ρ.U i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (pos_sub_pos_neg _).symm
  rw [this]; ring

lemma sum_chi (R S : Finset (Fin m)) : ∑ i ∈ R, chi S i = ((R ∩ S).card : ℤ) := by
  simp only [chi]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- **Tang's defect formula** (§9): after a traversal at `S` (`|S| = |R| = K`),
`ℓ'_R = ℓ_R + (a²(K - |R∩S|) - 2) ℓ_S`, where the second cube is read as the negated first one
(hence the global sign). -/
theorem ell_Psi (h : ℤ) {K : ℕ} {R S : Finset (Fin m)} (hR : R.card = K) (hS : S.card = K)
    (ρ : RD m) :
    ell h R (Psi h S ρ) =
      -(ell h R ρ + (4 * h ^ 2 * ((K : ℤ) - (R ∩ S).card) - 2) * ell h S ρ) := by
  set L := 2 * cS h S ρ + QS h S ρ with hL
  set g := pos (2 * cS h S ρ) - pos (-QS h S ρ) with hg
  have hUp : ∀ T : Finset (Fin m), ∑ i ∈ T, Up h S ρ i =
      ∑ i ∈ T, ρ.U i + 2 * h * L * ((T ∩ S).card : ℤ) - 2 * h * g * T.card := by
    intro T
    simp only [Up, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_chi,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hpos : ∑ i ∈ S, pos (-Up h S ρ i) - ∑ i ∈ S, pos (Up h S ρ i) = -∑ i ∈ S, Up h S ρ i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := pos_sub_pos_neg (Up h S ρ i); linarith
  have hLe : L = ell h S ρ := ell_eq_cS_QS h S ρ
  have hSS : S ∩ S = S := Finset.inter_self S
  have key : ell h R (Psi h S ρ) =
      L - 2 * h * ∑ i ∈ S, Up h S ρ i + 2 * h * ∑ i ∈ R, Up h S ρ i := by
    simp only [ell, Psi, Finset.sum_neg_distrib]
    linear_combination 2 * h * hpos
  rw [key, hUp S, hUp R, hSS, hS, hR, hLe]
  simp only [ell]
  ring

end TangNP
