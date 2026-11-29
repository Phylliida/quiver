import QuiverMutation.UGCharge

/-!
# Positive definite plays are short (round 10, classification-free)

Let `A` be a symmetric integer matrix with `A i i = 2`, `A i j ≤ 0` for `i ≠ j`, positive definite on integer
vectors. Write `Q x y = xᵀ A y`.

* `two_le_Q`: a nonzero integer vector has `Q x x ≥ 2` (the form is even).
* `sign_coherent`: an integer vector with `Q x x = 2` is nonnegative or nonpositive.
* `Q_pair`: two distinct nonnegative vectors of norm 2 pair in `{-1, 0, 1}`.
-/

namespace QuiverMutation

namespace UGFinite

variable {s : ℕ}

/-- The bilinear form `xᵀ A y`. -/
def Q (A : Matrix (Fin s) (Fin s) ℤ) (x y : Fin s → ℤ) : ℤ := ∑ i, ∑ j, x i * A i j * y j

/-- A symmetric generalized Cartan matrix. -/
structure GCM (A : Matrix (Fin s) (Fin s) ℤ) : Prop where
  diag : ∀ i, A i i = 2
  off : ∀ i j, i ≠ j → A i j ≤ 0
  symm : ∀ i j, A i j = A j i

/-- Positive definite on integer vectors. -/
def PosDefZ (A : Matrix (Fin s) (Fin s) ℤ) : Prop := ∀ x : Fin s → ℤ, x ≠ 0 → 0 < Q A x x

variable {A : Matrix (Fin s) (Fin s) ℤ}

lemma Q_symm (hA : GCM A) (x y : Fin s → ℤ) : Q A x y = Q A y x := by
  unfold Q
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA.symm j i]; ring

lemma Q_add_left (x y z : Fin s → ℤ) : Q A (x + y) z = Q A x z + Q A y z := by
  simp only [Q, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma Q_add_right (x y z : Fin s → ℤ) : Q A x (y + z) = Q A x y + Q A x z := by
  simp only [Q, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma Q_neg_left (x y : Fin s → ℤ) : Q A (-x) y = -Q A x y := by
  simp only [Q, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma Q_neg_right (x y : Fin s → ℤ) : Q A x (-y) = -Q A x y := by
  simp only [Q, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma Q_smul_left (c : ℤ) (x y : Fin s → ℤ) : Q A (c • x) y = c * Q A x y := by
  simp only [Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Q_smul_right (c : ℤ) (x y : Fin s → ℤ) : Q A x (c • y) = c * Q A x y := by
  simp only [Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Q_sub_self (hA : GCM A) (x y : Fin s → ℤ) :
    Q A (x - y) (x - y) = Q A x x - 2 * Q A x y + Q A y y := by
  rw [sub_eq_add_neg, Q_add_left, Q_add_right, Q_add_right, Q_neg_left, Q_neg_left, Q_neg_right,
    Q_neg_right, Q_symm hA y x]
  ring

lemma Q_add_self (hA : GCM A) (x y : Fin s → ℤ) :
    Q A (x + y) (x + y) = Q A x x + 2 * Q A x y + Q A y y := by
  rw [Q_add_left, Q_add_right, Q_add_right, Q_symm hA y x]
  ring

/-- The upper half of `A`, with diagonal `1`: `A = Uh + Uhᵀ`. -/
def Uh (A : Matrix (Fin s) (Fin s) ℤ) (i j : Fin s) : ℤ := if i < j then A i j else if i = j then 1 else 0

lemma A_eq_Uh (hA : GCM A) (i j : Fin s) : A i j = Uh A i j + Uh A j i := by
  unfold Uh
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le, h.ne']
  · simp [hA.diag]
  · simp [h, not_lt.2 h.le, h.ne', hA.symm i j]

/-- The form is even. -/
lemma Q_self_even (hA : GCM A) (x : Fin s → ℤ) :
    Q A x x = 2 * ∑ i, ∑ j, x i * Uh A i j * x j := by
  have h1 : Q A x x = ∑ i, ∑ j, x i * Uh A i j * x j + ∑ i, ∑ j, x i * Uh A j i * x j := by
    unfold Q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [A_eq_Uh hA i j]; ring
  have h2 : ∑ i, ∑ j, x i * Uh A j i * x j = ∑ i, ∑ j, x i * Uh A i j * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2]; ring

lemma two_le_Q (hA : GCM A) (hpd : PosDefZ A) {x : Fin s → ℤ} (hx : x ≠ 0) : 2 ≤ Q A x x := by
  have h := hpd x hx
  rw [Q_self_even hA] at h ⊢
  omega

/-- Vectors with disjoint supports and nonnegative entries pair nonpositively. -/
lemma Q_disjoint_nonpos (hA : GCM A) {u w : Fin s → ℤ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, u i = 0 ∨ w i = 0) : Q A u w ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rcases hd i with h | h <;> simp [h]
  · have := hA.off i j hij
    have h1 := hu i; have h2 := hw j
    have : 0 ≤ u i * w j := mul_nonneg h1 h2
    nlinarith

/-- **Sign coherence.** An integer vector of norm `2` is nonnegative or nonpositive. -/
theorem sign_coherent (hA : GCM A) (hpd : PosDefZ A) {x : Fin s → ℤ} (hx : Q A x x = 2) :
    (∀ i, 0 ≤ x i) ∨ (∀ i, x i ≤ 0) := by
  set u : Fin s → ℤ := fun i => max (x i) 0
  set w : Fin s → ℤ := fun i => max (-x i) 0
  have hxuw : x = u - w := by
    funext i; simp only [u, w, Pi.sub_apply]
    rcases le_total 0 (x i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hu : ∀ i, 0 ≤ u i := fun i => le_max_right _ _
  have hw : ∀ i, 0 ≤ w i := fun i => le_max_right _ _
  have hd : ∀ i, u i = 0 ∨ w i = 0 := by
    intro i; simp only [u, w]
    rcases le_total 0 (x i) with h | h
    · right; exact max_eq_right (by linarith)
    · left; exact max_eq_right h
  by_cases hu0 : u = 0
  · right; intro i
    have : u i = 0 := by rw [hu0]; rfl
    simp only [u] at this
    have := le_max_left (x i) 0; omega
  by_cases hw0 : w = 0
  · left; intro i
    have : w i = 0 := by rw [hw0]; rfl
    simp only [w] at this
    have := le_max_left (-x i) 0; omega
  exfalso
  have h1 := two_le_Q hA hpd hu0
  have h2 := two_le_Q hA hpd hw0
  have h3 := Q_disjoint_nonpos hA hu hw hd
  have := Q_sub_self hA u w
  rw [← hxuw, hx] at this
  linarith

/-- **Pairings.** Distinct nonnegative vectors of norm `2` pair in `{-1, 0, 1}`. -/
theorem Q_pair (hA : GCM A) (hpd : PosDefZ A) {v w : Fin s → ℤ} (hv : ∀ i, 0 ≤ v i)
    (hw : ∀ i, 0 ≤ w i) (hvv : Q A v v = 2) (hww : Q A w w = 2) (hvw : v ≠ w) :
    -1 ≤ Q A v w ∧ Q A v w ≤ 1 := by
  constructor
  · have hne : v + w ≠ 0 := by
      intro h
      have hv0 : v ≠ 0 := by rintro rfl; simp [Q] at hvv
      apply hv0; funext i
      have := congr_fun h i; simp only [Pi.add_apply, Pi.zero_apply] at this
      have := hv i; have := hw i; simp only [Pi.zero_apply]; omega
    have := two_le_Q hA hpd hne
    rw [Q_add_self hA, hvv, hww] at this
    linarith
  · have hne : v - w ≠ 0 := sub_ne_zero.2 hvw
    have := two_le_Q hA hpd hne
    rw [Q_sub_self hA, hvv, hww] at this
    linarith

/-! ### The number of nonnegative norm-2 vectors -/

/-- The set of nonnegative integer vectors of norm `2`. -/
def S (A : Matrix (Fin s) (Fin s) ℤ) : Set (Fin s → ℤ) := {v | (∀ i, 0 ≤ v i) ∧ Q A v v = 2}

/-- Value of a coordinate, with `none ↦ 1`. -/
def val (o : Option (Fin s)) (w : Fin s → ℤ) : ℚ := o.elim 1 fun k => (w k : ℚ)

/-- Coefficient of the linear form `x ↦ Q v x`, with `none ↦ 0`. -/
def coefL (A : Matrix (Fin s) (Fin s) ℤ) (v : Fin s → ℤ) (o : Option (Fin s)) : ℚ :=
  o.elim 0 fun k => ((∑ i, v i * A i k : ℤ) : ℚ)

lemma sum_coefL_val (v w : Fin s → ℤ) :
    ∑ o : Option (Fin s), coefL A v o * val o w = (Q A v w : ℚ) := by
  rw [Fintype.sum_option]
  simp only [coefL, val, Option.elim, zero_mul, zero_add, Q]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

/-- The cubic `F_v(w) = L³ - L`, `L = Q v w`, as a sum over monomials of degree `≤ 3`. -/
lemma cubic_expand (v w : Fin s → ℤ) :
    ∑ μ : Option (Fin s) × Option (Fin s) × Option (Fin s),
      (coefL A v μ.1 * coefL A v μ.2.1 * coefL A v μ.2.2 -
        (if μ.2.1 = none ∧ μ.2.2 = none then coefL A v μ.1 else 0)) *
      (val μ.1 w * val μ.2.1 w * val μ.2.2 w) =
    (Q A v w : ℚ) ^ 3 - (Q A v w : ℚ) := by
  rw [← sum_coefL_val (A := A) v w]
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option]
    simp [val, Option.elim]

/-- **Cardinality bound.** Every finite set of nonnegative norm-2 vectors has at most `(s+1)³` elements. -/
theorem card_le (hA : GCM A) (hpd : PosDefZ A) (T : Finset (Fin s → ℤ)) (hT : ↑T ⊆ S A) :
    T.card ≤ (s + 1) ^ 3 := by
  classical
  let ι := Option (Fin s) × Option (Fin s) × Option (Fin s)
  let Co : Matrix T ι ℚ := fun v μ =>
    (coefL A v.1 μ.1 * coefL A v.1 μ.2.1 * coefL A v.1 μ.2.2 -
      (if μ.2.1 = none ∧ μ.2.2 = none then coefL A v.1 μ.1 else 0)) / 6
  let Mo : Matrix ι T ℚ := fun μ w => val μ.1 w.1 * val μ.2.1 w.1 * val μ.2.2 w.1
  have hprod : Co * Mo = 1 := by
    ext v w
    simp only [Matrix.mul_apply, Co, Mo, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [cubic_expand]
    have hv := hT v.2; have hw := hT w.2
    simp only [S, Set.mem_setOf_eq] at hv hw
    by_cases hvw : v = w
    · subst hvw
      rw [hv.2, Matrix.one_apply_eq]; norm_num
    · rw [Matrix.one_apply_ne hvw]
      have hne : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
      obtain ⟨h1, h2⟩ := Q_pair hA hpd hv.1 hw.1 hv.2 hw.2 hne
      have : Q A v.1 w.1 = -1 ∨ Q A v.1 w.1 = 0 ∨ Q A v.1 w.1 = 1 := by omega
      rcases this with h | h | h <;> rw [h] <;> norm_num
  have hrank : (1 : Matrix T T ℚ).rank ≤ Fintype.card ι := by
    rw [← hprod]
    exact (Matrix.rank_mul_le_left Co Mo).trans (Matrix.rank_le_card_width Co)
  rw [Matrix.rank_one, Fintype.card_coe] at hrank
  simpa [ι, Fintype.card_prod, Fintype.card_option, pow_three, mul_assoc] using hrank

lemma S_finite (hA : GCM A) (hpd : PosDefZ A) : (S A).Finite := by
  by_contra h
  obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq h ((s + 1) ^ 3 + 1)
  have := card_le hA hpd T hT
  omega

/-! ### Each firing lowers the count by one -/

/-- The standard basis vector. -/
def e (i : Fin s) : Fin s → ℤ := Pi.single i 1

/-- The simple reflection `v ↦ v - Q(e_i, v) e_i`. -/
def refl (A : Matrix (Fin s) (Fin s) ℤ) (i : Fin s) (v : Fin s → ℤ) : Fin s → ℤ :=
  v - Q A (e i) v • e i

/-- Evaluation of the position functional. -/
def ev (p v : Fin s → ℤ) : ℤ := ∑ j, p j * v j

lemma Q_e_left (i : Fin s) (v : Fin s → ℤ) : Q A (e i) v = ∑ k, A i k * v k := by
  simp [Q, e, Pi.single_apply]

lemma Q_e_e (hA : GCM A) (i : Fin s) : Q A (e i) (e i) = 2 := by
  rw [Q_e_left]; simp [e, Pi.single_apply, hA.diag]

lemma ev_fire (hA : GCM A) (p v : Fin s → ℤ) (i : Fin s) :
    ev (UGCharge.fire A p i) v = ev p (refl A i v) := by
  have h1 : ev (UGCharge.fire A p i) v = ev p v - p i * ∑ k, A k i * v k := by
    simp only [ev, UGCharge.fire, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ev p (refl A i v) = ev p v - p i * Q A (e i) v := by
    simp only [ev, refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  rw [h1, h2, Q_e_left]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by rw [hA.symm k i]

lemma Q_e_refl (hA : GCM A) (i : Fin s) (v : Fin s → ℤ) : Q A (e i) (refl A i v) = -Q A (e i) v := by
  unfold refl
  rw [sub_eq_add_neg, Q_add_right, Q_neg_right, Q_smul_right, Q_e_e hA]; ring

lemma refl_refl (hA : GCM A) (i : Fin s) (v : Fin s → ℤ) : refl A i (refl A i v) = v := by
  have h := Q_e_refl hA i v
  unfold refl at h ⊢
  rw [h]; funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Q_refl (hA : GCM A) (i : Fin s) (v : Fin s → ℤ) :
    Q A (refl A i v) (refl A i v) = Q A v v := by
  unfold refl
  rw [Q_sub_self hA]
  simp only [Q_smul_left, Q_smul_right]
  rw [Q_symm hA v (e i), Q_e_e hA]; ring

lemma refl_apply_ne (i : Fin s) (v : Fin s → ℤ) {j : Fin s} (hj : j ≠ i) : refl A i v j = v j := by
  simp [refl, e, hj]

lemma refl_e (hA : GCM A) (i : Fin s) : refl A i (e i) = -e i := by
  unfold refl; rw [Q_e_e hA]; funext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply]; ring

lemma e_mem (hA : GCM A) (i : Fin s) : e i ∈ S A :=
  ⟨fun k => by simp only [e, Pi.single_apply]; split_ifs <;> norm_num, Q_e_e hA i⟩

/-- The reflection maps `S \ {e_i}` into itself. -/
lemma refl_mem (hA : GCM A) (hpd : PosDefZ A) {i : Fin s} {v : Fin s → ℤ} (hv : v ∈ S A)
    (hvi : v ≠ e i) : refl A i v ∈ S A ∧ refl A i v ≠ e i := by
  obtain ⟨hv0, hvv⟩ := hv
  have hnorm : Q A (refl A i v) (refl A i v) = 2 := by rw [Q_refl hA, hvv]
  -- some coordinate `j ≠ i` of `v` is positive
  have hj : ∃ j, j ≠ i ∧ 0 < v j := by
    by_contra h
    push Not at h
    have hvk : ∀ k, k ≠ i → v k = 0 := fun k hk => le_antisymm (h k hk) (hv0 k)
    obtain ⟨c, hc⟩ : ∃ c, v i = c := ⟨_, rfl⟩
    have hv_eq : v = c • e i := by
      funext k; by_cases hk : k = i
      · subst hk; simp [e, hc]
      · simp [e, hk, hvk k hk]
    have hQc : Q A (c • e i) (c • e i) = c * c * 2 := by
      rw [Q_smul_left, Q_smul_right, Q_e_e hA]; ring
    rw [← hv_eq, hvv] at hQc
    have hc0 : 0 ≤ c := hc ▸ hv0 i
    have hvi1 : c = 1 := by nlinarith
    exact hvi (by rw [hv_eq, hvi1, one_smul])
  obtain ⟨j, hji, hvj⟩ := hj
  have hpos : 0 < refl A i v j := by rw [refl_apply_ne i v hji]; exact hvj
  have hnn : ∀ k, 0 ≤ refl A i v k := by
    rcases sign_coherent hA hpd hnorm with h | h
    · exact h
    · exact absurd (h j) (not_le.2 hpos)
  refine ⟨⟨hnn, hnorm⟩, fun h => ?_⟩
  have : v = refl A i (e i) := by rw [← h, refl_refl hA]
  rw [refl_e hA] at this
  have := hv0 i
  rw [‹v = -e i›] at this
  simp [e] at this

/-- The number of nonnegative norm-2 vectors on which the position functional is positive. -/
noncomputable def N (hA : GCM A) (hpd : PosDefZ A) (p : Fin s → ℤ) : ℕ :=
  ((S_finite hA hpd).toFinset.filter fun v => 0 < ev p v).card

lemma ev_e (p : Fin s → ℤ) (i : Fin s) : ev p (e i) = p i := by
  simp [ev, e, Pi.single_apply]

/-- **Each positive firing lowers the count by exactly one.** -/
theorem N_fire (hA : GCM A) (hpd : PosDefZ A) (p : Fin s → ℤ) {i : Fin s} (hp : 0 < p i) :
    N hA hpd (UGCharge.fire A p i) + 1 = N hA hpd p := by
  classical
  set F := (S_finite hA hpd).toFinset
  have hEq : F.filter (fun v => 0 < ev (UGCharge.fire A p i) v) =
      ((F.filter fun v => 0 < ev p v).erase (e i)).image (refl A i) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, F, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hv, hpos⟩
      rw [ev_fire hA] at hpos
      have hvi : v ≠ e i := by
        rintro rfl
        rw [refl_e hA] at hpos
        have : ev p (-e i) = -p i := by
          rw [← ev_e p i]; simp [ev, Finset.sum_neg_distrib]
        rw [this] at hpos; linarith
      obtain ⟨hm, hne⟩ := refl_mem hA hpd hv hvi
      exact ⟨refl A i v, ⟨hne, hm, hpos⟩, refl_refl hA i v⟩
    · rintro ⟨u, ⟨hui, hu, hpos⟩, rfl⟩
      obtain ⟨hm, -⟩ := refl_mem hA hpd hu hui
      refine ⟨hm, ?_⟩
      rw [ev_fire hA, refl_refl hA]; exact hpos
  have hinj : Set.InjOn (refl A i) ↑((F.filter fun v => 0 < ev p v).erase (e i)) :=
    fun a _ b _ hab => by rw [← refl_refl hA i a, hab, refl_refl hA]
  have hmem : e i ∈ F.filter (fun v => 0 < ev p v) := by
    simp only [Finset.mem_filter, F, Set.Finite.mem_toFinset]
    exact ⟨e_mem hA i, by rw [ev_e]; exact hp⟩
  have hcard : (F.filter fun v => 0 < ev (UGCharge.fire A p i) v).card + 1 =
      (F.filter fun v => 0 < ev p v).card := by
    rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  exact hcard

lemma N_le (hA : GCM A) (hpd : PosDefZ A) (p : Fin s → ℤ) : N hA hpd p ≤ (s + 1) ^ 3 := by
  unfold N
  refine (Finset.card_filter_le _ _).trans (card_le hA hpd _ ?_)
  intro v hv; simpa using hv

/-- **Positive definite plays are short.** A play on a positive definite symmetric GCM of size `s` that fires
only positive positions has at most `(s+1)³` firings. -/
theorem play_length (hA : GCM A) (hpd : PosDefZ A) {p : ℕ → Fin s → ℤ} {j : ℕ → Fin s} {T : ℕ}
    (hstep : ∀ t < T, p (t + 1) = UGCharge.fire A (p t) (j t))
    (hleg : ∀ t < T, 0 < p t (j t)) : T ≤ (s + 1) ^ 3 := by
  have key : ∀ t ≤ T, N hA hpd (p t) + t = N hA hpd (p 0) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have := N_fire hA hpd (p t) (hleg t (by omega))
      rw [← hstep t (by omega)] at this
      omega
  have h1 := key T le_rfl
  have h2 := N_le hA hpd (p 0)
  calc T ≤ N hA hpd (p T) + T := Nat.le_add_left _ _
    _ = N hA hpd (p 0) := h1
    _ ≤ (s + 1) ^ 3 := h2

end UGFinite

end QuiverMutation
