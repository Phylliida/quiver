import QuiverMutation.ST.Prelim

/-!
# The chain lemma and "no local minimum" (descent.md §3.3)

Root combinatorics for the descent lemma (M12a). With `S = cartan B0`:

* `no_nonneg_chain` (descent.md Lemma 3): for `h ≥ 3` there is no sequence `y : ℤ → ℤⁿ` with
  `y (m+1) + y (m-1) = h y m`, `y 0`, `y 1` real roots with `(y 0, y 1) = h`, and all `y m ≥ 0`.
* `no_local_min` (descent.md Lemma 4): for real roots `x, v ≥ 0`, `x ≠ v`, `(x, v) = h ≥ 1`, it is
  impossible that both `x ≤ v` and `x ≤ h x - v`.

This file imports only `ST/Prelim`. Its helpers live in the namespace `QuiverMutation.ST.Chain`, so
they cannot clash with names declared in later `ST/` files.
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ} {B0 : Mat n}

namespace Chain

/-- A nonnegative real root supported on `{i}` is `e_i`. -/
lemma eq_simple_of_support {S : Mat n} (hS : IsCartanLike S) {v : Vec n} {i : Fin n}
    (hr : IsRealRoot S v) (hv : Nonneg v) (hz : ∀ j, j ≠ i → v j = 0) : v = simple i := by
  have hvi : v = v i • simple i := by
    ext j; by_cases hj : j = i
    · subst hj; simp [simple]
    · simp [simple, hj, hz j hj]
  have h2 := hr.bil_self hS
  rw [hvi] at h2
  simp only [bil, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
  have h22 := bil_simple_simple hS i
  unfold bil at h22
  rw [h22] at h2
  have h1 : v i = 1 := by nlinarith [hv i]
  rw [hvi, h1, one_smul]

/-- One step of the chain: if `a, b` are real roots with `(a, b) = h` and `c + a = h b`, then `c` is
a real root (`c = -s_b a`) and `(b, c) = h`. -/
lemma step {S : Mat n} (hS : IsCartanLike S) {a b c : Vec n} {h : ℤ}
    (ha : IsRealRoot S a) (hb : IsRealRoot S b) (hab : bil S a b = h) (hc : c + a = h • b) :
    IsRealRoot S c ∧ bil S b c = h := by
  have hc' : c = h • b - a := eq_sub_of_add_eq hc
  have hrefl : reflMat S b *ᵥ a = -c := by
    rw [reflMat_mulVec, bil_comm hS b a, hab, hc', neg_sub]
  refine ⟨?_, ?_⟩
  · have := (IsRealRoot.reflMat_isW hS hb).isRealRoot ha
    rw [hrefl] at this
    simpa using this.neg hS
  · have hb2 := hb.bil_self hS
    have hba : bil S b a = h := by rw [bil_comm hS, hab]
    simp only [bil] at hb2 hba ⊢
    rw [hc', mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, hb2, hba, smul_eq_mul]
    ring

/-- descent.md Lemma 3 (a): every term of the chain is a real root, and consecutive terms pair
to `h`. -/
lemma roots {S : Mat n} (hS : IsCartanLike S) {h : ℤ} {y : ℤ → Vec n}
    (hrec : ∀ m, y (m + 1) + y (m - 1) = h • y m)
    (h0 : IsRealRoot S (y 0)) (h1 : IsRealRoot S (y 1)) (hp : bil S (y 0) (y 1) = h) :
    ∀ m, IsRealRoot S (y m) ∧ IsRealRoot S (y (m + 1)) ∧ bil S (y m) (y (m + 1)) = h := by
  have up : ∀ m, (IsRealRoot S (y m) ∧ IsRealRoot S (y (m + 1)) ∧ bil S (y m) (y (m + 1)) = h) →
      IsRealRoot S (y (m + 1)) ∧ IsRealRoot S (y (m + 1 + 1)) ∧
        bil S (y (m + 1)) (y (m + 1 + 1)) = h := by
    rintro m ⟨ha, hb, hab⟩
    have hc := hrec (m + 1)
    rw [add_sub_cancel_right] at hc
    obtain ⟨hc1, hc2⟩ := step hS ha hb hab hc
    exact ⟨hb, hc1, hc2⟩
  have down : ∀ m, (IsRealRoot S (y m) ∧ IsRealRoot S (y (m + 1)) ∧ bil S (y m) (y (m + 1)) = h) →
      IsRealRoot S (y (m - 1)) ∧ IsRealRoot S (y (m - 1 + 1)) ∧
        bil S (y (m - 1)) (y (m - 1 + 1)) = h := by
    rintro m ⟨ha, hb, hab⟩
    rw [sub_add_cancel]
    have hc := hrec m
    rw [add_comm] at hc
    obtain ⟨hc1, hc2⟩ := step hS hb ha (by rw [bil_comm hS, hab]) hc
    exact ⟨hc1, ha, by rw [bil_comm hS, hc2]⟩
  intro m
  induction m using Int.induction_on with
  | zero => exact ⟨h0, by simpa using h1, by simpa using hp⟩
  | succ k ih => exact up _ ih
  | pred k ih => exact down _ ih

/-- descent.md Lemma 3 (b): no term of a nonnegative chain with `h ≥ 3` is a simple root. -/
lemma ne_simple {S : Mat n} (hS : IsCartanLike S) {h : ℤ} (hh : 3 ≤ h) {y : ℤ → Vec n}
    (hrec : ∀ m, y (m + 1) + y (m - 1) = h • y m)
    (hall : ∀ m, IsRealRoot S (y m) ∧ IsRealRoot S (y (m + 1)) ∧ bil S (y m) (y (m + 1)) = h)
    (hpos : ∀ m, Nonneg (y m)) (m : ℤ) (i : Fin n) : y m ≠ simple i := by
  intro hm
  have hz : ∀ j, j ≠ i → y (m + 1) j = 0 := by
    intro j hj
    have := congrFun (hrec m) j
    rw [hm] at this
    simp only [Pi.add_apply, Pi.smul_apply, simple, Pi.single_apply, if_neg hj, smul_eq_mul,
      mul_zero] at this
    linarith [hpos (m + 1) j, hpos (m - 1) j]
  have h1 : y (m + 1) = simple i := eq_simple_of_support hS (hall m).2.1 (hpos _) hz
  have := (hall m).2.2
  rw [hm, h1, bil_simple_simple hS] at this
  omega

/-- The coordinate sum of `s_i v`. -/
lemma sum_reflSimple (S : Mat n) (i : Fin n) (v : Vec n) :
    ∑ j, (reflMat S (simple i) *ᵥ v) j = (∑ j, v j) - bil S (simple i) v := by
  have hz : ∀ j, (reflMat S (simple i) *ᵥ v) j = v j - bil S (simple i) v * simple i j := by
    intro j; rw [reflMat_mulVec]; simp
  simp only [hz, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [simple]

/-- `(v, v) = Σ_i v_i (e_i, v)`. -/
lemma bil_self_eq_sum (S : Mat n) (v : Vec n) :
    bil S v v = ∑ i, v i * bil S (simple i) v := by
  simp only [bil_simple_left]; rfl

end Chain

/-- **Chain lemma** (descent.md §3.3, Lemma 3). For `h ≥ 3` there is no sequence of nonnegative
vectors `y m` with `y (m+1) + y (m-1) = h y m` whose terms `y 0`, `y 1` are real roots with
`(y 0, y 1) = h`. -/
theorem no_nonneg_chain (hskew : IsSkew B0) {h : ℤ} (hh : 3 ≤ h) (y : ℤ → Vec n)
    (hrec : ∀ m, y (m + 1) + y (m - 1) = h • y m)
    (h0 : IsRealRoot (cartan B0) (y 0)) (h1 : IsRealRoot (cartan B0) (y 1))
    (hp : bil (cartan B0) (y 0) (y 1) = h) (hpos : ∀ m, Nonneg (y m)) : False := by
  have hS := isCartanLike_cartan hskew
  suffices key : ∀ N : ℕ, ∀ y : ℤ → Vec n, (∑ i, y 0 i) < N →
      (∀ m, y (m + 1) + y (m - 1) = h • y m) → IsRealRoot (cartan B0) (y 0) →
      IsRealRoot (cartan B0) (y 1) → bil (cartan B0) (y 0) (y 1) = h →
      (∀ m, Nonneg (y m)) → False by
    exact key ((∑ i, y 0 i).toNat + 1) y (by omega) hrec h0 h1 hp hpos
  intro N
  induction N with
  | zero =>
    intro y hN _ _ _ _ hpos
    have : 0 ≤ ∑ i, y 0 i := Finset.sum_nonneg fun i _ => hpos 0 i
    push_cast at hN
    omega
  | succ N ih =>
    intro y hN hrec h0 h1 hp hpos
    have hall := Chain.roots hS hrec h0 h1 hp
    have hns := Chain.ne_simple hS hh hrec hall hpos
    -- some `(e_i, y 0) ≥ 1`, since `2 = (y 0, y 0) = Σ_i (y 0)_i (e_i, y 0)` and `y 0 ≥ 0`
    obtain ⟨i, hi⟩ : ∃ i, 1 ≤ bil (cartan B0) (simple i) (y 0) := by
      by_contra hcon
      simp only [not_exists, not_le] at hcon
      have h2 := h0.bil_self hS
      rw [Chain.bil_self_eq_sum] at h2
      have : ∑ i, y 0 i * bil (cartan B0) (simple i) (y 0) ≤ 0 :=
        Finset.sum_nonpos fun i _ =>
          mul_nonpos_of_nonneg_of_nonpos (hpos 0 i) (by linarith [hcon i])
      omega
    -- apply `s_i` to the whole chain
    refine ih (fun m => reflMat (cartan B0) (simple i) *ᵥ y m) ?_ ?_ (.reflect i h0)
      (.reflect i h1) ?_ ?_
    · have hz : 0 ≤ ∑ j, (reflMat (cartan B0) (simple i) *ᵥ y 0) j :=
        Finset.sum_nonneg fun j _ => reflSimple_nonneg_of_ne hskew (hall 0).1 (hpos 0) (hns 0 i) j
      simp only [Chain.sum_reflSimple] at hz ⊢
      push_cast at hN
      omega
    · intro m
      simp only
      rw [← mulVec_add, hrec m, mulVec_smul]
    · simp only
      rw [bil_reflSimple hS, hp]
    · intro m
      exact reflSimple_nonneg_of_ne hskew (hall m).1 (hpos m) (hns m i)

namespace Chain

/-- The shift `(a, b) ↦ (b, h b - a)` of the recurrence, as a permutation of pairs. -/
def shiftPerm (h : ℤ) : Equiv.Perm (Vec n × Vec n) where
  toFun p := (p.2, h • p.2 - p.1)
  invFun p := (h • p.1 - p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The two-sided solution of `y (m+1) + y (m-1) = h y m` with `y 0 = x`, `y 1 = v`. -/
def twoSided (h : ℤ) (x v : Vec n) (m : ℤ) : Vec n := ((shiftPerm h ^ m) (x, v)).1

lemma twoSided_rec (h : ℤ) (x v : Vec n) (m : ℤ) :
    twoSided h x v (m + 1) + twoSided h x v (m - 1) = h • twoSided h x v m := by
  simp only [twoSided]
  rw [add_comm m 1, zpow_add, zpow_one, sub_eq_add_neg, add_comm m (-1), zpow_add, zpow_neg,
    zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  set P := (shiftPerm h ^ m) (x, v)
  simp [shiftPerm, Equiv.Perm.inv_def]

lemma twoSided_zero (h : ℤ) (x v : Vec n) : twoSided h x v 0 = x := by
  simp [twoSided]

lemma twoSided_one (h : ℤ) (x v : Vec n) : twoSided h x v 1 = v := by
  simp [twoSided, shiftPerm]

lemma twoSided_neg_one (h : ℤ) (x v : Vec n) : twoSided h x v (-1) = h • x - v := by
  simp [twoSided, shiftPerm, Equiv.Perm.inv_def]

/-- Nonnegativity and monotonicity propagate forward along the recurrence when `h ≥ 2`. -/
lemma nonneg_forward {h : ℤ} (hh : 2 ≤ h) {y : ℤ → Vec n}
    (hrec : ∀ m, y (m + 1) + y (m - 1) = h • y m) (h0 : Nonneg (y 0))
    (h01 : ∀ i, y 0 i ≤ y 1 i) : ∀ k : ℕ, Nonneg (y k) ∧ ∀ i, y k i ≤ y (k + 1) i := by
  intro k
  induction k with
  | zero => exact ⟨h0, by simpa using h01⟩
  | succ k ih =>
    obtain ⟨hk, hk1⟩ := ih
    push_cast
    refine ⟨fun i => le_trans (hk i) (hk1 i), fun i => ?_⟩
    have := congrFun (hrec ((k : ℤ) + 1)) i
    rw [add_sub_cancel_right] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have := mul_nonneg (sub_nonneg.2 hh) (le_trans (hk i) (hk1 i))
    nlinarith [hk1 i]

end Chain

/-- **No local minimum** (descent.md §3.3, Lemma 4). For real roots `x, v ≥ 0` with `x ≠ v` and
`(x, v) = h ≥ 1`, it is impossible that both `x ≤ v` and `x ≤ h x - v`. -/
theorem no_local_min (hskew : IsSkew B0) {x v : Vec n} {h : ℤ} (hh : 1 ≤ h)
    (hx : IsRealRoot (cartan B0) x) (hv : IsRealRoot (cartan B0) v)
    (hxn : Nonneg x) (hvn : Nonneg v) (hne : x ≠ v) (hp : bil (cartan B0) x v = h) :
    ¬ ((∀ i, x i ≤ v i) ∧ ∀ i, x i ≤ h * x i - v i) := by
  rintro ⟨hxv, hxh⟩
  have hS := isCartanLike_cartan hskew
  rcases (show h = 1 ∨ h = 2 ∨ 3 ≤ h by omega) with rfl | rfl | h3
  · have h0 : v = 0 := funext fun i => le_antisymm (by rw [Pi.zero_apply]; linarith [hxh i]) (hvn i)
    have := hv.bil_self hS
    simp [h0, bil] at this
  · exact hne (funext fun i => le_antisymm (hxv i) (by linarith [hxh i]))
  · set y := Chain.twoSided h x v with hy
    have hrec : ∀ m, y (m + 1) + y (m - 1) = h • y m := Chain.twoSided_rec h x v
    have hy0 : y 0 = x := Chain.twoSided_zero h x v
    have hy1 : y 1 = v := Chain.twoSided_one h x v
    have hym : y (-1) = h • x - v := Chain.twoSided_neg_one h x v
    have fwd := Chain.nonneg_forward (by omega) hrec (by rw [hy0]; exact hxn)
      (by rw [hy0, hy1]; exact hxv)
    have hrec' : ∀ m, y (-(m + 1)) + y (-(m - 1)) = h • y (-m) := by
      intro m
      rw [show -(m + 1) = -m - 1 by ring, show -(m - 1) = -m + 1 by ring, add_comm]
      exact hrec (-m)
    have bwd := Chain.nonneg_forward (y := fun m => y (-m)) (by omega) hrec'
      (by simp only [neg_zero, hy0]; exact hxn)
      (by
        intro i
        simp only [neg_zero, hy0, hym, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        exact hxh i)
    refine no_nonneg_chain hskew h3 y hrec (by rwa [hy0]) (by rwa [hy1])
      (by rw [hy0, hy1]; exact hp) ?_
    intro m
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · exact (fwd k).1
    · exact (bwd k).1

end QuiverMutation.ST
