import QuiverMutation.UnitRad

/-!
# The isotropic invariant holds somewhere at every seed

For `Q₀` acyclic, connected, with positive semidefinite Cartan matrix (finite or affine type), every seed of its
mutation class has a vertex `v` with `RadAt (cGram Q₀ ks) v` (`rad_base`). Ingredients:
* the c-vectors are linearly independent (`cvec_indep`: across a mutation, `Σ x_i c'_i = Σ y_i c_i` with
  `y = 0 ⇒ x = 0`, `cvec_comb_mutate`);
* a nonzero isotropic vector of a connected positive semidefinite Cartan form has full support
  (`isotropic_full_support`: `|u|` is isotropic too, hence in the radical, and the zero set of a radical vector
  with nonnegative entries is closed under adjacency).
So the isotropic vectors of `cGram` correspond to those of `cartan Q₀`, which are proportional; pick `v` in the
support of one of them.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma cartan_symm {Q : Mat n} (hQ : IsSkew Q) (i j : Fin n) : cartan Q i j = cartan Q j i := by
  unfold cartan
  by_cases h : i = j
  · rw [h]
  · rw [if_neg h, if_neg (Ne.symm h), hQ i j, abs_neg]

/-- **Full support.** In a connected positive semidefinite Cartan form, a nonzero isotropic vector has no zero
coordinate. -/
theorem isotropic_full_support {Q : Mat n} (hQ : IsSkew Q) (hconn : IsConnected Q)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan Q) x x) {u : Vec n} (hu : u ≠ 0) (hq : bil (cartan Q) u u = 0)
    (i : Fin n) : u i ≠ 0 := by
  classical
  set a : Vec n := fun j => |u j| with ha
  have hqa : bil (cartan Q) a a ≤ bil (cartan Q) u u := by
    rw [bil_eq_sum, bil_eq_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [a, cartan]
    split_ifs with h
    · rw [h]; nlinarith [abs_mul_abs_self (u j)]
    · have h1 : u i * u j ≤ |u i| * |u j| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (Q i j))]
  have hqa0 : bil (cartan Q) a a = 0 := le_antisymm (hqa.trans hq.le) (hpsd a)
  have hker := isotropic_bil_zero (cartan_symm hQ) hpsd hqa0
  have hclosed : ∀ i j, u i = 0 → Q i j ≠ 0 → u j = 0 := fun i j hi hij => by
    have h0 : ∑ l, a l * cartan Q l i = 0 := by
      rw [← hker (simple i)]; simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
    have hnp : ∀ l ∈ Finset.univ, a l * cartan Q l i ≤ 0 := fun l _ => by
      simp only [a, cartan]
      split_ifs with h
      · rw [h, hi, abs_zero, zero_mul]
      · nlinarith [abs_nonneg (u l), abs_nonneg (Q l i)]
    have hj := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 h0 j (Finset.mem_univ _)
    have hji : j ≠ i := fun h => hij (by rw [h]; have := hQ i i; omega)
    simp only [a, cartan, if_neg hji] at hj
    have hQji : |Q j i| ≠ 0 := by rw [hQ i j, abs_neg]; exact abs_ne_zero.2 hij
    rcases mul_eq_zero.1 hj with h | h
    · exact abs_eq_zero.1 h
    · exact absurd (neg_eq_zero.1 h) hQji
  intro hi
  apply hu; funext j
  have hr := hconn i j
  induction hr with
  | refl => exact hi
  | tail _ hbc ih => exact hclosed _ _ ih hbc

section Seed

variable {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
include hskew hup

/-- Re-expressing a c-vector combination across one mutation. -/
lemma cvec_comb_mutate (ks : List (Fin n)) (k : Fin n) (x : Vec n) :
    ∃ y : Vec n, (∀ i, i ≠ k → y i = x i) ∧ (y = 0 → x = 0) ∧
      ∑ i, x i • (seedOf Q0 (ks ++ [k])).cvec i = ∑ i, y i • (seedOf Q0 ks).cvec i := by
  classical
  set t := seedOf Q0 ks with ht
  have hsc := cvec_signCoherent hskew hup ks k
  set y : Vec n := Function.update x k (∑ i ∈ Finset.univ.erase k, mcoef t k i * x i - x k) with hy
  refine ⟨y, fun i hi => by rw [hy, Function.update_of_ne hi], fun hy0 => funext fun i => ?_, ?_⟩
  · have h2 : ∑ j ∈ Finset.univ.erase k, mcoef t k j * x j = 0 := Finset.sum_eq_zero fun j hj => by
      have := congrFun hy0 j
      rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
      rw [this, Pi.zero_apply, mul_zero]
    by_cases hik : i = k
    · have h1 := congrFun hy0 k
      rw [hy, Function.update_self, h2] at h1
      rw [hik, Pi.zero_apply]; simpa using h1
    · have := congrFun hy0 i; rwa [hy, Function.update_of_ne hik] at this
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [seedOf_append_singleton, cvec_mutate_k']
    have e1 : ∀ i ∈ Finset.univ.erase k, x i • (t.mutate k).cvec i =
        x i • t.cvec i + (mcoef t k i * x i) • t.cvec k := fun i hi => by
      rw [cvec_mutate _ _ hsc (Finset.ne_of_mem_erase hi), smul_add, smul_smul, mul_comm]
    have e2 : ∀ i ∈ Finset.univ.erase k, y i • t.cvec i = x i • t.cvec i := fun i hi => by
      rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.sum_smul, hy,
      Function.update_self, sub_smul, smul_neg]
    abel

/-- **The c-vectors are linearly independent.** -/
theorem cvec_indep (ks : List (Fin n)) (x : Vec n) (h : ∑ i, x i • (seedOf Q0 ks).cvec i = 0) : x = 0 := by
  induction ks using List.reverseRecOn generalizing x with
  | nil =>
    have hc : (seedOf Q0 []).cvec = simple := by
      funext a; ext j; simp [Seed.cvec, simple, Pi.single_apply, one_apply, eq_comm]
    rw [hc] at h
    funext j
    have := congrFun h j
    simpa [simple, Pi.single_apply] using this
  | append_singleton ks k ih =>
    obtain ⟨y, -, hyx, hcomb⟩ := cvec_comb_mutate hskew hup ks k x
    exact hyx (ih y (hcomb ▸ h))

/-- **The base of the invariant.** Every seed of a connected acyclic quiver with positive semidefinite Cartan
matrix has a vertex `v` with `RadAt (cGram Q₀ ks) v`. -/
theorem rad_base (ks : List (Fin n)) (hconn : IsConnected Q0)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan Q0) x x) (hn : 0 < n) : ∃ v, RadAt (cGram Q0 ks) v := by
  classical
  by_cases hex : ∃ x : Vec n, x ≠ 0 ∧ bil (cGram Q0 ks) x x = 0
  · obtain ⟨x0, hx0, hq0⟩ := hex
    obtain ⟨v, hv⟩ : ∃ v, x0 v ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    refine ⟨v, fun x hx hq hxv => ?_⟩
    set c := (seedOf Q0 ks).cvec
    set u := ∑ i, x i • c i with hu_def
    set u0 := ∑ i, x0 i • c i with hu0_def
    have hu : u ≠ 0 := fun h => hx (cvec_indep hskew hup ks x h)
    have hqu : bil (cartan Q0) u u = 0 := by rw [← bil_cGram]; exact hq
    have hqu0 : bil (cartan Q0) u0 u0 = 0 := by rw [← bil_cGram]; exact hq0
    set a : Fin n := ⟨0, hn⟩
    have hRA : RadAt (cartan Q0) a := fun w hw hqw => isotropic_full_support hskew hconn hpsd hw hqw a
    have hz : u0 a • u = u a • u0 := hRA.prop (cartan_symm hskew) hpsd hqu hqu0
    have hlin : ∑ i, (u0 a • x - u a • x0) i • c i = u0 a • u - u a • u0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib, hu_def, hu0_def,
        Finset.smul_sum, smul_smul]
    have hx' := cvec_indep hskew hup ks _ (hlin.trans (sub_eq_zero.2 hz))
    have e := congrFun hx' v
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxv, mul_zero, zero_sub, neg_eq_zero,
      Pi.zero_apply] at e
    exact mul_ne_zero (isotropic_full_support hskew hconn hpsd hu hqu a) hv e
  · push Not at hex
    exact ⟨⟨0, hn⟩, fun x hx hq _ => hex x hx hq⟩

end Seed

end QuiverMutation
