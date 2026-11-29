import QuiverMutation.UnitPSD
import QuiverMutation.SevenCycles

/-!
# The isotropic invariant of the one-vertex extension algorithm

`RadAt S v`: every nonzero isotropic vector of `S` has a nonzero `v`-coordinate. For a positive semidefinite
symmetric `S` this gives:
* positive definiteness off `v` (`RadAt.pos`): a source game inside `V ∖ {v}` never blocks;
* corank at most one: two isotropic vectors are proportional (`RadAt.prop`) and share their support
  (`RadAt.supp`);
* transfer (`RadAt.transfer`): an isotropic vector with `x_p ≠ 0` gives `RadAt S p` (the pivot).

For the c-vector companion `cGram Q₀ ks` the invariant survives every mutation at a vertex `k ≠ v`
(`rad_mutate`, `rad_mutateSeq`): the new c-vector combination `Σ x_i c'_i` is the old combination `Σ y_i c_i`
with `y` differing from `x` only at `k`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The form of `cGram` is the form of the c-vector combinations. -/
lemma bil_cGram (Q0 : Mat n) (ks : List (Fin n)) (x y : Vec n) :
    bil (cGram Q0 ks) x y =
      bil (cartan Q0) (∑ i, x i • (seedOf Q0 ks).cvec i) (∑ j, y j • (seedOf Q0 ks).cvec j) := by
  rw [bil_sum_left]; simp only [bil_sum_right]
  rw [bil_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cGram]; ring

/-- Every nonzero isotropic vector of `S` has a nonzero `v`-coordinate. -/
def RadAt (S : Mat n) (v : Fin n) : Prop := ∀ x : Vec n, x ≠ 0 → bil S x x = 0 → x v ≠ 0

section PSD

variable {S : Mat n} (hsym : ∀ i j, S i j = S j i) (hpsd : ∀ x : Vec n, 0 ≤ bil S x x)
include hsym

lemma bil_symm_of (x y : Vec n) : bil S x y = bil S y x := by
  rw [bil_eq_sum, bil_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym]; ring

include hpsd

/-- An isotropic vector of a positive semidefinite form is in its radical. -/
lemma isotropic_bil_zero {x : Vec n} (hx : bil S x x = 0) (y : Vec n) : bil S x y = 0 := by
  by_contra hb
  have hc : 0 ≤ bil S y y := hpsd y
  have key : ∀ m : ℤ, 0 ≤ 2 * m * bil S x y + bil S y y := fun m => by
    have h := hpsd (m • x + y)
    have e : bil S (m • x + y) (m • x + y) = m * m * bil S x x + 2 * m * bil S x y + bil S y y := by
      simp only [bil_add_left', bil_add_right', bil_smul_left', bil_smul_right']
      rw [bil_symm_of hsym y x]; ring
    rw [e, hx] at h; linarith
  have h := key (-(bil S y y + 1) * bil S x y)
  have hb2 : 1 ≤ bil S x y * bil S x y := by
    rcases lt_or_gt_of_ne hb with h' | h' <;> nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hb2 (show 0 ≤ bil S y y + 1 by linarith)]

variable {v : Fin n}

omit hsym in
/-- Positive definite off `v`. -/
lemma RadAt.pos (h : RadAt S v) {x : Vec n} (hx : x ≠ 0) (hxv : x v = 0) : 0 < bil S x x :=
  lt_of_le_of_ne (hpsd x) fun h0 => h x hx h0.symm hxv

/-- Two isotropic vectors are proportional. -/
lemma RadAt.prop (h : RadAt S v) {x y : Vec n} (hx : bil S x x = 0) (hy : bil S y y = 0) :
    y v • x = x v • y := by
  by_contra hne
  have hz : y v • x - x v • y ≠ 0 := sub_ne_zero.2 hne
  refine h _ hz ?_ ?_
  · have hxy := isotropic_bil_zero hsym hpsd hx y
    have hyx := isotropic_bil_zero hsym hpsd hy x
    rw [show y v • x - x v • y = y v • x + (-x v) • y by rw [neg_smul, sub_eq_add_neg]]
    simp only [bil_add_left', bil_add_right', bil_smul_left', bil_smul_right', hx, hy, hxy, hyx]; ring
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Two nonzero isotropic vectors have the same support. -/
lemma RadAt.supp (h : RadAt S v) {x y : Vec n} (hx0 : x ≠ 0) (hx : bil S x x = 0) (hy : bil S y y = 0)
    {j : Fin n} (hj : y j ≠ 0) : x j ≠ 0 := fun hxj => by
  have e := congrFun (h.prop hsym hpsd hx hy) j
  simp only [Pi.smul_apply, smul_eq_mul, hxj, mul_zero] at e
  exact h x hx0 hx ((mul_eq_zero.1 e.symm).resolve_right hj)

/-- **Transfer.** An isotropic vector with `x_p ≠ 0` moves the invariant from `v` to `p`. -/
lemma RadAt.transfer (h : RadAt S v) {x0 : Vec n} (h0 : bil S x0 x0 = 0) {p : Fin n} (hp : x0 p ≠ 0) :
    RadAt S p := fun x hx hq hxp => by
  have e := congrFun (h.prop hsym hpsd hq h0) p
  simp only [Pi.smul_apply, smul_eq_mul, hxp, mul_zero] at e
  exact h x hx hq ((mul_eq_zero.1 e.symm).resolve_right hp)

end PSD

section Seed

variable {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
include hskew hup

/-- **The invariant survives a mutation away from `v`.** -/
theorem rad_mutate (ks : List (Fin n)) {k v : Fin n} (hkv : k ≠ v) (h : RadAt (cGram Q0 ks) v) :
    RadAt (cGram Q0 (ks ++ [k])) v := by
  classical
  intro x hx hq
  set t := seedOf Q0 ks with ht
  have hsc := cvec_signCoherent hskew hup ks k
  set y : Vec n := Function.update x k (∑ i ∈ Finset.univ.erase k, mcoef t k i * x i - x k) with hy
  have hcomb : ∑ i, x i • (seedOf Q0 (ks ++ [k])).cvec i = ∑ i, y i • t.cvec i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [seedOf_append_singleton, cvec_mutate_k']
    have e1 : ∀ i ∈ Finset.univ.erase k, x i • (t.mutate k).cvec i =
        x i • t.cvec i + (mcoef t k i * x i) • t.cvec k := fun i hi => by
      rw [cvec_mutate _ _ hsc (Finset.ne_of_mem_erase hi), smul_add, smul_smul, mul_comm]
    have e2 : ∀ i ∈ Finset.univ.erase k, y i • t.cvec i = x i • t.cvec i := fun i hi => by
      rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.sum_smul, hy,
      Function.update_self, sub_smul, smul_neg]
    abel
  have hyv : y v = x v := by rw [hy, Function.update_of_ne hkv.symm]
  have hy0 : y ≠ 0 := fun hy0 => hx <| funext fun i => by
    have h2 : ∑ j ∈ Finset.univ.erase k, mcoef t k j * x j = 0 := Finset.sum_eq_zero fun j hj => by
      have := congrFun hy0 j
      rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
      rw [this, Pi.zero_apply, mul_zero]
    by_cases hik : i = k
    · have h1 := congrFun hy0 k
      rw [hy, Function.update_self, h2] at h1
      rw [hik, Pi.zero_apply]; simpa using h1
    · have := congrFun hy0 i; rwa [hy, Function.update_of_ne hik] at this
  have hqy : bil (cGram Q0 ks) y y = 0 := by rw [bil_cGram, ← hcomb, ← bil_cGram]; exact hq
  rw [← hyv]; exact h y hy0 hqy

/-- The invariant survives any mutation sequence avoiding `v`. -/
theorem rad_mutateSeq (ks ls : List (Fin n)) {v : Fin n} (hls : ∀ k ∈ ls, k ≠ v)
    (h : RadAt (cGram Q0 ks) v) : RadAt (cGram Q0 (ks ++ ls)) v := by
  induction ls generalizing ks with
  | nil => simpa using h
  | cons k ls ih =>
    rw [show ks ++ k :: ls = (ks ++ [k]) ++ ls by simp]
    exact ih (ks ++ [k]) (fun j hj => hls j (List.mem_cons_of_mem _ hj))
      (rad_mutate hskew hup ks (hls k List.mem_cons_self) h)

end Seed

end QuiverMutation
