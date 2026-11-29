import QuiverMutation.UGFinitePlay

/-!
# Affine components: roots and position functionals

Let `A` be a symmetric generalized Cartan matrix (`UGFinite.GCM`) on a finite index type, positive
semidefinite on integer vectors, with a positive integer null vector `δ`, such that every nonzero integer
vector with a zero coordinate has positive norm (`AffData`). This is what a connected positive semidefinite
singular `A` satisfies (`AffData.of_connected` in `Affine/Classes.lean`).

* `sign_coherent_aff`: an integer vector of norm `2` is nonnegative or nonpositive.
* `refl_mem_aff`: the simple reflection `s_i` maps the nonnegative norm-2 vectors other than `e_i` into
  themselves.
* Functionals with values in a linearly ordered additive group `G` (`fireG`, `evG`), with
  `evG_fire : (q ∘ s_i)(z) = q(s_i z)` and the invariance of the level `q(δ)`.
* `Nset`: the nonnegative norm-2 vectors on which a functional is positive; a positive firing removes `e_i`
  and reflects the rest (`Nset_fire`), so the count drops by one (`Nset_fire_ncard`).
-/

namespace QuiverMutation

namespace Affine

open UGFinite

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Affine data** on a symmetric GCM: positive semidefinite, a positive null vector `δ`, and positive
norm on every nonzero vector with a zero coordinate (proper principal submatrices are positive definite). -/
structure AffData (A : Matrix ι ι ℤ) (δ : ι → ℤ) : Prop where
  gcm : GCM A
  psd : ∀ x : ι → ℤ, 0 ≤ Q A x x
  pos : ∀ i, 0 < δ i
  null : ∀ i, ∑ j, A i j * δ j = 0
  proper : ∀ x : ι → ℤ, x ≠ 0 → (∃ i, x i = 0) → 0 < Q A x x

variable {A : Matrix ι ι ℤ} {δ : ι → ℤ}

lemma Q_e_e' (i j : ι) : Q A (e i) (e j) = A i j := by
  rw [Q_e_left]; simp [e, Pi.single_apply]

lemma Q_delta_left (hA : AffData A δ) (x : ι → ℤ) : Q A δ x = 0 := by
  unfold Q
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have : ∑ i, δ i * A i j * x j = (∑ i, A j i * δ i) * x j := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hA.gcm.symm i j]; ring
  rw [this, hA.null j, zero_mul]

lemma Q_delta_right (hA : AffData A δ) (x : ι → ℤ) : Q A x δ = 0 := by
  rw [Q_symm hA.gcm]; exact Q_delta_left hA x

lemma refl_delta (hA : AffData A δ) (i : ι) : UGFinite.refl A i δ = δ := by
  unfold UGFinite.refl
  rw [Q_symm hA.gcm, Q_delta_left hA]; simp

lemma two_le_Q_proper (hA : AffData A δ) {x : ι → ℤ} (hx : x ≠ 0) (hz : ∃ i, x i = 0) :
    2 ≤ Q A x x := by
  have h := hA.proper x hx hz
  obtain ⟨k, hk⟩ := Q_self_even hA.gcm x
  omega

/-- **Sign coherence** on an affine component. -/
theorem sign_coherent_aff (hA : AffData A δ) {x : ι → ℤ} (hx : Q A x x = 2) :
    (∀ i, 0 ≤ x i) ∨ (∀ i, x i ≤ 0) := by
  set u : ι → ℤ := fun i => max (x i) 0
  set w : ι → ℤ := fun i => max (-x i) 0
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
  have hzu : ∃ i, u i = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    exact ⟨i, (hd i).resolve_right hi⟩
  have hzw : ∃ i, w i = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu0 (funext h)
    exact ⟨i, (hd i).resolve_left hi⟩
  have h1 := two_le_Q_proper hA hu0 hzu
  have h2 := two_le_Q_proper hA hw0 hzw
  have h3 := Q_disjoint_nonpos hA.gcm hu hw hd
  have := Q_sub_self hA.gcm u w
  rw [← hxuw, hx] at this
  linarith

/-- The reflection maps `S \ {e_i}` into itself (affine version of `UGFinite.refl_mem`). -/
lemma refl_mem_aff (hA : AffData A δ) {i : ι} {v : ι → ℤ} (hv : v ∈ S A)
    (hvi : v ≠ e i) : UGFinite.refl A i v ∈ S A ∧ UGFinite.refl A i v ≠ e i := by
  have hG := hA.gcm
  obtain ⟨hv0, hvv⟩ := hv
  have hnorm : Q A (UGFinite.refl A i v) (UGFinite.refl A i v) = 2 := by rw [Q_refl hG, hvv]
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
      rw [Q_smul_left, Q_smul_right, Q_e_e hG]; ring
    rw [← hv_eq, hvv] at hQc
    have hc0 : 0 ≤ c := hc ▸ hv0 i
    have hvi1 : c = 1 := by nlinarith
    exact hvi (by rw [hv_eq, hvi1, one_smul])
  obtain ⟨j, hji, hvj⟩ := hj
  have hpos : 0 < UGFinite.refl A i v j := by rw [refl_apply_ne i v hji]; exact hvj
  have hnn : ∀ k, 0 ≤ UGFinite.refl A i v k := by
    rcases sign_coherent_aff hA hnorm with h | h
    · exact h
    · exact absurd (h j) (not_le.2 hpos)
  refine ⟨⟨hnn, hnorm⟩, fun h => ?_⟩
  have : v = UGFinite.refl A i (e i) := by rw [← h, refl_refl hG]
  rw [refl_e hG] at this
  have := hv0 i
  rw [‹v = -e i›] at this
  simp [e] at this

/-- Off-diagonal entries of a positive semidefinite GCM are at least `-2`. -/
lemma neg_two_le (hA : AffData A δ) (i j : ι) : -2 ≤ A i j := by
  have h := hA.psd (e i + e j)
  rw [Q_add_self hA.gcm, Q_e_e hA.gcm, Q_e_e hA.gcm, Q_e_e'] at h
  linarith

/-! ### Functionals with values in an ordered group -/

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- Firing node `i` of a functional: `q j ↦ q j - A j i • q i`. -/
def fireG (A : Matrix ι ι ℤ) (q : ι → G) (i : ι) : ι → G := fun j => q j - A j i • q i

/-- Evaluation of a functional on an integer vector. -/
def evG (q : ι → G) (z : ι → ℤ) : G := ∑ j, z j • q j

lemma evG_add (q : ι → G) (x y : ι → ℤ) : evG q (x + y) = evG q x + evG q y := by
  simp only [evG, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma evG_neg (q : ι → G) (x : ι → ℤ) : evG q (-x) = -evG q x := by
  simp only [evG, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

lemma evG_sub (q : ι → G) (x y : ι → ℤ) : evG q (x - y) = evG q x - evG q y := by
  simp only [evG, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

lemma evG_smul (q : ι → G) (c : ℤ) (x : ι → ℤ) : evG q (c • x) = c • evG q x := by
  simp only [evG, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma evG_e (q : ι → G) (i : ι) : evG q (e i) = q i := by
  simp [evG, e, Pi.single_apply]

lemma evG_fire (hA : GCM A) (q : ι → G) (i : ι) (z : ι → ℤ) :
    evG (fireG A q i) z = evG q (UGFinite.refl A i z) := by
  have h1 : evG (fireG A q i) z = evG q z - (∑ j, z j * A j i) • q i := by
    simp only [evG, fireG, smul_sub, smul_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  have h2 : evG q (UGFinite.refl A i z) = evG q z - Q A (e i) z • q i := by
    unfold UGFinite.refl
    rw [evG_sub, evG_smul, evG_e]
  rw [h1, h2, Q_e_left]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by rw [hA.symm i k]; ring

lemma fireG_apply_self (hA : GCM A) (q : ι → G) (i : ι) : fireG A q i i = -q i := by
  simp only [fireG, hA.diag]
  rw [two_smul]; abel

lemma fireG_fireG (hA : GCM A) (q : ι → G) (i : ι) : fireG A (fireG A q i) i = q := by
  funext j
  simp only [fireG, hA.diag, smul_sub, smul_smul]
  module

/-- The level `q(δ)` is invariant under firing. -/
lemma evG_fire_delta (hA : AffData A δ) (q : ι → G) (i : ι) :
    evG (fireG A q i) δ = evG q δ := by
  rw [evG_fire hA.gcm, refl_delta hA]

lemma evG_nonpos {q : ι → G} (hq : ∀ j, q j ≤ 0) {z : ι → ℤ} (hz : ∀ j, 0 ≤ z j) : evG q z ≤ 0 :=
  Finset.sum_nonpos fun j _ => by
    have := zsmul_nonneg (neg_nonneg.2 (hq j)) (hz j)
    rw [smul_neg] at this
    exact neg_nonneg.1 this

/-! ### The positive set of a functional -/

/-- The nonnegative norm-2 vectors on which `q` is positive. -/
def Nset (A : Matrix ι ι ℤ) (q : ι → G) : Set (ι → ℤ) := {z | z ∈ S A ∧ 0 < evG q z}

lemma e_mem_Nset (hA : GCM A) {q : ι → G} {i : ι} (h : 0 < q i) : e i ∈ Nset A q :=
  ⟨e_mem hA i, by rw [evG_e]; exact h⟩

lemma Nset_eq_empty_iff (hA : GCM A) (q : ι → G) : Nset A q = ∅ ↔ ∀ j, q j ≤ 0 := by
  constructor
  · intro h j
    by_contra hj; push Not at hj
    have := e_mem_Nset hA hj
    rw [h] at this; exact this
  · intro h
    ext z
    simp only [Nset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hz => evG_nonpos h hz.1

/-- **A positive firing removes `e_i` and reflects the rest.** -/
theorem Nset_fire (hA : AffData A δ) {q : ι → G} {i : ι} (hq : 0 < q i) :
    Nset A (fireG A q i) = UGFinite.refl A i '' (Nset A q \ {e i}) := by
  have hG := hA.gcm
  ext v
  simp only [Nset, Set.mem_setOf_eq, Set.mem_image, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, hpos⟩
    rw [evG_fire hG] at hpos
    have hvi : v ≠ e i := by
      rintro rfl
      rw [refl_e hG, evG_neg, evG_e] at hpos
      exact absurd hpos (not_lt.2 (neg_nonpos.2 hq.le))
    obtain ⟨hm, hne⟩ := refl_mem_aff hA hv hvi
    exact ⟨UGFinite.refl A i v, ⟨⟨hm, hpos⟩, hne⟩, refl_refl hG i v⟩
  · rintro ⟨u, ⟨⟨hu, hpos⟩, hui⟩, rfl⟩
    obtain ⟨hm, -⟩ := refl_mem_aff hA hu hui
    refine ⟨hm, ?_⟩
    rw [evG_fire hG, refl_refl hG]; exact hpos

lemma refl_injective (hA : GCM A) (i : ι) : Function.Injective (UGFinite.refl A i) :=
  fun a b hab => by rw [← refl_refl hA i a, hab, refl_refl hA]

lemma Nset_fire_finite_iff (hA : AffData A δ) {q : ι → G} {i : ι} (hq : 0 < q i) :
    (Nset A (fireG A q i)).Finite ↔ (Nset A q).Finite := by
  rw [Nset_fire hA hq]
  constructor
  · intro h
    have h1 : (Nset A q \ {e i}).Finite :=
      Set.Finite.of_finite_image h ((refl_injective hA.gcm i).injOn)
    exact (h1.union (Set.finite_singleton (e i))).subset (by intro z hz; by_cases hzi : z = e i <;> simp_all)
  · intro h
    exact (h.diff).image _

lemma Nset_fire_ncard (hA : AffData A δ) {q : ι → G} {i : ι} (hq : 0 < q i) (hf : (Nset A q).Finite) :
    (Nset A (fireG A q i)).ncard + 1 = (Nset A q).ncard := by
  rw [Nset_fire hA hq, Set.ncard_image_of_injective _ (refl_injective hA.gcm i),
    Set.ncard_diff_singleton_of_mem (e_mem_Nset hA.gcm hq)]
  have : 0 < (Nset A q).ncard := Set.ncard_pos hf |>.2 ⟨_, e_mem_Nset hA.gcm hq⟩
  omega

end Affine

end QuiverMutation
