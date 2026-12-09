import QuiverMutation.SkewUG.AffineS
import QuiverMutation.SkewUG.FinitePlayS
import QuiverMutation.Affine.Sort

/-!
# Affine components, symmetrizable form: position functionals (port of `Affine/Roots.lean`)

Setting: a symmetrizable GCM `A` (`SGCM A d`, roots `IsRR A`, reflections `rr A i z = z - (A z)_i e_i`). A
functional `q : ι → G` (values in a linearly ordered additive group) is played with the **transpose** of `A` in
the template's generic firing rule: `fireG Aᵀ q i j = q j - a_ij q i`. This is the convention in which

* `evG_fireS : evG (fireG Aᵀ q i) z = evG q (rr A i z)` (no hypotheses),

so the positive set of `q` consists of nonnegative real roots of `A` (`Spos A`, not norm-`2` vectors: norms do
not characterize real roots in the symmetrizable case, `C4Example.lean`).

* `NsetS A q = {z ∈ Spos A : q(z) > 0}`; `NsetS_fire`: a positive firing removes `e_i` and reflects the rest
  (only `SGCM` is needed, `rr_mem_Spos`); `NsetS_fire_ncard`: the count drops by one.
* `evG_fire_deltaS`: the level `q(δ)` is invariant when `δ` is a null vector (`Σ_j a_ij δ_j = 0`).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d δ : ι → ℤ}
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

lemma evG_e' (q : ι → G) (i : ι) : evG q (UGFinite.e i) = q i := evG_e q i

/-- **Duality of the transposed game with the simple reflections of `A`.** -/
lemma evG_fireS (q : ι → G) (i : ι) (z : ι → ℤ) :
    evG (fireG A.transpose q i) z = evG q (rr A i z) := by
  have h1 : evG (fireG A.transpose q i) z = evG q z - (∑ j, z j * A i j) • q i := by
    simp only [evG, fireG, Matrix.transpose_apply, smul_sub, smul_smul, Finset.sum_sub_distrib,
      Finset.sum_smul]
  have h2 : evG q (rr A i z) = evG q z - (∑ k, A i k * z k) • q i := by
    unfold rr
    rw [evG_sub, evG_smul, evG_e]
  rw [h1, h2]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

lemma fireG_apply_selfS (h : SGCM A d) (q : ι → G) (i : ι) : fireG A.transpose q i i = -q i := by
  simp only [fireG, Matrix.transpose_apply, h.diag]
  rw [two_smul]; abel

lemma fireG_fireGS (h : SGCM A d) (q : ι → G) (i : ι) : fireG A.transpose (fireG A.transpose q i) i = q := by
  funext j
  simp only [fireG, Matrix.transpose_apply, h.diag, smul_sub, smul_smul]
  module

/-- The level `q(δ)` is invariant under firing. -/
lemma evG_fire_deltaS (hnull : ∀ i, ∑ j, A i j * δ j = 0) (q : ι → G) (i : ι) :
    evG (fireG A.transpose q i) δ = evG q δ := by
  rw [evG_fireS, rr_null hnull]

/-! ### The positive set of a functional -/

/-- The nonnegative real roots on which `q` is positive. -/
def NsetS (A : Matrix ι ι ℤ) (q : ι → G) : Set (ι → ℤ) := {z | z ∈ Spos A ∧ 0 < evG q z}

lemma e_mem_NsetS {q : ι → G} {i : ι} (hq : 0 < q i) : UGFinite.e i ∈ NsetS A q :=
  ⟨e_mem_Spos i, by rw [evG_e]; exact hq⟩

lemma NsetS_eq_empty_iff (q : ι → G) : NsetS A q = ∅ ↔ ∀ j, q j ≤ 0 := by
  constructor
  · intro h j
    by_contra hj; push Not at hj
    have := e_mem_NsetS (A := A) hj
    rw [h] at this; exact this
  · intro h
    ext z
    simp only [NsetS, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hz => evG_nonpos h hz.2

lemma rr_injective (h : SGCM A d) (i : ι) : Function.Injective (rr A i) :=
  fun a b hab => by rw [← rr_rr h i a, hab, rr_rr h]

/-- **A positive firing removes `e_i` and reflects the rest.** -/
theorem NsetS_fire (h : SGCM A d) {q : ι → G} {i : ι} (hq : 0 < q i) :
    NsetS A (fireG A.transpose q i) = rr A i '' (NsetS A q \ {UGFinite.e i}) := by
  ext v
  simp only [NsetS, Set.mem_setOf_eq, Set.mem_image, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, hpos⟩
    rw [evG_fireS] at hpos
    have hvi : v ≠ UGFinite.e i := by
      rintro rfl
      rw [rr_e h, evG_neg, evG_e] at hpos
      exact absurd hpos (not_lt.2 (neg_nonpos.2 hq.le))
    obtain ⟨hm, hne⟩ := rr_mem_Spos h hv hvi
    exact ⟨rr A i v, ⟨⟨hm, hpos⟩, hne⟩, rr_rr h i v⟩
  · rintro ⟨u, ⟨⟨hu, hpos⟩, hui⟩, rfl⟩
    obtain ⟨hm, -⟩ := rr_mem_Spos h hu hui
    refine ⟨hm, ?_⟩
    rw [evG_fireS, rr_rr h]; exact hpos

lemma NsetS_fire_finite_iff (h : SGCM A d) {q : ι → G} {i : ι} (hq : 0 < q i) :
    (NsetS A (fireG A.transpose q i)).Finite ↔ (NsetS A q).Finite := by
  rw [NsetS_fire h hq]
  constructor
  · intro hf
    have h1 : (NsetS A q \ {UGFinite.e i}).Finite :=
      Set.Finite.of_finite_image hf ((rr_injective h i).injOn)
    exact (h1.union (Set.finite_singleton (UGFinite.e i))).subset
      (by intro z hz; by_cases hzi : z = UGFinite.e i <;> simp_all)
  · intro hf
    exact (hf.diff).image _

lemma NsetS_fire_ncard (h : SGCM A d) {q : ι → G} {i : ι} (hq : 0 < q i) (hf : (NsetS A q).Finite) :
    (NsetS A (fireG A.transpose q i)).ncard + 1 = (NsetS A q).ncard := by
  rw [NsetS_fire h hq, Set.ncard_image_of_injective _ (rr_injective h i),
    Set.ncard_diff_singleton_of_mem (e_mem_NsetS hq)]
  have : 0 < (NsetS A q).ncard := Set.ncard_pos hf |>.2 ⟨_, e_mem_NsetS hq⟩
  omega

end SkewUG

end QuiverMutation
