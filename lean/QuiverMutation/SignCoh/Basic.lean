import Mathlib
import QuiverMutation.Basic

/-!
# Sign-coherence via scattering diagrams: the power series layer

Blueprint: `docs/formalization-survey/sc/BLUEPRINT.md`, `docs/formalization-survey/sc/MI.md` (§A).

We work in seed coordinates: `PS n = ℚ[[y_1, …, y_n]]`. The `x`-variables of the principal extension are not
formed; an element `F x^m` is recorded as the pair `(m, F)` (`m` = the `x`-weight).

* `DegGe f d F`: all monomials of `F` have `f`-degree `≥ d` (`f` an additive weight, e.g. the total degree).
* `euler m`: the Euler derivation `y^a ↦ ⟨m, a⟩ y^a`.
* `br B F G = Σ_{a,b} (aᵀ B b) F_a G_b y^{a+b}`, the log-canonical Poisson bracket of `B`.
* `wbr B m m' F G`: the bracket of `F x^m` and `G x^{m'}` in the principal extension, divided by `x^{m+m'}`:
  `{y^a x^m, y^b x^{m'}} = (aᵀ B b + ⟨a, m'⟩ − ⟨b, m⟩) y^{a+b} x^{m+m'}`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-- Formal power series in `y_1, …, y_n` over `ℚ`. -/
abbrev PS (n : ℕ) := MvPowerSeries (Fin n) ℚ

/-- An exponent vector as a lattice vector. -/
def toL (a : Fin n →₀ ℕ) : Fin n → ℤ := fun i => (a i : ℤ)

@[simp] lemma toL_apply (a : Fin n →₀ ℕ) (i : Fin n) : toL a i = (a i : ℤ) := rfl

@[simp] lemma toL_add (a b : Fin n →₀ ℕ) : toL (a + b) = toL a + toL b := by
  ext i; simp [toL]

@[simp] lemma toL_zero : toL (0 : Fin n →₀ ℕ) = 0 := by ext i; simp [toL]

/-- The pairing `⟨m, a⟩ = Σ m_i a_i`. -/
def pair (m : Fin n → ℤ) (a : Fin n →₀ ℕ) : ℤ := ∑ i, m i * a i

lemma pair_add_right (m : Fin n → ℤ) (a b : Fin n →₀ ℕ) : pair m (a + b) = pair m a + pair m b := by
  simp [pair, mul_add, sum_add_distrib]

lemma pair_add_left (m m' : Fin n → ℤ) (a : Fin n →₀ ℕ) : pair (m + m') a = pair m a + pair m' a := by
  simp [pair, add_mul, sum_add_distrib]

@[simp] lemma pair_zero_left (a : Fin n →₀ ℕ) : pair 0 a = 0 := by simp [pair]

@[simp] lemma pair_zero_right (m : Fin n → ℤ) : pair m 0 = 0 := by simp [pair]

/-- The skew form `ω(a, b) = aᵀ B b` on exponent vectors. -/
def om (B : Mat n) (a b : Fin n →₀ ℕ) : ℤ := ∑ i, ∑ j, (a i : ℤ) * B i j * b j

lemma om_add_left (B : Mat n) (a a' b : Fin n →₀ ℕ) : om B (a + a') b = om B a b + om B a' b := by
  simp only [om, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, sum_add_distrib]

lemma om_add_right (B : Mat n) (a b b' : Fin n →₀ ℕ) : om B a (b + b') = om B a b + om B a b' := by
  simp only [om, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add, sum_add_distrib]

@[simp] lemma om_zero_left (B : Mat n) (b : Fin n →₀ ℕ) : om B 0 b = 0 := by simp [om]

@[simp] lemma om_zero_right (B : Mat n) (a : Fin n →₀ ℕ) : om B a 0 = 0 := by simp [om]

lemma om_self (B : Mat n) (hB : IsSkew B) (a : Fin n →₀ ℕ) : om B a a = 0 := by
  unfold om
  have h : ∑ i, ∑ j, (a i : ℤ) * B i j * a j = ∑ i, ∑ j, (a j : ℤ) * B j i * a i := Finset.sum_comm
  have h2 : ∑ i, ∑ j, (a j : ℤ) * B j i * a i = -∑ i, ∑ j, (a i : ℤ) * B i j * a j := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB j i]; ring
  linarith

lemma om_swap (B : Mat n) (hB : IsSkew B) (a b : Fin n →₀ ℕ) : om B b a = -om B a b := by
  unfold om
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [hB i j]; ring

/-! ### Degree filtrations -/

/-- All monomials of `F` have `f`-degree at least `d`. -/
def DegGe (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) (F : PS n) : Prop :=
  ∀ a, coeff a F ≠ 0 → d ≤ f a

namespace DegGe

variable {f : (Fin n →₀ ℕ) →+ ℕ} {d e : ℕ} {F G : PS n}

lemma zero : DegGe f d (0 : PS n) := fun a h => by simp at h

lemma mono (h : DegGe f d F) (hed : e ≤ d) : DegGe f e F := fun a ha => hed.trans (h a ha)

lemma of_zero (F : PS n) : DegGe f 0 F := fun _ _ => Nat.zero_le _

lemma add (hF : DegGe f d F) (hG : DegGe f d G) : DegGe f d (F + G) := fun a ha => by
  by_cases h1 : coeff a F = 0
  · exact hG a (by simpa [h1] using ha)
  · exact hF a h1

lemma neg (hF : DegGe f d F) : DegGe f d (-F) := fun a ha => hF a (by simpa using ha)

lemma sub (hF : DegGe f d F) (hG : DegGe f d G) : DegGe f d (F - G) := by
  rw [sub_eq_add_neg]; exact hF.add hG.neg

lemma smul (c : ℚ) (hF : DegGe f d F) : DegGe f d (c • F) := fun a ha => hF a (by
  intro h; apply ha; simp [h])

lemma mul (hF : DegGe f d F) (hG : DegGe f e G) : DegGe f (d + e) (F * G) := fun a ha => by
  classical
  rw [coeff_mul] at ha
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [mem_antidiagonal] at hp
  have h1 : coeff p.1 F ≠ 0 := left_ne_zero_of_mul hne
  have h2 : coeff p.2 G ≠ 0 := right_ne_zero_of_mul hne
  rw [← hp, map_add]
  exact Nat.add_le_add (hF _ h1) (hG _ h2)

lemma sum {ι : Type*} (s : Finset ι) (g : ι → PS n) (h : ∀ i ∈ s, DegGe f d (g i)) :
    DegGe f d (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : DegGe f d (0 : PS n))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end DegGe

/-- The total degree. -/
noncomputable abbrev tdeg : (Fin n →₀ ℕ) →+ ℕ := Finsupp.degree

/-! ### Euler derivations, brackets -/

/-- The Euler derivation of weight `m`: `y^a ↦ ⟨m, a⟩ y^a`. -/
noncomputable def euler (m : Fin n → ℤ) : PS n →ₗ[ℚ] PS n where
  toFun F := fun a => (pair m a : ℚ) * coeff a F
  map_add' F G := by
    ext a
    change (pair m a : ℚ) * (F a + G a) = (pair m a : ℚ) * F a + (pair m a : ℚ) * G a
    ring
  map_smul' c F := by
    ext a
    change (pair m a : ℚ) * (c * F a) = c * ((pair m a : ℚ) * F a)
    ring

@[simp] lemma coeff_euler (m : Fin n → ℤ) (F : PS n) (a : Fin n →₀ ℕ) :
    coeff a (euler m F) = (pair m a : ℚ) * coeff a F := rfl

lemma euler_mul (m : Fin n → ℤ) (F G : PS n) : euler m (F * G) = euler m F * G + F * euler m G := by
  classical
  ext a
  simp only [coeff_euler, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [← hp, pair_add_right]; push_cast; ring

lemma euler_add_left (m m' : Fin n → ℤ) (F : PS n) : euler (m + m') F = euler m F + euler m' F := by
  ext a; simp [pair_add_left, add_mul]

@[simp] lemma euler_zero (F : PS n) : euler 0 F = 0 := by ext a; simp

lemma euler_one (m : Fin n → ℤ) : euler m (1 : PS n) = 0 := by
  classical
  ext a; simp only [coeff_euler, coeff_one, map_zero]
  split_ifs with h <;> simp [h]

lemma DegGe.euler {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {F : PS n} (h : DegGe f d F) (m : Fin n → ℤ) :
    DegGe f d (euler m F) := fun a ha => h a (by intro h0; apply ha; simp [h0])

/-- The bracket of `F x^m` and `G x^{m'}` divided by `x^{m+m'}`, by its coefficients:
`(aᵀ B b + ⟨m', a⟩ − ⟨m, b⟩)`. -/
noncomputable def wbr (B : Mat n) (m m' : Fin n → ℤ) (F G : PS n) : PS n :=
  fun c => ∑ p ∈ antidiagonal c, ((om B p.1 p.2 + pair m' p.1 - pair m p.2 : ℤ) : ℚ) *
    (coeff p.1 F * coeff p.2 G)

lemma coeff_wbr (B : Mat n) (m m' : Fin n → ℤ) (F G : PS n) (c : Fin n →₀ ℕ) :
    coeff c (wbr B m m' F G) = ∑ p ∈ antidiagonal c, ((om B p.1 p.2 + pair m' p.1 - pair m p.2 : ℤ) : ℚ) *
      (coeff p.1 F * coeff p.2 G) := rfl

end QuiverMutation.SignCoh
