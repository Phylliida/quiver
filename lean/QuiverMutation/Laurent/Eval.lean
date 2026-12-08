import QuiverMutation.Laurent.Rings

/-!
# Exchange binomials are prime in `ℤ[x^{±1}, y^{±1}]` (Laurent phenomenon, part 2)

Let `β ∈ ℤ^{2n}` (`LExp n`) and let `λ : ℤ^{2n} → ℤ` be additive with `λ(β) = 1` (for a column
`β = b̃_i` of an extended exchange matrix with an integer left inverse, `λ` is the `i`-th row of the
left inverse). With `π(e) = e − λ(e) β`, the map

  `ev : t^e ↦ (−1)^{λ(e)} t^{π(e)}`

is a ring endomorphism of `DZ n = ℤ[x^{±1}, y^{±1}]` that kills the exchange binomial
`PZ β = t^{[β]₊} + t^{[−β]₊}`, and `PZ β ∣ g − ev g` for every `g`. Hence `ker ev = (PZ β)` and,
`DZ n` being a domain, **`PZ β` is prime** (`prime_PZ`). This replaces the "universal coefficients"
coprimality argument of [FZ I, proof of Thm 3.2].

[FZ I] S. Fomin, A. Zelevinsky, *Cluster algebras I: Foundations*, J. AMS 15 (2002),
arXiv:math/0104151 (`docs/papers/fomin-zelevinsky-I-math0104151/caI.tex`, §3).
-/

namespace QuiverMutation.Laurent

open QuiverMutation AddMonoidAlgebra

variable {n : ℕ}

lemma single_eq_intCast_mul (e : LExp n) (c : ℤ) : (single e c : DZ n) = (c : DZ n) * tz e := by
  rw [AddMonoidAlgebra.intCast_def, tz, single_mul_single]
  simp

/-- A sum of two monomials at distinct exponents with nonzero first coefficient is nonzero. -/
lemma single_add_single_ne_zero {a b : LExp n} (hab : a ≠ b) {c : ℤ} (hc : c ≠ 0) (d : ℤ) :
    (single a c + single b d : DZ n) ≠ 0 := by
  intro h
  have := congrArg (fun f : DZ n => f a) h
  simp [hab] at this
  exact hc this

section Eval

variable (β : LExp n) (lam : LExp n →+ ℤ)

/-- The projection `π(e) = e − λ(e) β`. -/
def proj : LExp n →+ LExp n where
  toFun e := e - lam e • β
  map_zero' := by simp
  map_add' a b := by simp only [map_add, add_smul]; abel

lemma proj_apply (e : LExp n) : proj β lam e = e - lam e • β := rfl

/-- The monomial part of `ev`: `t^e ↦ (−1)^{λ(e)} t^{π(e)}`. -/
noncomputable def evMon : Multiplicative (LExp n) →* DZ n where
  toFun e := single (proj β lam e.toAdd) ((lam e.toAdd).negOnePow : ℤ)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by
    simp only [toAdd_mul, map_add, single_mul_single, Int.negOnePow_add, Units.val_mul]

/-- The evaluation `t^e ↦ (−1)^{λ(e)} t^{π(e)}`, a ring endomorphism of `ℤ[x^{±1}, y^{±1}]`. -/
noncomputable def ev : DZ n →+* DZ n :=
  (AddMonoidAlgebra.lift ℤ (DZ n) (LExp n) (evMon β lam)).toRingHom

lemma ev_single (e : LExp n) (c : ℤ) :
    ev β lam (single e c) = single (proj β lam e) (c * (lam e).negOnePow) := by
  simp [ev, AddMonoidAlgebra.lift_single, evMon]

lemma ev_tz (e : LExp n) :
    ev β lam (tz e) = ((lam e).negOnePow : DZ n) * tz (proj β lam e) := by
  rw [tz, ev_single, one_mul, single_eq_intCast_mul]

lemma ev_tz_ne_zero (e : LExp n) : ev β lam (tz e) ≠ 0 := by
  rw [tz, ev_single]
  simp

/-- `(t^β + 1) ∣ t^{aβ} − (−1)^a`. -/
lemma dvd_tz_zsmul_sub (a : ℤ) :
    tz β + 1 ∣ tz (a • β) - ((a.negOnePow : ℤ) : DZ n) := by
  have key : ∀ k : ℕ, tz β + 1 ∣ tz β ^ k - (-1 : DZ n) ^ k := by
    intro k
    have := sub_dvd_pow_sub_pow (tz β) (-1 : DZ n) k
    rwa [sub_neg_eq_add] at this
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [natCast_zsmul, ← tz_pow, Int.cast_negOnePow_natCast]
    exact key k
  · rw [Int.negOnePow_neg, Int.cast_negOnePow_natCast, neg_smul, natCast_zsmul]
    have h1 : tz (-(k • β)) * tz β ^ k = 1 := by rw [tz_pow, tz_neg_mul]
    have h2 : ((-1 : DZ n) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    have e : tz (-(k • β)) - (-1 : DZ n) ^ k =
        -((-1) ^ k * tz (-(k • β))) * (tz β ^ k - (-1) ^ k) := by
      linear_combination (-1 : DZ n) ^ k * h1 - tz (-(k • β)) * h2
    rw [e]
    exact Dvd.dvd.mul_left (key k) _

lemma PZ_eq_mul : PZ β = tz (posL (-β)) * (tz β + 1) := by
  rw [PZ, mul_add, mul_one, ← tz_add, ← posL_eq]

lemma PZ_dvd_iff (g : DZ n) : PZ β ∣ g ↔ tz β + 1 ∣ g := by
  rw [PZ_eq_mul, (isUnit_tz _).mul_left_dvd]

variable {β lam} (hβ : lam β = 1)
include hβ

lemma lam_proj (e : LExp n) : lam (proj β lam e) = 0 := by
  rw [proj_apply, map_sub, map_zsmul, hβ, smul_eq_mul, mul_one, sub_self]

lemma proj_beta : proj β lam β = 0 := by
  rw [proj_apply, hβ, one_smul, sub_self]

lemma ev_PZ : ev β lam (PZ β) = 0 := by
  have h := posL_eq β
  rw [PZ, map_add, h, tz, tz, ev_single, ev_single, map_add, proj_beta hβ, add_zero, map_add, hβ,
    Int.negOnePow_succ, ← single_add]
  simp only [one_mul, Units.val_neg, neg_add_cancel, single_zero]

omit hβ in
lemma dvd_sub_ev (g : DZ n) : PZ β ∣ g - ev β lam g := by
  rw [PZ_dvd_iff]
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]; exact dvd_add hf hg
  | single e c =>
    rw [single_eq_intCast_mul, map_mul, map_intCast, ev_tz, ← mul_sub]
    apply Dvd.dvd.mul_left
    have he : tz e = tz (proj β lam e) * tz (lam e • β) := by
      rw [← tz_add, proj_apply, sub_add_cancel]
    rw [he, mul_comm ((lam e).negOnePow : DZ n), ← mul_sub]
    exact Dvd.dvd.mul_left (dvd_tz_zsmul_sub β _) _

lemma ev_eq_zero_iff (g : DZ n) : ev β lam g = 0 ↔ PZ β ∣ g := by
  constructor
  · intro h
    have := dvd_sub_ev (β := β) (lam := lam) g
    rwa [h, sub_zero] at this
  · rintro ⟨h, rfl⟩
    rw [map_mul, ev_PZ hβ, zero_mul]

omit hβ in
lemma PZ_ne_zero : PZ β ≠ 0 := by
  rw [PZ, tz, tz]
  by_cases hab : posL β = posL (-β)
  · rw [hab, ← single_add]; simp
  · exact single_add_single_ne_zero hab one_ne_zero 1

/-- **The exchange binomial `PZ β` is prime** in `ℤ[x^{±1}, y^{±1}]` when `λ(β) = 1`. -/
theorem prime_PZ : Prime (PZ β) := by
  refine ⟨PZ_ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have := hu.map (ev β lam)
    rw [ev_PZ hβ] at this
    exact not_isUnit_zero this
  · rw [← ev_eq_zero_iff hβ, map_mul] at hab
    rcases mul_eq_zero.1 hab with h | h
    · exact Or.inl ((ev_eq_zero_iff hβ a).1 h)
    · exact Or.inr ((ev_eq_zero_iff hβ b).1 h)

lemma not_PZ_dvd_of_ev_ne_zero {g : DZ n} (hg : ev β lam g ≠ 0) : ¬ PZ β ∣ g :=
  fun h => hg ((ev_eq_zero_iff hβ g).2 h)

end Eval

/-- `π` does not change coordinates at which `β` vanishes. -/
lemma proj_fst_of_eq_zero {β : LExp n} (lam : LExp n →+ ℤ) {r : Fin n} (hr : β.1 r = 0)
    (e : LExp n) : (proj β lam e).1 r = e.1 r := by
  simp [proj_apply, hr]

end QuiverMutation.Laurent
