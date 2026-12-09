import QuiverMutation.Positivity.ThetaConst
import QuiverMutation.SignCoh.Conseq
import QuiverMutation.Laurent.GVec

/-!
# Specialisation `x_k ↦ 1 + y_k`, `x_i ↦ 1` (`i ≠ k`) of rational functions

`KF n` is the fraction field of `PS n = ℚ[[y]]` (a domain). `ev k : LPoly n → KF n` sends `x_k ↦ 1 + y_k`,
`x_i ↦ 1` (`i ≠ k`), `y_j ↦ y_j`. `IsVal k w f`: the rational function `w ∈ ℚ(x, y)` has the value `f` under
`ev k`, i.e. `w = p / q` with `ev q ≠ 0` and `f = ev p / ev q`. Values are unique and compatible with the field
operations (where defined) and with polynomial evaluation.
-/

namespace QuiverMutation.Positivity

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries

variable {n : ℕ}

instance instIsDomainPS : IsDomain (PS n) := NoZeroDivisors.to_isDomain _

/-- The fraction field of `ℚ[[y]]`. -/
abbrev KF (n : ℕ) := FractionRing (PS n)

/-- `ℚ[[y]] → KF`. -/
noncomputable abbrev iK : PS n →+* KF n := algebraMap (PS n) (KF n)

lemma iK_injective : Function.Injective (iK (n := n)) := IsFractionRing.injective _ _

lemma iK_ne_zero {F : PS n} (hF : F ≠ 0) : iK F ≠ 0 := fun h => hF (iK_injective (by rw [h, map_zero]))

lemma one_add_X_ne_zero (k : Fin n) : (1 + X k : PS n) ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℚ)) h
  simp at this

lemma X_ne_zero' (j : Fin n) : (X j : PS n) ≠ 0 := by
  intro h
  have := congrArg (coeff (Finsupp.single j 1)) h
  simp [coeff_X] at this

/-- `1 + y_k` as a unit of `KF`. -/
noncomputable def uK (k : Fin n) : (KF n)ˣ := Units.mk0 (iK (1 + X k)) (iK_ne_zero (one_add_X_ne_zero k))

/-- `y_j` as a unit of `KF`. -/
noncomputable def yU (j : Fin n) : (KF n)ˣ := Units.mk0 (iK (X j)) (iK_ne_zero (X_ne_zero' j))

/-- The value of the monomial `x^a y^h`. -/
noncomputable def evE (k : Fin n) : LExp n →+ Additive (KF n)ˣ where
  toFun e := Additive.ofMul (uK k ^ e.1 k * ∏ j, yU j ^ e.2 j)
  map_zero' := by simp
  map_add' e f := by
    rw [← ofMul_mul]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

/-- The specialisation homomorphism `x_k ↦ 1 + y_k`, `x_i ↦ 1`, `y ↦ y`. -/
noncomputable def ev (k : Fin n) : LPoly n →+* KF n :=
  (AddMonoidAlgebra.lift ℚ (KF n) (LExp n)
    ((Units.coeHom (KF n)).comp (AddMonoidHom.toMultiplicative (evE k)))).toRingHom

lemma ev_lmon (k : Fin n) (e : LExp n) :
    ev k (lmon e) = ((uK k ^ e.1 k * ∏ j, yU j ^ e.2 j : (KF n)ˣ) : KF n) := by
  simp only [ev, lmon, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-! ### Values -/

/-- `w` has the value `f` under `φ` (`w = p / q`, `φ q ≠ 0`, `f = φ p / φ q`). -/
def IsVal {K : Type*} [Field K] (φ : LPoly n →+* K) (w : Amb n) (f : K) : Prop :=
  ∃ p q : LPoly n, φ q ≠ 0 ∧ w * algebraMap (LPoly n) (Amb n) q = algebraMap (LPoly n) (Amb n) p ∧
    f * φ q = φ p

variable {K : Type*} [Field K] {φ : LPoly n →+* K}

theorem IsVal.unique {w : Amb n} {f f' : K} (h : IsVal φ w f) (h' : IsVal φ w f') : f = f' := by
  obtain ⟨p, q, hq, e1, e2⟩ := h
  obtain ⟨p', q', hq', e1', e2'⟩ := h'
  have hpq : p * q' = p' * q := by
    apply algebraMap_LPoly_injective
    rw [map_mul, map_mul, ← e1, ← e1']; ring
  have := congrArg (φ) hpq
  rw [map_mul, map_mul, ← e2, ← e2'] at this
  have h2 : (f - f') * (φ q * φ q') = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 (mul_ne_zero hq hq')

lemma isVal_alg (p : LPoly n) : IsVal φ (algebraMap (LPoly n) (Amb n) p) (φ p) :=
  ⟨p, 1, by simp, by simp, by simp⟩

lemma isVal_mon (e : LExp n) : IsVal φ (mon e) (φ (lmon e)) := isVal_alg _

lemma isVal_one : IsVal φ 1 1 := by simpa using isVal_alg (φ := φ) 1

lemma IsVal.mul {w w' : Amb n} {f f' : K} (h : IsVal φ w f) (h' : IsVal φ w' f') : IsVal φ (w * w') (f * f') := by
  obtain ⟨p, q, hq, e1, e2⟩ := h
  obtain ⟨p', q', hq', e1', e2'⟩ := h'
  refine ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_, ?_⟩
  · rw [map_mul, map_mul, ← e1, ← e1']; ring
  · rw [map_mul, map_mul, ← e2, ← e2']; ring

lemma IsVal.add {w w' : Amb n} {f f' : K} (h : IsVal φ w f) (h' : IsVal φ w' f') : IsVal φ (w + w') (f + f') := by
  obtain ⟨p, q, hq, e1, e2⟩ := h
  obtain ⟨p', q', hq', e1', e2'⟩ := h'
  refine ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← e1, ← e1']; ring
  · rw [map_mul, map_add, map_mul, map_mul, ← e2, ← e2']; ring

lemma IsVal.ne_zero {w : Amb n} {f : K} (h : IsVal φ w f) (hf : f ≠ 0) : w ≠ 0 := by
  obtain ⟨p, q, hq, e1, e2⟩ := h
  intro hw
  rw [hw, zero_mul] at e1
  have hp : p = 0 := algebraMap_LPoly_injective (by rw [← e1, map_zero])
  rw [hp, map_zero] at e2
  exact mul_ne_zero hf hq e2

lemma IsVal.inv {w : Amb n} {f : K} (h : IsVal φ w f) (hf : f ≠ 0) : IsVal φ w⁻¹ f⁻¹ := by
  have hw := h.ne_zero hf
  obtain ⟨p, q, hq, e1, e2⟩ := h
  have hp : φ p ≠ 0 := by rw [← e2]; exact mul_ne_zero hf hq
  refine ⟨q, p, hp, ?_, ?_⟩
  · rw [← e1]; field_simp
  · rw [← e2]; field_simp

lemma IsVal.pow {w : Amb n} {f : K} (h : IsVal φ w f) (m : ℕ) : IsVal φ (w ^ m) (f ^ m) := by
  induction m with
  | zero => simpa using (isVal_one (φ := φ))
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma IsVal.zpow {w : Amb n} {f : K} (h : IsVal φ w f) (hf : f ≠ 0) (z : ℤ) : IsVal φ (w ^ z) (f ^ z) := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · simpa using h.pow m
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact (h.pow m).inv (pow_ne_zero _ hf)

lemma IsVal.div {w w' : Amb n} {f f' : K} (h : IsVal φ w f) (h' : IsVal φ w' f') (hf' : f' ≠ 0) :
    IsVal φ (w / w') (f / f') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul (h'.inv hf')

lemma isVal_intCast (c : ℤ) : IsVal φ (c : Amb n) (c : K) := by
  have h := isVal_alg (φ := φ) (c : LPoly n)
  simpa using h

lemma IsVal.prod {ι : Type*} (s : Finset ι) {w : ι → Amb n} {f : ι → K} (h : ∀ i ∈ s, IsVal φ (w i) (f i)) :
    IsVal φ (∏ i ∈ s, w i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isVal_one (φ := φ))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isVal_aeval {v : Fin n → Amb n} {fv : Fin n → K} (hv : ∀ i, IsVal φ (v i) (fv i))
    (P : MvPolynomial (Fin n) ℤ) : IsVal φ (MvPolynomial.aeval v P) (MvPolynomial.eval₂ (Int.castRingHom K) fv P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval₂_C, eq_intCast, eq_intCast]
    exact isVal_intCast c
  | add p q hp hq => rw [map_add, MvPolynomial.eval₂_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_X]; exact hp.mul (hv i)

/-! ### Values of the basic monomials -/

variable {k : Fin n}


lemma ev_xinit (i : Fin n) : ev k (lmon (Pi.single i 1, 0)) = if i = k then iK (1 + X k) else 1 := by
  rw [ev_lmon]
  by_cases hi : i = k
  · subst hi; simp [uK]
  · simp [Pi.single_apply, Ne.symm hi, hi]

lemma isVal_xinit (i : Fin n) : IsVal (ev k) (xinit i) (if i = k then iK (1 + X k) else 1) := by
  rw [← ev_xinit]; exact isVal_mon _

/-- The value of `y^h`. -/
noncomputable def yK (h : Vec n) : KF n := ((∏ j, yU j ^ h j : (KF n)ˣ) : KF n)

lemma isVal_ymon (h : Vec n) : IsVal (ev k) (ymon h) (yK h) := by
  have := isVal_mon (φ := ev k) (0, h)
  rw [ev_lmon] at this
  simpa [yK, ymon] using this

end QuiverMutation.Positivity
