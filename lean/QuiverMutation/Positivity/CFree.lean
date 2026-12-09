import QuiverMutation.Positivity.Main

/-!
# Positivity for the coefficient-free cluster algebra (T4)

`positivity_coeff_free`: for a skew-symmetric `B0`, every cluster variable of the coefficient-free cluster algebra
(`Laurent.cfClusOf`) is a Laurent polynomial with nonnegative integer coefficients in the cluster of any seed
[Lee–Schiffler, Ann. Math. 182 (2015), Thm 1.1 (skew-symmetric case); GHKK, JAMS 31 (2018), Cor 0.4].
Proof: specialise `y ↦ 1` (`ev1`, a partial homomorphism `IsVal ev1`) in T3; the principal cluster variables
specialise to the coefficient-free ones (`Laurent.cf_specialise`).
-/

namespace QuiverMutation.Positivity

open QuiverMutation QuiverMutation.SignCoh AddMonoidAlgebra

variable {n : ℕ}

/-- The specialisation `x ↦ x`, `y ↦ 1` on Laurent polynomials. -/
noncomputable def ev1 : LPoly n →+* Amb n :=
  (AddMonoidAlgebra.lift ℚ (Amb n) (LExp n)
    { toFun := fun e => mon ((Multiplicative.toAdd e).1, 0)
      map_one' := by
        show mon ((0 : LExp n).1, 0) = 1
        exact mon_zero
      map_mul' := fun a b => by
        rw [← mon_add]
        congr 1 }).toRingHom

lemma ev1_lmon (e : LExp n) : ev1 (lmon e) = mon (e.1, 0) := by
  simp only [ev1, lmon, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single, one_smul]
  rfl

lemma IsVal.congr_val {K : Type*} [Field K] {φ : LPoly n →+* K} {w : Amb n} {f f' : K} (h : IsVal φ w f)
    (e : f = f') : IsVal φ w f' := e ▸ h

lemma isVal_zero {K : Type*} [Field K] {φ : LPoly n →+* K} : IsVal φ 0 0 := by
  simpa using isVal_intCast (φ := φ) 0

lemma IsVal.sum {K : Type*} [Field K] {φ : LPoly n →+* K} {ι : Type*} (s : Finset ι) {w : ι → Amb n}
    {f : ι → K} (h : ∀ i ∈ s, IsVal φ (w i) (f i)) : IsVal φ (∑ i ∈ s, w i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isVal_zero (φ := φ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isVal1_ymon (h : Vec n) : IsVal ev1 (ymon h) 1 := by
  have := isVal_mon (φ := ev1) (0, h)
  rw [ev1_lmon] at this
  exact this.congr_val mon_zero

/-- Principal Laurent polynomials specialise to `rho`. -/
lemma isVal1_iS (g : Laurent.SZ n) : IsVal ev1 (Laurent.iS g) (Laurent.iX (Laurent.rho g)) := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]; exact isVal_zero
  | add f g hf hg => rw [map_add, map_add, map_add]; exact hf.add hg
  | single e c =>
    rw [Laurent.iS_single, Laurent.rho_single, Laurent.iX_single, Laurent.iS_single]
    refine ((isVal_intCast (φ := ev1) c).mul (isVal_mon (φ := ev1) (Laurent.pincl e))).congr_val ?_
    rw [ev1_lmon]
    congr 2

variable {B0 : Mat n} (hB0 : IsSkew B0)

include hB0 in
lemma isVal1_clus (ks : List (Fin n)) (i : Fin n) :
    IsVal ev1 ((clusOf B0 ks).x i) ((Laurent.cfClusOf B0 ks).x i) := by
  obtain ⟨g, hg1, hg2, -⟩ := Laurent.cf_specialise hB0 ks i
  rw [← hg1, ← hg2]; exact isVal1_iS g

include hB0 in
lemma cfClus_ne_zero (ks : List (Fin n)) (i : Fin n) : (Laurent.cfClusOf B0 ks).x i ≠ 0 := by
  obtain ⟨g, -, hg2, hg3⟩ := Laurent.cf_specialise hB0 ks i
  rw [← hg2]; exact Laurent.iX_ne_zero_of_aug hg3.ne'

include hB0 in
/-- **T4 (positivity, coefficient-free, any seed)** [Lee–Schiffler 2015, Thm 1.1; GHKK 2018, Cor 0.4]: for a
skew-symmetric `B0`, every cluster variable `x_{l;ks'}` of the coefficient-free cluster algebra is a Laurent
polynomial with nonnegative integer coefficients in the cluster `x_{·;ks}` of any seed `ks`. -/
theorem positivity_coeff_free (ks ks' : List (Fin n)) (l : Fin n) :
    ∃ f : AddMonoidAlgebra ℤ (Fin n → ℤ), (∀ a, 0 ≤ f a) ∧
      (Laurent.cfClusOf B0 ks').x l = f.sum fun a c => (c : Amb n) * ∏ i, (Laurent.cfClusOf B0 ks).x i ^ a i := by
  classical
  obtain ⟨f, hf, hz⟩ := positivity_principal hB0 ks ks' l
  have hv := isVal1_clus hB0 ks' l
  have hv' : IsVal ev1 (f.sum fun e c => (c : Amb n) * (∏ i, (clusOf B0 ks).x i ^ e.1 i) * ymon e.2)
      (f.sum fun e c => (c : Amb n) * (∏ i, (Laurent.cfClusOf B0 ks).x i ^ e.1 i) * 1) :=
    IsVal.sum f.support fun e _ => ((isVal_intCast (f e)).mul (IsVal.prod Finset.univ fun i _ =>
      (isVal1_clus hB0 ks i).zpow (cfClus_ne_zero hB0 ks i) (e.1 i))).mul (isVal1_ymon e.2)
  rw [← hz] at hv'
  refine ⟨Finsupp.mapDomain Prod.fst f, mapDomain_nonneg _ hf, ?_⟩
  rw [hv.unique hv', Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp only [mul_one]

end QuiverMutation.Positivity
