import QuiverMutation.ClusterAlg

/-!
# Transport endomorphisms of `ℚ(x, y)` (Phase I, M5)

Ring endomorphisms of the ambient field `Amb n = ℚ(x_1, …, x_n, y_1, …, y_n)` of `ClusterAlg.lean`:

* `exchSubst B C k`: `x_k ↦ E_k / x_k`, the other `x_i` and all `y_j` fixed, where
  `E_k = exchPoly B C k = y^{[c_k]_+} x^{[b_k]_+} + y^{[-c_k]_+} x^{[-b_k]_+}` is the exchange
  binomial of the extended matrix `(B; C)`. It exists when `B k k = 0` (then `E_k` does not involve
  `x_k`): `x_k ↦ E_k / x_k` is an involution of the localization `ℚ[x^±, y^±][1/E_k]`, so it is
  injective on `ℚ[x^±, y^±]` and extends to the fraction field.
* `clusSubst B0 ks`: the composite of the `exchSubst` along `ks`; for skew `B0` it sends `x_i` to
  the cluster variable `x_{i;ks}` and fixes `y` (`clusSubst_xinit`, `clusSubst_ymon`). Ring
  homomorphisms out of a field are injective, so every cluster variable and every exchange binomial
  is nonzero (`clusOf_x_ne_zero`, `clusOf_exch_ne_zero`), and seed mutation of `clusOf B0 ks` is an
  involution (`clusOf_append_pair`).
* `coefSubst M`: `y^h ↦ y^{M h}`, `x` fixed, for `M` with unit determinant.
* `transp B0 ks hC = clusSubst B0 ks ∘ coefSubst C_ks`: it maps the initial seed of the pattern
  rooted at `(B_ks; I)` to the seed `ks` of the `B0`-pattern, `x_i ↦ x_{i;ks}`, `y^h ↦ y^{C_ks h}`
  and `ŷ_j ↦ ŷ_{j;ks}` (`transp_xinit`, `transp_ymon`, `transp_yhat_init`).

This is the birationality of mutation used in [FZ IV, §3] (proof of Prop 3.9 and Thm 3.7).

[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: coefficients*, arXiv:math/0602259.
-/

namespace QuiverMutation.FK

open Matrix

variable {n : ℕ}

/-! ### Laurent monomials and ring homomorphisms of `Amb` -/

/-- `x^a y^h = (∏ x_i^{a_i}) y^h`. -/
lemma mon_eq_prod (e : LExp n) : mon e = (∏ i, xinit i ^ e.1 i) * ymon e.2 := by
  rw [prod_xv_zpow, ymon, ← mon_add]
  simp

lemma xinit_ne_zero (i : Fin n) : xinit i ≠ 0 := mon_ne_zero _

/-- A ring endomorphism of `Amb` that fixes the frozen monomials maps `x^a y^h` to
`(∏ f(x_i)^{a_i}) y^h`. -/
lemma map_mon (f : Amb n →+* Amb n) (hf : ∀ h, f (ymon h) = ymon h) (e : LExp n) :
    f (mon e) = (∏ i, f (xinit i) ^ e.1 i) * ymon e.2 := by
  rw [mon_eq_prod, map_mul, map_prod, hf]
  simp only [map_zpow₀]

/-! ### The involution `x_k ↦ E / x_k` -/

/-- Negate the `k`-th `x`-exponent: `x^a y^h ↦ x^{a'} y^h` with `a'_k = -a_k`. -/
def reflK (k : Fin n) : LExp n →+ LExp n where
  toFun e := (fun i => if i = k then -e.1 i else e.1 i, e.2)
  map_zero' := by ext i <;> simp
  map_add' a b := by
    ext i
    · simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> ring
    · rfl

/-- The `k`-th `x`-exponent. -/
def degK (k : Fin n) : LExp n →+ ℤ where
  toFun e := e.1 k
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma reflK_reflK (k : Fin n) (e : LExp n) : reflK k (reflK k e) = e := by
  ext i <;> simp [reflK]; split_ifs <;> simp

lemma reflK_of_eq_zero {k : Fin n} {e : LExp n} (he : e.1 k = 0) : reflK k e = e := by
  ext i
  · simp only [reflK, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with h
    · subst h; simp [he]
    · rfl
  · rfl

section Core

variable (k : Fin n) (E : LPoly n)

/-- `E` as a unit of `Localization.Away E`. -/
noncomputable def unitE : (Localization.Away E)ˣ := (IsLocalization.Away.algebraMap_isUnit E).unit

/-- `x^e ↦ x^{reflK e} E^{e_k}`, i.e. `x_k ↦ E / x_k`, as a monoid homomorphism into
`Localization.Away E`. -/
noncomputable def monK : Multiplicative (LExp n) →* Localization.Away E :=
  ((algebraMap (LPoly n) (Localization.Away E)).toMonoidHom.comp
    ((AddMonoidAlgebra.of ℚ (LExp n)).comp (AddMonoidHom.toMultiplicative (reflK k)))) *
  ((Units.coeHom _).comp ((zpowersHom _ (unitE E)).comp (AddMonoidHom.toMultiplicative (degK k))))

/-- `x_k ↦ E / x_k` from `LPoly` to `Localization.Away E`. -/
noncomputable def sig0 : LPoly n →+* Localization.Away E :=
  (AddMonoidAlgebra.lift ℚ (Localization.Away E) (LExp n) (monK k E)).toRingHom

lemma sig0_single (e : LExp n) (c : ℚ) :
    sig0 k E (AddMonoidAlgebra.single e c) =
      algebraMap (LPoly n) (Localization.Away E) (AddMonoidAlgebra.single (reflK k e) c) *
        ((unitE E ^ e.1 k : (Localization.Away E)ˣ) : Localization.Away E) := by
  simp only [sig0, monK, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single]
  rw [Algebra.smul_def, MonoidHom.mul_apply, ← mul_assoc,
    IsScalarTower.algebraMap_apply ℚ (LPoly n) (Localization.Away E)]
  simp [degK, ← map_mul, AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.single_mul_single]

variable {k E}

/-- On Laurent polynomials not involving `x_k`, `sig0` is the localization map. -/
lemma sig0_of_kfree {f : LPoly n} (hf : ∀ e ∈ f.support, e.1 k = 0) :
    sig0 k E f = algebraMap (LPoly n) (Localization.Away E) f := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_single f]
  conv_rhs => rw [← AddMonoidAlgebra.sum_single f]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sig0_single, reflK_of_eq_zero (hf e he), hf e he, zpow_zero, Units.val_one, mul_one]

variable (hEk : ∀ e ∈ E.support, e.1 k = 0)
include hEk

lemma isUnit_sig0_self : IsUnit (sig0 k E E) := by
  rw [sig0_of_kfree hEk]; exact IsLocalization.Away.algebraMap_isUnit E

/-- The extension of `sig0` to `Localization.Away E`; an involution (`sig_sig`). -/
noncomputable def sig : Localization.Away E →+* Localization.Away E :=
  IsLocalization.Away.lift E (isUnit_sig0_self hEk)

lemma sig_algebraMap (a : LPoly n) :
    sig hEk (algebraMap (LPoly n) (Localization.Away E) a) = sig0 k E a :=
  IsLocalization.Away.lift_eq _ _ _

lemma sig_comp_algebraMap : (sig hEk).comp (algebraMap (LPoly n) (Localization.Away E)) = sig0 k E :=
  IsLocalization.Away.lift_comp _ _

lemma sig_unitE :
    Units.map (sig hEk : Localization.Away E →* Localization.Away E) (unitE E) = unitE E :=
  Units.ext (by simp [unitE, sig_algebraMap, sig0_of_kfree hEk])

/-- `x_k ↦ E / x_k ↦ E / (E / x_k) = x_k`. -/
lemma sig_sig : (sig hEk).comp (sig hEk) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers E)
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp [sig_algebraMap, sig0_single]
  · intro m
    simp only [RingHom.comp_apply, sig_algebraMap, RingHom.id_apply]
    rw [sig0_single, map_mul, sig_algebraMap, sig0_single, reflK_reflK]
    have hu : ∀ z : ℤ, sig hEk ((unitE E ^ z : (Localization.Away E)ˣ) : Localization.Away E) =
        ((unitE E ^ z : (Localization.Away E)ˣ) : Localization.Away E) := by
      intro z
      have h := Units.coe_map (sig hEk : Localization.Away E →* Localization.Away E) (unitE E ^ z)
      rw [map_zpow, sig_unitE] at h
      exact h.symm
    rw [hu, mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
    simp [reflK]

lemma sig_bijective : Function.Bijective (sig hEk) :=
  Function.Involutive.bijective fun x => by
    rw [← RingHom.comp_apply, sig_sig, RingHom.id_apply]

omit hEk

variable (hE0 : E ≠ 0)
include hE0

/-- The inclusion `Localization.Away E → Amb`. -/
noncomputable def iota : Localization.Away E →+* Amb n :=
  IsLocalization.Away.lift E (g := algebraMap (LPoly n) (Amb n))
    (algebraMap_LPoly_ne_zero hE0).isUnit

lemma iota_algebraMap (a : LPoly n) :
    iota hE0 (algebraMap (LPoly n) (Localization.Away E) a) = algebraMap (LPoly n) (Amb n) a :=
  IsLocalization.Away.lift_eq _ _ _

lemma iota_injective : Function.Injective (iota hE0) := by
  unfold iota IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsLocalization.injective (Localization.Away E)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hE0)).eq_iff,
    algebraMap_LPoly_injective.eq_iff]

lemma iota_unitE_zpow (z : ℤ) :
    iota hE0 ((unitE E ^ z : (Localization.Away E)ˣ) : Localization.Away E) =
      algebraMap (LPoly n) (Amb n) E ^ z := by
  have h := Units.coe_map (iota hE0 : Localization.Away E →* Amb n) (unitE E ^ z)
  have h2 : ((Units.map (iota hE0 : Localization.Away E →* Amb n) (unitE E)) : Amb n) =
      algebraMap (LPoly n) (Amb n) E := by
    simp [unitE, iota_algebraMap]
  rw [map_zpow, Units.val_zpow_eq_zpow_val, h2] at h
  exact h.symm

/-- `x_k ↦ E / x_k` from `LPoly` to `Amb`. -/
noncomputable def tau0 : LPoly n →+* Amb n := (iota hE0).comp (sig0 k E)

include hEk in
lemma tau0_injective : Function.Injective (tau0 (k := k) hE0) := by
  rw [tau0, ← sig_comp_algebraMap hEk, ← RingHom.comp_assoc]
  exact (iota_injective hE0).comp ((sig_bijective hEk).1.comp
    (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hE0)))

lemma tau0_lmon (e : LExp n) :
    tau0 (k := k) hE0 (lmon e) = mon (reflK k e) * algebraMap (LPoly n) (Amb n) E ^ e.1 k := by
  rw [tau0, RingHom.comp_apply, lmon, sig0_single, map_mul, iota_algebraMap, iota_unitE_zpow]
  rfl

end Core

/-- For `E ≠ 0` not involving `x_k`, the endomorphism `x_k ↦ E / x_k` of `Amb` (the other `x_i`
and all `y_j` fixed); the identity otherwise. -/
noncomputable def xkSubst (k : Fin n) (E : LPoly n) : Amb n →+* Amb n :=
  if h : E ≠ 0 ∧ ∀ e ∈ E.support, e.1 k = 0 then IsFractionRing.lift (tau0_injective h.2 h.1)
  else RingHom.id _

lemma xkSubst_mon {k : Fin n} {E : LPoly n} (hE0 : E ≠ 0) (hEk : ∀ e ∈ E.support, e.1 k = 0)
    (e : LExp n) :
    xkSubst k E (mon e) = mon (reflK k e) * algebraMap (LPoly n) (Amb n) E ^ e.1 k := by
  rw [xkSubst, dif_pos ⟨hE0, hEk⟩, mon, IsFractionRing.lift_algebraMap, tau0_lmon]

lemma xkSubst_ymon (k : Fin n) (E : LPoly n) (h : Vec n) : xkSubst k E (ymon h) = ymon h := by
  by_cases hE : E ≠ 0 ∧ ∀ e ∈ E.support, e.1 k = 0
  · rw [ymon, xkSubst_mon hE.1 hE.2, reflK_of_eq_zero rfl]
    simp
  · rw [xkSubst, dif_neg hE]; rfl

lemma xkSubst_xinit {k : Fin n} {E : LPoly n} (hE0 : E ≠ 0) (hEk : ∀ e ∈ E.support, e.1 k = 0)
    (i : Fin n) :
    xkSubst k E (xinit i) = if i = k then algebraMap (LPoly n) (Amb n) E / xinit k else xinit i := by
  rw [xinit, xkSubst_mon hE0 hEk]
  split_ifs with h
  · subst h
    have : reflK i (Pi.single i 1, 0) = -(Pi.single i 1, 0) := by
      ext j
      · simp only [reflK, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_neg, Pi.neg_apply]
        split_ifs with hj
        · rfl
        · simp [hj]
      · simp [reflK]
    rw [this, mon_neg, xinit]
    simp [div_eq_mul_inv, mul_comm]
  · rw [reflK_of_eq_zero (by simp [Ne.symm h])]
    simp [Ne.symm h]

/-! ### Exchange binomials and `exchSubst` -/

/-- The exchange binomial `y^{[c_k]_+} x^{[b_k]_+} + y^{[-c_k]_+} x^{[-b_k]_+}` of the extended
exchange matrix `(B; C)` at `k`, in `LPoly` (`b_k`, `c_k` are the `k`-th columns). -/
noncomputable def exchPoly (B C : Mat n) (k : Fin n) : LPoly n :=
  lmon (fun i => pos (B i k), fun j => pos (C j k)) +
    lmon (fun i => pos (-B i k), fun j => pos (-C j k))

lemma exchPoly_ne_zero (B C : Mat n) (k : Fin n) : exchPoly B C k ≠ 0 := by
  intro h
  have := congrArg (AddMonoidAlgebra.lift ℚ ℚ (LExp n) 1) h
  simp only [exchPoly, lmon, map_add, AddMonoidAlgebra.lift_single, map_zero] at this
  norm_num at this

lemma exchPoly_kfree {B : Mat n} (C : Mat n) {k : Fin n} (hk : B k k = 0) :
    ∀ e ∈ (exchPoly B C k).support, e.1 k = 0 := by
  classical
  intro e he
  have hpos : pos (0 : ℤ) = 0 := by simp [pos]
  have := Finsupp.support_add he
  rw [Finset.mem_union] at this
  rcases this with h | h <;>
  · have := Finsupp.support_single_subset h
    rw [Finset.mem_singleton] at this
    subst this
    simp [hk, hpos]

/-- A ring endomorphism of `Amb` fixing `y` maps the exchange binomial of `(B; C)` to the
exchange binomial of the seed `((B; C), f ∘ xinit)`. -/
lemma map_exchPoly (f : Amb n →+* Amb n) (hf : ∀ h, f (ymon h) = ymon h) (B C : Mat n)
    (k : Fin n) :
    f (algebraMap (LPoly n) (Amb n) (exchPoly B C k)) =
      (⟨⟨B, C⟩, fun i => f (xinit i)⟩ : CSeed n).exch k := by
  simp only [exchPoly, map_add, CSeed.exch]
  rw [← mon, ← mon, map_mon f hf, map_mon f hf]
  ring

/-- **`x_k ↦ E_k / x_k`** for the exchange binomial `E_k` of `(B; C)` (when `B k k = 0`; the
identity otherwise). -/
noncomputable def exchSubst (B C : Mat n) (k : Fin n) : Amb n →+* Amb n :=
  xkSubst k (exchPoly B C k)

lemma exchSubst_xinit {B : Mat n} (C : Mat n) {k : Fin n} (hk : B k k = 0) (i : Fin n) :
    exchSubst B C k (xinit i) =
      if i = k then algebraMap (LPoly n) (Amb n) (exchPoly B C k) / xinit k else xinit i :=
  xkSubst_xinit (exchPoly_ne_zero B C k) (exchPoly_kfree C hk) i

lemma exchSubst_ymon (B C : Mat n) (k : Fin n) (h : Vec n) : exchSubst B C k (ymon h) = ymon h :=
  xkSubst_ymon k _ h

/-! ### `clusSubst`: `x_i ↦ x_{i;ks}` -/

/-- The seed and the composite substitution along `ks`. -/
noncomputable def clusSubstAux (B0 : Mat n) (ks : List (Fin n)) : Seed n × (Amb n →+* Amb n) :=
  ks.foldl (fun p k => (p.1.mutate k, p.2.comp (exchSubst p.1.B p.1.C k))) (⟨B0, 1⟩, RingHom.id _)

lemma foldl_clusSubstAux_fst (ks : List (Fin n)) (p : Seed n × (Amb n →+* Amb n)) :
    (ks.foldl (fun p k => (p.1.mutate k, p.2.comp (exchSubst p.1.B p.1.C k))) p).1 =
      ks.foldl (fun t k => t.mutate k) p.1 := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => exact ih _

lemma clusSubstAux_fst (B0 : Mat n) (ks : List (Fin n)) : (clusSubstAux B0 ks).1 = seedOf B0 ks :=
  foldl_clusSubstAux_fst ks _

/-- **The substitution `x_i ↦ x_{i;ks}`, `y ↦ y`** (for skew `B0`, `clusSubst_xinit`):
`clusSubst B0 (ks ++ [k]) = clusSubst B0 ks ∘ exchSubst B_ks C_ks k`. -/
noncomputable def clusSubst (B0 : Mat n) (ks : List (Fin n)) : Amb n →+* Amb n :=
  (clusSubstAux B0 ks).2

@[simp] lemma clusSubst_nil (B0 : Mat n) : clusSubst B0 [] = RingHom.id _ := rfl

lemma clusSubst_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    clusSubst B0 (ks ++ [k]) =
      (clusSubst B0 ks).comp (exchSubst (seedOf B0 ks).B (seedOf B0 ks).C k) := by
  rw [clusSubst, clusSubstAux, List.foldl_append, ← clusSubstAux, ← clusSubstAux_fst B0 ks]
  rfl

theorem clusSubst_ymon (B0 : Mat n) (ks : List (Fin n)) (h : Vec n) :
    clusSubst B0 ks (ymon h) = ymon h := by
  induction ks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ks k ih =>
    rw [clusSubst_append_singleton, RingHom.comp_apply, exchSubst_ymon, ih]

lemma diag_zero_of_isSkew {B : Mat n} (hB : IsSkew B) (k : Fin n) : B k k = 0 := by
  have := hB k k; omega

theorem clusSubst_xinit {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n)) (i : Fin n) :
    clusSubst B0 ks (xinit i) = (clusOf B0 ks).x i := by
  induction ks using List.reverseRecOn generalizing i with
  | nil => rfl
  | append_singleton ks k ih =>
    have hk : (seedOf B0 ks).B k k = 0 := by
      rw [seedOf_B]; exact diag_zero_of_isSkew (mutateSeq_isSkew ks hskew) k
    rw [clusSubst_append_singleton, RingHom.comp_apply, exchSubst_xinit _ hk,
      clusOf_append_singleton]
    split_ifs with h
    · subst h
      have e : (⟨⟨(seedOf B0 ks).B, (seedOf B0 ks).C⟩, fun j => clusSubst B0 ks (xinit j)⟩ :
          CSeed n) = clusOf B0 ks := by
        rw [show (fun j => clusSubst B0 ks (xinit j)) = (clusOf B0 ks).x from funext ih,
          ← clusOf_s]
      rw [map_div₀, map_exchPoly _ (clusSubst_ymon B0 ks), ih, e]
      simp only [CSeed.mutate, Function.update_self]
    · simp only [CSeed.mutate, Function.update_of_ne h]
      exact ih i

/-- Every cluster variable is nonzero. -/
theorem clusOf_x_ne_zero {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n)) (i : Fin n) :
    (clusOf B0 ks).x i ≠ 0 := by
  rw [← clusSubst_xinit hskew]
  exact (map_ne_zero _).2 (xinit_ne_zero i)

lemma clusOf_exch_eq {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n)) (k : Fin n) :
    (clusOf B0 ks).exch k = clusSubst B0 ks
      (algebraMap (LPoly n) (Amb n) (exchPoly (seedOf B0 ks).B (seedOf B0 ks).C k)) := by
  rw [map_exchPoly _ (clusSubst_ymon B0 ks),
    show (fun j => clusSubst B0 ks (xinit j)) = (clusOf B0 ks).x from
      funext (clusSubst_xinit hskew ks), ← clusOf_s]

/-- Every exchange binomial is nonzero. -/
theorem clusOf_exch_ne_zero {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n)) (k : Fin n) :
    (clusOf B0 ks).exch k ≠ 0 := by
  rw [clusOf_exch_eq hskew]
  exact (map_ne_zero _).2 (algebraMap_LPoly_ne_zero (exchPoly_ne_zero _ _ k))

/-- Seed mutation along the pattern is an involution: `μ_k μ_k t = t`. -/
theorem clusOf_append_pair {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n)) (k : Fin n) :
    clusOf B0 (ks ++ [k, k]) = clusOf B0 ks := by
  rw [show ks ++ [k, k] = ks ++ [k] ++ [k] by simp, clusOf_append_singleton,
    clusOf_append_singleton]
  refine CSeed.mutate_mutate _ k ?_ (clusOf_x_ne_zero hskew ks k) (clusOf_exch_ne_zero hskew ks k)
  rw [clusOf_s, seedOf_B]; exact diag_zero_of_isSkew (mutateSeq_isSkew ks hskew) k

/-! ### `coefSubst`: `y^h ↦ y^{M h}` -/

/-- `(a, h) ↦ (a, M h)`. -/
def coefExp (M : Mat n) : LExp n →+ LExp n where
  toFun e := (e.1, M *ᵥ e.2)
  map_zero' := by simp
  map_add' a b := by simp [mulVec_add]

lemma coefExp_injective {M : Mat n} (hM : IsUnit M.det) : Function.Injective (coefExp M) := by
  intro a b h
  simp only [coefExp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
  refine Prod.ext h.1 ?_
  have := congrArg (fun v => M⁻¹ *ᵥ v) h.2
  simpa [mulVec_mulVec, nonsing_inv_mul M hM] using this

/-- The substitution `y^h ↦ y^{M h}`, `x` fixed, for `M` with unit determinant. -/
noncomputable def coefSubst (M : Mat n) (hM : IsUnit M.det) : Amb n →+* Amb n :=
  IsFractionRing.lift (g := (algebraMap (LPoly n) (Amb n)).comp
    (AddMonoidAlgebra.mapDomainRingHom ℚ (coefExp M)))
    (algebraMap_LPoly_injective.comp (Finsupp.mapDomain_injective (coefExp_injective hM)))

lemma coefSubst_mon (M : Mat n) (hM : IsUnit M.det) (e : LExp n) :
    coefSubst M hM (mon e) = mon (coefExp M e) := by
  rw [coefSubst, mon, IsFractionRing.lift_algebraMap, RingHom.comp_apply, mon]
  congr 1
  simp [lmon, AddMonoidAlgebra.mapDomainRingHom_apply, Finsupp.mapDomain_single]

theorem coefSubst_xinit (M : Mat n) (hM : IsUnit M.det) (i : Fin n) :
    coefSubst M hM (xinit i) = xinit i := by
  rw [xinit, coefSubst_mon]
  simp [coefExp]

theorem coefSubst_ymon (M : Mat n) (hM : IsUnit M.det) (h : Vec n) :
    coefSubst M hM (ymon h) = ymon (M *ᵥ h) := by
  rw [ymon, coefSubst_mon]
  simp [coefExp, ymon]

/-! ### `transp`: from the pattern rooted at `(B_ks; I)` to the seed `ks` -/

/-- **The transport endomorphism** `T_ks = Φ_ks ∘ τ_{C_ks}`: `x_i ↦ x_{i;ks}`, `y^h ↦ y^{C_ks h}`. -/
noncomputable def transp (B0 : Mat n) (ks : List (Fin n)) (hC : IsUnit (seedOf B0 ks).C.det) :
    Amb n →+* Amb n :=
  (clusSubst B0 ks).comp (coefSubst _ hC)

theorem transp_xinit {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n))
    (hC : IsUnit (seedOf B0 ks).C.det) (i : Fin n) :
    transp B0 ks hC (xinit i) = (clusOf B0 ks).x i := by
  rw [transp, RingHom.comp_apply, coefSubst_xinit, clusSubst_xinit hskew]

theorem transp_ymon (B0 : Mat n) (ks : List (Fin n)) (hC : IsUnit (seedOf B0 ks).C.det)
    (h : Vec n) : transp B0 ks hC (ymon h) = ymon ((seedOf B0 ks).C *ᵥ h) := by
  rw [transp, RingHom.comp_apply, coefSubst_ymon, clusSubst_ymon]

theorem transp_yhat_init {B0 : Mat n} (hskew : IsSkew B0) (ks : List (Fin n))
    (hC : IsUnit (seedOf B0 ks).C.det) (j : Fin n) :
    transp B0 ks hC ((clusOf (mutateSeq ks B0) []).yhat j) = (clusOf B0 ks).yhat j := by
  simp only [CSeed.yhat, clusOf_nil, map_mul, map_prod, map_zpow₀, transp_ymon,
    transp_xinit hskew, clusOf_s, seedOf_B]
  congr 2
  ext i
  simp [mulVec, dotProduct, one_apply]

end QuiverMutation.FK
