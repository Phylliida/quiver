import QuiverMutation.FK.Transport

/-!
# Integer Laurent rings inside `ℚ(x, y)` (Laurent phenomenon, part 1)

The ambient field of `ClusterAlg.lean` is `Amb n = ℚ(x_1, …, x_n, y_1, …, y_n)`. We introduce

* `DZ n = ℤ[x^{±1}, y^{±1}]` (an `AddMonoidAlgebra` over `ℤ`), its embedding `iD` into `Amb n`, and
  the subring `Dsub n = ℤ[x^{±1}, y^{±1}] ⊆ Amb n` (the range of `iD`);
* the columns `col s k = (b_k, c_k)` of the extended exchange matrix `(B; C)` of a seed, the
  positive part `posL`, and the exchange binomial `PZ c = x^{[c]₊} + x^{[-c]₊}` in `DZ`, which maps
  to `exchPoly` of `FK/Transport.lean`;
* the formula `exchSubst_mon'` for the substitution `x_k ↦ P_k / x_k` on Laurent monomials, in the
  form `x^e ↦ x^{e'} z_k^{e_k}` with `z_k = P_k / x_k` and `e'` the vector `e` with `e_k` zeroed.
-/

namespace QuiverMutation.Laurent

open QuiverMutation QuiverMutation.FK AddMonoidAlgebra

variable {n : ℕ}

/-! ### `ℤ[x^{±1}, y^{±1}]` -/

/-- `ℤ[x_1^{±1}, …, x_n^{±1}, y_1^{±1}, …, y_n^{±1}]`. -/
abbrev DZ (n : ℕ) := AddMonoidAlgebra ℤ (LExp n)

/-- The Laurent monomial `x^a y^h` in `DZ`. -/
noncomputable def tz (e : LExp n) : DZ n := single e 1

lemma tz_add (e f : LExp n) : tz (e + f) = tz e * tz f := by
  simp [tz, single_mul_single]

lemma tz_zero : tz (0 : LExp n) = 1 := rfl

lemma tz_neg_mul (e : LExp n) : tz (-e) * tz e = 1 := by
  rw [← tz_add, neg_add_cancel, tz_zero]

lemma isUnit_tz (e : LExp n) : IsUnit (tz e) :=
  ⟨⟨tz e, tz (-e), by rw [mul_comm, tz_neg_mul], tz_neg_mul e⟩, rfl⟩

lemma tz_ne_zero (e : LExp n) : tz e ≠ 0 := (isUnit_tz e).ne_zero

lemma tz_pow (e : LExp n) (k : ℕ) : tz e ^ k = tz (k • e) := by
  simp [tz, single_pow]

/-- The embedding `ℤ[x^{±1}, y^{±1}] → ℚ(x, y)`. -/
noncomputable def iD : DZ n →+* Amb n :=
  (algebraMap (LPoly n) (Amb n)).comp (mapRingHom (LExp n) (Int.castRingHom ℚ))

lemma iD_single (e : LExp n) (c : ℤ) : iD (single e c) = (c : Amb n) * mon e := by
  simp only [iD, RingHom.comp_apply, mapRingHom_single, eq_intCast, mon, lmon]
  rw [← map_intCast (algebraMap (LPoly n) (Amb n)), ← map_mul]
  congr 1
  rw [← map_intCast (algebraMap ℚ (LPoly n)), AddMonoidAlgebra.coe_algebraMap]
  simp [single_mul_single]

lemma iD_tz (e : LExp n) : iD (tz e) = mon e := by
  simp [tz, iD_single]

lemma iD_injective : Function.Injective (iD (n := n)) := by
  intro f g h
  have h2 := algebraMap_LPoly_injective h
  ext m
  have := congrArg (fun F : LPoly n => F m) h2
  simpa using this

/-- The subring `ℤ[x^{±1}, y^{±1}]` of `ℚ(x, y)`. -/
noncomputable def Dsub (n : ℕ) : Subring (Amb n) := (iD (n := n)).range

lemma iD_mem (g : DZ n) : iD g ∈ Dsub n := ⟨g, rfl⟩

lemma mon_mem (e : LExp n) : mon e ∈ Dsub n := ⟨tz e, iD_tz e⟩

/-- A ring endomorphism of `Amb` that maps every Laurent monomial into a subring `R` maps `Dsub`
into `R`. -/
lemma map_iD_mem (F : Amb n →+* Amb n) (R : Subring (Amb n)) (hF : ∀ e, F (mon e) ∈ R)
    (g : DZ n) : F (iD g) ∈ R := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]; exact R.zero_mem
  | add f g hf hg => rw [map_add, map_add]; exact R.add_mem hf hg
  | single e c =>
    rw [iD_single, map_mul, map_intCast]
    exact R.mul_mem (intCast_mem R c) (hF e)

/-! ### Columns, positive parts and exchange binomials -/

/-- The `k`-th column `b̃_k = (b_k, c_k)` of the extended exchange matrix `(B; C)`. -/
def col (s : Seed n) (k : Fin n) : LExp n := (fun r => s.B r k, fun r => s.C r k)

/-- The componentwise positive part. -/
def posL (e : LExp n) : LExp n := (fun r => pos (e.1 r), fun r => pos (e.2 r))

lemma posL_eq (e : LExp n) : posL e = posL (-e) + e := by
  ext r <;> simp [posL, pos] <;> omega

/-- The exchange binomial `x^{[c]₊} + x^{[-c]₊}` (in `DZ`) of a column `c`. -/
noncomputable def PZ (c : LExp n) : DZ n := tz (posL c) + tz (posL (-c))

lemma PZ_neg (c : LExp n) : PZ (-c) = PZ c := by
  rw [PZ, PZ, neg_neg, add_comm]

lemma iD_PZ_col (s : Seed n) (k : Fin n) :
    iD (PZ (col s k)) = algebraMap (LPoly n) (Amb n) (exchPoly s.B s.C k) := by
  simp only [PZ, map_add, iD_tz, exchPoly, mon]
  rfl

/-- The unit vector of `x_k`. -/
def dx (k : Fin n) : LExp n := (Pi.single k 1, 0)

lemma mon_dx (k : Fin n) : mon (dx k) = xinit k := rfl

/-- The vector `e` with its `x_k`-coordinate set to `0`. -/
def offK (k : Fin n) (e : LExp n) : LExp n := e - e.1 k • dx k

@[simp] lemma offK_fst_self (k : Fin n) (e : LExp n) : (offK k e).1 k = 0 := by
  simp [offK, dx]

lemma offK_fst_ne {k r : Fin n} (h : r ≠ k) (e : LExp n) : (offK k e).1 r = e.1 r := by
  simp [offK, dx, h]

@[simp] lemma offK_snd (k : Fin n) (e : LExp n) : (offK k e).2 = e.2 := by
  simp [offK, dx]

lemma offK_of_eq_zero {k : Fin n} {e : LExp n} (h : e.1 k = 0) : offK k e = e := by
  simp [offK, h]

lemma offK_add_dx (k : Fin n) (e : LExp n) : offK k e + e.1 k • dx k = e := by
  simp [offK]

/-! ### The substitution `x_k ↦ P_k / x_k` on monomials -/

/-- `z_k = E / x_k`, the new cluster variable. -/
noncomputable def zk (k : Fin n) (E : LPoly n) : Amb n := algebraMap (LPoly n) (Amb n) E / xinit k

lemma xkSubst_mon' {k : Fin n} {E : LPoly n} (hE0 : E ≠ 0) (hEk : ∀ e ∈ E.support, e.1 k = 0)
    (e : LExp n) : xkSubst k E (mon e) = mon (offK k e) * zk k E ^ e.1 k := by
  rw [xkSubst_mon hE0 hEk]
  have hx : xinit k ≠ 0 := xinit_ne_zero k
  have h1 : reflK k e = offK k e + (-e.1 k) • dx k := by
    ext r
    · by_cases hr : r = k
      · subst hr; simp [reflK, offK, dx]
      · simp [reflK, offK, dx, hr]
    · simp [reflK, offK, dx]
  rw [h1, mon_add, mon_zsmul, mon_dx, zk, div_zpow, mul_assoc]
  congr 1
  rw [zpow_neg, div_eq_mul_inv, mul_comm]

/-- `exchSubst` on monomials, for a seed whose `B` has zero diagonal entry at `k`. -/
lemma exchSubst_mon' (s : Seed n) {k : Fin n} (hk : s.B k k = 0) (e : LExp n) :
    exchSubst s.B s.C k (mon e) = mon (offK k e) *
      zk k (exchPoly s.B s.C k) ^ e.1 k :=
  xkSubst_mon' (exchPoly_ne_zero _ _ k) (exchPoly_kfree _ hk) e

lemma exchSubst_mon_of_eq_zero (s : Seed n) {k : Fin n} (hk : s.B k k = 0) {e : LExp n}
    (he : e.1 k = 0) : exchSubst s.B s.C k (mon e) = mon e := by
  rw [exchSubst_mon' s hk, he, zpow_zero, mul_one, offK_of_eq_zero he]

lemma zk_mem (s : Seed n) (k : Fin n) : zk k (exchPoly s.B s.C k) ∈ Dsub n := by
  rw [zk, ← iD_PZ_col, ← mon_dx, div_eq_mul_inv, ← mon_neg, ← iD_tz]
  exact (Dsub n).mul_mem (iD_mem _) (iD_mem _)

lemma zk_eq_iD (s : Seed n) (k : Fin n) :
    zk k (exchPoly s.B s.C k) = iD (PZ (col s k) * tz (-dx k)) := by
  rw [zk, map_mul, iD_PZ_col, iD_tz, mon_neg, mon_dx, div_eq_mul_inv]

lemma zk_ne_zero (s : Seed n) (k : Fin n) : zk k (exchPoly s.B s.C k) ≠ 0 :=
  div_ne_zero (algebraMap_LPoly_ne_zero (exchPoly_ne_zero _ _ k)) (xinit_ne_zero k)

end QuiverMutation.Laurent
