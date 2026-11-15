import QuiverMutation.GMat
import Mathlib

/-!
# The cluster algebra with principal coefficients

The concrete cluster algebra of Fomin–Zelevinsky [FZ IV, §2–3], in the notation of Fu–Keller
[FK, §2.1]: for a skew-symmetric `B⁰`, the extended exchange matrix is `B̃ = (B⁰; I)` (`2n × n`),
the frozen variables are `y_1, …, y_n`, and the ambient field is `ℚ(x_1, …, x_n, y_1, …, y_n)`
(`Amb`, the fraction field of the Laurent polynomial ring `LPoly`). A seed (`CSeed`) is an extended
exchange matrix (the top half `B` and the bottom half `C` of `Seed`) with a cluster `x`. Mutation
at `k` is matrix mutation of `B̃` (`Seed.mutate`) together with the exchange relation [FK, §2.1]
`x'_k x_k = ∏_{i=1}^{2n} x_i^{[b̃_ik]_+} + ∏_{i=1}^{2n} x_i^{[-b̃_ik]_+}`, where `x_{n+j} = y_j` and
`b̃_{n+j,k} = c_jk` (`CSeed.exch`).

**`g`-vectors** [FZ IV, §7], as recalled in [FK, §4.2]: with `ŷ_{j;t} = ∏_{i=1}^{2n} x_{i;t}^{b̃^t_ij}`
(`CSeed.yhat`), an element `z` has `g`-vector `g` with respect to the seed `t` (`HasGVecAt`) if
`z = R(ŷ_{1;t}, …, ŷ_{n;t}) ∏_{i=1}^{2n} x_{i;t}^{a_i}` with `R` primitive (a ratio of two polynomials
not divisible by any variable, `Prim`) and `g = (a_1, …, a_n)` [FZ IV, Def. 7.10]. The presentation
is unique [FZ IV, Prop. 7.8]; we prove this at the initial seed (`hasGVecAt_init_unique`), which is
the only place it is used.

[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007)
(arXiv:math/0602259; `docs/papers/fomin-zelevinsky-IV-math0602259/ca4.tex`, §7, l. 3200–3290).
[FK] C. Fu, B. Keller, *On cluster algebras with coefficients and 2-Calabi-Yau categories*,
Trans. AMS 362 (2010) (arXiv:0710.3152; `docs/papers/fu-keller-0710.3152`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Exponent vectors `(a, h)` of the Laurent monomials `x^a y^h`. -/
abbrev LExp (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ)

/-- Laurent polynomials in `x_1, …, x_n, y_1, …, y_n` with rational coefficients. -/
abbrev LPoly (n : ℕ) := AddMonoidAlgebra ℚ (LExp n)

/-- The ambient field `ℚ(x_1, …, x_n, y_1, …, y_n)`. -/
abbrev Amb (n : ℕ) := FractionRing (LPoly n)

/-- The Laurent monomial `x^a y^h` in `LPoly`. -/
noncomputable def lmon (e : LExp n) : LPoly n := AddMonoidAlgebra.single e 1

/-- The Laurent monomial `x^a y^h` in the ambient field. -/
noncomputable def mon (e : LExp n) : Amb n := algebraMap (LPoly n) (Amb n) (lmon e)

lemma lmon_add (e f : LExp n) : lmon (e + f) = lmon e * lmon f := by
  simp [lmon, AddMonoidAlgebra.single_mul_single]

lemma mon_add (e f : LExp n) : mon (e + f) = mon e * mon f := by
  simp [mon, lmon_add]

lemma mon_zero : mon (0 : LExp n) = 1 := by
  simp [mon, lmon, ← AddMonoidAlgebra.one_def]

lemma lmon_ne_zero (e : LExp n) : lmon e ≠ 0 := by
  simp [lmon]

lemma algebraMap_LPoly_injective : Function.Injective (algebraMap (LPoly n) (Amb n)) :=
  IsFractionRing.injective _ _

lemma algebraMap_LPoly_ne_zero {f : LPoly n} (hf : f ≠ 0) : algebraMap (LPoly n) (Amb n) f ≠ 0 :=
  fun h => hf (algebraMap_LPoly_injective (by rw [h, map_zero]))

lemma mon_ne_zero (e : LExp n) : mon e ≠ 0 := algebraMap_LPoly_ne_zero (lmon_ne_zero e)

lemma mon_neg (e : LExp n) : mon (-e) = (mon e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← mon_add, neg_add_cancel, mon_zero]

lemma mon_zsmul (z : ℤ) (e : LExp n) : mon (z • e) = mon e ^ z := by
  induction z using Int.induction_on with
  | zero => simp [mon_zero]
  | succ k ih => rw [add_smul, one_smul, mon_add, ih, zpow_add_one₀ (mon_ne_zero e)]
  | pred k ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, mon_add, mon_neg, ih, ← div_eq_mul_inv,
      zpow_sub_one₀ (mon_ne_zero e), div_eq_mul_inv]

lemma mon_sum (s : Finset (Fin n)) (e : Fin n → LExp n) :
    mon (∑ i ∈ s, e i) = ∏ i ∈ s, mon (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mon_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, mon_add, ih]

/-- The initial cluster variable `x_i`. -/
noncomputable def xinit (i : Fin n) : Amb n := mon (Pi.single i 1, 0)

/-- The frozen monomial `y^h`. -/
noncomputable def ymon (h : Vec n) : Amb n := mon (0, h)

lemma ymon_add (h h' : Vec n) : ymon (h + h') = ymon h * ymon h' := by
  rw [ymon, ymon, ymon, ← mon_add]; simp

lemma ymon_zero : ymon (0 : Vec n) = 1 := mon_zero

lemma ymon_ne_zero (h : Vec n) : ymon h ≠ 0 := mon_ne_zero _

/-- `∏ x_i^{a_i} = x^a`. -/
lemma prod_xv_zpow (a : Vec n) : ∏ i, xinit i ^ a i = mon (a, 0) := by
  classical
  simp only [xinit, ← mon_zsmul, ← mon_sum]
  congr 1
  ext j
  · simp only [Prod.smul_mk, smul_zero, Prod.fst_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp [Prod.snd_sum]

/-! ### Seeds and mutation -/

/-- A seed of the cluster algebra with principal coefficients: an extended exchange matrix
(`s.B` on top of `s.C`) and a cluster `x`. -/
structure CSeed (n : ℕ) where
  s : Seed n
  x : Fin n → Amb n

/-- The exchange binomial `∏_{i=1}^{2n} x_i^{[b̃_ik]_+} + ∏_{i=1}^{2n} x_i^{[-b̃_ik]_+}` [FK, §2.1],
with `x_{n+j} = y_j` and `b̃_{n+j,k} = c_jk`. -/
noncomputable def CSeed.exch (t : CSeed n) (k : Fin n) : Amb n :=
  ymon (fun j => pos (t.s.C j k)) * ∏ i, t.x i ^ pos (t.s.B i k) +
    ymon (fun j => pos (-t.s.C j k)) * ∏ i, t.x i ^ pos (-t.s.B i k)

/-- Seed mutation at `k` [FK, §2.1]: matrix mutation and the exchange relation. -/
noncomputable def CSeed.mutate (k : Fin n) (t : CSeed n) : CSeed n :=
  ⟨t.s.mutate k, Function.update t.x k (t.exch k / t.x k)⟩

/-- The seed reached from the initial seed `((B⁰; I), (x_1, …, x_n))` along `ks`. -/
noncomputable def clusOf (B0 : Mat n) (ks : List (Fin n)) : CSeed n :=
  ks.foldl (fun t k => t.mutate k) ⟨⟨B0, 1⟩, xinit⟩

/-- The cluster variables: the elements of the clusters [FK, §2.1]. -/
def IsClusterVar (B0 : Mat n) (z : Amb n) : Prop := ∃ (ks : List (Fin n)) (l : Fin n),
  z = (clusOf B0 ks).x l

lemma clusOf_nil (B0 : Mat n) : clusOf B0 [] = ⟨⟨B0, 1⟩, xinit⟩ := rfl

lemma clusOf_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    clusOf B0 (ks ++ [k]) = (clusOf B0 ks).mutate k := by
  simp [clusOf, List.foldl_append]

lemma foldl_cseed_s (ks : List (Fin n)) (t : CSeed n) :
    (ks.foldl (fun t k => t.mutate k) t).s = ks.foldl (fun t k => t.mutate k) t.s := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => exact ih (t.mutate k)

@[simp] lemma clusOf_s (B0 : Mat n) (ks : List (Fin n)) : (clusOf B0 ks).s = seedOf B0 ks :=
  foldl_cseed_s ks _

/-! ### `g`-vectors -/

/-- `ŷ_{j;t} = ∏_{i=1}^{2n} x_{i;t}^{b̃^t_ij} = y^{c_j} ∏_{i=1}^n x_{i;t}^{b_ij}` [FZ IV, (7.?)],
[FK, §4.2]. -/
noncomputable def CSeed.yhat (t : CSeed n) (j : Fin n) : Amb n :=
  ymon (fun i => t.s.C i j) * ∏ i, t.x i ^ t.s.B i j

/-- A polynomial is primitive if it is not divisible by any variable [FZ IV, §7]. -/
def Prim (P : MvPolynomial (Fin n) ℚ) : Prop := ∀ i, ¬ MvPolynomial.X i ∣ P

/-- **`g`-vectors** [FZ IV, Def. 7.10], [FK, §4.2]: `z = R(ŷ_{1;t}, …, ŷ_{n;t}) ∏_{i=1}^{2n}
x_{i;t}^{a_i}` with `R = P / Q` primitive (`Q(ŷ) ≠ 0`, automatic as the `ŷ_{j;t}` are algebraically
independent), the frozen exponents `a_{n+j}` being `h_j`, and `g = (a_1, …, a_n)`. -/
def HasGVecAt (t : CSeed n) (z : Amb n) (g : Vec n) : Prop :=
  ∃ P Q : MvPolynomial (Fin n) ℚ, Prim P ∧ Prim Q ∧ MvPolynomial.aeval t.yhat Q ≠ 0 ∧
    ∃ h : Vec n, z = MvPolynomial.aeval t.yhat P / MvPolynomial.aeval t.yhat Q *
      (∏ i, t.x i ^ g i) * ymon h

/-! ### Primitive polynomials -/

lemma prim_of_constantCoeff {P : MvPolynomial (Fin n) ℚ} (h : MvPolynomial.constantCoeff P ≠ 0) :
    Prim P := by
  rintro i ⟨q, rfl⟩
  apply h; simp

lemma prim_one : Prim (1 : MvPolynomial (Fin n) ℚ) := prim_of_constantCoeff (by simp)

lemma Prim.mul {P Q : MvPolynomial (Fin n) ℚ} (hP : Prim P) (hQ : Prim Q) : Prim (P * Q) := by
  intro i h
  rcases (MvPolynomial.X_prime (σ := Fin n) (R := ℚ) (i := i)).2.2 P Q h with h | h
  · exact hP i h
  · exact hQ i h

lemma Prim.ne_zero {P : MvPolynomial (Fin n) ℚ} (hP : Prim P) (i : Fin n) : P ≠ 0 := by
  rintro rfl; exact hP i (dvd_zero _)

/-- A primitive polynomial has, for each `i`, a monomial not involving `u_i`. -/
lemma Prim.exists_support {P : MvPolynomial (Fin n) ℚ} (hP : Prim P) (i : Fin n) :
    ∃ m ∈ P.support, m i = 0 := by
  have h := hP i
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero] at h
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 h
  have hle : ¬ Finsupp.single i 1 ≤ m := by
    intro hle
    apply hm
    show MvPolynomial.coeff m (P.modMonomial _) = 0
    exact MvPolynomial.coeff_modMonomial_of_le _ hle
  refine ⟨m, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff]
    have := MvPolynomial.coeff_modMonomial_of_not_le (s' := m) P hle
    change MvPolynomial.coeff m _ ≠ 0 at hm
    rwa [this] at hm
  · by_contra hmi
    apply hle
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]

/-! ### Uniqueness of the `g`-vector at the initial seed [FZ IV, Prop. 7.8] -/

/-- The exponent of `ŷ^m` at the initial seed: `ŷ_j = x^{b⁰_j} y_j`. -/
def yexp (B0 : Mat n) : (Fin n →₀ ℕ) →+ LExp n where
  toFun m := (fun i => ∑ j, B0 i j * (m j : ℤ), fun j => (m j : ℤ))
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [mul_add, Finset.sum_add_distrib]

lemma yexp_injective (B0 : Mat n) : Function.Injective (yexp B0) := by
  intro a b h
  ext j
  have := congrFun (congrArg Prod.snd h) j
  simp only [yexp, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  exact_mod_cast this

/-- Evaluation at the initial `ŷ` lands in `LPoly`: `P(ŷ) = Σ_m P_m x^{B⁰m} y^m`. -/
noncomputable def evalYhat (B0 : Mat n) : MvPolynomial (Fin n) ℚ →+* LPoly n :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (yexp B0)

lemma yhat_init (B0 : Mat n) (j : Fin n) :
    (clusOf B0 []).yhat j = mon (yexp B0 (Finsupp.single j 1)) := by
  classical
  simp only [CSeed.yhat, clusOf_nil, ymon]
  rw [show (∏ i, xinit i ^ B0 i j) = mon (fun i => B0 i j, 0) from prod_xv_zpow _, ← mon_add]
  congr 1
  ext i
  · simp [yexp, Finsupp.single_apply]
  · simp [yexp, Finsupp.single_apply, one_apply, eq_comm]

lemma aeval_yhat_init (B0 : Mat n) (P : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.aeval (clusOf B0 []).yhat P = algebraMap (LPoly n) (Amb n) (evalYhat B0 P) := by
  have : (MvPolynomial.aeval (R := ℚ) (clusOf B0 []).yhat).toRingHom =
      (algebraMap (LPoly n) (Amb n)).comp (evalYhat B0) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, RingHom.coe_comp,
        Function.comp_apply, evalYhat, AddMonoidAlgebra.mapDomainRingHom_apply]
      rw [MvPolynomial.C_apply, MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply,
        AddMonoidAlgebra.mapDomain_single, map_zero,
        IsScalarTower.algebraMap_apply ℚ (LPoly n) (Amb n)]
      simp [AddMonoidAlgebra.coe_algebraMap]
    · intro j
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, RingHom.coe_comp,
        Function.comp_apply, evalYhat, AddMonoidAlgebra.mapDomainRingHom_apply, yhat_init]
      rw [MvPolynomial.X, MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply,
        AddMonoidAlgebra.mapDomain_single]
      rfl
  exact congrArg (fun f => f P) this

lemma support_evalYhat_mul_lmon (B0 : Mat n) (P : MvPolynomial (Fin n) ℚ) (e : LExp n) :
    (evalYhat B0 P * lmon e).support = (P.support.image (yexp B0)).map (addRightEmbedding e) := by
  classical
  rw [lmon, AddMonoidAlgebra.support_mul_single _ _ (by simp)]
  congr 1
  simp only [evalYhat, AddMonoidAlgebra.mapDomainRingHom_apply]
  exact Finsupp.mapDomain_support_of_injective (yexp_injective B0) _

/-- **[FZ IV, Prop. 7.8]** at the initial seed: the `g`-vector is unique. -/
theorem hasGVecAt_init_unique {B0 : Mat n} {z : Amb n} {g g' : Vec n}
    (hg : HasGVecAt (clusOf B0 []) z g) (hg' : HasGVecAt (clusOf B0 []) z g') : g = g' := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  obtain ⟨P, Q, hP, hQ, hQ0, h, hz⟩ := hg
  obtain ⟨P', Q', hP', hQ', hQ0', h', hz'⟩ := hg'
  simp only [aeval_yhat_init] at hz hz' hQ0 hQ0'
  simp only [clusOf_nil] at hz hz'
  rw [prod_xv_zpow, ymon, mul_assoc, ← mon_add] at hz hz'
  set A := algebraMap (LPoly n) (Amb n)
  -- clear denominators
  have key : evalYhat B0 (P * Q') * lmon ((g, 0) + (0, h)) =
      evalYhat B0 (P' * Q) * lmon ((g', 0) + (0, h')) := by
    have e := hz.symm.trans hz'
    apply algebraMap_LPoly_injective
    simp only [map_mul]
    field_simp at e
    simp only [mon] at e
    linear_combination e
  set F := P * Q'
  set F' := P' * Q
  have hF : Prim F := hP.mul hQ'
  have hF' : Prim F' := hP'.mul hQ
  have hsupp := congrArg Finsupp.support key
  rw [support_evalYhat_mul_lmon, support_evalYhat_mul_lmon] at hsupp
  have mem : ∀ m ∈ F.support, ∃ m' ∈ F'.support,
      yexp B0 m + ((g, 0) + (0, h)) = yexp B0 m' + ((g', 0) + (0, h')) := by
    intro m hm
    have : yexp B0 m + ((g, 0) + (0, h)) ∈
        (F'.support.image (yexp B0)).map (addRightEmbedding ((g', 0) + (0, h'))) := by
      rw [← hsupp]; simp only [Finset.mem_map, Finset.mem_image, addRightEmbedding_apply]
      exact ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    simp only [Finset.mem_map, Finset.mem_image, addRightEmbedding_apply] at this
    obtain ⟨_, ⟨m', hm', rfl⟩, he⟩ := this
    exact ⟨m', hm', he.symm⟩
  have mem' : ∀ m ∈ F'.support, ∃ m' ∈ F.support,
      yexp B0 m + ((g', 0) + (0, h')) = yexp B0 m' + ((g, 0) + (0, h)) := by
    intro m hm
    have : yexp B0 m + ((g', 0) + (0, h')) ∈
        (F.support.image (yexp B0)).map (addRightEmbedding ((g, 0) + (0, h))) := by
      rw [hsupp]; simp only [Finset.mem_map, Finset.mem_image, addRightEmbedding_apply]
      exact ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    simp only [Finset.mem_map, Finset.mem_image, addRightEmbedding_apply] at this
    obtain ⟨_, ⟨m', hm', rfl⟩, he⟩ := this
    exact ⟨m', hm', he.symm⟩
  have snd : ∀ (m m' : Fin n →₀ ℕ) (a a' b b' : Vec n),
      yexp B0 m + ((a, 0) + (0, b)) = yexp B0 m' + ((a', 0) + (0, b')) →
      ∀ j, (m j : ℤ) + b j = m' j + b' j := by
    intro m m' a a' b b' he j
    have := congrFun (congrArg Prod.snd he) j
    simpa [yexp] using this
  -- the frozen exponents agree
  have hh : h = h' := by
    ext j
    obtain ⟨m, hm, hmj⟩ := hF.exists_support j
    obtain ⟨m', hm', he⟩ := mem m hm
    obtain ⟨p, hp, hpj⟩ := hF'.exists_support j
    obtain ⟨p', hp', he'⟩ := mem' p hp
    have h1 := snd _ _ _ _ _ _ he j
    have h2 := snd _ _ _ _ _ _ he' j
    rw [hmj] at h1; rw [hpj] at h2
    have : (0 : ℤ) ≤ m' j := by positivity
    have : (0 : ℤ) ≤ p' j := by positivity
    push_cast at h1 h2
    omega
  subst hh
  obtain ⟨m, hm⟩ : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hF.ne_zero ⟨0, hn⟩
  obtain ⟨m', -, he⟩ := mem m hm
  have hmm : m = m' := by
    apply yexp_injective B0
    ext j
    · have := snd _ _ _ _ _ _ he
      simp only [yexp, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      congr 1; ext l; congr 1; have := this l; omega
    · have := snd _ _ _ _ _ _ he j
      simp only [yexp, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; omega
  subst hmm
  ext i
  have := congrFun (congrArg Prod.fst he) i
  simpa using this

/-- The trivial presentation `x_{l;t} = x_{l;t}`: the `g`-vector of `x_{l;t}` w.r.t. `t` is `e_l`. -/
lemma hasGVecAt_self (t : CSeed n) (l : Fin n) : HasGVecAt t (t.x l) (simple l) := by
  classical
  refine ⟨1, 1, prim_one, prim_one, by simp, 0, ?_⟩
  rw [map_one, div_one, one_mul, ymon_zero, mul_one]
  rw [Finset.prod_eq_single l]
  · simp [simple]
  · intro b _ hb; simp [simple, Pi.single_apply, hb]
  · simp

/-! ### Mutation is an involution -/

lemma Seed.mutate_mutate (t : Seed n) (k : Fin n) : (t.mutate k).mutate k = t := by
  cases t with
  | mk B C =>
  simp only [Seed.mutate, Seed.mk.injEq]
  refine ⟨QuiverMutation.mutate_mutate k B, ?_⟩
  ext i j
  by_cases hj : j = k
  · subst hj; simp
  · simp only [if_neg hj, ↓reduceIte, neg_neg, mutate_apply_k_left]
    ring

lemma CSeed.exch_mutate (t : CSeed n) (k : Fin n) (hk : t.s.B k k = 0) :
    (t.mutate k).exch k = t.exch k := by
  classical
  have e : ∀ (b : Fin n → ℤ), b k = 0 →
      ∏ i, (t.mutate k).x i ^ b i = ∏ i, t.x i ^ b i := by
    intro b hb
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = k
    · subst hi; simp [hb]
    · simp [CSeed.mutate, Function.update_of_ne hi]
  have hpos0 : pos (0 : ℤ) = 0 := by simp [pos]
  simp only [CSeed.exch]
  rw [e (fun i => pos ((t.mutate k).s.B i k)) (by
      simp [CSeed.mutate, Seed.mutate, mutate_apply_k_left, hk, hpos0]),
    e (fun i => pos (-(t.mutate k).s.B i k)) (by
      simp [CSeed.mutate, Seed.mutate, mutate_apply_k_left, hk, hpos0])]
  simp only [CSeed.mutate, Seed.mutate, mutate_apply_k_right, ↓reduceIte, neg_neg]
  ring

lemma CSeed.mutate_mutate (t : CSeed n) (k : Fin n) (hk : t.s.B k k = 0) (hx : t.x k ≠ 0)
    (hex : t.exch k ≠ 0) : (t.mutate k).mutate k = t := by
  have h2 := CSeed.exch_mutate t k hk
  cases t with
  | mk s x =>
  simp only [CSeed.mutate] at h2 ⊢
  congr 1
  · exact Seed.mutate_mutate s k
  · rw [Function.update_idem]
    have : (⟨s.mutate k, Function.update x k ((⟨s, x⟩ : CSeed n).exch k / x k)⟩ : CSeed n).exch k /
        Function.update x k ((⟨s, x⟩ : CSeed n).exch k / x k) k = x k := by
      rw [h2, Function.update_self]
      field_simp
    rw [this, Function.update_eq_self]

end QuiverMutation
