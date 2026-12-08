import QuiverMutation.Laurent.CoeffFree

/-!
# `F`-polynomials (FZ IV, Def. 3.3, Prop. 3.6 second half, Props. 5.1 and 5.2)

For the cluster algebra with principal coefficients at a skew-symmetric `B⁰`, the `F`-polynomial
`F_{ℓ;t}` is the rational function `X_{ℓ;t}(1, …, 1; y_1, …, y_n)` obtained from the cluster
variable `X_{ℓ;t}` by specialising all `x_i` to `1` [FZ IV, Def. 3.3].

* `IsValueAtOne w f`: `f ∈ ℚ(x, y)` is the value of the rational function `w` at `x = 1`, i.e.
  `w = p / q` with `p, q ∈ ℚ[x^{±1}, y^{±1}]`, `q(1, y) ≠ 0` and `f = p(1, y) / q(1, y)`; the value
  is unique when it exists (`IsValueAtOne.unique`).
* `Fpoly B⁰ ks ℓ ∈ ℤ[y_1, …, y_n]` (`MvPolynomial (Fin n) ℤ`): the specialisation `x ↦ 1` of the
  (unique) Laurent representative `lrep B⁰ ks ℓ ∈ ℤ[x^{±1}; y]` of `X_{ℓ;ks}` (which exists by the
  Laurent phenomenon). `isValueAtOne_Fpoly`: its image `iY (Fpoly …)` in `ℚ(x, y)` is the value of
  `X_{ℓ;ks}` at `x = 1`; hence **`F_{ℓ;t} ∈ ℤ[y]`** (`valueAtOne_mem_polyY`, [FZ IV, Prop. 3.6]).
* [FZ IV, Prop. 5.1]: `Fpoly_nil`, `Fpoly_append_ne`, `Fpoly_append_self` (the recurrence in the
  product form `F_{k;t'} F_{k;t} = …`), `Fpoly_ne_zero`, and `Fpoly_unique` (the recurrence
  determines the `F`-polynomials).
* [FZ IV, Prop. 5.2]: no `y_j` divides `F_{ℓ;t}` (`not_X_dvd_Fpoly`), from the positivity
  invariant `Pos` of `Poly.lean`.

[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
arXiv:math/0602259 (`docs/papers/fomin-zelevinsky-IV-math0602259/ca4.tex`, Def. 3.3 l. 1082,
Prop. 3.6 l. 1248, Prop. 5.1 l. 1938, Prop. 5.2 l. 1995).
-/

namespace QuiverMutation.Laurent

open QuiverMutation QuiverMutation.FK AddMonoidAlgebra

variable {n : ℕ}

/-! ### The value of a rational function at `x = 1` -/

/-- `(a, h) ↦ (0, h)`. -/
def yproj : LExp n →+ LExp n := (AddMonoidHom.inr _ _).comp (AddMonoidHom.snd _ _)

/-- The specialisation `x ↦ 1` on Laurent polynomials, with values in `ℚ(y) ⊆ ℚ(x, y)`. -/
noncomputable def sp1 : LPoly n →+* Amb n :=
  (algebraMap (LPoly n) (Amb n)).comp (mapDomainRingHom ℚ yproj)

/-- `f` is the value at `x_1 = ⋯ = x_n = 1` of the rational function `w`: `w = p / q` with
`q(1, y) ≠ 0` and `f = p(1, y) / q(1, y)`. -/
def IsValueAtOne (w f : Amb n) : Prop :=
  ∃ p q : LPoly n, sp1 q ≠ 0 ∧ w * algebraMap (LPoly n) (Amb n) q = algebraMap (LPoly n) (Amb n) p ∧
    f * sp1 q = sp1 p

/-- The value at `x = 1` does not depend on the representation `w = p / q`. -/
theorem IsValueAtOne.unique {w f f' : Amb n} (h : IsValueAtOne w f) (h' : IsValueAtOne w f') :
    f = f' := by
  obtain ⟨p, q, hq, e1, e2⟩ := h
  obtain ⟨p', q', hq', e1', e2'⟩ := h'
  have hpq : p * q' = p' * q := by
    apply algebraMap_LPoly_injective
    rw [map_mul, map_mul, ← e1, ← e1']; ring
  have := congrArg sp1 hpq
  rw [map_mul, map_mul, ← e2, ← e2'] at this
  have h2 : (f - f') * (sp1 q * sp1 q') = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 (mul_ne_zero hq hq')

/-! ### `ℤ[y]` and the specialisation `x ↦ 1` on `ℤ[x^{±1}; y]` -/

/-- `(a, h) ↦ h`. -/
noncomputable def yexpF : PExp n →+ (Fin n →₀ ℕ) where
  toFun e := Finsupp.equivFunOnFinite.symm e.2
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- The specialisation `x ↦ 1`: `ℤ[x^{±1}; y] → ℤ[y]`. -/
noncomputable def rho1 : SZ n →+* MvPolynomial (Fin n) ℤ := mapDomainRingHom ℤ yexpF

lemma rho1_single (e : PExp n) (c : ℤ) :
    rho1 (single e c) = MvPolynomial.monomial (yexpF e) c := by
  simp [rho1, MvPolynomial.monomial, AddMonoidAlgebra.lsingle_apply]

/-- `ℤ[y_1, …, y_n] → ℚ(x, y)`. -/
noncomputable def iY : MvPolynomial (Fin n) ℤ →+* Amb n :=
  (MvPolynomial.aeval (fun j : Fin n => ymon (Pi.single j 1))).toRingHom

/-- **The subring `ℤ[y_1, …, y_n]` of `ℚ(x, y)`.** -/
noncomputable def polyRingY (n : ℕ) : Subring (Amb n) := (iY (n := n)).range

lemma prod_X_pow (α : Fin n → ℕ) :
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : ℤ) =
      ∏ j, MvPolynomial.X j ^ α j := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

lemma iY_monomial (α : Fin n → ℕ) (c : ℤ) :
    iY (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) c) =
      (c : Amb n) * ymon (fun j => (α j : ℤ)) := by
  simp only [iY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_monomial,
    eq_intCast]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ymon_natCast]
  rfl

/-- `ℤ[x^{±1}; y] → ℚ[x^{±1}, y^{±1}]`; `iS` factors through it. -/
noncomputable def toL : SZ n →+* LPoly n :=
  (mapRingHom (LExp n) (Int.castRingHom ℚ)).comp (mapDomainRingHom ℤ pincl)

lemma iS_eq_algebraMap (g : SZ n) : iS g = algebraMap (LPoly n) (Amb n) (toL g) := rfl

lemma sp1_toL (g : SZ n) : sp1 (toL g) = iY (rho1 g) := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single e c =>
    rw [rho1_single, show yexpF e = Finsupp.equivFunOnFinite.symm e.2 from rfl, iY_monomial]
    have : sp1 (toL (single e c)) = iD (single (yproj (pincl e)) c) := by
      simp [sp1, toL, iD]
    rw [this, iD_single]
    rfl

/-! ### The Laurent representative and the `F`-polynomial -/

/-- The Laurent representative of `X_{ℓ;ks}` in `ℤ[x^{±1}; y]` (unique: `lrep_eq`). -/
noncomputable def lrep (B0 : Mat n) (ks : List (Fin n)) (l : Fin n) : SZ n :=
  Classical.epsilon fun g : SZ n => iS g = (clusOf B0 ks).x l

lemma iS_lrep {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    iS (lrep B0 ks l) = (clusOf B0 ks).x l := by
  have h : ∃ g : SZ n, iS g = (clusOf B0 ks).x l := laurent_phenomenon hB0 ⟨ks, l, rfl⟩
  exact Classical.epsilon_spec h

lemma lrep_eq {B0 : Mat n} (hB0 : IsSkew B0) {ks : List (Fin n)} {l : Fin n} {g : SZ n}
    (hg : iS g = (clusOf B0 ks).x l) : lrep B0 ks l = g :=
  iS_injective ((iS_lrep hB0 ks l).trans hg.symm)

/-- **The `F`-polynomial** `F_{ℓ;ks} ∈ ℤ[y_1, …, y_n]` [FZ IV, Def. 3.3]: the specialisation
`x_1 = ⋯ = x_n = 1` of the cluster variable `X_{ℓ;ks}` (see `isValueAtOne_Fpoly`). -/
noncomputable def Fpoly (B0 : Mat n) (ks : List (Fin n)) (l : Fin n) : MvPolynomial (Fin n) ℤ :=
  rho1 (lrep B0 ks l)

/-- `iY (F_{ℓ;ks})` is the value of the rational function `X_{ℓ;ks}` at `x = 1` [FZ IV,
Def. 3.3]. -/
theorem isValueAtOne_Fpoly {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    IsValueAtOne ((clusOf B0 ks).x l) (iY (Fpoly B0 ks l)) :=
  ⟨toL (lrep B0 ks l), 1, by rw [map_one]; exact one_ne_zero,
    by rw [map_one, mul_one, ← iS_eq_algebraMap, iS_lrep hB0],
    by rw [map_one, mul_one, sp1_toL]; rfl⟩

/-- **[FZ IV, Prop. 3.6], second half**: for every skew-symmetric `B⁰`, the `F`-polynomial
`F_{ℓ;t} = X_{ℓ;t}(1, …, 1; y)` of every cluster variable of the cluster algebra with principal
coefficients at `B⁰` lies in `ℤ[y_1, …, y_n]`. -/
theorem valueAtOne_mem_polyY {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n)
    {f : Amb n} (hf : IsValueAtOne ((clusOf B0 ks).x l) f) : f ∈ polyRingY n := by
  rw [hf.unique (isValueAtOne_Fpoly hB0 ks l)]
  exact ⟨_, rfl⟩

/-! ### The recurrence [FZ IV, Prop. 5.1] -/

lemma lrep_nil {B0 : Mat n} (hB0 : IsSkew B0) (l : Fin n) :
    lrep B0 [] l = tsz (Pi.single l 1, 0) := by
  refine lrep_eq hB0 ?_
  rw [iS_tsz]; rfl

lemma lrep_append_ne {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) {k l : Fin n}
    (hl : l ≠ k) : lrep B0 (ks ++ [k]) l = lrep B0 ks l := by
  refine lrep_eq hB0 ?_
  rw [iS_lrep hB0, clusOf_append_singleton]
  simp only [CSeed.mutate, Function.update_of_ne hl]

/-- The exchange relation in `ℤ[x^{±1}; y]`: `X_{k;t'} X_{k;t} = y^{[c_k]₊} ∏ X_i^{[b_ik]₊} +
y^{[−c_k]₊} ∏ X_i^{[−b_ik]₊}`. -/
lemma lrep_append_self {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (k : Fin n) :
    lrep B0 (ks ++ [k]) k * lrep B0 ks k = exchSZ (seedOf B0 ks) (lrep B0 ks) k := by
  apply iS_injective
  have hx0 : (clusOf B0 ks).x k ≠ 0 := clusOf_x_ne_zero hB0 ks k
  rw [map_mul, iS_lrep hB0, iS_lrep hB0, ← clusOf_s, iS_exchSZ _ _ (iS_lrep hB0 ks),
    clusOf_append_singleton]
  simp only [CSeed.mutate, Function.update_self]
  field_simp

lemma rho1_yS (α : Fin n → ℕ) : rho1 (yS α) = ∏ j, MvPolynomial.X j ^ α j := by
  rw [yS, tsz, rho1_single, ← prod_X_pow]; rfl

/-- `F_{ℓ;t₀} = 1` [FZ IV, (5.1)]. -/
theorem Fpoly_nil {B0 : Mat n} (hB0 : IsSkew B0) (l : Fin n) : Fpoly B0 [] l = 1 := by
  rw [Fpoly, lrep_nil hB0, tsz, rho1_single]
  have : yexpF ((Pi.single l 1, 0) : PExp n) = 0 := by ext; simp [yexpF]
  rw [this]
  exact MvPolynomial.C_1

/-- `F_{ℓ;t'} = F_{ℓ;t}` for `ℓ ≠ k` [FZ IV, (5.2)]. -/
theorem Fpoly_append_ne {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) {k l : Fin n}
    (hl : l ≠ k) : Fpoly B0 (ks ++ [k]) l = Fpoly B0 ks l := by
  rw [Fpoly, Fpoly, lrep_append_ne hB0 ks hl]

/-- **The `F`-polynomial recurrence** [FZ IV, Prop. 5.1, (5.3)], in product form:
`F_{k;t'} F_{k;t} = ∏_j y_j^{[c_jk]₊} ∏_i F_{i;t}^{[b_ik]₊} + ∏_j y_j^{[−c_jk]₊} ∏_i
F_{i;t}^{[−b_ik]₊}`, where `(B; C)` is the extended exchange matrix of `t = ks`. -/
theorem Fpoly_append_self {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (k : Fin n) :
    Fpoly B0 (ks ++ [k]) k * Fpoly B0 ks k =
      (∏ j, MvPolynomial.X j ^ (pos ((seedOf B0 ks).C j k)).toNat) *
          ∏ i, Fpoly B0 ks i ^ (pos (mutateSeq ks B0 i k)).toNat +
        (∏ j, MvPolynomial.X j ^ (pos (-(seedOf B0 ks).C j k)).toNat) *
          ∏ i, Fpoly B0 ks i ^ (pos (-mutateSeq ks B0 i k)).toNat := by
  have h := congrArg rho1 (lrep_append_self hB0 ks k)
  simp only [map_mul, exchSZ, map_add, map_prod, map_pow, rho1_yS, seedOf_B] at h
  exact h

lemma aug_lrep_pos {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    0 < aug (lrep B0 ks l) := by
  obtain ⟨g, hg, -, hpos⟩ := cf_specialise hB0 ks l
  rwa [lrep_eq hB0 hg]

lemma eval_one_rho1 (g : SZ n) : MvPolynomial.eval (fun _ => (1 : ℤ)) (rho1 g) = aug g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single e c => rw [rho1_single, MvPolynomial.eval_monomial, aug_single]; simp

/-- `F_{ℓ;t}(1, …, 1) > 0`; in particular `F_{ℓ;t} ≠ 0`, so the recurrence can be solved for
`F_{k;t'}`. -/
theorem Fpoly_eval_one_pos {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    0 < MvPolynomial.eval (fun _ => (1 : ℤ)) (Fpoly B0 ks l) := by
  rw [Fpoly, eval_one_rho1]; exact aug_lrep_pos hB0 ks l

theorem Fpoly_ne_zero {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    Fpoly B0 ks l ≠ 0 := by
  intro h
  have := Fpoly_eval_one_pos hB0 ks l
  rw [h, map_zero] at this
  exact lt_irrefl _ this

/-- **[FZ IV, Prop. 5.1]: the `F`-polynomials are uniquely determined** by the initial
conditions `F_{ℓ;t₀} = 1` and the recurrence. -/
theorem Fpoly_unique {B0 : Mat n} (hB0 : IsSkew B0)
    (G : List (Fin n) → Fin n → MvPolynomial (Fin n) ℤ) (h0 : ∀ l, G [] l = 1)
    (h1 : ∀ ks k l, l ≠ k → G (ks ++ [k]) l = G ks l)
    (h2 : ∀ ks k, G (ks ++ [k]) k * G ks k =
      (∏ j, MvPolynomial.X j ^ (pos ((seedOf B0 ks).C j k)).toNat) *
          ∏ i, G ks i ^ (pos (mutateSeq ks B0 i k)).toNat +
        (∏ j, MvPolynomial.X j ^ (pos (-(seedOf B0 ks).C j k)).toNat) *
          ∏ i, G ks i ^ (pos (-mutateSeq ks B0 i k)).toNat)
    (ks : List (Fin n)) : G ks = Fpoly B0 ks := by
  induction ks using List.reverseRecOn with
  | nil => funext l; rw [h0, Fpoly_nil hB0]
  | append_singleton ks k ih =>
    funext l
    by_cases hl : l = k
    · subst hl
      have e := h2 ks l
      rw [ih, ← Fpoly_append_self hB0] at e
      exact mul_right_cancel₀ (Fpoly_ne_zero hB0 ks l) e
    · rw [h1 ks k l hl, Fpoly_append_ne hB0 ks hl, ih]

/-! ### No `y_j` divides `F_{ℓ;t}` [FZ IV, Prop. 5.2] -/

lemma eps_lrep_pos {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) (j : Fin n) :
    0 < eps j (lrep B0 ks l) := by
  obtain ⟨p, q, hp, hq, e⟩ := pos_clusOf hB0 ks l
  have key : lrep B0 ks l * q = p := by
    apply iS_injective; rw [map_mul, iS_lrep hB0]; exact e
  have := congrArg (eps j) key
  rw [map_mul] at this
  have h1 := hp j
  have h2 := hq j
  rw [← this] at h1
  exact pos_of_mul_pos_left h1 h2.le

lemma eval_rho1_update (j : Fin n) (g : SZ n) :
    MvPolynomial.eval (Function.update (fun _ => (1 : ℤ)) j 0) (rho1 g) = eps j g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single e c =>
    rw [rho1_single, MvPolynomial.eval_monomial, eps_single,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Fintype.prod_eq_single j (fun i hi => by simp [Function.update_of_ne hi])]
    simp only [yexpF, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.coe_equivFunOnFinite_symm,
      Function.update_self]
    split_ifs with h
    · rw [h, pow_zero, mul_one]
    · rw [zero_pow h, mul_zero]

/-- **[FZ IV, Prop. 5.2]**: no `F`-polynomial is divisible by any `y_j`; indeed
`F_{ℓ;t}(1, …, 1, 0, 1, …, 1) > 0` (`0` in position `j`). -/
theorem not_X_dvd_Fpoly {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l j : Fin n) :
    ¬ MvPolynomial.X j ∣ Fpoly B0 ks l := by
  rintro ⟨G, hG⟩
  have h := eps_lrep_pos hB0 ks l j
  rw [← eval_rho1_update, ← Fpoly, hG, map_mul, MvPolynomial.eval_X, Function.update_self,
    zero_mul] at h
  exact lt_irrefl _ h

end QuiverMutation.Laurent
