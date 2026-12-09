import QuiverMutation.FZCount.CoeffFree

/-!
# FZCOUNT, transporting coefficient-free cluster variables along a mutation equivalence

For skew-symmetric `B⁰`, `B¹` with `mutateSeq p B⁰ = relabel σ B¹`, the seed `(B¹, u)` of the
coefficient-free pattern of `B⁰` (`u = x(p) ∘ σ⁻¹`) gives a substitution `substX u : ℤ[x^{±1}] → ℚ(x, y)`,
`x_i ↦ u_i`, which maps the coefficient-free cluster variables of `B¹` (as Laurent polynomials) to those of
`B⁰` (`subst_cf`). It is injective (`substX_injective`): the reverse substitution undoes it on polynomials
(no transcendence degree argument is needed). Hence **`#cf(B¹) ≤ #cf(B⁰)`** (`ncard_cf_le`).
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType QuiverMutation.Laurent AddMonoidAlgebra

variable {n : ℕ}

lemma iX_inj : Function.Injective (iX (n := n)) := by
  intro a b h
  apply Finsupp.mapDomain_injective (f := (xincl (n := n) : (Fin n → ℤ) → PExp n))
  · intro u v huv; simpa [xincl] using congrArg Prod.fst huv
  · exact iS_injective h

lemma iX_single_simple (i : Fin n) :
    iX (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : ℤ)) = xinit i := by
  rw [iX_single]; exact iS_tsz _

/-- Coefficient-free cluster variables are nonzero. -/
lemma cf_ne_zero {B : Mat n} (hB : IsSkew B) (ks : List (Fin n)) (l : Fin n) :
    (cfClusOf B ks).x l ≠ 0 := by
  obtain ⟨g, -, hg, hpos⟩ := cf_specialise hB ks l
  rw [← hg]; exact iX_ne_zero_of_aug hpos.ne'

/-! ### The substitution homomorphism -/

/-- `a ↦ ∏ u_i^{a_i}`. -/
noncomputable def monU (u : Fin n → (Amb n)ˣ) : Multiplicative (Fin n → ℤ) →* Amb n where
  toFun a := ∏ i, (u i : Amb n) ^ (Multiplicative.toAdd a i)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (Units.ne_zero _) _ _

/-- The substitution `x_i ↦ u_i` on Laurent polynomials. -/
noncomputable def substX (u : Fin n → (Amb n)ˣ) : XZ n →+* Amb n :=
  (AddMonoidAlgebra.lift ℤ (Amb n) (Fin n → ℤ) (monU u)).toRingHom

lemma substX_single (u : Fin n → (Amb n)ˣ) (a : Fin n → ℤ) (c : ℤ) :
    substX u (AddMonoidAlgebra.single a c) = (c : Amb n) * ∏ i, (u i : Amb n) ^ a i := by
  simp only [substX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single,
    Algebra.smul_def, eq_intCast]
  rfl

lemma substX_simple (u : Fin n → (Amb n)ˣ) (i : Fin n) :
    substX u (AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) (1 : ℤ)) = u i := by
  rw [substX_single, Int.cast_one, one_mul]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

/-! ### The coefficient-free pattern from an arbitrary seed -/

/-- The coefficient-free pattern from the seed `(B', u)`. -/
noncomputable def cfFrom (B' : Mat n) (u : Fin n → Amb n) (ks : List (Fin n)) : CSeed n :=
  ks.foldl (fun t k => t.mutate k) ⟨⟨B', 0⟩, u⟩

lemma cfFrom_snoc (B' : Mat n) (u : Fin n → Amb n) (ks : List (Fin n)) (k : Fin n) :
    cfFrom B' u (ks ++ [k]) = (cfFrom B' u ks).mutate k := by
  simp [cfFrom, List.foldl_append]

lemma cfFrom_s (B' : Mat n) (u : Fin n → Amb n) (ks : List (Fin n)) :
    (cfFrom B' u ks).s = (cfClusOf B' ks).s := by
  simp only [cfFrom, cfClusOf, foldl_cseed_s]

/-- The coefficient-free exchange relation for a seed with zero frozen part. -/
lemma cseed_mutate_x_of_C_zero (t : CSeed n) (ht : t.s.C = 0) (k : Fin n) :
    (t.mutate k).x = Function.update t.x k
      ((∏ i, t.x i ^ pos (t.s.B i k) + ∏ i, t.x i ^ pos (-t.s.B i k)) / t.x k) := by
  simp only [CSeed.mutate, CSeed.exch, ht, Matrix.zero_apply, neg_zero]
  have h0 : (fun _ : Fin n => pos 0) = (0 : Fin n → ℤ) := by funext j; simp [pos]
  rw [h0, ymon_zero, one_mul, one_mul]

lemma cfFrom_C (B' : Mat n) (u : Fin n → Amb n) (ks : List (Fin n)) : (cfFrom B' u ks).s.C = 0 := by
  rw [cfFrom_s, cfClusOf_C]

lemma foldl_cseed_perm (σ : Equiv.Perm (Fin n)) (L : List (Fin n)) (t : CSeed n) :
    L.foldl (fun t k => t.mutate k) (t.perm σ) = ((L.map σ).foldl (fun t k => t.mutate k) t).perm σ := by
  induction L generalizing t with
  | nil => rfl
  | cons k L ih => simp only [List.foldl_cons, List.map_cons, CSeed.mutate_perm, ih]

lemma cfClusOf_append_reverse {B : Mat n} (hB : IsSkew B) (ks L : List (Fin n)) :
    cfClusOf B (ks ++ L ++ L.reverse) = cfClusOf B ks := by
  induction L generalizing ks with
  | nil => simp
  | cons k L ih =>
    have e : ks ++ k :: L ++ (k :: L).reverse = (ks ++ [k]) ++ L ++ L.reverse ++ [k] := by simp
    rw [e, cfClusOf_append_singleton, ih, cfClusOf_append_singleton]
    apply CSeed.mutate_mutate
    · rw [cfClusOf_B]; have := mutateSeq_isSkew ks hB k k; linarith
    · exact cf_ne_zero hB ks k
    · intro h0
      have h := cf_ne_zero hB (ks ++ [k]) k
      rw [cfClusOf_append_singleton] at h
      simp only [CSeed.mutate, Function.update_self, h0, zero_div] at h
      exact h rfl

section Transport

variable {B0 B1 : Mat n} (hB0 : IsSkew B0) (hB1 : IsSkew B1) (p : List (Fin n)) (σ : Equiv.Perm (Fin n))
  (h : mutateSeq p B0 = relabel σ B1)

/-- The cluster of the seed `(B¹, u)` of the coefficient-free pattern of `B⁰`. -/
noncomputable def uOf (B0 : Mat n) (hB0 : IsSkew B0) (p : List (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Fin n → (Amb n)ˣ :=
  fun i => Units.mk0 ((cfClusOf B0 p).x (σ.symm i)) (cf_ne_zero hB0 p _)

include h in
lemma cfFrom_eq (q : List (Fin n)) :
    cfFrom B1 (fun i => (uOf B0 hB0 p σ i : Amb n)) q =
      (cfClusOf B0 (p ++ q.map σ.symm)).perm σ.symm := by
  have hbase : (⟨⟨B1, 0⟩, fun i => (uOf B0 hB0 p σ i : Amb n)⟩ : CSeed n) = (cfClusOf B0 p).perm σ.symm := by
    simp only [CSeed.perm, Seed.perm, cfClusOf_B, cfClusOf_C, h, uOf, Units.val_mk0]
    congr 2
    ext a b; simp [relabel]
  rw [cfFrom, hbase, foldl_cseed_perm, cfClusOf, cfClusOf, List.foldl_append]

include hB0 hB1 h in
/-- **Substitution principle.** -/
theorem subst_cf (q : List (Fin n)) (l : Fin n) :
    ∃ f : XZ n, iX f = (cfClusOf B1 q).x l ∧
      substX (uOf B0 hB0 p σ) f = (cfClusOf B0 (p ++ q.map σ.symm)).x (σ.symm l) := by
  set u := uOf B0 hB0 p σ
  suffices H : ∀ q l, ∃ f : XZ n, iX f = (cfClusOf B1 q).x l ∧
      substX u f = (cfFrom B1 (fun i => (u i : Amb n)) q).x l by
    obtain ⟨f, h1, h2⟩ := H q l
    exact ⟨f, h1, by rw [h2, cfFrom_eq hB0 p σ h]; rfl⟩
  intro q
  induction q using List.reverseRecOn with
  | nil => intro l; exact ⟨_, iX_single_simple l, substX_simple u l⟩
  | append_singleton q k ih =>
    intro l
    choose f hf1 hf2 using ih
    by_cases hl : l = k
    · subst hl
      obtain ⟨f', hf'⟩ := cf_laurent_phenomenon hB1 ⟨q ++ [l], l, rfl⟩
      refine ⟨f', hf', ?_⟩
      have hvne : (cfFrom B1 (fun i => (u i : Amb n)) q).x l ≠ 0 := by
        rw [cfFrom_eq hB0 p σ h]; exact cf_ne_zero hB0 _ _
      -- the exchange relation in `ℤ[x^{±1}]`
      have hrel : f' * f l = ∏ i, f i ^ (pos (mutateSeq q B1 i l)).toNat +
          ∏ i, f i ^ (pos (-mutateSeq q B1 i l)).toNat := by
        apply iX_inj
        rw [map_mul, hf', hf1, map_add, map_prod, map_prod, cfClusOf_append_singleton_x,
          Function.update_self, div_mul_cancel₀ _ (cf_ne_zero hB1 q l)]
        simp only [map_pow, hf1, zpow_pos_eq]
      have hs := congrArg (substX u) hrel
      rw [map_mul, map_add, map_prod, map_prod] at hs
      simp only [map_pow, hf2] at hs
      rw [cfFrom_snoc, cseed_mutate_x_of_C_zero _ (cfFrom_C _ _ _), Function.update_self,
        eq_div_iff hvne, hs, cfFrom_s, cfClusOf_B]
      simp only [zpow_pos_eq]
    · refine ⟨f l, ?_, ?_⟩
      · rw [hf1, cfClusOf_append_singleton]; simp [CSeed.mutate, Function.update_of_ne hl]
      · rw [hf2, cfFrom_snoc]; simp [CSeed.mutate, Function.update_of_ne hl]

end Transport

/-! ### Injectivity -/

/-- `x_i ↦ x_i` from polynomials to Laurent polynomials. -/
noncomputable def embP : MvPolynomial (Fin n) ℤ →+* XZ n :=
  MvPolynomial.eval₂Hom (Int.castRingHom (XZ n)) fun i => AddMonoidAlgebra.single (Pi.single i 1 : Fin n → ℤ) 1

lemma embP_prod_X (k : Fin n → ℕ) :
    embP (∏ i, MvPolynomial.X i ^ k i) = AddMonoidAlgebra.single (fun i => (k i : ℤ)) (1 : ℤ) := by
  rw [map_prod]
  simp only [map_pow, embP, MvPolynomial.eval₂Hom_X', AddMonoidAlgebra.single_pow, one_pow]
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1
  funext j
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

lemma single_add_const (M1 M2 : ℕ) :
    AddMonoidAlgebra.single (fun _ : Fin n => ((M1 + M2 : ℕ) : ℤ)) (1 : ℤ) =
      AddMonoidAlgebra.single (fun _ => (M1 : ℤ)) 1 * AddMonoidAlgebra.single (fun _ => (M2 : ℤ)) 1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1

/-- Every Laurent polynomial times a large monomial is a polynomial. -/
lemma exists_poly (f : XZ n) : ∃ (g : MvPolynomial (Fin n) ℤ) (M : ℕ),
    f * AddMonoidAlgebra.single (fun _ => (M : ℤ)) 1 = embP g := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by show (0 : XZ n) * _ = _; rw [zero_mul, map_zero]⟩
  | add f1 f2 ih1 ih2 =>
    obtain ⟨g1, M1, h1⟩ := ih1
    obtain ⟨g2, M2, h2⟩ := ih2
    refine ⟨g1 * ∏ i, MvPolynomial.X i ^ M2 + g2 * ∏ i, MvPolynomial.X i ^ M1, M1 + M2, ?_⟩
    rw [map_add, map_mul, map_mul, embP_prod_X, embP_prod_X, ← h1, ← h2, single_add_const]
    have e : ∀ x y z w : XZ n, (x + y) * (z * w) = x * z * w + y * w * z := fun x y z w => by ring
    exact e f1 f2 _ _
  | single a c =>
    set M : ℕ := ∑ i, (a i).natAbs
    have hM : ∀ i, 0 ≤ a i + M := fun i => by
      have h1 : (a i).natAbs ≤ M := Finset.single_le_sum (f := fun i => (a i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : -(a i) ≤ ((a i).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs (a i)
      omega
    refine ⟨MvPolynomial.C c * ∏ i, MvPolynomial.X i ^ (a i + M).toNat, M, ?_⟩
    have hC : embP (MvPolynomial.C c) = AddMonoidAlgebra.single (0 : Fin n → ℤ) c := by
      rw [embP, MvPolynomial.eval₂Hom_C, eq_intCast, AddMonoidAlgebra.intCast_def, Int.cast_id]
    rw [map_mul, embP_prod_X, hC]
    change AddMonoidAlgebra.single a c * _ = _
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, zero_add]
    congr 1
    funext i
    simp only [Pi.add_apply]
    rw [Int.toNat_of_nonneg (hM i)]

lemma single_const_mul_inv (M : ℕ) :
    AddMonoidAlgebra.single (fun _ : Fin n => (M : ℤ)) (1 : ℤ) *
      AddMonoidAlgebra.single (fun _ => -(M : ℤ)) 1 = 1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one]
  have : (fun _ : Fin n => (M : ℤ)) + (fun _ => -(M : ℤ)) = 0 := by funext; simp
  rw [this]; rfl

/-- **Injectivity of a substitution with a polynomial left inverse.** -/
theorem substX_injective_of {u v : Fin n → (Amb n)ˣ} (a : Fin n → XZ n) (ha : ∀ i, iX (a i) = u i)
    (hv : ∀ i, substX v (a i) = xinit i) : Function.Injective (substX u) := by
  set evA : MvPolynomial (Fin n) ℤ →+* XZ n := MvPolynomial.eval₂Hom (Int.castRingHom (XZ n)) a
  have h1 : (substX u).comp embP = iX.comp evA := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, embP, evA, MvPolynomial.eval₂Hom_X']
      rw [substX_simple, ha]
  have h2 : (substX v).comp evA = iX.comp embP := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, embP, evA, MvPolynomial.eval₂Hom_X']
      rw [hv, iX_single_simple]
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨g, M, hg⟩ := exists_poly f
  have e1 : substX u (embP g) = 0 := by rw [← hg, map_mul, hf, zero_mul]
  have e2 : iX (evA g) = 0 := by rw [← RingHom.comp_apply, ← h1]; exact e1
  have e3 : evA g = 0 := iX_inj (by rw [e2, map_zero])
  have e4 : iX (embP g) = 0 := by rw [← RingHom.comp_apply, ← h2, RingHom.comp_apply, e3, map_zero]
  have e5 : embP g = 0 := iX_inj (by rw [e4, map_zero])
  have e6 : f * AddMonoidAlgebra.single (fun _ => (M : ℤ)) 1 = 0 := by rw [hg, e5]
  calc f = f * (AddMonoidAlgebra.single (fun _ => (M : ℤ)) 1 *
          AddMonoidAlgebra.single (fun _ => -(M : ℤ)) 1) := by
        rw [single_const_mul_inv, mul_one]
    _ = 0 := by rw [← mul_assoc, e6, zero_mul]

/-- **`#cf(B¹) ≤ #cf(B⁰)`** for `mutateSeq p B⁰ = relabel σ B¹`. -/
theorem ncard_cf_le {B0 B1 : Mat n} (hB0 : IsSkew B0) (hB1 : IsSkew B1) (p : List (Fin n))
    (σ : Equiv.Perm (Fin n)) (h : mutateSeq p B0 = relabel σ B1)
    (hfin : {z | IsCFClusterVar B0 z}.Finite) :
    {z | IsCFClusterVar B1 z}.ncard ≤ {z | IsCFClusterVar B0 z}.ncard := by
  classical
  set u := uOf B0 hB0 p σ
  -- the reverse data
  set p' := p.reverse.map σ with hp'
  have hB1' : B1 = relabel σ.symm (mutateSeq p B0) := by
    rw [h]; ext a b; simp [relabel]
  have h' : mutateSeq p' B1 = relabel σ.symm.symm.symm B0 := by
    rw [hB1', ← relabel_mutateSeq, hp', List.map_map]
    have e : (σ.symm ∘ σ) = id := by funext a; simp
    rw [e, List.map_id, mutateSeq_reverse]; simp
  set v := uOf B1 hB1 p' σ.symm
  have hrev : ∀ i, (cfClusOf B1 (p' ++ p.map σ)).x i = xinit i := by
    intro i
    have e : p' ++ p.map σ = [] ++ p' ++ p'.reverse := by
      rw [hp', List.map_reverse, List.reverse_reverse]; simp
    rw [e, cfClusOf_append_reverse hB1]; rfl
  have ha : ∀ i, ∃ f : XZ n, iX f = (u i : Amb n) ∧ substX v f = xinit i := by
    intro i
    obtain ⟨f, h1, h2⟩ := subst_cf hB1 hB0 p' σ.symm h' p (σ.symm i)
    refine ⟨f, h1, ?_⟩
    rw [h2, Equiv.symm_symm, Equiv.apply_symm_apply, hrev]
  choose a ha1 ha2 using ha
  have hinj := substX_injective_of a ha1 ha2
  set Θ : Amb n → Amb n := fun z => substX u (if hz : ∃ f, iX f = z then hz.choose else 0)
  have hΘ : ∀ f, Θ (iX f) = substX u f := fun f => by
    have hz : ∃ g, iX g = iX f := ⟨f, rfl⟩
    simp only [Θ, dif_pos hz]
    rw [iX_inj hz.choose_spec]
  refine Set.ncard_le_ncard_of_injOn Θ ?_ ?_ hfin
  · rintro z ⟨q, l, rfl⟩
    obtain ⟨f, h1, h2⟩ := subst_cf hB0 hB1 p σ h q l
    rw [← h1, hΘ, h2]
    exact ⟨_, _, rfl⟩
  · rintro z ⟨q, l, rfl⟩ z' ⟨q', l', rfl⟩ he
    obtain ⟨f, h1, -⟩ := subst_cf hB0 hB1 p σ h q l
    obtain ⟨f', h1', -⟩ := subst_cf hB0 hB1 p σ h q' l'
    rw [← h1, ← h1', hΘ, hΘ] at he
    rw [← h1, ← h1', hinj he]

end QuiverMutation.FZCount
