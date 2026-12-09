import QuiverMutation.Positivity.Ident

/-!
# The positivity theorem for skew-symmetric cluster algebras

[Lee–Schiffler, *Positivity for cluster algebras*, Ann. Math. 182 (2015), Thm 1.1] (skew-symmetric case);
[Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*, JAMS 31 (2018), Cor 0.4].

* **T1** `Fpoly_nonneg` (Ident.lean): every `F`-polynomial has nonnegative coefficients.
* **T2** `lrep_nonneg`, `positivity_initial`: with principal coefficients, every cluster variable is a Laurent
  polynomial in the initial cluster with coefficients in `ℕ[y]`.
* **T3** `positivity_principal`: with principal coefficients, every cluster variable is a Laurent polynomial in the
  cluster of any seed `ks`, with coefficients in `ℕ[y^{±1}]`.
-/

namespace QuiverMutation.Positivity

open QuiverMutation QuiverMutation.SignCoh AddMonoidAlgebra Matrix

variable {n : ℕ}

/-! ### T2: the initial seed -/

lemma lrep_injOn {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    Set.InjOn Laurent.yexpF (↑(Laurent.lrep B0 ks l).support : Set (Laurent.PExp n)) := by
  intro e he e' he' h
  have hh := Laurent.isHomog_lrep hB0 ks l
  have h2 : e.2 = e'.2 := funext fun j => by
    have := congrArg (fun f : Fin n →₀ ℕ => f j) h
    simpa [Laurent.yexpF] using this
  have d1 := hh e he
  have d2 := hh e' he'
  rw [← d2] at d1
  simp only [Laurent.degB, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h2] at d1
  exact Prod.ext (by simpa using d1) h2

lemma lrep_apply_eq_coeff {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n)
    {e : Laurent.PExp n} (he : e ∈ (Laurent.lrep B0 ks l).support) :
    Laurent.lrep B0 ks l e = (Laurent.Fpoly B0 ks l).coeff (Laurent.yexpF e) := by
  rw [Laurent.Fpoly, Laurent.rho1]
  show _ = (Finsupp.mapDomain Laurent.yexpF (Laurent.lrep B0 ks l)) (Laurent.yexpF e)
  rw [Finsupp.mapDomain_apply' _ _ subset_rfl (lrep_injOn hB0 ks l) he]

/-- **T2**: the Laurent representative of every principal-coefficient cluster variable in
`ℤ[x^{±1}; y]` has nonnegative coefficients. -/
theorem lrep_nonneg {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) (e : Laurent.PExp n) :
    0 ≤ Laurent.lrep B0 ks l e := by
  by_cases he : e ∈ (Laurent.lrep B0 ks l).support
  · rw [lrep_apply_eq_coeff hB0 ks l he]; exact Fpoly_nonneg hB0 ks l _
  · rw [Finsupp.notMem_support_iff.1 he]

/-- **T2 (positivity at the initial seed, principal coefficients)**: every cluster variable `x_{l;ks}` of the
cluster algebra with principal coefficients at a skew-symmetric `B0` lies in `ℕ[x_1^{±1}, …, x_n^{±1}; y_1, …, y_n]`. -/
theorem positivity_initial {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    ∃ g : Laurent.SZ n, (∀ e, 0 ≤ g e) ∧ Laurent.iS g = (clusOf B0 ks).x l :=
  ⟨Laurent.lrep B0 ks l, lrep_nonneg hB0 ks l, Laurent.iS_lrep hB0 ks l⟩

/-! ### T3: any seed -/

lemma mapDomain_nonneg {α β : Type*} (φ : α → β) {g : α →₀ ℤ} (hg : ∀ a, 0 ≤ g a) (b : β) :
    0 ≤ Finsupp.mapDomain φ g b := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact Finset.sum_nonneg fun a _ => by simp only [Finsupp.single_apply]; split_ifs <;> simp [hg a]

/-- **T3 (positivity at any seed, principal coefficients)** [GHKK, Cor 0.4; Lee–Schiffler, Thm 1.1]: for a
skew-symmetric `B0`, every cluster variable `x_{l;ks'}` is a Laurent polynomial in the cluster `x_{·;ks}` of any
seed `ks`, with coefficients in `ℕ[y_1^{±1}, …, y_n^{±1}]`:
`x_{l;ks'} = Σ_{(a,h)} f(a,h) ∏_i x_{i;ks}^{a_i} y^h` with all `f(a,h) ≥ 0`. -/
theorem positivity_principal {B0 : Mat n} (hB0 : IsSkew B0) (ks ks' : List (Fin n)) (l : Fin n) :
    ∃ f : AddMonoidAlgebra ℤ (LExp n), (∀ e, 0 ≤ f e) ∧
      (clusOf B0 ks').x l = f.sum fun e c => (c : Amb n) * (∏ i, (clusOf B0 ks).x i ^ e.1 i) * ymon e.2 := by
  classical
  have hR : IsSkew (mutateSeq ks B0) := mutateSeq_isSkew ks hB0
  have hC : IsUnit (seedOf B0 ks).C.det := FK.cmat_det_isUnit hB0 (rootSC_of_isSkew hB0) ks
  set g := Laurent.lrep (mutateSeq ks B0) (ks.reverse ++ ks') l
  obtain ⟨hx, -⟩ := FK.transp_clusOf hB0 ks hC (ks.reverse ++ ks')
  obtain ⟨h, hh⟩ := hx l
  rw [← List.append_assoc, FK.clusOf_append_reverse hB0, ← Laurent.iS_lrep hR] at hh
  set C := (seedOf B0 ks).C
  set φ : Laurent.PExp n → LExp n := fun e => (e.1, C *ᵥ (fun j => (e.2 j : ℤ)) - h)
  refine ⟨Finsupp.mapDomain φ g, mapDomain_nonneg φ (lrep_nonneg hR _ l), ?_⟩
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  have hT : ∀ e : Laurent.PExp n, FK.transp B0 ks hC (mon (Laurent.pincl e)) =
      (∏ i, (clusOf B0 ks).x i ^ e.1 i) * ymon (C *ᵥ (fun j => (e.2 j : ℤ))) := by
    intro e
    rw [FK.mon_eq_prod, map_mul, map_prod, FK.transp_ymon]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, FK.transp_xinit hB0]
    rfl
  have hiS : FK.transp B0 ks hC (Laurent.iS g) = g.sum fun e c =>
      (c : Amb n) * ((∏ i, (clusOf B0 ks).x i ^ e.1 i) * ymon (C *ᵥ (fun j => (e.2 j : ℤ)))) := by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]; rfl
    | add f g hf hg =>
      rw [map_add, map_add, hf, hg]
      exact (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)).symm
    | single e c =>
      rw [Laurent.iS_single, map_mul, map_intCast, hT, Finsupp.sum_single_index (by simp)]
  rw [hiS] at hh
  have hy : ymon h ≠ 0 := ymon_ne_zero h
  rw [eq_comm, ← eq_div_iff hy] at hh
  rw [hh, Finsupp.sum, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [φ, FK.ymon_sub]
  ring

end QuiverMutation.Positivity
