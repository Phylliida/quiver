import QuiverMutation.PolyArea.Realize
import QuiverMutation.PolyArea.NegSD
import QuiverMutation.PolyArea.Spectral

/-!
# Polygon-area invariant: headline theorems

Wiki `INVARIANTS.md` row B4, `OBSTRUCTIONS.md` row "rank 2 and rank 4"; source
`prover-logs/improved-gadget-3.txt` §1–§4 (Theorems 1–3, lines 9011–9232).

Setting: `B` a skew-symmetric integer matrix of rank `≤ 2` (`rank_le_two_iff_realizable`), realized by
`z : ι → ℂ` (`b_ij = det(z_i, z_j)`), `Q = polyQ z`, real kernel vectors `IsKerR B v`.

* Theorem 1 (`polyQ_gmutate`, `polyQ_gmutateSeq` in `Mutation.lean`): invariance under mutation with
  kernel transport; `polyQ_eq_of_realizes`: `Q` on `ker B` depends only on `B`.
* Theorem 2 (`polyQ_posDef_codim_one`, `polyQ_posDef_subspace`): `Q` is positive definite on a
  subspace of `ker B` of codimension `≤ 1`.
* Theorem 3 (`loop_card_expanding_le_one`, `loop_card_expanding_le_one_of_rank`): for any mutation
  loop `μ_{ks} B = σ·B` (a word restoring `B` up to relabelling), the induced linear map on `ker B`
  (transport along the word, then relabel) has at most one eigenvalue of modulus `> 1`, counted with
  algebraic multiplicity (complex roots of its characteristic polynomial).
-/

namespace QuiverMutation.PolyArea

open Complex Finset Tang

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The real kernel -/

/-- The real kernel `{v | B v = 0}` as a subspace of `ℝ^ι`. -/
def kerR (B : Matrix ι ι ℤ) : Submodule ℝ (ι → ℝ) where
  carrier := {v | IsKerR B v}
  add_mem' := by
    intro v w hv hw i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv i, hw i, add_zero]
  zero_mem' := by intro i; simp
  smul_mem' := by
    intro c v hv i
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∑ j, (B i j : ℝ) * (c * v j) = c * ∑ j, (B i j : ℝ) * v j := by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [this, hv i, mul_zero]

omit [DecidableEq ι] in
@[simp] lemma mem_kerR (B : Matrix ι ι ℤ) (v : ι → ℝ) : v ∈ kerR B ↔ IsKerR B v := Iff.rfl

/-! ### Theorem 1 complement: realization independence -/

/-- On `ker B`, `Q` depends only on `B`, not on the realization (source §2). -/
theorem polyQ_eq_of_realizes (B : Matrix ι ι ℤ) (z w : ι → ℂ) (hz : Realizes B z) (hw : Realizes B w)
    (v : ι → ℝ) (hv : IsKerR B v) : polyQ w v = polyQ z v :=
  polyQ_indep z w (fun i j => by rw [hz, hw]) v ((isKerR_iff B z hz v).mp hv)

/-! ### Theorem 2 -/

/-- **Source Theorem 2.** If `z` realizes `B`, there is a linear functional `φ` such that `Q` is
positive definite on `{v ∈ ker B : φ v = 0}`. -/
theorem polyQ_posDef_codim_one (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) :
    ∃ φ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ v, IsKerR B v → φ v = 0 → v ≠ 0 → 0 < polyQ z v := by
  obtain ⟨φ, hφ⟩ := polyQ_posDef_hyperplane z
  exact ⟨φ, fun v hv => hφ v ((isKerR_iff B z hz v).mp hv)⟩

/-- **Source Theorem 2, dimension form.** `Q` is positive definite on a subspace `W ≤ ker B` with
`dim W ≥ dim ker B − 1` (rank two, corank `r`: a subspace of dimension `≥ r − 1`). -/
theorem polyQ_posDef_subspace (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) :
    ∃ W : Submodule ℝ (ι → ℝ), W ≤ kerR B ∧
      Module.finrank ℝ (kerR B) ≤ Module.finrank ℝ W + 1 ∧
      ∀ v ∈ W, v ≠ 0 → 0 < polyQ z v := by
  obtain ⟨φ, hφ⟩ := polyQ_posDef_codim_one B z hz
  refine ⟨kerR B ⊓ LinearMap.ker φ, inf_le_left, ?_, ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (kerR B) (LinearMap.ker φ)
    have h2 := LinearMap.finrank_range_add_finrank_ker φ
    have h3 : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range φ); rwa [Module.finrank_self] at this
    have h4 := Submodule.finrank_le (kerR B ⊔ LinearMap.ker φ)
    omega
  · intro v hv hv0
    exact hφ v (Submodule.mem_inf.mp hv).1 (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2) hv0

/-! ### The loop map -/

/-- Kernel transport at `k` as a linear map on `ℝ^ι`. -/
noncomputable def rtransportL (B : Matrix ι ι ℤ) (k : ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := rtransport B k
  map_add' := by
    intro v w; funext i
    by_cases hi : i = k
    · subst hi; simp only [rtransport, Function.update_self, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]; ring
    · simp [rtransport, hi]
  map_smul' := by
    intro c v; funext i
    by_cases hi : i = k
    · subst hi
      simp only [rtransport, Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [mul_sub, Finset.mul_sum]; congr 1; congr 1; ext j; ring
    · simp [rtransport, hi]

/-- Kernel transport along a word, as a linear map. -/
noncomputable def rtransportSeqL : List ι → Matrix ι ι ℤ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)
  | [], _ => LinearMap.id
  | k :: ks, B => (rtransportSeqL ks (gmutate k B)).comp (rtransportL B k)

lemma rtransportSeqL_apply (ks : List ι) (B : Matrix ι ι ℤ) (v : ι → ℝ) :
    rtransportSeqL ks B v = rtransportSeq ks B v := by
  induction ks generalizing B v with
  | nil => rfl
  | cons k ks ih =>
    change rtransportSeqL ks (gmutate k B) (rtransport B k v) = _
    rw [ih]; rfl

/-- The **loop map** of a word `ks` and a relabelling `σ`: transport along `ks`, then relabel
(`v ↦ (transport v) ∘ σ⁻¹`). For a loop `μ_{ks} B = σ·B` it maps `ker B` to itself. -/
noncomputable def loopL (ks : List ι) (B : Matrix ι ι ℤ) (σ : Equiv.Perm ι) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (LinearMap.funLeft ℝ ℝ σ.symm).comp (rtransportSeqL ks B)

lemma loopL_apply (ks : List ι) (B : Matrix ι ι ℤ) (σ : Equiv.Perm ι) (v : ι → ℝ) :
    loopL ks B σ v = fun i => rtransportSeq ks B v (σ.symm i) := by
  funext i
  simp [loopL, LinearMap.funLeft_apply, rtransportSeqL_apply]

/-- The loop map preserves `ker B`. -/
theorem loopL_mapsTo (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) (ks : List ι)
    (σ : Equiv.Perm ι) (hloop : gmutateSeq ks B = grelabel σ B) :
    ∀ v ∈ kerR B, loopL ks B σ v ∈ kerR B := by
  intro v hv i
  have hk := isKerR_rtransportSeq ks B z hz v hv
  rw [hloop] at hk
  have := hk (σ.symm i)
  simp only [grelabel, Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
  rw [loopL_apply]
  rw [← this]
  exact Fintype.sum_equiv σ.symm _ _ (fun j => by simp)

omit [DecidableEq ι] in
/-- Relabelling invariance of `Q`. -/
lemma polyQ_reindex (z : ι → ℂ) (w : ι → ℝ) (e : ι ≃ ι) :
    polyQ (fun i => z (e i)) (fun i => w (e i)) = polyQ z w := by
  unfold polyQ polyA polyAbil ang
  congr 1
  · exact Fintype.sum_equiv e _ _ (fun i => rfl)
  · apply Fintype.sum_equiv e
    intro i
    exact Fintype.sum_equiv e _ _ (fun j => rfl)

/-- **The loop map preserves `Q`** on `ker B`. -/
theorem polyQ_loopL (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z) (ks : List ι)
    (σ : Equiv.Perm ι) (hloop : gmutateSeq ks B = grelabel σ B) (v : ι → ℝ) (hv : IsKerR B v) :
    polyQ z (loopL ks B σ v) = polyQ z v := by
  set z' := zmutSeq ks z
  have hz' : Realizes (grelabel σ B) z' := hloop ▸ realizes_gmutateSeq ks B z hz
  have hz'' : Realizes B (fun i => z' (σ.symm i)) := by
    intro i j
    have := hz' (σ.symm i) (σ.symm j)
    simp only [grelabel, Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    exact this
  have hRv : IsKerR B (loopL ks B σ v) := loopL_mapsTo B z hz ks σ hloop v hv
  rw [← polyQ_eq_of_realizes B z _ hz hz'' _ hRv, loopL_apply,
    polyQ_reindex z' (rtransportSeq ks B v) σ.symm, polyQ_gmutateSeq ks B z hz v hv]

/-! ### The bilinear form of `Q` -/

/-- The symmetric bilinear form with `polyBil z x x = polyQ z x`. -/
noncomputable def polyBil (z : ι → ℂ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, x i * y i - (polyAbil z x y + polyAbil z y x) / 2)
    (by
      intro x x' y
      dsimp only
      rw [polyAbil_add_left, polyAbil_add_right]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (by
      intro c x y
      dsimp only
      rw [polyAbil_smul_left, polyAbil_smul_right]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
    (by
      intro x y y'
      dsimp only
      rw [polyAbil_add_left, polyAbil_add_right]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (by
      intro c x y
      dsimp only
      rw [polyAbil_smul_left, polyAbil_smul_right]
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]; ring)

omit [DecidableEq ι] in
lemma polyBil_apply (z : ι → ℂ) (x y : ι → ℝ) :
    polyBil z x y = ∑ i, x i * y i - (polyAbil z x y + polyAbil z y x) / 2 := rfl

omit [DecidableEq ι] in
lemma polyBil_self (z : ι → ℂ) (x : ι → ℝ) : polyBil z x x = polyQ z x := by
  rw [polyBil_apply]; unfold polyQ polyA
  simp only [sq]; ring

omit [DecidableEq ι] in
lemma polyBil_symm (z : ι → ℂ) (x y : ι → ℝ) : polyBil z x y = polyBil z y x := by
  rw [polyBil_apply, polyBil_apply]; simp only [mul_comm (x _)]; ring

/-! ### Theorem 3 -/

/-- **Source Theorem 3 (OBSTRUCTIONS "rank 2 and rank 4").** Let `z` realize `B` (so `B` has rank
`≤ 2`) and let `ks, σ` be a mutation loop: `μ_{ks} B = σ·B` (restoring `B` up to relabelling; `σ = 1`
for a restoring word). The induced linear map on `ker B` (transport along `ks`, then relabel) has at
most one eigenvalue of modulus `> 1`, counted with algebraic multiplicity: at most one complex root of
its characteristic polynomial, with multiplicity, has modulus `> 1`. -/
theorem loop_card_expanding_le_one (B : Matrix ι ι ℤ) (z : ι → ℂ) (hz : Realizes B z)
    (ks : List ι) (σ : Equiv.Perm ι) (hloop : gmutateSeq ks B = grelabel σ B) :
    (Multiset.filter (fun μ : ℂ => 1 < ‖μ‖)
      ((((loopL ks B σ).restrict (loopL_mapsTo B z hz ks σ hloop)).charpoly).map
        (algebraMap ℝ ℂ)).roots).card ≤ 1 := by
  set V := kerR B
  set R := (loopL ks B σ).restrict (loopL_mapsTo B z hz ks σ hloop)
  set S : LinearMap.BilinForm ℝ V := (polyBil z).compl₁₂ V.subtype V.subtype
  have hS : ∀ x y : V, S x y = polyBil z x y := fun x y => rfl
  have hRx : ∀ x : V, ((R x : V) : ι → ℝ) = loopL ks B σ x := fun x => rfl
  have hQ : ∀ x : V, polyQ z (R x : ι → ℝ) = polyQ z x := by
    intro x; rw [hRx]; exact polyQ_loopL B z hz ks σ hloop x x.2
  have hsymm : ∀ x y : V, S x y = S y x := fun x y => by rw [hS, hS, polyBil_symm]
  have hpol : ∀ x y : ι → ℝ, polyBil z x y = (polyQ z (x + y) - polyQ z x - polyQ z y) / 2 := by
    intro x y
    have e : polyBil z (x + y) (x + y) = polyBil z x x + 2 * polyBil z x y + polyBil z y y := by
      simp only [map_add, LinearMap.add_apply]; rw [polyBil_symm z y x]; ring
    rw [← polyBil_self, ← polyBil_self, ← polyBil_self, e]; ring
  have hR : ∀ x y : V, S (R x) (R y) = S x y := by
    intro x y
    rw [hS, hS, hpol, hpol]
    have hxy : ((R x : V) : ι → ℝ) + (R y : V) = ((R (x + y) : V) : ι → ℝ) := by
      rw [map_add]; rfl
    rw [hxy, hQ, hQ, hQ]
    rfl
  obtain ⟨φ, hφ⟩ := polyQ_posDef_codim_one B z hz
  have hpos : ∀ x : V, (φ.comp V.subtype) x = 0 → x ≠ 0 → 0 < S x x := by
    intro x hx hx0
    rw [hS, polyBil_self]
    exact hφ x x.2 hx (fun h => hx0 (Subtype.ext h))
  exact card_roots_norm_gt_one_le_one R S hsymm hR (φ.comp V.subtype) hpos

/-- **Theorem 3, rank form.** For a skew-symmetric integer matrix of rank `≤ 2` and any mutation loop
`μ_{ks} B = σ·B`, the loop map on `ker B` (the unique endomorphism `R` of `ker B` with
`R v = loopL ks B σ v`) has at most one eigenvalue of modulus `> 1`, counted with algebraic
multiplicity. -/
theorem loop_card_expanding_le_one_of_rank (B : Matrix ι ι ℤ) (hB : ∀ i j, B j i = -B i j)
    (hrank : (B.map (Int.cast : ℤ → ℝ)).rank ≤ 2) (ks : List ι) (σ : Equiv.Perm ι)
    (hloop : gmutateSeq ks B = grelabel σ B) :
    ∃ R : Module.End ℝ (kerR B), (∀ v : kerR B, (R v : ι → ℝ) = loopL ks B σ v) ∧
      (Multiset.filter (fun μ : ℂ => 1 < ‖μ‖)
        ((R.charpoly).map (algebraMap ℝ ℂ)).roots).card ≤ 1 := by
  obtain ⟨z, hz, -⟩ := exists_realization B hB hrank
  exact ⟨(loopL ks B σ).restrict (loopL_mapsTo B z hz ks σ hloop), fun v => rfl,
    loop_card_expanding_le_one B z hz ks σ hloop⟩

end QuiverMutation.PolyArea
