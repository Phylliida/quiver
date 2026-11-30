import QuiverMutation.Wide.Reflect

/-!
# Class lattices of wide subcategories (Route A, Step C: the rank of `E^⊥`)

`docs/lean-ug/ROUTE-A-WIDE-SUBCATEGORIES.md`, §2 Steps C–D. For a full subcategory `W`,
`classLat W = ℤ{[M] : M ∈ W} ⊆ ℤⁿ`. For `E` exceptional in a wide `W`:

* `classLat_le_sup`: `L(W) ⊆ L(W ∩ E^⊥) + ℤ[E]` (from `dimv_refl`);
* `classLat_inf_rperp`: `L(W ∩ E^⊥) = L(W) ∩ {x : χ([E], x) = 0}`;
* `classLat_rperp`: `L(E^⊥) = {x : χ([E], x) = 0}`, and `isCompl_classLat_rperp`:
  `ℤⁿ = L(E^⊥) ⊕ ℤ[E]`, so `L(E^⊥)` has rank `n - 1`.
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-- The class lattice `L(W) = ℤ{[M] : M ∈ W}`. -/
def classLat (W : Rep k B0 → Prop) : Submodule ℤ (Vec n) :=
  Submodule.span ℤ {v | ∃ M, W M ∧ M.dimv = v}

lemma dimv_mem_classLat {W : Rep k B0 → Prop} {M : Rep k B0} (hM : W M) :
    M.dimv ∈ classLat W :=
  Submodule.subset_span ⟨M, hM, rfl⟩

lemma classLat_mono {W W' : Rep k B0 → Prop} (h : ∀ M, W M → W' M) : classLat W ≤ classLat W' :=
  Submodule.span_mono fun _ ⟨M, hM, e⟩ => ⟨M, h M hM, e⟩

/-- The Euler form `χ(x, -)` as a `ℤ`-linear form. -/
def chiL (S : Mat n) (x : Vec n) : Vec n →ₗ[ℤ] ℤ where
  toFun y := bil S x y
  map_add' y z := by simp [bil, Matrix.mulVec_add, dotProduct_add]
  map_smul' c y := by
    simp only [bil, RingHom.id_apply]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

@[simp] lemma chiL_apply (S : Mat n) (x y : Vec n) : chiL S x y = bil S x y := rfl

/-- The classes of all representations span `ℤⁿ` (simple representations). -/
lemma classLat_top : classLat (fun _ : Rep k B0 => True) = ⊤ := by
  rw [eq_top_iff, ← (Pi.basisFun ℤ (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h := dimv_mem_classLat (W := fun _ : Rep k B0 => True) (M := simpleRep (k := k) i) trivial
  rw [dimv_simpleRep] at h
  simpa [simple] using h

section Perp

variable {W : Rep k B0 → Prop} (hW : IsWide W) {E : Rep k B0} (hEW : W E) (hE : IsExc E)
include hW hEW hE

/-- `L(W) ⊆ L(W ∩ E^⊥) + ℤ[E]`. -/
theorem classLat_le_sup :
    classLat W ≤ classLat (fun N => W N ∧ rperp E N) ⊔ Submodule.span ℤ {E.dimv} := by
  rw [classLat, Submodule.span_le]
  rintro _ ⟨M, hM, rfl⟩
  rw [dimv_refl M (E := E)]
  refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (dimv_mem_classLat ⟨hW.refl_mem hEW hM, rperp_refl M hE⟩)
  · exact Submodule.mem_sup_left (dimv_mem_classLat ⟨hW.reflKer_mem hEW hM, rperp_reflKer M hE⟩)
  · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

variable (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

omit hW hEW hE in
lemma bil_dimv_of_rperp {N : Rep k B0} (hN : rperp E N) :
    bil (companion B0) E.dimv N.dimv = 0 := by
  rw [← euler hskew hup, hN.1, hN.2]
  simp

omit hW hEW in
lemma bil_dimv_self : bil (companion B0) E.dimv E.dimv = 1 := by
  rw [← euler hskew hup, hE.1, hE.2]
  simp

omit hW hEW hE in
lemma classLat_rperp_le_ker (W' : Rep k B0 → Prop) (hW' : ∀ N, W' N → rperp E N) :
    classLat W' ≤ LinearMap.ker (chiL (companion B0) E.dimv) := by
  rw [classLat, Submodule.span_le]
  rintro _ ⟨N, hN, rfl⟩
  exact bil_dimv_of_rperp hskew hup (hW' N hN)

/-- `L(W ∩ E^⊥) = L(W) ∩ {x : χ([E], x) = 0}`. -/
theorem classLat_inf_rperp :
    classLat (fun N => W N ∧ rperp E N) =
      classLat W ⊓ LinearMap.ker (chiL (companion B0) E.dimv) := by
  refine le_antisymm (le_inf (classLat_mono fun _ h => h.1)
    (classLat_rperp_le_ker hskew hup _ fun _ h => h.2)) fun x hx => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (classLat_le_sup hW hEW hE hx.1)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have h1 : chiL (companion B0) E.dimv y = 0 :=
    classLat_rperp_le_ker hskew hup _ (fun _ h => h.2) hy
  have h2 := LinearMap.mem_ker.1 hx.2
  rw [map_add, h1, map_smul, chiL_apply, bil_dimv_self hE hskew hup] at h2
  simp only [zero_add, smul_eq_mul, mul_one] at h2
  rw [h2, zero_smul, add_zero]
  exact hy

end Perp

section Top

variable (hskew : IsSkew B0) (hup : UpperLabelled B0) {E : Rep k B0} (hE : IsExc E)
include hskew hup hE

/-- `L(E^⊥) = {x : χ([E], x) = 0}`. -/
theorem classLat_rperp :
    classLat (rperp E) = LinearMap.ker (chiL (companion B0) E.dimv) := by
  have h := classLat_inf_rperp isWide_top trivial hE hskew hup
  rw [classLat_top, top_inf_eq] at h
  rw [← h]
  congr 1
  funext N
  simp

/-- `ℤⁿ = L(E^⊥) ⊕ ℤ[E]`: the class lattice of `E^⊥` has rank `n - 1`. -/
theorem isCompl_classLat_rperp :
    IsCompl (classLat (rperp E)) (Submodule.span ℤ {E.dimv}) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    rw [classLat_rperp hskew hup hE, LinearMap.mem_ker, map_smul, chiL_apply,
      bil_dimv_self hE hskew hup] at hx
    simp only [smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]
  · rw [codisjoint_iff, eq_top_iff, ← classLat_top (k := k)]
    have h := classLat_le_sup isWide_top trivial hE
    have e : classLat (fun N : Rep k B0 => True ∧ rperp E N) = classLat (rperp E) := by
      congr 1; funext N; simp
    rw [e] at h
    exact h

end Top

end QuiverMutation.ST
