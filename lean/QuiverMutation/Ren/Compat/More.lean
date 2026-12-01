/-
New file of the Ren backport (not in https://github.com/32805433/Small-Groups): further local copies of
declarations missing from the Mathlib of this repository (see `QuiverMutation/Ren/Compat.lean`; kept separate so
that additions do not rebuild every importer of that file). Copied from Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (Nov 2026, Apache 2.0) with minimal edits; upstream names are kept.
-/
module

public import QuiverMutation.Ren.Compat.Imports

@[expose] public section

open scoped TensorProduct

/-- Copied from Mathlib `Mathlib/LinearAlgebra/TensorProduct/Defs.lean` (upstream proof uses `induction_on`'s
former body; here it is derived from this Mathlib's `TensorProduct.induction_on`). -/
@[elab_as_elim]
protected theorem TensorProduct.inductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] {motive : M ⊗[R] N → Prop} (z : M ⊗[R] N)
    (tmul : ∀ x y, motive (x ⊗ₜ[R] y)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add

/-- Copied from Mathlib `Mathlib/Algebra/Group/Subgroup/Basic.lean`. -/
theorem Subgroup.mem_normalizer_iff_map_conj_eq {G : Type*} [Group G] {H : Subgroup G} {g : G} :
    g ∈ Subgroup.normalizer (H : Set G) ↔ H.map (MulAut.conj g : G →* G) = H := by
  rw [Subgroup.mem_normalizer_iff_conj_image_eq, ← SetLike.coe_set_eq (p := H.map _), Subgroup.coe_map]
  rfl
