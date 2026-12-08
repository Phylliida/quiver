import QuiverMutation.Gabriel.Dynkin

/-!
# Reflection stability of indecomposable dimension vectors (GAB, Kac step (3))

[BGP, Thm 1.1] / [Kac80, §1]: for a sink `v` of `B` and `R` the reflected quiver, over any field, `F_v^+`
induces a bijection between isomorphism classes of indecomposable representations of `B` of dimension
`α ≠ eᵥ` and isomorphism classes of indecomposable representations of `R` of dimension `s_v α`:
* `Sp_indec_dimv`: `F_v^+ V` is indecomposable of dimension `s_v α` (`stepPlus`);
* `iso_of_Sp_iso`: `F_v^+ V ≅ F_v^+ V' ⇒ V ≅ V'`;
* `exists_Sp_iso`: every indecomposable `W` of `R` of dimension `s_v α` is `≅ F_v^+ V` for an indecomposable
  `V` of dimension `α`.
In particular the set of dimension vectors of indecomposables is stable under admissible simple reflections
(`indecDim_reflect`, `indecDim_reflect_iff`).
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k]

variable {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

/-- `α` is the dimension vector of an indecomposable representation. -/
def IsIndecDim (k : Type) [Field k] (B0 : Mat n) (α : Vec n) : Prop :=
  ∃ V : Rep k B0, IsIndec V ∧ V.dimv = α

lemma reflVec_ne_simple {α : Vec n} (hα : ∀ i, 0 ≤ α i) (hv : (B v v).toNat = 0) :
    reflVec B v α ≠ simple v := by
  intro h
  have := congrArg (reflVec B v) h
  rw [reflVec_reflVec B hv] at this
  have h2 := congrFun this v
  rw [reflVec_self] at h2
  have : ∑ i, ((B i v).toNat : ℤ) * simple v i = 0 := by
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [simple, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ v) h)]
    rw [hv]; simp
  rw [this] at h2
  have := hα v
  simp [simple] at h2
  omega

theorem Sp_indec_dimv {V : Rep k B} (hV : IsIndec V) (hd : V.dimv ≠ simple v) :
    IsIndec (Sp hr V) ∧ (Sp hr V).dimv = reflVec B v V.dimv :=
  ⟨(stepPlus hr hV hd).1, (stepPlus hr hV hd).2.1⟩

/-- `F_v^+` is injective on isomorphism classes of indecomposables `≠ S(v)`. -/
theorem iso_of_Sp_iso {V V' : Rep k B} (hV : IsIndec V) (hV' : IsIndec V')
    (hd : V.dimv ≠ simple v) (hd' : V'.dimv ≠ simple v) (φ : RepIso (Sp hr V) (Sp hr V')) :
    Nonempty (RepIso V V') := by
  obtain ⟨-, -, ⟨η⟩⟩ := stepPlus hr hV hd
  obtain ⟨-, -, ⟨η'⟩⟩ := stepPlus hr hV' hd'
  exact ⟨(η.symm.trans (Sm.mapIso hr φ)).trans η'⟩

/-- Every indecomposable of `R` of dimension `s_v α` comes from an indecomposable of dimension `α`. -/
theorem exists_Sp_iso {α : Vec n} (hα : ∀ i, 0 ≤ α i) {W : Rep k R} (hW : IsIndec W)
    (hd : W.dimv = reflVec B v α) :
    ∃ V : Rep k B, IsIndec V ∧ V.dimv = α ∧ Nonempty (RepIso W (Sp hr V)) := by
  have hne : W.dimv ≠ simple v := by rw [hd]; exact reflVec_ne_simple hα (hr.sinkB v)
  obtain ⟨hI, hdim, ⟨η⟩⟩ := stepMinus hr hW hne
  refine ⟨Sm hr W, hI, ?_, ⟨η⟩⟩
  rw [hdim, hd, reflVec_reflVec B (hr.sinkB v)]

include hr in
/-- **Indecomposable dimension vectors are stable under admissible reflections.** -/
theorem indecDim_reflect {α : Vec n} (h : IsIndecDim k B α) (hne : α ≠ simple v) :
    IsIndecDim k R (reflVec B v α) := by
  obtain ⟨V, hV, rfl⟩ := h
  exact ⟨Sp hr V, Sp_indec_dimv hr hV hne⟩

include hr in
theorem indecDim_reflect_iff {α : Vec n} (hα : ∀ i, 0 ≤ α i) (hne : α ≠ simple v) :
    IsIndecDim k B α ↔ IsIndecDim k R (reflVec B v α) := by
  refine ⟨fun h => indecDim_reflect hr h hne, fun ⟨W, hW, hd⟩ => ?_⟩
  obtain ⟨V, hV, hdV, -⟩ := exists_Sp_iso hr hα hW hd
  exact ⟨V, hV, hdV⟩

end QuiverMutation.Gabriel
