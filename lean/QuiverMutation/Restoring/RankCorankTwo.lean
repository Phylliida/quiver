import QuiverMutation.Restoring.FreeMain
import QuiverMutation.Restoring.CorankTwo
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Rank two and corank two: the restoring group is cyclic and torsion-free (RESTO)

Combining T6 (`restoringGroup_isFree`: rank 2 ⇒ free, hence torsion-free) with T5(a)
(`corank_two_structure`: corank 2 ⇒ a cyclic subgroup of index ≤ 2 whose complement consists of involutions):
when `rank P = 2` and `corank P = 2` (in particular for every `4 × 4` strict source of corank 2) the restoring group
is cyclic and torsion-free, i.e. trivial or `ℤ` — the wiki's "corank 2: trivial or ℤ" in this case.
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ} {P : Mat n} {v : Vec n}

/-- Free groups have no nontrivial elements of finite order. -/
lemma eq_one_of_pow_eq_one_of_isFree {G : Type} [Group G] [IsFreeGroup G] {g : G} {k : ℕ} (hk : k ≠ 0)
    (h : g ^ k = 1) : g = 1 := by
  let e := IsFreeGroup.toFreeGroup G
  have h' : (e g) ^ k = (1 : FreeGroup (IsFreeGroup.Generators G)) ^ k := by
    rw [← map_pow, h, map_one, one_pow]
  have := IsMulTorsionFree.pow_left_injective hk h'
  exact e.injective (this.trans (map_one e).symm)

/-- **Rank 2 and corank 2 ⇒ trivial or `ℤ`.** For a strict source `(P, v)` with `rank P = 2` and
`finrank ℤ (ker P) = 2`, the restoring group is cyclic and has no nontrivial element of finite order. -/
theorem restoringGroup_cyclic_of_rank_two_corank_two (hP : IsStrictSource P v) (hr : P.rank = 2)
    (hc : Module.finrank ℤ (kerLat P) = 2) :
    IsCyclic (restoringGroup P) ∧ ∀ (g : restoringGroup P) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1 := by
  haveI := restoringGroup_isFree hP hr
  have htf : ∀ (g : restoringGroup P) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1 :=
    fun g k hk h => eq_one_of_pow_eq_one_of_isFree hk h
  refine ⟨?_, htf⟩
  obtain ⟨H, hcyc, -, hout⟩ := corank_two_structure hP hc
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    by_contra hg
    have h1 := htf g 2 (by norm_num) (by rw [pow_two]; exact hout g hg)
    exact hg (h1 ▸ H.one_mem)
  subst htop
  exact isCyclic_of_surjective (Subgroup.topEquiv : (⊤ : Subgroup (restoringGroup P)) ≃* _).toMonoidHom
    (Subgroup.topEquiv).surjective

/-- **`4 × 4` strict sources of corank 2**: the restoring group is trivial or `ℤ` (cyclic and torsion-free). -/
theorem restoringGroup_cyclic_four (P : Mat 4) {v : Vec 4} (hP : IsStrictSource P v)
    (hc : Module.finrank ℤ (kerLat P) = 2) :
    IsCyclic (restoringGroup P) ∧ ∀ (g : restoringGroup P) (k : ℕ), k ≠ 0 → g ^ k = 1 → g = 1 := by
  have hr : P.rank = 2 := by have := finrank_kerLat_add_rank P; omega
  exact restoringGroup_cyclic_of_rank_two_corank_two hP hr hc

end Restoring
