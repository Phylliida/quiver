import QuiverMutation.SmallCancel.Twist
import QuiverMutation.SmallCancel.FreeProd.Cert
import QuiverMutation.Collatz.Presentation

/-!
# SC-M5 for the explicit instances: `K = G * ⟨x⟩` embeds in `J / ⟨⟨r(h)⟩⟩`

`K = ⟨S, x | rels⟩` is presented on `Fin (k + 1)` with the relators of `G` lifted along `Fin.castSucc` (`x` is the
last generator). Collatz: the generators of `K` are nontrivial (permutation representations, checked by `decide`),
so the certificate words are assigned to the generators directly. KLR: twisted generators (`Twist.lean`).
-/

namespace SmallCancel.Embed

open SmallCancel SmallCancel.FP Monoid WordProblem

/-! ### Collatz -/

/-- `a ↦ x + 1`, `t, s ↦ 2x` on `ZMod 5` (as permutations of `Fin 5`), `b, c ↦ 1`. -/
def collatzRepA : Fin 6 → Equiv.Perm (Fin 5) :=
  ![finRotate 5, 1, List.formPerm [1, 2, 4, 3], List.formPerm [1, 2, 4, 3], 1, 1]

/-- The generator `j ∈ {b, t, s, c}` alone, to `C₂`. -/
def collatzRepZ (j : Fin 6) : Fin 6 → Equiv.Perm (Fin 2) :=
  fun i => if i = j then Equiv.swap 0 1 else 1

theorem collatzRepA_rels : ∀ r ∈ liftRels Collatz.collatzRels, evalW collatzRepA r = 1 := by
  decide +kernel

theorem collatzRepZ_rels : ∀ j : Fin 6, j ≠ 0 → ∀ r ∈ liftRels Collatz.collatzRels,
    evalW (collatzRepZ j) r = 1 := by
  decide +kernel

/-- The generators of `K_C = G_C * ⟨x⟩` are nontrivial. -/
theorem collatz_gen_ne_one : ∀ j : Fin 6, (PresentedGroup.of j : KG (liftRels Collatz.collatzRels)) ≠ 1 := by
  intro j
  by_cases hj : j = 0
  · subst hj
    exact of_ne_one_of_hom collatzRepA collatzRepA_rels (by decide)
  · exact of_ne_one_of_hom (collatzRepZ j) (collatzRepZ_rels j hj) (by simp [collatzRepZ])

/-- **SC-M5 for Collatz**: `K_C = G_C * ⟨x⟩` embeds in `J / ⟨⟨r(h)⟩⟩` via `g ↦ h_g`. -/
theorem collatz_kToQ_injective : Function.Injective (kToQ hCollatz (liftRels Collatz.collatzRels)) :=
  kToQ_injective _ _ winHyp_collatz hCollatz_reduced collatz_gen_ne_one

theorem collatz_subst_mem_iff (w : FreeGroup (Fin 6)) :
    subst hCollatz w ∈ Subgroup.normalClosure (relJ hCollatz (liftRels Collatz.collatzRels)) ↔
      w ∈ Subgroup.normalClosure (relSet (liftRels Collatz.collatzRels)) :=
  subst_mem_iff _ _ winHyp_collatz hCollatz_reduced collatz_gen_ne_one w

/-- **SC-M5 for Collatz, twisted form** (the form used by Theorem J; `ψ g_j = h_j h_x⁻¹`). -/
theorem collatz_twist_mem_iff (w : FreeGroup (Fin 6)) :
    (subst hCollatz).comp tau w ∈
        Subgroup.normalClosure ((subst hCollatz).comp tau '' relSet (liftRels Collatz.collatzRels)) ↔
      w ∈ Subgroup.normalClosure (relSet (liftRels Collatz.collatzRels)) :=
  twist_mem_iff hCollatz winHyp_collatz hCollatz_reduced _ w

end SmallCancel.Embed
