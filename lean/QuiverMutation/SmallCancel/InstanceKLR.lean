import QuiverMutation.SmallCancel.Twist
import QuiverMutation.SmallCancel.FreeProd.Cert
import QuiverMutation.KLR.Explicit.Datum

/-!
# SC-M5 for the explicit KLR relators

`K = G_KLR * ⟨x⟩`, in the twisted generators `y_j = g_j x` (`Twist.lean`), so no knowledge of `G_KLR` is needed.
-/

namespace SmallCancel.Embed

open SmallCancel SmallCancel.FP WordProblem

/-- **SC-M5 for KLR**: for `ψ = subst hKLR ∘ tau` (`ψ g_j = h_j h_x⁻¹`, `ψ x = h_x`),
`ψ w ∈ ⟨⟨ψ '' R⟩⟩_J ↔ w ∈ ⟨⟨R⟩⟩` for the relators `R` of `G_KLR * ⟨x⟩`. -/
theorem klr_twist_mem_iff (w : FreeGroup (Fin 4)) :
    (subst hKLR).comp tau w ∈
        Subgroup.normalClosure ((subst hKLR).comp tau '' relSet (liftRels Undecidability.Explicit.klrRels)) ↔
      w ∈ Subgroup.normalClosure (relSet (liftRels Undecidability.Explicit.klrRels)) :=
  twist_mem_iff hKLR winHyp_klr hKLR_reduced _ w

end SmallCancel.Embed
