import QuiverMutation.AdjDescent.Correct
import QuiverMutation.ProperOrders

/-!
# The adjacent descent at every order of `Λ(B^t)` (PROOF.md, Theorem, "or any order in a class")

`docs/adjacent-descent/PROOF.md`. Proposition `anyclass` (`isTransport_of_inLambda`): for a seed
`t = seedOf B ks` of a connected wild acyclic `B` and an order `o ∈ Λ(B^t)`, the companion
`U = U(B^t, o)` has transport data `L` (`IsTransport B U L`: `Lᵀ U₀ L = U`, the columns of `L` are
real roots whose reflections generate `W`). These are exactly the hypotheses of
`adj_descent_correct`, so the Theorem holds at every such order (as `anyclass_lambda` does for the
full descent).
-/

namespace QuiverMutation.AdjDescent

open Matrix

variable {m : ℕ} {B : Mat (m + 1)}

/-- **The Theorem at every order of `Λ(B^t)`.** For a seed `t = seedOf B ks` of a connected wild
acyclic `B` and `o ∈ Λ(B^t)`, with `U = U(B^t, o)`, there is transport data `L` such that for every
generic `u > 0` and `ψ = η (φ_u ∘ L)`, `η > 0`, the conclusions of `adj_descent_correct` hold:
the adjacent descent terminates, and every terminal state is obtuse, is (after reindexing) a
terminal state of the full descent, is mapped by `L` onto the slice simple system, and certifies
mutation equivalence with `B`. -/
theorem adj_descent_correct_lambda (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin (m + 1))
    (ks : List (Fin (m + 1))) (o : Equiv.Perm (Fin (m + 1))) (ho : InLambda (seedOf B ks).B o)
    {U : Mat (m + 1)} (hUo : U = companionAt (seedOf B ks).B o) :
    ∃ L : Mat (m + 1), IsTransport B U L ∧
      ∀ (ψ : Fin (m + 1) → ℝ) (η u : ℝ), 0 < η → 0 < u → (∀ x, tu sd x ≠ u) →
        (∀ v : Vec (m + 1), ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) →
        (∀ chain : ℕ → (Fin (m + 1) → Vec (m + 1)), chain 0 = (fun a => normPos ψ (simple a)) →
            ¬ ∀ k, AStep U ψ (chain k) (chain (k + 1))) ∧
        ∀ Γ, Relation.ReflTransGen (AStep U ψ) (fun a => normPos ψ (simple a)) Γ →
          (∀ Γ', ¬ AStep U ψ Γ Γ') →
          IsUnitri (gram U Γ) ∧ (∀ a b, a < b → bil U (Γ a) (Γ b) ≤ 0) ∧
          (∃ Q : Equiv.Perm (Fin (m + 1)),
            Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) (Γ ∘ Q) ∧
            ∀ Γ', ¬ DStep (U + Uᵀ) ψ (Γ ∘ Q) Γ') ∧
          (∃ (w : Mat (m + 1)) (π : Equiv.Perm (Fin (m + 1))), IsW (cartan B) w ∧
            PosSys B (phiU sd u) = WPos B w ∧ ∀ i, L *ᵥ Γ i = w *ᵥ simple (π i)) ∧
          ∃ (ks' : List (Fin (m + 1))) (π0 : Equiv.Perm (Fin (m + 1))),
            mutateSeq ks' B = relabel π0 (quiverOfGram (gram U Γ)) := by
  subst hUo
  obtain ⟨L, hL⟩ := isTransport_of_inLambda hskew hup ks o ho
  refine ⟨L, hL, fun ψ η u hη hu hgen hψ => ?_⟩
  obtain ⟨hgram, hroots, hgenL⟩ := hL
  exact adj_descent_correct hskew hup hconn hwild sd i0 hgram (companion_isUnitri _) hroots hgenL
    hη hu hgen hψ

end QuiverMutation.AdjDescent
