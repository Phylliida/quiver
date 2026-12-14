import QuiverMutation.AdjDescent.ClassLevel
import QuiverMutation.Functional

/-!
# The route lemma (`DESCENT-PROOF.md` Lemma 5.2)

Let `γ_1, …, γ_n` be positive real roots of `cartan B0` (`B0` skew, upper labelled) whose Euler Gram matrix
`(χ(γ_a, γ_b))` is upper unitriangular, let `ψ > 0` on the simple roots, and let `i < k < j` with
`χ(γ_i, γ_j) > 0`. Then the shorter endpoint has nonnegative Euler pairing with the intervening root:
* `ψ(γ_i) < ψ(γ_j) → χ(γ_i, γ_k) ≥ 0`;
* `ψ(γ_j) < ψ(γ_i) → χ(γ_k, γ_j) ≥ 0`.

Proof (the note's argument; every ingredient is a library theorem built from scratch over `ℚ`): realize the
`γ` as an exceptional sequence of modules (`exists_excSeq_of_gram`, Igusa–Schiffler), take a nonzero
`f : E_i → E_j` (`pos_iff_homDim_ne_zero`), which is injective or surjective (`mono_or_epi`,
Happel–Ringel); the heights decide which (`dimv_le_of_injective/surjective`); then right exactness of `Ext¹`
(`extDim1_le_of_injective/surjective`) and Euler's formula (`euler_and_lemma41`).
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST QuiverMutation.AdjDescent

variable {n : ℕ}

lemma ev_mono {ψ : Fin n → ℝ} (hψ : ∀ k, 0 < ψ k) {u v : Vec n} (h : u ≤ v) : ev ψ u ≤ ev ψ v := by
  unfold ev
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h i) (le_of_lt (hψ i))

/-- **The route lemma.** -/
theorem route_lemma {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {γ : Fin n → Vec n}
    (hroot : ∀ a, IsRealRoot (cartan B0) (γ a)) (hpos : ∀ a, Nonneg (γ a))
    (hgram : IsUnitri (Matrix.of fun a b => bil (companion B0) (γ a) (γ b)))
    {ψ : Fin n → ℝ} (hψ : ∀ k, 0 < ψ k) {i k j : Fin n} (hik : i < k) (hkj : k < j)
    (hc : 0 < bil (companion B0) (γ i) (γ j)) :
    (ev ψ (γ i) < ev ψ (γ j) → 0 ≤ bil (companion B0) (γ i) (γ k)) ∧
      (ev ψ (γ j) < ev ψ (γ i) → 0 ≤ bil (companion B0) (γ k) (γ j)) := by
  obtain ⟨E, hE, hdim⟩ := exists_excSeq_of_gram (k := ℚ) hskew hup γ hroot hpos hgram
  have hij : i < j := lt_trans hik hkj
  have hhom := (pos_iff_homDim_ne_zero hskew hup hE hdim hij).1 hc
  obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hhom
  have hme := mono_or_epi (hE.1 i).1 (hE.1 j).1 (hE.2 i j hij).2 f hf
  constructor
  · intro hlt
    have hinj : ∀ l, Function.Injective (f.1 l) := by
      rcases hme with h | h
      · exact h
      · exfalso
        have := dimv_le_of_surjective f h
        rw [hdim, hdim] at this
        exact absurd (ev_mono hψ this) (not_le.2 hlt)
    have hext := extDim1_le_of_injective (E k) f hinj
    have h0 := (hE.2 k j hkj).2
    obtain ⟨he, -⟩ := euler_and_lemma41 hskew hup hE hdim hik
    rw [← he]
    have : extDim1 (E i) (E k) = 0 := by omega
    rw [this]; simp
  · intro hlt
    have hsurj : ∀ l, Function.Surjective (f.1 l) := by
      rcases hme with h | h
      · exfalso
        have := dimv_le_of_injective f h
        rw [hdim, hdim] at this
        exact absurd (ev_mono hψ this) (not_le.2 hlt)
      · exact h
    have hext := extDim1_le_of_surjective (E k) f hsurj
    have h0 := (hE.2 i k hik).2
    obtain ⟨he, -⟩ := euler_and_lemma41 hskew hup hE hdim hkj
    rw [← he]
    have : extDim1 (E k) (E j) = 0 := by omega
    rw [this]; simp

end QuiverMutation.DyadicDescent
