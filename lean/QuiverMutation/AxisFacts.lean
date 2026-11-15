import QuiverMutation.Spectral
import QuiverMutation.Kac

/-!
# Axis facts (a proved statement passed as a hypothesis)

Three statements about the functionals `p = -ℓ⁺` and `q = -ℓ⁻` of the spectral data, all proved
without axioms by the combinatorial argument of `docs/combinatorial-M/PROOF.md`:
* `ellP_yp`: `ℓ⁺(y⁺) > 0` (`ellP_yp_pos_comb`, `ArrowIneq.lean`);
* `pq_ne`: `p, q ≠ 0` on real roots (Corollary 2.3, `pq_ne_zero`, `GenPSet.lean`);
* `perron`: `p < 0 < q` on positive real roots outside `±T` (`perron_regular'`, `GenPSet.lean`).

Some files of the cluster-category path come before those proofs in the import order, so their
lemmas take `AxisFacts sd` as a hypothesis; every reported theorem discharges it with `axisFacts`
(`AxisFactsProof.lean`). It replaces the derived-category facts `kac` and `dlPT_±` on that path.
-/

namespace QuiverMutation

variable {n : ℕ} {B : Mat n}

/-- See the module docstring. -/
structure AxisFacts (sd : SpectralData B) : Prop where
  ellP_yp : 0 < ellP sd ⬝ᵥ sd.yp
  pq_ne : ∀ {β : Vec n}, IsRealRoot (cartan B) β → ev (pF sd) β ≠ 0 ∧ ev (qF sd) β ≠ 0
  perron : ∀ {β : Vec n}, PosRoot B β → (∀ x : ℤ × Fin n, β ≠ tclass B x.1 x.2) →
    (∀ x : ℤ × Fin n, β ≠ -tclass B x.1 x.2) → ev (pF sd) β < 0 ∧ 0 < ev (qF sd) β

/-- A real root is `±` a transjective class, or (outside `±T`) positive with `p < 0 < q`, or
negative with `q < 0 < p`. -/
lemma AxisFacts.split {sd : SpectralData B} (hF : AxisFacts sd) (hskew : IsSkew B) {β : Vec n}
    (hβ : IsRealRoot (cartan B) β) :
    (∃ x : ℤ × Fin n, β = tclass B x.1 x.2) ∨ (∃ x : ℤ × Fin n, β = -tclass B x.1 x.2) ∨
      (Nonneg β ∧ (∀ x : ℤ × Fin n, β ≠ tclass B x.1 x.2) ∧
        (∀ x : ℤ × Fin n, β ≠ -tclass B x.1 x.2) ∧ ev (pF sd) β < 0 ∧ 0 < ev (qF sd) β) ∨
      (Nonpos β ∧ (∀ x : ℤ × Fin n, β ≠ tclass B x.1 x.2) ∧
        (∀ x : ℤ × Fin n, β ≠ -tclass B x.1 x.2) ∧ 0 < ev (pF sd) β ∧ ev (qF sd) β < 0) := by
  by_cases h1 : ∃ x : ℤ × Fin n, β = tclass B x.1 x.2
  · exact Or.inl h1
  by_cases h2 : ∃ x : ℤ × Fin n, β = -tclass B x.1 x.2
  · exact Or.inr (Or.inl h2)
  push Not at h1 h2
  right; right
  rcases realRoot_nonneg_or_nonpos B hskew hβ with hn | hn
  · exact Or.inl ⟨hn, h1, h2, hF.perron ⟨hβ, hn⟩ h1 h2⟩
  · right
    have hpos : Nonneg (-β) := fun i => by have := hn i; simp only [Pi.neg_apply]; linarith
    have h := hF.perron ⟨hβ.neg (isCartanLike_cartan hskew), hpos⟩
      (fun x hx => h2 x (by rw [← neg_neg β, hx]))
      (fun x hx => h1 x (neg_inj.1 hx))
    rw [ev_neg, ev_neg] at h
    exact ⟨hn, h1, h2, by linarith [h.1], by linarith [h.2]⟩

end QuiverMutation
