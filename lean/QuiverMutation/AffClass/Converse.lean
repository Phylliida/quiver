import QuiverMutation.AffClass.Affine
import QuiverMutation.UGPattern

/-!
# AFFCLASS: the converse — affine diagrams are positive semidefinite and singular

`psd_of_isAffOrient`, `not_posDef_of_isAffOrient`: every orientation of an affine diagram has a positive
semidefinite, not positive definite Cartan form (the null root is a positive radical vector; `UGPattern.psd_of_u`).
With part 2 this gives the classification as an equivalence (`psd_not_posDef_iff`), and with part 1 the
trichotomy for connected quivers (`trichotomy`): Dynkin (positive definite), affine (positive semidefinite,
singular), or the Cartan form is indefinite.
-/

namespace QuiverMutation.AffClass

open Matrix FiniteType Gabriel UGFinite

variable {n : ℕ}

lemma cartan_relabel_eq {B : Mat n} {Y : AffFamily} {σ : Equiv.Perm (Fin n)}
    (habs : ∀ i j, |B (σ i) (σ j)| = |Y.quiver n i j|) : cartan (relabel σ B) = cartan (Y.quiver n) :=
  cartan_congr_abs habs

/-- Orientations of affine diagrams have positive semidefinite Cartan forms. -/
theorem psd_of_isAffOrient {B : Mat n} (h : IsAffOrient B) : ∀ x : Vec n, 0 ≤ bil (cartan B) x x := by
  obtain ⟨Y, hY, σ, habs⟩ := h
  rw [← psd_relabel_iff σ, cartan_relabel_eq habs]
  have hsk := AffFamily.quiver_isSkew hY
  have hG : GCM (cartan (Y.quiver n)) :=
    ⟨fun i => by simp [cartan], fun i j hij => by simp [cartan, hij], cartan_symm hsk⟩
  have hu := UGPattern.psd_of_u (K := Finset.univ) hG (Y.delta n) (fun i _ => AffFamily.delta_pos hY i)
    (fun i _ => by
      have := congrFun (AffFamily.cartan_mulVec_delta hY) i
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      rw [this])
  intro x
  have := hu x (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [bil_eq_sum]
  exact this

/-- Orientations of affine diagrams have singular Cartan forms. -/
theorem not_posDef_of_isAffOrient {B : Mat n} (h : IsAffOrient B) : ¬ FiniteType.PosDef (cartan B) := by
  obtain ⟨Y, hY, σ, habs⟩ := h
  rw [← posDef_relabel_iff σ, cartan_relabel_eq habs]
  intro hpd
  have hne : Y.delta n ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := AffFamily.exists_delta_eq_one hY
    rw [h0] at hi; simp at hi
  have := hpd _ hne
  simp [bil, AffFamily.cartan_mulVec_delta hY] at this

/-- **Classification of connected positive semidefinite singular simply-laced diagrams, as an equivalence.** -/
theorem psd_not_posDef_iff {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    ((∀ x : Vec n, 0 ≤ bil (cartan B) x x) ∧ ¬ FiniteType.PosDef (cartan B)) ↔ IsAffOrient B :=
  ⟨fun h => isAffOrient_of_psd hB hconn h.1 h.2,
    fun h => ⟨psd_of_isAffOrient h, not_posDef_of_isAffOrient h⟩⟩

/-- **Trichotomy** for a connected quiver: Dynkin (positive definite form), affine (positive semidefinite
singular form), or indefinite form (simply-laced symmetric case of Kac, *Infinite-dimensional Lie algebras*,
3rd ed., Theorem 4.3 with Theorem 4.8). -/
theorem trichotomy {B : Mat (n + 1)} (hB : IsSkew B) (hconn : IsConnected B) :
    IsDynOrient B ∨ IsAffOrient B ∨ ∃ x : Vec (n + 1), bil (cartan B) x x < 0 := by
  by_cases hpd : FiniteType.PosDef (cartan B)
  · exact Or.inl (isDynOrient_of_posDef n B hB hconn hpd)
  by_cases hpsd : ∀ x : Vec (n + 1), 0 ≤ bil (cartan B) x x
  · exact Or.inr (Or.inl (isAffOrient_of_psd hB hconn hpsd hpd))
  push Not at hpsd
  exact Or.inr (Or.inr hpsd)

end QuiverMutation.AffClass
