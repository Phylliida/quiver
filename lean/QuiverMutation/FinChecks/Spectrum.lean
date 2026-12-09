import Mathlib

/-!
# Locating all roots of a real-rooted integer polynomial

If a complex polynomial of degree `n` has `n` distinct real roots `r₀ < ⋯ < r_{n−1}` (found by sign changes),
then these are all of its roots; so counting eigenvalues of modulus `> 1` reduces to counting the `rᵢ`.
-/

namespace FinChecks

open Polynomial

/-- Intermediate value theorem with a strict sign change. -/
theorem exists_root_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : f a * f b < 0) : ∃ r ∈ Set.Ioo a b, f r = 0 := by
  rcases lt_or_gt_of_ne (show f a ≠ 0 by intro h0; simp [h0] at h) with ha | ha
  · have hb : 0 < f b := by nlinarith
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hab.le hf.continuousOn ⟨ha, hb⟩
    exact ⟨r, hr, hr0⟩
  · have hb : f b < 0 := by nlinarith
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hab.le hf.continuousOn ⟨hb, ha⟩
    exact ⟨r, hr, hr0⟩

/-- `n` distinct real roots of a degree-`n` complex polynomial are all its roots. -/
theorem roots_eq_of_real_roots {n : ℕ} (q : ℂ[X]) (hq : q ≠ 0) (hdeg : q.natDegree = n)
    (r : Fin n → ℝ) (hr : Function.Injective r) (hroot : ∀ i, q.IsRoot (r i)) :
    q.roots = (Finset.univ.val.map fun i => (r i : ℂ)) := by
  have hinj : Function.Injective fun i => (r i : ℂ) := fun i j h => hr (Complex.ofReal_injective h)
  have hnd : (Finset.univ.val.map fun i => (r i : ℂ)).Nodup :=
    Multiset.Nodup.map hinj Finset.univ.nodup
  have hle : (Finset.univ.val.map fun i => (r i : ℂ)) ≤ q.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_roots hq).mpr (hroot i)
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, ← hdeg]
  exact card_roots' q

/-- The number of roots of modulus `> 1`. -/
theorem card_expanding {n : ℕ} (q : ℂ[X]) (hq : q ≠ 0) (hdeg : q.natDegree = n)
    (r : Fin n → ℝ) (hr : Function.Injective r) (hroot : ∀ i, q.IsRoot (r i)) :
    (q.roots.filter fun z => 1 < ‖z‖).card = (Finset.univ.filter fun i => 1 < |r i|).card := by
  rw [roots_eq_of_real_roots q hq hdeg r hr hroot, Multiset.filter_map, Multiset.card_map]
  simp [Complex.norm_real]
  rfl

end FinChecks
