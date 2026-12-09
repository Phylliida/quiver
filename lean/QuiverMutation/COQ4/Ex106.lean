import QuiverMutation.COQ4.TreeFacts
import QuiverMutation.COQ3.Trees8

/-!
# [FN, Example 10.6]: two 8-vertex tree quivers with equal Alexander polynomials

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

`COQ3.treeL`, `COQ3.treeR` are the two quivers of [FN, (10.1)].

* **`fn_ex_10_6_alex`**: both are tree quivers with non-isomorphic underlying trees and, for every
  cyclic (linear) ordering, the same Alexander polynomial
  `t⁸ - t⁷ - 5t⁶ + 13t⁵ - 16t⁴ + 13t³ - 5t² - t + 1 = (t⁴ + 3t³ + t² + 3t + 1)(t - 1)⁴`.
* **`fn_ex_10_6_sole`**: this is the sole example with `n ≤ 8`: two tree quivers on `n ≤ 8`
  vertices with equal Alexander polynomials have isomorphic underlying trees, unless their trees are
  (in some order) the two trees of (10.1).
* **`fn_ex_10_6_lattice`**: every `c₀ + c₁t + ⋯ + c₇t⁷ ∈ 𝐝₇(Q, t)` of the left quiver satisfies
  `c₃ + c₄ + c₅ - c₆ - c₇ ≡ 0 mod 3`; for the right quiver this fails for some element of `𝐝₇`.
* **`fn_ex_10_6_distinguished`**: hence the Alexander lattices `𝐝₇` differ and the cosquares are not
  conjugate in `GL(8, ℤ)` (for all cyclic orderings).
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial SimpleGraph QuiverMutation.COQ3

/-- Parent arrays (in `treeList 8`) of the left and right trees of [FN, (10.1)]. -/
def treeLpar : List ℕ := [0, 0, 0, 0, 1, 1, 1]
def treeRpar : List ℕ := [0, 0, 0, 0, 0, 1, 6]

/-- The common Alexander polynomial of [FN, Ex 10.6]. -/
noncomputable def ex106Poly : ℤ[X] :=
  X ^ 8 - X ^ 7 - 5 * X ^ 6 + 13 * X ^ 5 - 16 * X ^ 4 + 13 * X ^ 3 - 5 * X ^ 2 - X + 1

lemma treeL_iso : Nonempty (ugraph treeL ≃g parGraph 8 treeLpar) :=
  iso_of_perm (σ := [2, 0, 1, 5, 3, 4, 6, 7]) (by decide) (by decide) (by decide) (by decide +kernel)

lemma treeR_iso : Nonempty (ugraph treeR ≃g parGraph 8 treeRpar) :=
  iso_of_perm (σ := [2, 3, 4, 0, 5, 1, 6, 7]) (by decide) (by decide) (by decide) (by decide +kernel)

lemma treeL_skew : IsSkew treeL := by unfold IsSkew; decide +kernel
lemma treeR_skew : IsSkew treeR := by unfold IsSkew; decide +kernel
lemma treeL_abs : ∀ a b, |treeL a b| ≤ 1 := by decide +kernel
lemma treeR_abs : ∀ a b, |treeR a b| ≤ 1 := by decide +kernel
lemma treeLpar_valid : treeLpar.length = 7 ∧ ValidPar 8 treeLpar := by decide
lemma treeRpar_valid : treeRpar.length = 7 ∧ ValidPar 8 treeRpar := by decide

lemma treeL_forest : IsForest treeL := isForest_of_iso treeL_skew treeLpar_valid.2 treeL_iso
lemma treeR_forest : IsForest treeR := isForest_of_iso treeR_skew treeRpar_valid.2 treeR_iso

lemma ex106_list : treePoly 8 treeLpar = [1, -1, -5, 13, -16, 13, -5, -1, 1] ∧
    treePoly 8 treeRpar = [1, -1, -5, 13, -16, 13, -5, -1, 1] := by decide +kernel

lemma toPoly_ex106 : toPoly [1, -1, -5, 13, -16, 13, -5, -1, 1] = ex106Poly := by
  simp [ex106Poly]; ring

/-- **[FN, Example 10.6]** The two quivers of (10.1) are tree quivers with non-isomorphic
underlying trees; every tree quiver whose underlying tree is isomorphic to either of them has, for
every linear (equivalently, cyclic) ordering, the Alexander polynomial
`t⁸ - t⁷ - 5t⁶ + 13t⁵ - 16t⁴ + 13t³ - 5t² - t + 1 = (t⁴ + 3t³ + t² + 3t + 1)(t - 1)⁴`. -/
theorem fn_ex_10_6_alex :
    IsTreeQuiver treeL ∧ IsTreeQuiver treeR ∧ IsEmpty (ugraph treeL ≃g ugraph treeR) ∧
    (∀ B : Mat 8, IsSkew B → (∀ a b, |B a b| ≤ 1) →
      (Nonempty (ugraph B ≃g ugraph treeL) ∨ Nonempty (ugraph B ≃g ugraph treeR)) →
      ∀ o : Equiv.Perm (Fin 8), alexPoly (companionAt B o) = ex106Poly) ∧
    ex106Poly = (X ^ 4 + 3 * X ^ 3 + X ^ 2 + 3 * X + 1) * (X - 1) ^ 4 := by
  refine ⟨isTreeQuiver_of_iso treeL_skew treeL_abs treeLpar_valid.1 treeLpar_valid.2 treeL_iso,
    isTreeQuiver_of_iso treeR_skew treeR_abs treeRpar_valid.1 treeRpar_valid.2 treeR_iso,
    ⟨fun φ => ?_⟩, fun B hB h1 hBQ o => ?_, by simp only [ex106Poly]; ring⟩
  · obtain ⟨ψL⟩ := treeL_iso
    obtain ⟨ψR⟩ := treeR_iso
    have := treeList_noniso (n := 8) (by norm_num) (T := treeLpar) (T' := treeRpar) (by decide)
      (by decide) ⟨(ψL.symm.trans φ).trans ψR⟩
    exact absurd this (by decide)
  · rcases hBQ with hBQ | hBQ
    · rw [alexPoly_tree hB h1 treeLpar_valid.2 treeL_iso hBQ o, ex106_list.1, toPoly_ex106]
    · rw [alexPoly_tree hB h1 treeRpar_valid.2 treeR_iso hBQ o, ex106_list.2, toPoly_ex106]

/-! ### The sole example with `n ≤ 8` -/

/-- All coincidences of `Δ` among listed trees on `n ≤ 8` vertices. -/
def Collide (n : ℕ) : Prop :=
  ∀ T ∈ treeList n, ∀ T' ∈ treeList n, treePoly n T = treePoly n T' →
    T = T' ∨ (T = treeLpar ∧ T' = treeRpar) ∨ (T = treeRpar ∧ T' = treeLpar)

lemma collide : ∀ n, n ≤ 8 → Collide n := by
  intro n hn
  unfold Collide
  interval_cases n <;> decide +kernel

/-- **[FN, Example 10.6]** "The sole example with `n ≤ 8`": if two tree quivers on `n ≤ 8` vertices
(with any cyclic orderings) have the same Alexander polynomial, then their underlying trees are
isomorphic, or they are (in some order) the two trees of (10.1). -/
theorem fn_ex_10_6_sole {n : ℕ} (hn : n ≤ 8) {B B' : Mat n} (hB : IsTreeQuiver B)
    (hB' : IsTreeQuiver B') (o o' : Equiv.Perm (Fin n))
    (h : alexPoly (companionAt B o) = alexPoly (companionAt B' o')) :
    Nonempty (ugraph B ≃g ugraph B') ∨
      (Nonempty (ugraph B ≃g ugraph treeL) ∧ Nonempty (ugraph B' ≃g ugraph treeR)) ∨
      (Nonempty (ugraph B ≃g ugraph treeR) ∧ Nonempty (ugraph B' ≃g ugraph treeL)) := by
  obtain ⟨T, hT, ⟨φ⟩⟩ := tree_classification (by omega) _ hB.2.2
  obtain ⟨T', hT', ⟨φ'⟩⟩ := tree_classification (by omega) _ hB'.2.2
  obtain ⟨hlT, hvT⟩ := treeList_valid n (by omega) T hT
  obtain ⟨hlT', hvT'⟩ := treeList_valid n (by omega) T' hT'
  rw [alexPoly_eq_treePoly hB.1 hB.2.1 hvT φ o, alexPoly_eq_treePoly hB'.1 hB'.2.1 hvT' φ' o'] at h
  have hl := eq_of_toPoly_eq (by rw [treePoly_length n (by omega) T hT,
    treePoly_length n (by omega) T' hT']) h
  rcases collide n hn T hT T' hT' hl with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨φ.trans φ'.symm⟩
  · obtain rfl : n = 8 := by rw [← hlT]; rfl
    obtain ⟨ψL⟩ := treeL_iso
    obtain ⟨ψR⟩ := treeR_iso
    exact Or.inr (Or.inl ⟨⟨φ.trans ψL.symm⟩, ⟨φ'.trans ψR.symm⟩⟩)
  · obtain rfl : n = 8 := by rw [← hlT]; rfl
    obtain ⟨ψL⟩ := treeL_iso
    obtain ⟨ψR⟩ := treeR_iso
    exact Or.inr (Or.inr ⟨⟨φ.trans ψR.symm⟩, ⟨φ'.trans ψL.symm⟩⟩)

/-! ### The Alexander lattices `𝐝₇` -/

/-- Weights of `c₃ + c₄ + c₅ - c₆ - c₇`. -/
def w106 : List ℤ := [0, 0, 0, 1, 1, 1, -1, -1]

lemma linP_w106 (f : ℤ[X]) :
    linP w106 f = f.coeff 3 + f.coeff 4 + f.coeff 5 - f.coeff 6 - f.coeff 7 := by
  simp [linP, w106, Finset.sum_range_succ]; ring

lemma treeL_minors : ∀ r c : Fin 8, (3 : ℤ) ∣ linL w106 (minorL (companion treeL) r c) := by
  decide +kernel

lemma treeR_minor00 : ¬ (3 : ℤ) ∣ linL w106 (minorL (companion treeR) 0 0) := by
  decide +kernel

/-- **[FN, Example 10.6]** For the left tree quiver of (10.1) (any cyclic ordering), every
polynomial `c₀ + c₁t + ⋯ + c₇t⁷ ∈ 𝐝₇(Q, t)` satisfies `c₃ + c₄ + c₅ - c₆ - c₇ ≡ 0 mod 3`; for the
right one this congruence fails for some element of `𝐝₇(Q, t)`. -/
theorem fn_ex_10_6_lattice :
    (∀ (o : Equiv.Perm (Fin 8)), ∀ f ∈ alexLattice (companionAt treeL o) 7,
      f.coeff 3 + f.coeff 4 + f.coeff 5 - f.coeff 6 - f.coeff 7 ≡ 0 [ZMOD 3]) ∧
    (∀ (o : Equiv.Perm (Fin 8)), ∃ f ∈ alexLattice (companionAt treeR o) 7,
      ¬ f.coeff 3 + f.coeff 4 + f.coeff 5 - f.coeff 6 - f.coeff 7 ≡ 0 [ZMOD 3]) := by
  refine ⟨fun o f hf => ?_, fun o => ?_⟩
  · rw [alexLattice_forest treeL_skew treeL_forest] at hf
    rw [Int.modEq_zero_iff_dvd, ← linP_w106]
    exact alexLattice_dvd (companion treeL) w106 3 treeL_minors f hf
  · refine ⟨toPoly (minorL (companion treeR) 0 0), ?_, ?_⟩
    · rw [alexLattice_forest treeR_skew treeR_forest]
      exact minor_mem_alexLattice _ 0 0
    · rw [Int.modEq_zero_iff_dvd, ← linP_w106, linP_toPoly]
      exact treeR_minor00

/-- **[FN, Example 10.6]** The two COQs are distinguished by their Alexander lattices `𝐝₇`, hence
by the `GL(8, ℤ)` conjugacy classes of their cosquares (for all cyclic orderings). -/
theorem fn_ex_10_6_distinguished (o o' : Equiv.Perm (Fin 8)) :
    alexLattice (companionAt treeL o) 7 ≠ alexLattice (companionAt treeR o') 7 ∧
    ¬ IntConj (cosquare (companionAt treeL o)) (cosquare (companionAt treeR o')) := by
  have hne : alexLattice (companionAt treeL o) 7 ≠ alexLattice (companionAt treeR o') 7 := by
    intro he
    obtain ⟨f, hf, hnot⟩ := fn_ex_10_6_lattice.2 o'
    rw [← he] at hf
    exact hnot (fn_ex_10_6_lattice.1 o f hf)
  refine ⟨hne, fun hc => hne ?_⟩
  exact (fn_prop_8_6 (companion_isUnitri _) (companion_isUnitri _) hc 7).symm

end QuiverMutation.COQ4
