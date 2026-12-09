import QuiverMutation.COQ4.TreeFacts
import QuiverMutation.COQ2.Exceptional

/-!
# [FN, Example 10.7]: data (figure quivers, certificates, kernel computations)

This file contains the definitions and all kernel computations; the theorems described below are
stated and proved in `QuiverMutation.COQ4.Ex107`.

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

"Among 47 pairwise non-isomorphic trees on 9 vertices, 37 trees give rise to tree quivers with unique
Alexander polynomials. The remaining 10 trees form five collision pairs, see Figures 2–3."

* **`fn_ex_10_7_trees`**: `treeList 9` has 47 pairwise non-isomorphic trees, and every tree on nine
  vertices is isomorphic to one of them.
* **`fn_ex_10_7_unique`**: exactly 37 of them have an Alexander polynomial different from those of all
  the others (`Δ` of the tree = `Δ` of any tree quiver on it, any cyclic ordering:
  `alexPoly_eq_treePoly`).
* **`fn_ex_10_7_pairs`**: the five pairs of Figures 2–3 (`figL k`, `figR k`) are tree quivers with
  non-isomorphic underlying trees and the displayed common `Δ`; any two tree quivers on nine vertices
  with equal `Δ` have isomorphic underlying trees or form one of these pairs; the ten trees are
  pairwise non-isomorphic. `fn_ex_10_7_factor`: the displayed factorizations.
* **`fn_ex_10_7_fig2`**: for the two pairs of Figure 2, the elements of `𝐝₈(Q, t)` of one quiver (but
  not of the other) satisfy `c₀ + c₃ + c₆ ≡ c₁ + c₄ + c₇ ≡ c₂ + c₅ + c₈ mod 2`; hence the cosquares are
  not conjugate in `GL(9, ℤ)`.
* **`fn_ex_10_7_fig3`**: for the three pairs of Figure 3 the cosquares are conjugate in `GL(9, ℤ)`
  (explicit conjugating matrices) and the Alexander lattices coincide.
* **Erratum** (`fig3_drawn_erratum`): the right quiver of the third pair of Figure 3 *as typeset*
  (the bottom-right vertex `b₅` attached to `a₅`) has a different `Δ`; the collision partner of the
  left quiver (with the displayed `Δ`) attaches `b₅` to `a₄` (`fig3cR`).

All figure quivers are labelled so that every vertex `v > 0` has exactly one smaller neighbour;
the labels of the drawn vertices (`a`'s in the top row, `b`'s below) are given in the docstrings.
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial SimpleGraph QuiverMutation.COQ2
  QuiverMutation.COQ3

/-! ### The quivers of Figures 2 and 3 -/

/-- Fig 2, first pair, left: `a₁ → ⋯ → a₆`, `b₁ → b₂ → a₂`, `b₃ → b₂`
(`a₁..a₃ = 0..2, b₂ = 3, a₄ = 4, b₁ = 5, b₃ = 6, a₅ = 7, a₆ = 8`). -/
def fig2aL : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 4), (4, 7), (7, 8), (5, 3), (3, 1), (6, 3)]
/-- Fig 2, first pair, right: `a₁ → ⋯ → a₆`, `b₂ → a₂`, `b₅ → b₄ → a₄`
(`a₁..a₃ = 0..2, b₂ = 3, a₄ = 4, a₅ = 5, b₄ = 6, a₆ = 7, b₅ = 8`). -/
def fig2aR : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 4), (4, 5), (5, 7), (3, 1), (6, 4), (8, 6)]
/-- Fig 2, second pair, left: `a₁ → ⋯ → a₅`, `b₁, b₂ → a₂`, `b₄ → b₃ → a₃`
(`a₁..a₃ = 0..2, b₁ = 3, b₂ = 4, a₄ = 5, b₃ = 6, a₅ = 7, b₄ = 8`). -/
def fig2bL : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 5), (5, 7), (3, 1), (4, 1), (6, 2), (8, 6)]
/-- Fig 2, second pair, right: `a₁ → ⋯ → a₆`, `b₃, b₄ → a₄`, `b₅ → a₅`
(`a₁..a₅ = 0..4, b₃ = 5, b₄ = 6, a₆ = 7, b₅ = 8`). -/
def fig2bR : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 7), (5, 3), (6, 3), (8, 4)]
/-- Fig 3, first pair, left: `a₁ → b₂`, `b₁ → b₂`, `b₃ → b₂`, `b₂ → a₂ → ⋯ → a₆`
(`a₁ = 0, b₂ = 1, a₂ = 2, b₁ = 3, b₃ = 4, a₃..a₆ = 5..8`). -/
def fig3aL : Mat 9 := arrowsMat 9 [(0, 1), (2, 5), (5, 6), (6, 7), (7, 8), (3, 1), (1, 2), (4, 1)]
/-- Fig 3, first pair, right: `a₁ → ⋯ → a₆`, `b₂ → a₂`, `b₄ → a₄`, `b₅ → a₅`
(`a₁..a₃ = 0..2, b₂ = 3, a₄ = 4, a₅ = 5, b₄ = 6, a₆ = 7, b₅ = 8`). -/
def fig3aR : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 4), (4, 5), (5, 7), (3, 1), (6, 4), (8, 5)]
/-- Fig 3, second pair, left: `a₁ → ⋯ → a₆`, `b₁, b₂ → a₂`, `b₃ → b₂`
(`a₁..a₃ = 0..2, b₁ = 3, b₂ = 4, a₄ = 5, b₃ = 6, a₅ = 7, a₆ = 8`). -/
def fig3bL : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 5), (5, 7), (7, 8), (3, 1), (4, 1), (6, 4)]
/-- Fig 3, second pair, right: `a₁ → ⋯ → a₆`, `b₃ → a₃`, `b₄ → a₄`, `b₅ → a₅`
(`a₁..a₄ = 0..3, b₃ = 4, a₅ = 5, b₄ = 6, a₆ = 7, b₅ = 8`). -/
def fig3bR : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 3), (3, 5), (5, 7), (4, 2), (6, 3), (8, 5)]
/-- Fig 3, third pair, left: `a₁ → ⋯ → a₅`, `b₁, b₂ → a₂`, `b₄ → b₃ → b₂`
(`a₁..a₃ = 0..2, b₁ = 3, b₂ = 4, a₄ = 5, b₃ = 6, a₅ = 7, b₄ = 8`). -/
def fig3cL : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 5), (5, 7), (3, 1), (4, 1), (6, 4), (8, 6)]
/-- Fig 3, third pair, right, **corrected**: `a₁ → ⋯ → a₅`, `b₂ → a₂`, `b₄ → b₃ → a₃`, `b₅ → a₄`
(`a₁..a₃ = 0..2, b₂ = 3, a₄ = 4, b₃ = 5, a₅ = 6, b₅ = 7, b₄ = 8`). As typeset, `b₅ → a₅`
(`fig3cRdrawn`), which does not have the displayed Alexander polynomial. -/
def fig3cR : Mat 9 := arrowsMat 9 [(0, 1), (1, 2), (2, 4), (4, 6), (3, 1), (5, 2), (8, 5), (7, 4)]
/-- Fig 3, third pair, right, as typeset: `a₁ → ⋯ → a₅`, `b₂ → a₂`, `b₄ → b₃ → a₃`, `b₅ → a₅`
(`a₁..a₃ = 0..2, b₂ = 3, a₄ = 4, b₃ = 5, a₅ = 6, b₄ = 7, b₅ = 8`). -/
def fig3cRdrawn : Mat 9 :=
  arrowsMat 9 [(0, 1), (1, 2), (2, 4), (4, 6), (3, 1), (5, 2), (7, 5), (8, 6)]

/-- Left quivers of the five collision pairs (Fig 2: `k = 0, 1`; Fig 3: `k = 2, 3, 4`). -/
def figL : Fin 5 → Mat 9 := ![fig2aL, fig2bL, fig3aL, fig3bL, fig3cL]
/-- Right quivers of the five collision pairs. -/
def figR : Fin 5 → Mat 9 := ![fig2aR, fig2bR, fig3aR, fig3bR, fig3cR]

/-- The common Alexander polynomials displayed in Figures 2–3. -/
noncomputable def figPoly : Fin 5 → ℤ[X] :=
  ![X ^ 9 - X ^ 8 - X ^ 7 + 3 * X ^ 6 - 4 * X ^ 5 + 4 * X ^ 4 - 3 * X ^ 3 + X ^ 2 + X - 1,
    X ^ 9 - X ^ 8 - 3 * X ^ 7 + 9 * X ^ 6 - 14 * X ^ 5 + 14 * X ^ 4 - 9 * X ^ 3 + 3 * X ^ 2 + X - 1,
    X ^ 9 - X ^ 8 - 2 * X ^ 7 + 4 * X ^ 6 - 4 * X ^ 5 + 4 * X ^ 4 - 4 * X ^ 3 + 2 * X ^ 2 + X - 1,
    X ^ 9 - X ^ 8 - 2 * X ^ 7 + 6 * X ^ 6 - 8 * X ^ 5 + 8 * X ^ 4 - 6 * X ^ 3 + 2 * X ^ 2 + X - 1,
    X ^ 9 - X ^ 8 - 2 * X ^ 7 + 6 * X ^ 6 - 10 * X ^ 5 + 10 * X ^ 4 - 6 * X ^ 3 + 2 * X ^ 2 + X - 1]

/-- Coefficient lists (constant term first) of `figPoly`. -/
def figList : Fin 5 → List ℤ :=
  ![[-1, 1, 1, -3, 4, -4, 3, -1, -1, 1], [-1, 1, 3, -9, 14, -14, 9, -3, -1, 1],
    [-1, 1, 2, -4, 4, -4, 4, -2, -1, 1], [-1, 1, 2, -6, 8, -8, 6, -2, -1, 1],
    [-1, 1, 2, -6, 10, -10, 6, -2, -1, 1]]

/-- Parent arrays (elements of `treeList 9`) of the left trees. -/
def figTreeL : Fin 5 → List ℕ :=
  ![[0, 0, 0, 1, 1, 2, 6, 7], [0, 0, 0, 0, 1, 1, 5, 6], [0, 0, 0, 0, 1, 5, 6, 7],
    [0, 0, 0, 0, 1, 2, 5, 7], [0, 0, 0, 0, 1, 2, 5, 6]]
/-- Parent arrays (elements of `treeList 9`) of the right trees. -/
def figTreeR : Fin 5 → List ℕ :=
  ![[0, 0, 0, 1, 2, 3, 4, 4], [0, 0, 0, 0, 1, 1, 2, 7], [0, 0, 0, 1, 1, 2, 6, 6],
    [0, 0, 0, 1, 1, 2, 2, 4], [0, 0, 0, 1, 1, 2, 2, 3]]
def figSigmaL : Fin 5 → List ℕ :=
  ![[3, 0, 2, 1, 6, 4, 5, 7, 8], [2, 0, 1, 3, 4, 5, 6, 7, 8], [2, 0, 1, 3, 4, 5, 6, 7, 8],
    [3, 0, 1, 4, 2, 5, 6, 7, 8], [3, 0, 1, 4, 2, 5, 6, 7, 8]]
def figSigmaR : Fin 5 → List ℕ :=
  ![[7, 4, 1, 8, 0, 2, 3, 5, 6], [8, 7, 2, 0, 1, 3, 4, 5, 6], [7, 6, 2, 8, 0, 1, 3, 4, 5],
    [8, 4, 1, 0, 5, 2, 3, 6, 7], [4, 1, 0, 5, 2, 3, 6, 7, 8]]

lemma fig_sigma : ∀ k : Fin 5,
    ((figSigmaL k).length = 9 ∧ (∀ x ∈ figSigmaL k, x < 9) ∧ (figSigmaL k).Nodup) ∧
    ((figSigmaR k).length = 9 ∧ (∀ x ∈ figSigmaR k, x < 9) ∧ (figSigmaR k).Nodup) := by
  decide +kernel

lemma figL_adj : ∀ (k : Fin 5) (a b : Fin 9), (ugraph (figL k)).Adj a b ↔
    adjB (figTreeL k) ((figSigmaL k).getD a 0) ((figSigmaL k).getD b 0) = true := by
  decide +kernel

lemma figR_adj : ∀ (k : Fin 5) (a b : Fin 9), (ugraph (figR k)).Adj a b ↔
    adjB (figTreeR k) ((figSigmaR k).getD a 0) ((figSigmaR k).getD b 0) = true := by
  decide +kernel

lemma figL_iso (k : Fin 5) : Nonempty (ugraph (figL k) ≃g parGraph 9 (figTreeL k)) :=
  iso_of_perm (fig_sigma k).1.1 (fig_sigma k).1.2.1 (fig_sigma k).1.2.2 (figL_adj k)

lemma figR_iso (k : Fin 5) : Nonempty (ugraph (figR k) ≃g parGraph 9 (figTreeR k)) :=
  iso_of_perm (fig_sigma k).2.1 (fig_sigma k).2.2.1 (fig_sigma k).2.2.2 (figR_adj k)

lemma fig_skew : ∀ k : Fin 5, IsSkew (figL k) ∧ IsSkew (figR k) := by
  unfold IsSkew; decide +kernel

lemma fig_abs : ∀ k : Fin 5, (∀ a b, |figL k a b| ≤ 1) ∧ (∀ a b, |figR k a b| ≤ 1) := by
  decide +kernel

lemma figTree_valid : ∀ k : Fin 5, ((figTreeL k).length = 8 ∧ ValidPar 9 (figTreeL k)) ∧
    ((figTreeR k).length = 8 ∧ ValidPar 9 (figTreeR k)) := by decide

lemma figTree_mem : ∀ k : Fin 5, figTreeL k ∈ treeList 9 ∧ figTreeR k ∈ treeList 9 := by
  decide +kernel

lemma figTree_ne : ∀ k l : Fin 5, figTreeL k ≠ figTreeR l := by decide

lemma figTreeL_inj : ∀ k l : Fin 5, figTreeL k = figTreeL l → k = l := by decide
lemma figTreeR_inj : ∀ k l : Fin 5, figTreeR k = figTreeR l → k = l := by decide

lemma fig_treePoly : ∀ k : Fin 5, treePoly 9 (figTreeL k) = figList k ∧
    treePoly 9 (figTreeR k) = figList k := by decide +kernel

lemma toPoly_figList (k : Fin 5) : toPoly (figList k) = figPoly k := by
  fin_cases k <;> simp [figList, figPoly] <;> ring

lemma figL_forest (k : Fin 5) : IsForest (figL k) :=
  isForest_of_iso (fig_skew k).1 (figTree_valid k).1.2 (figL_iso k)

lemma figR_forest (k : Fin 5) : IsForest (figR k) :=
  isForest_of_iso (fig_skew k).2 (figTree_valid k).2.2 (figR_iso k)

/-! ### Kernel computations for the collisions, Figure 2 and Figure 3 -/

/-- All coincidences of `Δ` among the trees on nine vertices. -/
def Collide9 : Prop :=
  ∀ T ∈ treeList 9, ∀ T' ∈ treeList 9, treePoly 9 T = treePoly 9 T' →
    T = T' ∨ ∃ k : Fin 5, (T = figTreeL k ∧ T' = figTreeR k) ∨ (T = figTreeR k ∧ T' = figTreeL k)

lemma collide9 : Collide9 := by unfold Collide9; decide +kernel

/-- The congruences `c₀ + c₃ + c₆ ≡ c₁ + c₄ + c₇ ≡ c₂ + c₅ + c₈ mod 2` of [FN, Ex 10.7]. -/
def Cong2 (f : ℤ[X]) : Prop :=
  f.coeff 0 + f.coeff 3 + f.coeff 6 ≡ f.coeff 1 + f.coeff 4 + f.coeff 7 [ZMOD 2] ∧
    f.coeff 1 + f.coeff 4 + f.coeff 7 ≡ f.coeff 2 + f.coeff 5 + f.coeff 8 [ZMOD 2]

def w107a : List ℤ := [1, -1, 0, 1, -1, 0, 1, -1, 0]
def w107b : List ℤ := [0, 1, -1, 0, 1, -1, 0, 1, -1]

lemma cong2_iff (f : ℤ[X]) : Cong2 f ↔ (2 : ℤ) ∣ linP w107a f ∧ (2 : ℤ) ∣ linP w107b f := by
  have ha : linP w107a f = (f.coeff 0 + f.coeff 3 + f.coeff 6) - (f.coeff 1 + f.coeff 4 + f.coeff 7) := by
    simp [linP, w107a, Finset.sum_range_succ]; ring
  have hb : linP w107b f = (f.coeff 1 + f.coeff 4 + f.coeff 7) - (f.coeff 2 + f.coeff 5 + f.coeff 8) := by
    simp [linP, w107b, Finset.sum_range_succ]; ring
  rw [Cong2, ha, hb, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

lemma fig2aR_minors_a : ∀ r c : Fin 9, (2 : ℤ) ∣ linL w107a (minorL (companion fig2aR) r c) := by
  decide +kernel
lemma fig2aR_minors_b : ∀ r c : Fin 9, (2 : ℤ) ∣ linL w107b (minorL (companion fig2aR) r c) := by
  decide +kernel
lemma fig2bL_minors_a : ∀ r c : Fin 9, (2 : ℤ) ∣ linL w107a (minorL (companion fig2bL) r c) := by
  decide +kernel
lemma fig2bL_minors_b : ∀ r c : Fin 9, (2 : ℤ) ∣ linL w107b (minorL (companion fig2bL) r c) := by
  decide +kernel
lemma fig2aL_minor00 : ¬ (2 : ℤ) ∣ linL w107a (minorL (companion fig2aL) 0 0) := by decide +kernel
lemma fig2bR_minor00 : ¬ (2 : ℤ) ∣ linL w107a (minorL (companion fig2bR) 0 0) := by decide +kernel

def cosq3aL : Mat 9 := !![1, -1, 0, 0, 0, 0, 0, 0, 0; 1, 0, -1, 1, 1, 0, 0, 0, 0; 1, 0, 0, 1, 1, -1, 0, 0, 0; -1, 0, 1, 0, -1, 0, 0, 0, 0; -1, 0, 1, -1, 0, 0, 0, 0, 0; 1, 0, 0, 1, 1, 0, -1, 0, 0; 1, 0, 0, 1, 1, 0, 0, -1, 0; 1, 0, 0, 1, 1, 0, 0, 0, -1; 1, 0, 0, 1, 1, 0, 0, 0, 0]
def cosq3aR : Mat 9 := !![1, -1, 0, 0, 0, 0, 0, 0, 0; 1, 0, -1, 1, 0, 0, 0, 0, 0; 1, 0, 0, 1, -1, 0, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 1, 0, -1, 1, 0, 0; 1, 0, 0, 1, 0, 0, 1, -1, 1; -1, 0, 0, -1, 0, 1, 0, 0, 0; 1, 0, 0, 1, 0, 0, 1, 0, 1; -1, 0, 0, -1, 0, 0, -1, 1, 0]
def conj3a : Mat 9 := !![1, 0, 1, 0, 0, -1, 1, -1, -1; 1, 1, 1, 1, 1, 0, 0, 0, -2; 0, 2, -1, 0, 1, 0, 1, -1, -1; -2, 1, -1, -1, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, -2, 1, 0, -2; 0, 1, -1, 0, 0, 1, 0, -2, 1; 0, 0, -2, 0, -1, 1, 1, -2, 2; -1, 1, -1, -1, 0, 0, 1, -1, -1; 0, 0, 0, 0, 1, 1, -2, 2, 0]
def conj3aInv : Mat 9 := !![5, 2, -1, 4, 0, -2, 4, -2, 3; 14, 7, -3, 14, -1, -6, 11, -7, 7; 14, 7, -3, 14, -2, -6, 10, -7, 6; -10, -4, 2, -9, 1, 4, -7, 4, -5; -9, -5, 3, -9, 0, 4, -8, 4, -5; 13, 7, -3, 13, -2, -6, 10, -6, 6; 12, 6, -2, 12, -2, -6, 9, -6, 5; 10, 5, -2, 10, -1, -5, 8, -5, 5; 7, 3, -1, 7, -1, -3, 5, -4, 3]
def cosq3bL : Mat 9 := !![1, -1, 0, 0, 0, 0, 0, 0, 0; 1, 0, -1, 1, 1, 0, 0, 0, 0; 1, 0, 0, 1, 1, -1, 0, 0, 0; -1, 0, 1, 0, -1, 0, 0, 0, 0; -1, 0, 1, -1, 0, 0, 1, 0, 0; 1, 0, 0, 1, 1, 0, 0, -1, 0; 1, 0, -1, 1, 0, 0, 0, 0, 0; 1, 0, 0, 1, 1, 0, 0, 0, -1; 1, 0, 0, 1, 1, 0, 0, 0, 0]
def cosq3bR : Mat 9 := !![1, -1, 0, 0, 0, 0, 0, 0, 0; 1, 0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, -1, 1, 0, 0, 0, 0; 1, 0, 0, 0, 1, -1, 1, 0, 0; -1, 0, 0, 1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 1, 0, 1, -1, 1; -1, 0, 0, 0, -1, 1, 0, 0, 0; 1, 0, 0, 0, 1, 0, 1, 0, 1; -1, 0, 0, 0, -1, 0, -1, 1, 0]
def conj3b : Mat 9 := !![-1, -3, 1, -1, 0, 1, 1, 0, 0; -1, -4, 0, -1, 0, 2, 1, 1, 0; -1, -4, -1, -1, 0, 1, 1, 2, 1; -1, -3, 0, -1, 0, 0, 1, 0, 1; 0, 1, 1, 0, 0, 0, 0, -1, -1; 0, -2, 1, 0, 1, 1, 1, -1, -1; 0, 1, 0, 0, 0, 0, 0, 0, 0; 1, -1, 0, 0, 1, 1, 0, 0, -1; 0, 0, 0, -1, -1, -1, 0, 0, 1]
def conj3bInv : Mat 9 := !![0, 0, 0, -1, -1, 1, 0, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0, 0; 2, -1, 0, -1, -1, 0, 0, 0, 0; 0, 0, 0, -1, -1, 1, -1, -1, 0; 1, -1, 0, 1, 0, -1, 1, 1, -1; 0, 1, -1, 0, -1, 0, 1, 0, 0; -1, 0, 1, -1, 0, 2, 1, -1, 1; 1, -1, 1, -1, 0, 0, 0, 0, 0; 1, 0, -1, 0, -2, 0, 1, 0, 0]
def cosq3cL : Mat 9 := !![1, -1, 0, 0, 0, 0, 0, 0, 0; 1, 0, -1, 1, 1, 0, 0, 0, 0; 1, 0, 0, 1, 1, -1, 0, 0, 0; -1, 0, 1, 0, -1, 0, 0, 0, 0; -1, 0, 1, -1, 0, 0, 1, 0, 0; 1, 0, 0, 1, 1, 0, 0, -1, 0; 1, 0, -1, 1, 0, 0, 0, 0, 1; 1, 0, 0, 1, 1, 0, 0, 0, 0; -1, 0, 1, -1, 0, 0, 0, 0, 0]
def cosq3cR : Mat 9 := !![1, -1, 0, 0, 0, 0, 0, 0, 0; 1, 0, -1, 1, 0, 0, 0, 0, 0; 1, 0, 0, 1, -1, 1, 0, 0, 0; -1, 0, 1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 1, 0, 1, -1, 1, 0; -1, 0, 0, -1, 1, 0, 0, 0, 1; 1, 0, 0, 1, 0, 1, 0, 1, 0; -1, 0, 0, -1, 0, -1, 1, 0, 0; 1, 0, 0, 1, -1, 0, 0, 0, 0]
def conj3c : Mat 9 := !![2, -2, 1, -2, 1, -2, 1, 2, 1; 0, 0, 0, 0, 0, -1, 0, 0, 0; 2, -1, 0, -1, 2, -1, 1, 1, 1; -1, 1, -1, 0, 0, 1, 0, 0, 0; 1, 0, -1, 1, 0, 0, 0, 0, 1; 0, -1, 1, 0, -1, 1, 1, -1, 1; 1, 0, -1, -1, 2, 0, 2, 0, 2; -2, 1, 0, -1, 0, 1, 0, -1, 0; 1, -1, 1, -2, 1, -2, 0, 1, 1]
def conj3cInv : Mat 9 := !![2, -5, -5, -6, 1, -3, 3, 1, -1; -1, -3, -4, -1, -2, -1, 3, -3, 2; -3, 1, 1, 4, -3, 2, 0, -4, 3; -3, 4, 4, 6, -2, 3, -2, -3, 2; -2, 3, 4, 4, -1, 2, -2, -1, 1; 0, -1, 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, -1, 0, 1, -1, 0; -2, 2, 2, 5, -2, 2, -1, -3, 2; -2, 2, 2, 4, -1, 2, -1, -2, 2]

lemma fig3_cosq :
    cosquare (companion fig3aL) = cosq3aL ∧ cosquare (companion fig3aR) = cosq3aR ∧
    cosquare (companion fig3bL) = cosq3bL ∧ cosquare (companion fig3bR) = cosq3bR ∧
    cosquare (companion fig3cL) = cosq3cL ∧ cosquare (companion fig3cR) = cosq3cR :=
  ⟨cosquare_eq_of (companion_isUnitri _) (by decide +kernel),
    cosquare_eq_of (companion_isUnitri _) (by decide +kernel),
    cosquare_eq_of (companion_isUnitri _) (by decide +kernel),
    cosquare_eq_of (companion_isUnitri _) (by decide +kernel),
    cosquare_eq_of (companion_isUnitri _) (by decide +kernel),
    cosquare_eq_of (companion_isUnitri _) (by decide +kernel)⟩

lemma intConj_of {C C' X Y : Mat 9} (h1 : X * Y = 1) (h2 : Y * X = 1) (h : C' = X * C * Y) :
    IntConj C C' := ⟨⟨X, Y, h1, h2⟩, h⟩

lemma fig3_conj :
    IntConj cosq3aL cosq3aR ∧ IntConj cosq3bL cosq3bR ∧ IntConj cosq3cL cosq3cR :=
  ⟨intConj_of (X := conj3a) (Y := conj3aInv) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    intConj_of (X := conj3b) (Y := conj3bInv) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    intConj_of (X := conj3c) (Y := conj3cInv) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)⟩

end QuiverMutation.COQ4
