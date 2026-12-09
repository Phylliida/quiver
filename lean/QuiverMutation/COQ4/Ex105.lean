import QuiverMutation.COQ4.TreeFacts
import QuiverMutation.COQ2.Exceptional

/-!
# [FN, Example 10.5]: tree quivers on six vertices

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

"There are six pairwise non-isomorphic trees on 6 vertices: the Dynkin diagrams of types `A_6`,
`D_6`, and `E_6`, plus three more. The corresponding Alexander polynomials are shown below."

`ex105Quiver i` are the six quivers: `A_6`, `D_6`, `E_6` as in [FN, Ex 10.1–10.3] (`COQ2.famMat`),
and the three drawn quivers. **`fn_ex_10_5`**: they are tree quivers, their underlying trees are
pairwise non-isomorphic, every tree on six vertices is isomorphic to one of them, and every tree
quiver whose underlying tree is isomorphic to the `i`-th one has, for every cyclic (linear) ordering,
the displayed Alexander polynomial `ex105Poly i`. **`fn_ex_10_5_factor`**: the displayed
factorizations.
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial SimpleGraph QuiverMutation.COQ2

/-- Fourth quiver of [FN, Ex 10.5]: path `p₁ → p₂ → p₃ → p₄` with `b₂ → p₂`, `b₃ → p₃`
(labels `0 = b₂, 1 = p₂, 2 = p₁, 3 = p₃, 4 = b₃, 5 = p₄`). -/
def ex105Q4 : Mat 6 := arrowsMat 6 [(2, 1), (1, 3), (3, 5), (0, 1), (4, 3)]

/-- Fifth quiver of [FN, Ex 10.5]: path `m₁ → m₂ → m₃ → m₄` with `u → m₂`, `b → m₂`
(labels `0 = b, 1 = m₂, 2 = m₁, 3 = m₃, 4 = u, 5 = m₄`). -/
def ex105Q5 : Mat 6 := arrowsMat 6 [(2, 1), (1, 3), (3, 5), (4, 1), (0, 1)]

/-- Sixth quiver of [FN, Ex 10.5]: `t₁ → m₂`, `t₂ → m₂`, `m₂ → t₃`, `m₁ → m₂ → m₃`
(labels `0 = m₁, 1 = m₂, 2 = m₃, 3 = t₁, 4 = t₂, 5 = t₃`). -/
def ex105Q6 : Mat 6 := arrowsMat 6 [(3, 1), (4, 1), (1, 5), (0, 1), (1, 2)]

/-- The six quivers of [FN, Ex 10.5]: `A_6`, `D_6`, `E_6`, and the three drawn ones. -/
def ex105Quiver : Fin 6 → Mat 6 :=
  ![famMat arrA 6, famMat arrD 6, famMat arrE 6, ex105Q4, ex105Q5, ex105Q6]

/-- The Alexander polynomials displayed in [FN, Ex 10.5]. -/
noncomputable def ex105Poly : Fin 6 → ℤ[X] :=
  ![X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1,
    X ^ 6 - X ^ 5 - X + 1,
    X ^ 6 - X ^ 5 + X ^ 3 - X + 1,
    X ^ 6 - X ^ 5 - X ^ 4 + 2 * X ^ 3 - X ^ 2 - X + 1,
    X ^ 6 - X ^ 5 - 2 * X ^ 4 + 4 * X ^ 3 - 2 * X ^ 2 - X + 1,
    X ^ 6 - X ^ 5 - 5 * X ^ 4 + 10 * X ^ 3 - 5 * X ^ 2 - X + 1]

/-- Parent arrays (elements of `treeList 6`) of the six trees. -/
def ex105Tree : Fin 6 → List ℕ :=
  ![[0, 0, 1, 2, 3], [0, 0, 0, 1, 4], [0, 0, 0, 1, 2], [0, 0, 0, 1, 1], [0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0]]

/-- Isomorphism certificates `Γ(ex105Quiver i) ≅ parGraph 6 (ex105Tree i)`. -/
def ex105Sigma : Fin 6 → List ℕ :=
  ![[4, 2, 0, 1, 3, 5], [2, 3, 0, 1, 4, 5], [4, 1, 3, 0, 2, 5], [2, 0, 3, 1, 4, 5],
    [2, 0, 3, 1, 4, 5], [1, 0, 2, 3, 4, 5]]

lemma ex105_sigma : ∀ i : Fin 6, (ex105Sigma i).length = 6 ∧ (∀ x ∈ ex105Sigma i, x < 6) ∧
    (ex105Sigma i).Nodup := by decide +kernel

lemma ex105_adj : ∀ (i : Fin 6) (a b : Fin 6), (ugraph (ex105Quiver i)).Adj a b ↔
    adjB (ex105Tree i) ((ex105Sigma i).getD a 0) ((ex105Sigma i).getD b 0) = true := by
  decide +kernel

lemma ex105_iso (i : Fin 6) : Nonempty (ugraph (ex105Quiver i) ≃g parGraph 6 (ex105Tree i)) :=
  iso_of_perm (ex105_sigma i).1 (ex105_sigma i).2.1 (ex105_sigma i).2.2 (ex105_adj i)

lemma ex105_skew : ∀ i : Fin 6, IsSkew (ex105Quiver i) := by
  unfold IsSkew; decide +kernel

lemma ex105_abs : ∀ (i : Fin 6) (a b : Fin 6), |ex105Quiver i a b| ≤ 1 := by
  decide +kernel

lemma ex105_valid (i : Fin 6) : (ex105Tree i).length = 5 ∧ ValidPar 6 (ex105Tree i) := by
  fin_cases i <;> decide

lemma ex105_tree_inj : ∀ i j : Fin 6, ex105Tree i = ex105Tree j → i = j := by decide

lemma ex105_mem (i : Fin 6) : ex105Tree i ∈ treeList 6 := by fin_cases i <;> decide

lemma ex105_cover : ∀ T ∈ treeList 6, ∃ i, ex105Tree i = T := by decide

/-- Coefficient lists (constant term first) of the displayed polynomials. -/
def ex105List : Fin 6 → List ℤ :=
  ![[1, -1, 1, -1, 1, -1, 1], [1, -1, 0, 0, 0, -1, 1], [1, -1, 0, 1, 0, -1, 1],
    [1, -1, -1, 2, -1, -1, 1], [1, -1, -2, 4, -2, -1, 1], [1, -1, -5, 10, -5, -1, 1]]

lemma ex105_treePolyL : ∀ i, treePoly 6 (ex105Tree i) = ex105List i := by decide +kernel

lemma ex105_treePoly (i : Fin 6) : toPoly (treePoly 6 (ex105Tree i)) = ex105Poly i := by
  rw [ex105_treePolyL]
  fin_cases i <;> simp [ex105List, ex105Poly] <;> ring

/-- **[FN, Example 10.5]** The six quivers are tree quivers; their underlying trees are pairwise
non-isomorphic; every tree on six vertices is isomorphic to one of them; and every tree quiver
whose underlying tree is isomorphic to the `i`-th one has, for every linear (equivalently, cyclic)
ordering, the Alexander polynomial `ex105Poly i`. -/
theorem fn_ex_10_5 :
    (∀ i, IsTreeQuiver (ex105Quiver i)) ∧
    (∀ i j, Nonempty (ugraph (ex105Quiver i) ≃g ugraph (ex105Quiver j)) → i = j) ∧
    (∀ G : SimpleGraph (Fin 6), G.IsTree → ∃ i, Nonempty (G ≃g ugraph (ex105Quiver i))) ∧
    (∀ i (B : Mat 6), IsSkew B → (∀ a b, |B a b| ≤ 1) →
      Nonempty (ugraph B ≃g ugraph (ex105Quiver i)) →
      ∀ o : Equiv.Perm (Fin 6), alexPoly (companionAt B o) = ex105Poly i) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun G hG => ?_, fun i B hB h1 hBQ o => ?_⟩
  · exact isTreeQuiver_of_iso (ex105_skew i) (ex105_abs i) (ex105_valid i).1 (ex105_valid i).2
      (ex105_iso i)
  · obtain ⟨φ⟩ := h
    obtain ⟨ψi⟩ := ex105_iso i
    obtain ⟨ψj⟩ := ex105_iso j
    exact ex105_tree_inj i j (treeList_noniso (by norm_num) (ex105_mem i) (ex105_mem j)
      ⟨(ψi.symm.trans φ).trans ψj⟩)
  · obtain ⟨T, hT, ⟨φ⟩⟩ := tree_classification (by norm_num) G hG
    obtain ⟨i, rfl⟩ := ex105_cover T hT
    obtain ⟨ψ⟩ := ex105_iso i
    exact ⟨i, ⟨φ.trans ψ.symm⟩⟩
  · rw [alexPoly_tree hB h1 (ex105_valid i).2 (ex105_iso i) hBQ o, ex105_treePoly]

/-- **[FN, Example 10.5]** The displayed factorizations. -/
theorem fn_ex_10_5_factor :
    ex105Poly 1 = (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X - 1) ^ 2 ∧
    ex105Poly 2 = (X ^ 2 - X + 1) * (X ^ 4 - X ^ 2 + 1) ∧
    ex105Poly 3 = (X ^ 2 - X + 1) * (X - 1) ^ 2 * (X + 1) ^ 2 ∧
    ex105Poly 4 = (X ^ 4 + X ^ 3 - X ^ 2 + X + 1) * (X - 1) ^ 2 ∧
    ex105Poly 5 = (X ^ 2 + 3 * X + 1) * (X - 1) ^ 4 := by
  simp only [ex105Poly]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring

end QuiverMutation.COQ4
