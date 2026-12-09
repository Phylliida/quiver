import QuiverMutation.COQ4.SubsetRec
import QuiverMutation.COQ.Extras

/-!
# Tree quivers given by parent arrays; `Δ` depends only on the underlying tree

* `ugraph B`: the underlying simple graph `Γ_Q` of a quiver [FN, Def 1.7].
* `IsTreeQuiver B`: [FN, Def 1.6] — the underlying undirected graph is a tree. (The underlying
  undirected graph keeps multiplicities, so a tree quiver has single arrows: `|b_ij| ≤ 1` and
  `Γ_Q` is a tree.)
* `parGraph n par`: the tree on `{0, …, n-1}` in which vertex `k ≥ 1` has parent `par[k-1] < k`.
* **`alexPoly_eq_treePoly`**: if `Γ_Q ≅ parGraph n par` and `Q` has single arrows, then for every
  linear (equivalently cyclic) ordering of `Q`, `Δ_Q = toPoly (treePoly n par)`, where `treePoly`
  is computed by the leaf recursion `apoly`.
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial

variable {n : ℕ}

/-- The underlying simple graph `Γ_Q` of a quiver ([FN, Def 1.7]). -/
def ugraph (B : Mat n) : SimpleGraph (Fin n) := SimpleGraph.fromRel (fun i j => B i j ≠ 0)

instance (B : Mat n) : DecidableRel (ugraph B).Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ (B i j ≠ 0 ∨ B j i ≠ 0)) (by simp [ugraph])

/-- **[FN, Def 1.6]** A tree quiver: its underlying undirected graph (with multiplicities) is a
tree, i.e. all arrows are single and `Γ_Q` is a tree. -/
def IsTreeQuiver (B : Mat n) : Prop := IsSkew B ∧ (∀ i j, |B i j| ≤ 1) ∧ (ugraph B).IsTree

/-- Parent function of a parent array: vertex `k ≥ 1` has parent `par[k-1]`. -/
def paf (par : List ℕ) (k : ℕ) : ℕ := par.getD (k - 1) 0

/-- `par` is a parent array on `n` vertices: every vertex `0 < v < n` has a smaller parent. -/
def ValidPar (n : ℕ) (par : List ℕ) : Prop := ∀ v, v < n → 0 < v → paf par v < v

instance (n : ℕ) (par : List ℕ) : Decidable (ValidPar n par) := by
  unfold ValidPar; infer_instance

/-- The tree of a parent array: `v` is joined to `paf par v` for `0 < v < n`. -/
def parGraph (n : ℕ) (par : List ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j : Fin n => 0 < (j : ℕ) ∧ paf par j = i)

instance (n : ℕ) (par : List ℕ) : DecidableRel (parGraph n par).Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ ((0 < (j : ℕ) ∧ paf par j = i) ∨ (0 < (i : ℕ) ∧ paf par i = j)))
    (by simp [parGraph])

lemma parGraph_adj_of_lt {par : List ℕ} (hv : ValidPar n par) {i j : Fin n} (hij : i < j) :
    (parGraph n par).Adj i j ↔ (0 < (j : ℕ) ∧ paf par j = i) := by
  simp only [parGraph, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exfalso
      have := hv i i.isLt h.1
      rw [Fin.lt_def] at hij; omega
  · intro h; exact ⟨ne_of_lt hij, Or.inl h⟩

/-- `Δ` of the tree `parGraph n par`, by the leaf recursion. -/
def treePoly (n : ℕ) (par : List ℕ) : List ℤ := apoly (paf par) n (List.range n)

/-- Extension of a matrix by zero to `ℕ × ℕ`. -/
def bOf (B : Mat n) (i j : ℕ) : ℤ := if h : i < n ∧ j < n then B ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

lemma subMat_bOf_range (B : Mat n) : subMat (bOf B) n (fun i => (List.range n).getD i 0) = B := by
  ext i j
  have hi : (i : ℕ) < (List.range n).length := by simp
  have hj : (j : ℕ) < (List.range n).length := by simp
  simp only [subMat, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.getElem_range,
    bOf, i.isLt, j.isLt, and_self, dif_pos]

/-- The quiver `B` is parent ordered by `pa`: for `i < j`, `b_ij ≠ 0` iff `j > 0` and `i = pa j`. -/
def ParOrd (B : Mat n) (pa : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n, i < j → (B i j ≠ 0 ↔ (0 < (j : ℕ) ∧ pa j = i))

lemma parentOrdered_bOf {B : Mat n} (hB : IsSkew B) (h1 : ∀ i j, |B i j| ≤ 1) {pa : ℕ → ℕ}
    (hpo : ParOrd B pa) : ParentOrdered (bOf B) pa n where
  skew i j := by
    unfold bOf
    by_cases h : i < n ∧ j < n
    · rw [dif_pos h, dif_pos ⟨h.2, h.1⟩, hB]
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2, h'.1⟩), neg_zero]
  sq_le i j := by
    unfold bOf
    split_ifs with h
    · have := h1 ⟨i, h.1⟩ ⟨j, h.2⟩
      have h2 := abs_le.1 this
      nlinarith
    · simp
  supp i v hiv hvN := by
    have hiN : i < n := by omega
    simp only [bOf, hiN, hvN, and_self, dif_pos]
    exact hpo ⟨i, hiN⟩ ⟨v, hvN⟩ (by rw [Fin.lt_def]; exact hiv)

lemma finRotate_finRotate_ne {ℓ : ℕ} (h3 : 3 ≤ ℓ) (j : Fin ℓ) : finRotate ℓ (finRotate ℓ j) ≠ j := by
  obtain ⟨l, rfl⟩ : ∃ l, ℓ = l + 3 := ⟨ℓ - 3, by omega⟩
  rw [finRotate_succ_apply, finRotate_succ_apply, add_assoc]
  intro h
  have h2 : ((1 : Fin (l + 3)) + 1) = 0 := by
    have := congrArg (fun x => x - j) h
    simpa [add_sub_cancel_left] using this
  have := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- A parent-ordered skew-symmetric quiver is a forest. -/
lemma isForest_of_parOrd {B : Mat n} (hB : IsSkew B) {pa : ℕ → ℕ} (hpo : ParOrd B pa) :
    IsForest B := by
  intro ℓ w hw
  have hne : Nonempty (Fin ℓ) := ⟨⟨0, by have := hw.three; omega⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => w i)
  set j := (finRotate ℓ).symm i with hj
  have hji : finRotate ℓ j = i := by rw [hj, Equiv.apply_symm_apply]
  -- the two neighbours of `w i` on the cycle are smaller, hence both equal `pa (w i)`
  have hsmall : ∀ x : Fin ℓ, x ≠ i → w x < w i := fun x hx =>
    lt_of_le_of_ne (hi x) (fun e => hx (hw.inj e))
  have hn1 : finRotate ℓ i ≠ i := by
    intro e
    exact finRotate_finRotate_ne hw.three i (by rw [e, e])
  have hn2 : j ≠ i := by
    intro e
    rw [e] at hji; exact hn1 hji
  have a1 : B (w (finRotate ℓ i)) (w i) ≠ 0 := by
    have := hw.adj i
    rwa [hB, neg_ne_zero] at this
  have a2 : B (w j) (w i) ≠ 0 := by
    have := hw.adj j; rwa [hji] at this
  have e1 := ((hpo _ _ (hsmall _ hn1)).1 a1).2
  have e2 := ((hpo _ _ (hsmall _ hn2)).1 a2).2
  have hww : w (finRotate ℓ i) = w j := Fin.ext (by rw [← e1, ← e2])
  have hij' := hw.inj hww
  exact finRotate_finRotate_ne hw.three j (by rw [hji, hij'])

/-- **`Δ` of a tree quiver depends only on the underlying tree.** If the quiver `B` has single
arrows and its underlying graph is isomorphic to `parGraph n par`, then for every linear ordering
`o`, `Δ_{(B,o)}(t) = toPoly (treePoly n par)`. -/
theorem alexPoly_eq_treePoly {B : Mat n} (hB : IsSkew B) (h1 : ∀ i j, |B i j| ≤ 1)
    {par : List ℕ} (hv : ValidPar n par) (φ : ugraph B ≃g parGraph n par)
    (o : Equiv.Perm (Fin n)) :
    alexPoly (companionAt B o) = toPoly (treePoly n par) := by
  set e : Equiv.Perm (Fin n) := φ.toEquiv with he
  set B' : Mat n := B.submatrix e.symm e.symm with hB'
  have hB's : IsSkew B' := fun i j => hB _ _
  have h1' : ∀ i j, |B' i j| ≤ 1 := fun i j => h1 _ _
  have hrel : companionAt B o = companionAt B' (o.trans e) := by
    unfold companionAt relabel
    congr 1
    ext a b
    simp only [hB', submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hpo : ParOrd B' (paf par) := by
    intro i j hij
    rw [← parGraph_adj_of_lt hv hij]
    have hadj : (parGraph n par).Adj i j ↔ (ugraph B).Adj (e.symm i) (e.symm j) := by
      rw [← φ.map_rel_iff]
      show _ ↔ (parGraph n par).Adj (e (e.symm i)) (e (e.symm j))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hadj]
    simp only [ugraph, SimpleGraph.fromRel_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro h; exact ⟨ne_of_lt hij, Or.inl h⟩
    · rintro ⟨-, h | h⟩
      · exact h
      · rwa [hB, neg_eq_zero] at h
  rw [hrel, (forest_companion_congr hB's (isForest_of_parOrd hB's hpo) 1 (o.trans e)).2,
    QuiverMutation.COQ2.companionAt_one]
  rw [treePoly, apoly_spec (parentOrdered_bOf hB's h1' hpo) n (List.range n) n (by simp) le_rfl
    (List.pairwise_lt_range) (fun x hx => List.mem_range.1 hx), subMat_bOf_range]

end QuiverMutation.COQ4
