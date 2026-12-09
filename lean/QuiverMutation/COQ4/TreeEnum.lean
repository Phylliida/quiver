import QuiverMutation.COQ4.TreeData

/-!
# Verified enumeration of trees on at most nine vertices

* `iso_of_isoB`: a kernel-checkable isomorphism certificate between parent-array trees.
* `treeList_complete`: every parent-array tree on `n ≤ 9` vertices is isomorphic to a listed one
  (induction on `n`: leaf extensions of listed trees, certificates `certs`).
* **`tree_classification`**: every tree (Mathlib `SimpleGraph.IsTree`) on `Fin n`, `n ≤ 9`, is
  isomorphic to `parGraph n T` for some `T ∈ treeList n`.
* **`treeList_noniso`**: distinct listed trees are non-isomorphic (distinguished by `Δ` or `leaf12`).
* `treeList_length`: `1, 1, 1, 2, 3, 6, 11, 23, 47` trees.
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial SimpleGraph

variable {n : ℕ}

/-! ### Isomorphism certificates -/

/-- Adjacency in `parGraph` as a Boolean function on `ℕ`. -/
def adjB (par : List ℕ) (i j : ℕ) : Bool :=
  i != j && ((decide (0 < j) && paf par j == i) || (decide (0 < i) && paf par i == j))

lemma parGraph_adj_iff {par : List ℕ} (i j : Fin n) :
    (parGraph n par).Adj i j ↔ adjB par i j = true := by
  simp only [parGraph, fromRel_adj, ne_eq, adjB, Bool.and_eq_true, Bool.or_eq_true,
    bne_iff_ne, decide_eq_true_eq, beq_iff_eq, Fin.val_ne_iff]

/-- `σ` (as a list) is an isomorphism `parGraph n P ≅ parGraph n T`. -/
def isoB (n : ℕ) (P T σ : List ℕ) : Bool :=
  σ.length == n && σ.all (· < n) && decide σ.Nodup &&
    (List.range n).all (fun i => (List.range n).all (fun j =>
      adjB P i j == adjB T (σ.getD i 0) (σ.getD j 0)))

lemma iso_of_isoB {P T σ : List ℕ} (h : isoB n P T σ = true) :
    Nonempty (parGraph n P ≃g parGraph n T) := by
  simp only [isoB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨hlen, hlt⟩, hnd⟩, hadj⟩ := h
  have hval : ∀ i : Fin n, σ.getD i 0 < n := fun i => by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hlt _ (List.getElem_mem _)
  let f : Fin n → Fin n := fun i => ⟨σ.getD i 0, hval i⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have := congrArg Fin.val hab
    simp only [f] at this
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
      hnd.getElem_inj_iff] at this
    exact Fin.ext this
  refine ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_⟩⟩
  intro a b
  rw [parGraph_adj_iff, parGraph_adj_iff, Equiv.ofBijective_apply, Equiv.ofBijective_apply,
    hadj a a.isLt b b.isLt]

/-! ### Data checks -/

/-- Every listed tree is a parent array on `n` vertices. -/
lemma treeList_valid : ∀ n, n ≤ 9 → ∀ T ∈ treeList n, T.length + 1 = n ∧ ValidPar n T := by
  intro n hn
  interval_cases n <;> decide +kernel

/-- The certificates cover all leaf extensions of listed trees. -/
def CertProp (n : ℕ) : Prop :=
  ∀ T ∈ treeList n, ∀ v < n, ∃ e ∈ certs n, e.1 = T ++ [v] ∧ e.2.1 ∈ treeList (n + 1) ∧
    isoB (n + 1) e.1 e.2.1 e.2.2 = true

lemma certProp : ∀ n, 1 ≤ n → n ≤ 8 → CertProp n := by
  intro n h1 h8
  unfold CertProp
  interval_cases n <;> decide +kernel

lemma treeList_length : (List.range 10).map (fun n => (treeList n).length) =
    [0, 1, 1, 1, 2, 3, 6, 11, 23, 47] := by decide

/-! ### Completeness -/

/-- **Every parent-array tree on `k+1 ≤ 9` vertices is isomorphic to a listed tree.** -/
theorem treeList_complete : ∀ k, k + 1 ≤ 9 → ∀ par : List ℕ, par.length = k →
    ValidPar (k + 1) par → ∃ T ∈ treeList (k + 1), Nonempty (parGraph (k + 1) par ≃g parGraph (k + 1) T)
  | 0, _, par, hl, _ => by
    obtain rfl : par = [] := List.length_eq_zero_iff.1 hl
    exact ⟨[], by decide, ⟨Iso.refl⟩⟩
  | k + 1, hk, par, hl, hv => by
    have hne : par ≠ [] := by intro h; rw [h] at hl; simp at hl
    have hdec := List.dropLast_append_getLast hne
    set par0 := par.dropLast
    set p := par.getLast hne
    have hl0 : par0.length + 1 = k + 1 := by simp [par0, hl]
    rw [← hdec] at hv ⊢
    obtain ⟨hv0, hp⟩ := validPar_dropLast hl0 hv
    obtain ⟨T0, hT0, ⟨ψ⟩⟩ := treeList_complete k (by omega) par0 (by omega) hv0
    obtain ⟨hlT0, hvT0⟩ := treeList_valid (k + 1) (by omega) T0 hT0
    let ψ' : (parGraph (k + 2) (par0 ++ [p])).comap (Fin.last (k + 1)).succAbove ≃g
        parGraph (k + 1) T0 :=
      ⟨ψ.toEquiv, by
        intro a b
        rw [comap_adj, Fin.succAbove_last, parGraph_castSucc_adj hl0]
        exact ψ.map_rel_iff⟩
    have hu : ∀ b, (parGraph (k + 2) (par0 ++ [p])).Adj (Fin.last (k + 1))
        ((Fin.last (k + 1)).succAbove b) ↔ b = ⟨p, hp⟩ := by
      intro b
      rw [Fin.succAbove_last, parGraph_last_adj hv0 hl0, Fin.ext_iff]
    obtain ⟨φ1⟩ := extIso ψ' hvT0 hlT0 hu
    obtain ⟨e, he, he1, he2, he3⟩ :=
      certProp (k + 1) (by omega) (by omega) T0 hT0 (ψ' ⟨p, hp⟩) (ψ' ⟨p, hp⟩).isLt
    obtain ⟨φ2⟩ := iso_of_isoB he3
    rw [he1] at φ2
    exact ⟨e.2.1, he2, ⟨φ1.trans φ2⟩⟩

/-- **Classification of trees on at most nine vertices**: every tree on `Fin n` (`n ≤ 9`) is
isomorphic to one of the listed trees. -/
theorem tree_classification (hn : n ≤ 9) (G : SimpleGraph (Fin n)) (hG : G.IsTree) :
    ∃ T ∈ treeList n, Nonempty (G ≃g parGraph n T) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    rcases n with _ | k
    · exact hG.connected.nonempty.elim (fun x => Fin.elim0 x)
    · exact ⟨k, rfl⟩
  obtain ⟨par, hl, hv, ⟨φ⟩⟩ := exists_parGraph_iso k G hG
  obtain ⟨T, hT, ⟨ψ⟩⟩ := treeList_complete k hn par hl hv
  exact ⟨T, hT, ⟨φ.trans ψ⟩⟩

/-! ### Non-isomorphism -/

/-- The orientation of `parGraph` from parent to child (any orientation would do). -/
def parMat (n : ℕ) (par : List ℕ) : Mat n :=
  fun i j => if (parGraph n par).Adj i j then (if i < j then 1 else -1) else 0

lemma parMat_skew (par : List ℕ) : IsSkew (parMat n par) := by
  intro i j
  unfold parMat
  by_cases h : (parGraph n par).Adj i j
  · have h' := h.symm
    have hne := (parGraph n par).ne_of_adj h
    rw [if_pos h, if_pos h']
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [if_pos hl, if_neg (not_lt.2 hl.le)] <;> norm_num
    · rw [if_neg (not_lt.2 hl.le), if_pos hl] <;> norm_num
  · have h' : ¬ (parGraph n par).Adj j i := fun h' => h h'.symm
    rw [if_neg h, if_neg h', neg_zero]

lemma parMat_abs (par : List ℕ) (i j : Fin n) : |parMat n par i j| ≤ 1 := by
  unfold parMat; split_ifs <;> norm_num

lemma parMat_ne_zero {par : List ℕ} (i j : Fin n) :
    parMat n par i j ≠ 0 ↔ (parGraph n par).Adj i j := by
  unfold parMat; split_ifs with h <;> simp [h]

/-- The underlying graph of `parMat n par` is `parGraph n par`. -/
def parMatIso (n : ℕ) (par : List ℕ) : ugraph (parMat n par) ≃g parGraph n par :=
  ⟨Equiv.refl _, by
    intro a b
    simp only [Equiv.refl_apply, ugraph, fromRel_adj, ne_eq, parMat_ne_zero]
    constructor
    · intro h; exact ⟨(parGraph n par).ne_of_adj h, Or.inl h⟩
    · rintro ⟨-, h | h⟩
      · exact h
      · exact h.symm⟩

/-- Isomorphic parent-array trees have the same `Δ`. -/
theorem treePoly_iso {T T' : List ℕ} (hv : ValidPar n T) (hv' : ValidPar n T')
    (φ : parGraph n T ≃g parGraph n T') : toPoly (treePoly n T) = toPoly (treePoly n T') := by
  rw [← alexPoly_eq_treePoly (parMat_skew T) (parMat_abs T) hv (parMatIso n T) 1,
    alexPoly_eq_treePoly (parMat_skew T) (parMat_abs T) hv' ((parMatIso n T).trans φ) 1]

lemma treePoly_length : ∀ n, n ≤ 9 → ∀ T ∈ treeList n, (treePoly n T).length = n + 1 := by
  intro n hn
  interval_cases n <;> decide +kernel

/-- Distinct listed trees have distinct `Δ` or distinct `leaf12`. -/
def NonIsoProp (n : ℕ) : Prop :=
  ∀ T ∈ treeList n, ∀ T' ∈ treeList n, T ≠ T' →
    treePoly n T ≠ treePoly n T' ∨ leaf12 (parGraph n T) ≠ leaf12 (parGraph n T')

lemma nonIsoProp : ∀ n, n ≤ 9 → NonIsoProp n := by
  intro n hn
  unfold NonIsoProp
  interval_cases n <;> decide +kernel

/-- **Distinct listed trees are non-isomorphic.** -/
theorem treeList_noniso (hn : n ≤ 9) {T T' : List ℕ} (hT : T ∈ treeList n) (hT' : T' ∈ treeList n)
    (h : Nonempty (parGraph n T ≃g parGraph n T')) : T = T' := by
  obtain ⟨φ⟩ := h
  by_contra hne
  rcases nonIsoProp n hn T hT T' hT' hne with h1 | h1
  · apply h1
    apply eq_of_toPoly_eq (by rw [treePoly_length n hn T hT, treePoly_length n hn T' hT'])
    exact treePoly_iso (treeList_valid n hn T hT).2 (treeList_valid n hn T' hT').2 φ
  · exact h1 (leaf12_iso φ).symm

end QuiverMutation.COQ4
