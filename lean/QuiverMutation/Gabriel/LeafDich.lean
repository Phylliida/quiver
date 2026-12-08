import QuiverMutation.Gabriel.Euclid
import QuiverMutation.FiniteType.LeafD

/-!
# Attaching a leaf to a Dynkin diagram: Dynkin or Euclidean (GAB)

`leaf_dich`: for a Dynkin diagram `X_n` and a vertex `u`, the graph of `X_n` with a new leaf at `u`
(`FiniteType.leafQ X n u`) is either a Dynkin diagram `Y_{n+1}` after a relabelling (`LeafGood`) or contains a
full subgraph with a positive radical vector, namely `D̃_m`, `Ẽ₆`, `Ẽ₇` or `Ẽ₈` (`LeafBad`).

This is the TwoFinite-free form of the leaf analysis of FZFT (`FiniteType/Leaf.lean`, `LeafD.lean`,
`LeafE.lean`, [FZII, §9]); the relabellings and embeddings are FZFT's (for `E` the private data of
`LeafE.lean` is restated here).
-/

namespace QuiverMutation.Gabriel

open Matrix FiniteType FPSTData

/-- `X_n` plus a leaf at `u` is a Dynkin diagram `Y_{n+1}`. -/
def LeafGood (X : DynkinFamily) (n : ℕ) (u : Fin n) : Prop :=
  ∃ Y : DynkinFamily, Y.Valid (n + 1) ∧ ∃ τ : Equiv.Perm (Fin (n + 1)),
    ∀ i j, |leafQ X n u (τ i) (τ j)| = |Y.quiver (n + 1) i j|

/-- `X_n` plus a leaf at `u` contains a full subgraph with a positive radical vector. -/
def LeafBad (X : DynkinFamily) (n : ℕ) (u : Fin n) : Prop :=
  ∃ m, 0 < m ∧ ∃ E : Mat m, HasNullRoot E ∧ ∃ f : Fin m → Fin (n + 1), Function.Injective f ∧
    ∀ i j, |E i j| = |leafQ X n u (f i) (f j)|

lemma leaf_transfer {X : DynkinFamily} {n : ℕ} {u u' : Fin n} (ρ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i j, |leafQ X n u (ρ i) (ρ j)| = |leafQ X n u' i j|) :
    LeafGood X n u' ∨ LeafBad X n u' → LeafGood X n u ∨ LeafBad X n u := by
  rintro (⟨Y, hY, τ, hτ⟩ | ⟨m, hm, E, hE, f, hf, habs⟩)
  · exact Or.inl ⟨Y, hY, τ.trans ρ, fun i j => by rw [Equiv.trans_apply, Equiv.trans_apply, h]; exact hτ i j⟩
  · exact Or.inr ⟨m, hm, E, hE, ρ ∘ f, ρ.injective.comp hf, fun i j => by
      rw [habs]; exact (h _ _).symm⟩

lemma leafBad_of {X : DynkinFamily} {n : ℕ} {u : Fin n} {m : ℕ} (hm : 0 < m) {E : Mat m}
    (hE : HasNullRoot E) (f : Fin m → Fin (n + 1)) (hf : Function.Injective f)
    (habs : ∀ i j, |E i j| = |leafQ X n u (f i) (f j)|) : LeafBad X n u :=
  ⟨m, hm, E, hE, f, hf, habs⟩

/-! ### Type `A` -/

lemma leafA_main (n : ℕ) (u : Fin n) (hu : n - 1 ≤ 2 * (u : ℕ)) : LeafGood .A n u ∨ LeafBad .A n u := by
  have hun := u.isLt
  by_cases e1 : (u : ℕ) = n - 1
  · rw [show u = ⟨n - 1, by omega⟩ from Fin.ext e1]
    exact Or.inl ⟨.A, by simp only [DynkinFamily.Valid]; omega, 1, abs_leafQ_A_last n (by omega)⟩
  by_cases e2 : (u : ℕ) = n - 2
  · rw [show u = ⟨n - 2, by omega⟩ from Fin.ext e2]
    exact Or.inl ⟨.D, by simp only [DynkinFamily.Valid]; omega, 1, abs_leafQ_A_D n (by omega)⟩
  by_cases e3 : (u : ℕ) = n - 3
  · rw [show u = ⟨n - 3, by omega⟩ from Fin.ext e3]
    by_cases h8 : 8 ≤ n
    · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et8 _ (fE8A_inj n h8) (fE8A_abs n h8))
    · exact Or.inl ⟨.E, by simp only [DynkinFamily.Valid]; omega, 1, abs_leafQ_A_E n (by omega)⟩
  · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et7 _ (fE7A_inj n u (by omega) (by omega))
      (fE7A_abs n u (by omega) (by omega)))

theorem leafA (n : ℕ) (u : Fin n) : LeafGood .A n u ∨ LeafBad .A n u := by
  by_cases hu : n - 1 ≤ 2 * (u : ℕ)
  · exact leafA_main n u hu
  · have hun := u.isLt
    exact leaf_transfer _ (abs_leafQ_A_rev n u) (leafA_main n ⟨n - 1 - u, by omega⟩ (by simp only; omega))

/-! ### Type `D` -/

lemma leafD_two (n : ℕ) (hn : 4 ≤ n) : LeafGood .D n ⟨n - 2, by omega⟩ ∨ LeafBad .D n ⟨n - 2, by omega⟩ := by
  by_cases h4 : n = 4
  · subst h4
    exact Or.inl ⟨.D, by simp [DynkinFamily.Valid], permD4, abs_leafQ_D4⟩
  by_cases h8 : 8 ≤ n
  · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et8 _ (fE8D_inj n h8) (fE8D_abs n h8))
  · exact Or.inl ⟨.E, by simp only [DynkinFamily.Valid]; omega, _, abs_leafQ_D_E n (by omega)⟩

theorem leafD (n : ℕ) (hn : 4 ≤ n) (u : Fin n) : LeafGood .D n u ∨ LeafBad .D n u := by
  have hun := u.isLt
  by_cases e0 : (u : ℕ) = 0
  · rw [show u = ⟨0, by omega⟩ from Fin.ext e0]
    exact Or.inl ⟨.D, by simp only [DynkinFamily.Valid]; omega, _, abs_leafQ_D_zero n hn⟩
  by_cases e3 : (u : ℕ) = n - 3
  · rw [show u = ⟨n - 3, by omega⟩ from Fin.ext e3]
    exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 4 le_rfl) _ (fD4_inj n hn) (fD4_abs n hn))
  by_cases e2 : (u : ℕ) = n - 2
  · rw [show u = ⟨n - 2, by omega⟩ from Fin.ext e2]
    exact leafD_two n hn
  by_cases e1 : (u : ℕ) = n - 1
  · rw [show u = ⟨n - 1, by omega⟩ from Fin.ext e1]
    exact leaf_transfer _ (abs_leafQ_D_swap n hn) (leafD_two n hn)
  · exact Or.inr (leafBad_of (by omega) (hasNullRoot_dtil (n - u + 1) (by omega)) _
      (fDt_inj n u (by omega) (by omega)) (fDt_abs n u (by omega) (by omega)))

/-! ### Type `E` (concrete; data from FZFT `LeafE.lean`) -/

/-- `E₆` with a leaf at `0` is `E₇`. -/
def permE60 : Equiv.Perm (Fin 7) where
  toFun := ![6, 0, 1, 2, 3, 4, 5]
  invFun := ![1, 2, 3, 4, 5, 6, 0]
  left_inv := by decide
  right_inv := by decide

/-- `E₆` with a leaf at `4` is `E₇`. -/
def permE64 : Equiv.Perm (Fin 7) where
  toFun := ![6, 4, 3, 2, 1, 0, 5]
  invFun := ![5, 4, 3, 2, 1, 6, 0]
  left_inv := by decide
  right_inv := by decide

/-- `E₇` with a leaf at `0` is `E₈`. -/
def permE70 : Equiv.Perm (Fin 8) where
  toFun := ![7, 0, 1, 2, 3, 4, 5, 6]
  invFun := ![1, 2, 3, 4, 5, 6, 7, 0]
  left_inv := by decide
  right_inv := by decide

set_option maxHeartbeats 4000000 in
theorem leafE6 (u : Fin 6) : LeafGood .E 6 u ∨ LeafBad .E 6 u := by
  fin_cases u
  · exact Or.inl ⟨.E, by simp [DynkinFamily.Valid], permE60, by decide⟩
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 5 (by norm_num))
      (![0, 6, 1, 2, 3, 5] : Fin 6 → Fin 7) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 4 (by norm_num))
      (![1, 3, 2, 5, 6] : Fin 5 → Fin 7) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 5 (by norm_num))
      (![1, 5, 2, 3, 4, 6] : Fin 6 → Fin 7) (by decide) (by decide))
  · exact Or.inl ⟨.E, by simp [DynkinFamily.Valid], permE64, by decide⟩
  · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et6
      (![2, 1, 0, 3, 4, 5, 6] : Fin 7 → Fin 7) (by decide) (by decide))

set_option maxHeartbeats 4000000 in
theorem leafE7 (u : Fin 7) : LeafGood .E 7 u ∨ LeafBad .E 7 u := by
  fin_cases u
  · exact Or.inl ⟨.E, by simp [DynkinFamily.Valid], permE70, by decide⟩
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 6 (by norm_num))
      (![0, 7, 1, 2, 3, 4, 6] : Fin 7 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 5 (by norm_num))
      (![1, 7, 2, 3, 4, 6] : Fin 6 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 4 (by norm_num))
      (![2, 4, 3, 6, 7] : Fin 5 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 5 (by norm_num))
      (![2, 6, 3, 4, 5, 7] : Fin 6 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et7
      (![3, 6, 2, 1, 0, 4, 5, 7] : Fin 8 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et6
      (![3, 2, 1, 4, 5, 6, 7] : Fin 7 → Fin 8) (by decide) (by decide))

set_option maxHeartbeats 4000000 in
theorem leafE8 (u : Fin 8) : LeafGood .E 8 u ∨ LeafBad .E 8 u := by
  fin_cases u
  · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et8
      (![4, 7, 5, 6, 3, 2, 1, 0, 8] : Fin 9 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 7 (by norm_num))
      (![0, 8, 1, 2, 3, 4, 5, 7] : Fin 8 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 6 (by norm_num))
      (![1, 8, 2, 3, 4, 5, 7] : Fin 7 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 5 (by norm_num))
      (![2, 8, 3, 4, 5, 7] : Fin 6 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 4 (by norm_num))
      (![3, 5, 4, 7, 8] : Fin 5 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) (hasNullRoot_dtil 5 (by norm_num))
      (![3, 7, 4, 5, 6, 8] : Fin 6 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et7
      (![4, 7, 3, 2, 1, 5, 6, 8] : Fin 8 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafBad_of (by norm_num) hasNullRoot_et6
      (![4, 3, 2, 5, 6, 7, 8] : Fin 7 → Fin 9) (by decide) (by decide))

/-! ### The dichotomy -/

/-- **A Dynkin diagram with a new leaf is Dynkin or contains a Euclidean diagram.** -/
theorem leaf_dich (X : DynkinFamily) (n : ℕ) (hX : X.Valid n) (u : Fin n) :
    LeafGood X n u ∨ LeafBad X n u := by
  cases X
  · exact leafA n u
  · exact leafD n hX u
  · rcases hX with rfl | rfl | rfl
    · exact leafE6 u
    · exact leafE7 u
    · exact leafE8 u

end QuiverMutation.Gabriel
