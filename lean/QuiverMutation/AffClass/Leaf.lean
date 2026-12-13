import QuiverMutation.AffClass.Family
import QuiverMutation.Gabriel.LeafDich

/-!
# AFFCLASS: the leaf dichotomy with named Euclidean diagrams

`leaf_dich_aff`: a Dynkin diagram `X_n` with a new leaf at `u` is a Dynkin diagram, or contains a full subgraph
which is one of the named affine diagrams `D̃_k` (`k ≥ 4`), `Ẽ₆`, `Ẽ₇`, `Ẽ₈` (`LeafAff`). This is
`Gabriel.leaf_dich` with the Euclidean subgraph recorded as an `AffFamily` member instead of an anonymous matrix
with a null root; the case analysis is the same (copied from `Gabriel/LeafDich.lean`, with the embedding data from
`FiniteType/Leaf*.lean`).
-/

namespace QuiverMutation.AffClass

open Matrix FiniteType FPSTData Gabriel

/-- `X_n` plus a leaf at `u` contains a full subgraph which is a named affine diagram. -/
def LeafAff (X : DynkinFamily) (n : ℕ) (u : Fin n) : Prop :=
  ∃ Y : AffFamily, ∃ m, Y.Valid m ∧ ∃ f : Fin m → Fin (n + 1), Function.Injective f ∧
    ∀ i j, |Y.quiver m i j| = |leafQ X n u (f i) (f j)|

lemma leafAff_transfer {X : DynkinFamily} {n : ℕ} {u u' : Fin n} (ρ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ i j, |leafQ X n u (ρ i) (ρ j)| = |leafQ X n u' i j|) :
    LeafGood X n u' ∨ LeafAff X n u' → LeafGood X n u ∨ LeafAff X n u := by
  rintro (⟨Y, hY, τ, hτ⟩ | ⟨Y, m, hm, f, hf, habs⟩)
  · exact Or.inl ⟨Y, hY, τ.trans ρ, fun i j => by rw [Equiv.trans_apply, Equiv.trans_apply, h]; exact hτ i j⟩
  · exact Or.inr ⟨Y, m, hm, ρ ∘ f, ρ.injective.comp hf, fun i j => by
      rw [habs]; exact (h _ _).symm⟩

lemma leafAff_dtil {X : DynkinFamily} {n : ℕ} {u : Fin n} {k : ℕ} (hk : 4 ≤ k) (f : Fin (k + 1) → Fin (n + 1))
    (hf : Function.Injective f) (habs : ∀ i j, |dtil k i j| = |leafQ X n u (f i) (f j)|) : LeafAff X n u :=
  ⟨.D, k + 1, (show 5 ≤ k + 1 by omega), f, hf, habs⟩

lemma leafAff_et6 {X : DynkinFamily} {n : ℕ} {u : Fin n} (f : Fin 7 → Fin (n + 1))
    (hf : Function.Injective f) (habs : ∀ i j, |et6 i j| = |leafQ X n u (f i) (f j)|) : LeafAff X n u :=
  ⟨.E, 7, Or.inl rfl, f, hf, habs⟩

lemma leafAff_et7 {X : DynkinFamily} {n : ℕ} {u : Fin n} (f : Fin 8 → Fin (n + 1))
    (hf : Function.Injective f) (habs : ∀ i j, |et7 i j| = |leafQ X n u (f i) (f j)|) : LeafAff X n u :=
  ⟨.E, 8, Or.inr (Or.inl rfl), f, hf, habs⟩

lemma leafAff_et8 {X : DynkinFamily} {n : ℕ} {u : Fin n} (f : Fin 9 → Fin (n + 1))
    (hf : Function.Injective f) (habs : ∀ i j, |et8 i j| = |leafQ X n u (f i) (f j)|) : LeafAff X n u :=
  ⟨.E, 9, Or.inr (Or.inr rfl), f, hf, habs⟩

lemma leafA_main_aff (n : ℕ) (u : Fin n) (hu : n - 1 ≤ 2 * (u : ℕ)) : LeafGood .A n u ∨ LeafAff .A n u := by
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
    · exact Or.inr (leafAff_et8 _ (fE8A_inj n h8) (fE8A_abs n h8))
    · exact Or.inl ⟨.E, by simp only [DynkinFamily.Valid]; omega, 1, abs_leafQ_A_E n (by omega)⟩
  · exact Or.inr (leafAff_et7 _ (fE7A_inj n u (by omega) (by omega))
      (fE7A_abs n u (by omega) (by omega)))

theorem leafA_aff (n : ℕ) (u : Fin n) : LeafGood .A n u ∨ LeafAff .A n u := by
  by_cases hu : n - 1 ≤ 2 * (u : ℕ)
  · exact leafA_main_aff n u hu
  · have hun := u.isLt
    exact leafAff_transfer _ (abs_leafQ_A_rev n u) (leafA_main_aff n ⟨n - 1 - u, by omega⟩ (by simp only; omega))

/-! ### Type `D` -/

lemma leafD_two_aff (n : ℕ) (hn : 4 ≤ n) : LeafGood .D n ⟨n - 2, by omega⟩ ∨ LeafAff .D n ⟨n - 2, by omega⟩ := by
  by_cases h4 : n = 4
  · subst h4
    exact Or.inl ⟨.D, by simp [DynkinFamily.Valid], permD4, abs_leafQ_D4⟩
  by_cases h8 : 8 ≤ n
  · exact Or.inr (leafAff_et8 _ (fE8D_inj n h8) (fE8D_abs n h8))
  · exact Or.inl ⟨.E, by simp only [DynkinFamily.Valid]; omega, _, abs_leafQ_D_E n (by omega)⟩

theorem leafD_aff (n : ℕ) (hn : 4 ≤ n) (u : Fin n) : LeafGood .D n u ∨ LeafAff .D n u := by
  have hun := u.isLt
  by_cases e0 : (u : ℕ) = 0
  · rw [show u = ⟨0, by omega⟩ from Fin.ext e0]
    exact Or.inl ⟨.D, by simp only [DynkinFamily.Valid]; omega, _, abs_leafQ_D_zero n hn⟩
  by_cases e3 : (u : ℕ) = n - 3
  · rw [show u = ⟨n - 3, by omega⟩ from Fin.ext e3]
    exact Or.inr (leafAff_dtil (k := 4) le_rfl _ (fD4_inj n hn) (fD4_abs n hn))
  by_cases e2 : (u : ℕ) = n - 2
  · rw [show u = ⟨n - 2, by omega⟩ from Fin.ext e2]
    exact leafD_two_aff n hn
  by_cases e1 : (u : ℕ) = n - 1
  · rw [show u = ⟨n - 1, by omega⟩ from Fin.ext e1]
    exact leafAff_transfer _ (abs_leafQ_D_swap n hn) (leafD_two_aff n hn)
  · exact Or.inr (leafAff_dtil (k := n - u + 1) (by omega) _
      (fDt_inj n u (by omega) (by omega)) (fDt_abs n u (by omega) (by omega)))

/-! ### Type `E` (concrete; data from FZFT `LeafE.lean`) -/

set_option maxHeartbeats 4000000 in
theorem leafE6_aff (u : Fin 6) : LeafGood .E 6 u ∨ LeafAff .E 6 u := by
  fin_cases u
  · exact Or.inl ⟨.E, by simp [DynkinFamily.Valid], permE60, by decide⟩
  · exact Or.inr (leafAff_dtil (k := 5) (by norm_num)
      (![0, 6, 1, 2, 3, 5] : Fin 6 → Fin 7) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 4) (by norm_num)
      (![1, 3, 2, 5, 6] : Fin 5 → Fin 7) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 5) (by norm_num)
      (![1, 5, 2, 3, 4, 6] : Fin 6 → Fin 7) (by decide) (by decide))
  · exact Or.inl ⟨.E, by simp [DynkinFamily.Valid], permE64, by decide⟩
  · exact Or.inr (leafAff_et6
      (![2, 1, 0, 3, 4, 5, 6] : Fin 7 → Fin 7) (by decide) (by decide))

set_option maxHeartbeats 4000000 in
theorem leafE7_aff (u : Fin 7) : LeafGood .E 7 u ∨ LeafAff .E 7 u := by
  fin_cases u
  · exact Or.inl ⟨.E, by simp [DynkinFamily.Valid], permE70, by decide⟩
  · exact Or.inr (leafAff_dtil (k := 6) (by norm_num)
      (![0, 7, 1, 2, 3, 4, 6] : Fin 7 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 5) (by norm_num)
      (![1, 7, 2, 3, 4, 6] : Fin 6 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 4) (by norm_num)
      (![2, 4, 3, 6, 7] : Fin 5 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 5) (by norm_num)
      (![2, 6, 3, 4, 5, 7] : Fin 6 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafAff_et7
      (![3, 6, 2, 1, 0, 4, 5, 7] : Fin 8 → Fin 8) (by decide) (by decide))
  · exact Or.inr (leafAff_et6
      (![3, 2, 1, 4, 5, 6, 7] : Fin 7 → Fin 8) (by decide) (by decide))

set_option maxHeartbeats 4000000 in
theorem leafE8_aff (u : Fin 8) : LeafGood .E 8 u ∨ LeafAff .E 8 u := by
  fin_cases u
  · exact Or.inr (leafAff_et8
      (![4, 7, 5, 6, 3, 2, 1, 0, 8] : Fin 9 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 7) (by norm_num)
      (![0, 8, 1, 2, 3, 4, 5, 7] : Fin 8 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 6) (by norm_num)
      (![1, 8, 2, 3, 4, 5, 7] : Fin 7 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 5) (by norm_num)
      (![2, 8, 3, 4, 5, 7] : Fin 6 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 4) (by norm_num)
      (![3, 5, 4, 7, 8] : Fin 5 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafAff_dtil (k := 5) (by norm_num)
      (![3, 7, 4, 5, 6, 8] : Fin 6 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafAff_et7
      (![4, 7, 3, 2, 1, 5, 6, 8] : Fin 8 → Fin 9) (by decide) (by decide))
  · exact Or.inr (leafAff_et6
      (![4, 3, 2, 5, 6, 7, 8] : Fin 7 → Fin 9) (by decide) (by decide))

/-! ### The dichotomy -/

/-- **A Dynkin diagram with a new leaf is Dynkin or contains a Euclidean diagram.** -/
theorem leaf_dich_aff (X : DynkinFamily) (n : ℕ) (hX : X.Valid n) (u : Fin n) :
    LeafGood X n u ∨ LeafAff X n u := by
  cases X
  · exact leafA_aff n u
  · exact leafD_aff n hX u
  · rcases hX with rfl | rfl | rfl
    · exact leafE6_aff u
    · exact leafE7_aff u
    · exact leafE8_aff u

end QuiverMutation.AffClass
