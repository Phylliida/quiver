import QuiverMutation.FZCount.CfTransport
import QuiverMutation.FiniteType.Theorem1

/-!
# FZCOUNT, bipartite orientations

For a skew-symmetric `Q` with a proper 2-colouring of its underlying graph and no isolated vertex,
`exists_bip` produces an upper labelled bipartite orientation `Q'` of the same graph (up to relabelling) with
a vector `w`, `Q' w < 0`. For every Dynkin diagram with `n ≥ 2` vertices this gives an upper labelled
orientation `Q'` (`dynkin_bip`) satisfying the hypothesis of `gvecL_eq_of_cf_eq`.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

variable {n : ℕ}

/-- **Bipartite orientations.** -/
theorem exists_bip {Q : Mat n} (hQ : IsSkew Q) (c : Fin n → ℕ) (hc2 : ∀ i, c i < 2)
    (hc : ∀ i j, Q i j ≠ 0 → c i ≠ c j) (hnbr : ∀ i, ∃ j, Q i j ≠ 0) :
    ∃ (Q' : Mat n) (σ : Equiv.Perm (Fin n)), IsSkew Q' ∧ UpperLabelled Q' ∧
      (∀ i j, |Q' (σ i) (σ j)| = |Q i j|) ∧ ∃ w : Vec n, ∀ j, (Q' *ᵥ w) j < 0 := by
  set P : Mat n := fun i j => if c i = 0 then |Q i j| else -|Q i j| with hP
  have habs : ∀ i j, |Q j i| = |Q i j| := fun i j => by rw [hQ i j, abs_neg]
  have hPskew : IsSkew P := by
    intro i j
    by_cases h0 : Q i j = 0
    · have h0' : Q j i = 0 := by rw [hQ i j, h0, neg_zero]
      simp [hP, h0, h0']
    · have hne := hc i j h0
      have := hc2 i; have := hc2 j
      simp only [hP, habs i j]
      split_ifs <;> first | omega | ring
  set τ := Tuple.sort c with hτ
  have hmono : Monotone (c ∘ τ) := Tuple.monotone_sort c
  refine ⟨relabel τ P, τ.symm, ?_, ?_, ?_, ?_⟩
  · intro a b; simp only [relabel, submatrix_apply]; exact hPskew _ _
  · intro a b hab
    simp only [relabel, submatrix_apply, hP]
    have hle := hmono hab.le
    simp only [Function.comp_apply] at hle
    split_ifs with h
    · exact abs_nonneg _
    · have h1 : c (τ a) = 1 := by have := hc2 (τ a); omega
      have h2 : c (τ b) = 1 := by have := hc2 (τ b); omega
      have : Q (τ a) (τ b) = 0 := by
        by_contra hne; exact hc _ _ hne (by rw [h1, h2])
      rw [this, abs_zero, neg_zero]
  · intro i j
    simp only [relabel, submatrix_apply, Equiv.apply_symm_apply, hP]
    split_ifs <;> simp
  · set w' : Vec n := fun j => if c j = 0 then 1 else -1
    have hPw : ∀ i, (P *ᵥ w') i = -∑ j, |Q i j| := by
      intro i
      simp only [mulVec, dotProduct, hP, w', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : Q i j = 0
      · simp [h0]
      · have hne := hc i j h0
        have := hc2 i; have := hc2 j
        split_ifs <;> first | omega | ring
    refine ⟨fun a => w' (τ a), fun a => ?_⟩
    have e : (relabel τ P *ᵥ fun a => w' (τ a)) a = (P *ᵥ w') (τ a) := by
      simp only [mulVec, dotProduct, relabel, submatrix_apply]
      exact Fintype.sum_equiv τ _ _ fun b => rfl
    rw [e, hPw]
    obtain ⟨j, hj⟩ := hnbr (τ a)
    have : 0 < ∑ j, |Q (τ a) j| :=
      lt_of_lt_of_le (abs_pos.2 hj) (Finset.single_le_sum (f := fun j => |Q (τ a) j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ j))
    linarith

/-- The 2-colouring of the Dynkin diagrams `X.quiver n`. -/
def colr : DynkinFamily → ℕ → ℕ → ℕ
  | .A, _, i => i % 2
  | .D, n, i => if i + 1 = n then (n - 2) % 2 else i % 2
  | .E, n, i => if i + 1 = n then (n - 3) % 2 else i % 2

lemma colr_lt (X : DynkinFamily) (n i : ℕ) : colr X n i < 2 := by
  cases X <;> simp only [colr] <;> (try split_ifs) <;> omega

lemma colr_ne (X : DynkinFamily) (i j : Fin n) (h : X.quiver n i j ≠ 0) : colr X n i ≠ colr X n j := by
  cases X
  · simp only [DynkinFamily.quiver, FPSTData.dynA, colr] at h ⊢
    split_ifs at h <;> omega
  · simp only [DynkinFamily.quiver, FPSTData.dynD, FPSTData.adjD, colr] at h ⊢
    have := i.isLt; have := j.isLt
    split_ifs at h ⊢ <;> omega
  · simp only [DynkinFamily.quiver, FPSTData.dynE, FPSTData.adjE, colr] at h ⊢
    have := i.isLt; have := j.isLt
    split_ifs at h ⊢ <;> omega

lemma exists_nbr (X : DynkinFamily) (hX : X.Valid n) (h2 : 2 ≤ n) (i : Fin n) :
    ∃ j, X.quiver n i j ≠ 0 := by
  have hi := i.isLt
  cases X
  · by_cases h : (i : ℕ) + 1 < n
    · refine ⟨⟨i + 1, h⟩, ?_⟩
      dsimp only [DynkinFamily.quiver, FPSTData.dynA]
      split_ifs <;> first | omega | norm_num
    · refine ⟨⟨i - 1, by omega⟩, ?_⟩
      dsimp only [DynkinFamily.quiver, FPSTData.dynA]
      split_ifs <;> first | omega | norm_num
  · simp only [DynkinFamily.Valid] at hX
    have key : ∀ j : Fin n, (FPSTData.adjD n i j ∨ FPSTData.adjD n j i) → FPSTData.dynD n i j ≠ 0 := by
      intro j hj
      simp only [FPSTData.dynD]
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · tauto
    by_cases h : (i : ℕ) + 1 = n
    · exact ⟨⟨n - 3, by omega⟩, key _ (Or.inr (by dsimp only [FPSTData.adjD]; omega))⟩
    · by_cases h' : (i : ℕ) + 2 < n
      · exact ⟨⟨i + 1, by omega⟩, key _ (Or.inl (by dsimp only [FPSTData.adjD]; omega))⟩
      · exact ⟨⟨i - 1, by omega⟩, key _ (Or.inr (by dsimp only [FPSTData.adjD]; omega))⟩
  · simp only [DynkinFamily.Valid] at hX
    have key : ∀ j : Fin n, (FPSTData.adjE n i j ∨ FPSTData.adjE n j i) → FPSTData.dynE n i j ≠ 0 := by
      intro j hj
      simp only [FPSTData.dynE]
      split_ifs with h1 h2
      · norm_num
      · norm_num
      · tauto
    by_cases h : (i : ℕ) + 1 = n
    · exact ⟨⟨n - 4, by omega⟩, key _ (Or.inr (by dsimp only [FPSTData.adjE]; omega))⟩
    · by_cases h' : (i : ℕ) + 2 < n
      · exact ⟨⟨i + 1, by omega⟩, key _ (Or.inl (by dsimp only [FPSTData.adjE]; omega))⟩
      · exact ⟨⟨i - 1, by omega⟩, key _ (Or.inr (by dsimp only [FPSTData.adjE]; omega))⟩

/-- Positive definiteness only depends on the underlying graph up to relabelling. -/
lemma posDef_of_abs {Q Q' : Mat n} (σ : Equiv.Perm (Fin n)) (h : ∀ i j, |Q' (σ i) (σ j)| = |Q i j|)
    (hpd : FiniteType.PosDef (cartan Q)) : FiniteType.PosDef (cartan Q') := by
  intro x hx
  have e : bil (cartan Q') x x = bil (cartan Q) (fun i => x (σ i)) (fun i => x (σ i)) := by
    simp only [bil, dotProduct, mulVec]
    rw [← Fintype.sum_equiv σ (fun i => x (σ i) * ∑ j, cartan Q' (σ i) j * x j) _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Fintype.sum_equiv σ (fun j => cartan Q' (σ i) (σ j) * x (σ j)) _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cartan, σ.injective.eq_iff, h]
  rw [e]
  exact hpd _ fun h0 => hx (funext fun j => by simpa using congrFun h0 (σ.symm j))

/-- **A bipartite upper labelled orientation of every Dynkin diagram with `n ≥ 2` vertices.** -/
theorem dynkin_bip (X : DynkinFamily) (hX : X.Valid n) (h2 : 2 ≤ n) :
    ∃ Q' : Mat n, IsSkew Q' ∧ UpperLabelled Q' ∧ FiniteType.PosDef (cartan Q') ∧
      MutEquiv Q' (X.quiver n) ∧ ∃ w : Vec n, ∀ j, (Q' *ᵥ w) j < 0 := by
  obtain ⟨Q', σ, hs, hu, habs, hw⟩ := exists_bip (X.quiver_isSkew n) (fun i => colr X n i)
    (fun i => colr_lt X n i) (fun i j h => colr_ne X i j h) (exists_nbr X hX h2)
  refine ⟨Q', hs, hu, posDef_of_abs σ habs (DynkinFamily.posDef_cartan hX), ?_, hw⟩
  exact IsOrientationOf.mutEquiv_quiver hX ⟨hs, σ, habs⟩

end QuiverMutation.FZCount
