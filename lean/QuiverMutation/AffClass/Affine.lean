import QuiverMutation.AffClass.Leaf

/-!
# AFFCLASS part 2: connected positive semidefinite singular Cartan forms are affine

`affine_of_psd`: if `B : Mat n` is skew-symmetric and connected, and `cartan B` is positive semidefinite but not
positive definite, then the underlying weighted graph of `B` is one of the affine diagrams `Ã₁` (a double edge,
`n = 2`), `Ã_{n−1}` (an `n`-cycle, `n ≥ 3`), `D̃_{n−1}` (`n ≥ 5`), `Ẽ₆`, `Ẽ₇`, `Ẽ₈` (`AffFamily`), and the
radical of `cartan B` (over `ℤ`) is `ℤ δ` for the null root `δ` of that diagram, transported by the relabelling.

Proof. A nonzero isotropic vector exists and has full support (`isotropic_full_support`).
* Not a forest: one cycle (`CKFin.cycle_of_not_forest`), type `Ã_{n−1}`.
* A multiple edge `|b_ij| ≥ 2`: `e_i + e_j` has norm `4 − 2|b_ij| ≥ 0`, so it is isotropic, and full support gives
  `n = 2`: type `Ã₁`.
* Otherwise delete a non-cut vertex `v`; the rest is positive definite (an isotropic vector vanishing at `v` would
  contradict full support), hence Dynkin (part 1). The vertex `v` has no multiple edge; if it had two neighbours,
  the all-ones vector would be isotropic, hence radical, so every vertex would have degree `2`, impossible in a
  tree. So `v` is a leaf, and `leaf_dich_aff` gives a Dynkin diagram (excluded: positive definite) or a full affine
  subgraph, whose null root extended by zero is isotropic, so by full support the subgraph is everything.
-/

namespace QuiverMutation.AffClass

open Matrix FiniteType Gabriel

variable {n : ℕ}

/-- `B` is an orientation of an affine diagram (after relabelling). -/
def IsAffOrient (B : Mat n) : Prop :=
  ∃ Y : AffFamily, Y.Valid n ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i j, |B (σ i) (σ j)| = |Y.quiver n i j|

lemma IsAffOrient.of_relabel {B : Mat n} (σ0 : Equiv.Perm (Fin n)) (h : IsAffOrient (relabel σ0 B)) :
    IsAffOrient B := by
  obtain ⟨Y, hY, σ, hσ⟩ := h
  exact ⟨Y, hY, σ.trans σ0, fun i j => hσ i j⟩

lemma push_id {m : ℕ} (y : Vec m) : push id y = y := by
  funext a
  unfold push
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- A nonzero isotropic vector of a positive semidefinite, not positive definite form. -/
lemma exists_isotropic {S : Mat n} (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) (hnpd : ¬ FiniteType.PosDef S) :
    ∃ u : Vec n, u ≠ 0 ∧ bil S u u = 0 := by
  unfold FiniteType.PosDef at hnpd
  push Not at hnpd
  obtain ⟨u, hu, hle⟩ := hnpd
  exact ⟨u, hu, le_antisymm hle (hpsd u)⟩

/-! ### The radical -/

/-- **The radical is spanned by the transported null root.** -/
theorem radical_eq {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan B) x x) {Y : AffFamily} (hY : Y.Valid n) {σ : Equiv.Perm (Fin n)}
    (habs : ∀ i j, |B (σ i) (σ j)| = |Y.quiver n i j|) (x : Vec n) :
    cartan B *ᵥ x = 0 ↔ ∃ c : ℤ, x = c • fun i => Y.delta n (σ.symm i) := by
  set δ' : Vec n := fun i => Y.delta n (σ.symm i) with hδ'
  have hnull : cartan B *ᵥ δ' = 0 := by
    have h1 : cartan (relabel σ B) = cartan (Y.quiver n) := cartan_congr_abs habs
    have h2 := AffFamily.cartan_mulVec_delta hY
    rw [← h1, show relabel σ B = B.submatrix σ σ from rfl, ← cartan_submatrix σ.injective,
      submatrix_mulVec_equiv] at h2
    funext a
    have := congrFun h2 (σ.symm a)
    simpa [Function.comp, δ'] using this
  constructor
  · intro hx
    obtain ⟨i0, hi0⟩ := AffFamily.exists_delta_eq_one hY
    refine ⟨x (σ i0), ?_⟩
    set y := x - x (σ i0) • δ' with hy
    have hyrad : cartan B *ᵥ y = 0 := by
      rw [hy, mulVec_sub, mulVec_smul, hx, hnull, smul_zero, sub_zero]
    have hyiso : bil (cartan B) y y = 0 := by simp [bil, hyrad]
    by_contra hne
    have hy0 : y ≠ 0 := fun h => hne (by rw [← sub_eq_zero, ← hy, h])
    apply isotropic_full_support hB hconn hpsd hy0 hyiso (σ i0)
    simp [hy, δ', hi0]
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, hnull, smul_zero]

/-! ### Two neighbours in a tree -/

/-- If the edge sum reaches `2N`, the all-ones vector is isotropic, every vertex has degree `2`, and the graph is
not a forest. -/
lemma not_isAcyclic_of_sum {B : Mat (n + 2)} (hB : IsSkew B) (hconn : IsConnected B)
    (hpsd : ∀ x : Vec (n + 2), 0 ≤ bil (cartan B) x x) (hle : ∀ i j, |B i j| ≤ 1)
    (hsum : 2 * ((n : ℤ) + 2) ≤ ∑ i, ∑ j, |B i j|) : ¬ (CKFin.ugraph B).IsAcyclic := by
  classical
  intro hac
  have hiso : bil (cartan B) 1 1 = 0 := by
    have h := bil_one hB
    rw [push_id] at h
    have := hpsd 1
    push_cast at h
    linarith
  have hrad := isotropic_bil_zero (cartan_symm hB) hpsd hiso
  -- every vertex has weighted degree `2`
  have hdeg : ∀ v, ∑ i, |B i v| = 2 := fun v => by
    have h := hrad (Pi.single v 1)
    rw [bil_eq_sum] at h
    simp only [Pi.one_apply, one_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, cartan_eq_sub hB, Finset.sum_sub_distrib] at h
    linarith
  have htree : (CKFin.ugraph B).IsTree := ⟨⟨(isConnected_iff_preconnected hB).1 hconn⟩, hac⟩
  obtain ⟨v, hv⟩ := htree.exists_vert_degree_one_of_nontrivial
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at hv
  have hcount : ∑ j, |B v j| = ((Finset.univ.filter fun j => (CKFin.ugraph B).Adj v j).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CKFin.ugraph_adj_iff hB]
    have := hle v j
    by_cases h : B v j = 0
    · simp [h]
    · rw [if_pos h]; have := abs_pos.2 h; push_cast; omega
  have h2 : ∑ j, |B v j| = 2 := by
    rw [← hdeg v]; exact Finset.sum_congr rfl fun j _ => by rw [hB, abs_neg]
  rw [hcount, hv] at h2
  norm_num at h2

/-! ### Part 2 -/

/-- **The shape**: a connected quiver with positive semidefinite, not positive definite Cartan form is an
orientation of an affine diagram. -/
theorem isAffOrient_of_psd {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan B) x x) (hnpd : ¬ FiniteType.PosDef (cartan B)) :
    IsAffOrient B := by
  classical
  obtain ⟨u, hu0, hq⟩ := exists_isotropic hpsd hnpd
  -- (a) not a forest: a cycle
  by_cases hnf : ¬ (CKFin.ugraph B).IsAcyclic
  · obtain ⟨h3, σ, s, hσ⟩ := CKFin.cycle_of_not_forest hB hconn hpsd hnf
    refine ⟨.A, h3, σ, fun i j => ?_⟩
    have := congrFun (congrFun hσ i) j
    simp only [relabel, submatrix_apply] at this
    rw [this, CKFin.abs_cycQ h3, AffFamily.quiver, CKFin.abs_cycQ h3]
  push Not at hnf
  -- (b) a multiple edge: the Kronecker quiver
  by_cases hmult : ∃ i j, 2 ≤ |B i j|
  · obtain ⟨i, j, hij⟩ := hmult
    have hne : i ≠ j := fun h => by subst h; have := hB i i; rw [show B i i = 0 by omega] at hij; simp at hij
    have h1 := bil_pair hB hne
    have h2 := hpsd (push ![i, j] 1)
    have h3 : |B i j| = 2 := by omega
    have hone : (1 : Vec 2) ≠ 0 := fun h => by have := congrFun h 0; simp at this
    have hfull := isotropic_full_support hB hconn hpsd (push_ne_zero (inj_pair hne) hone) (by omega)
    have hcov : ∀ a, a = i ∨ a = j := fun a => by
      by_contra hc
      push Not at hc
      apply hfull a
      apply push_apply_of_notMem
      intro k; fin_cases k
      · exact fun h => hc.1 h.symm
      · exact fun h => hc.2 h.symm
    have hn2 : n = 2 := by
      have hle : Finset.univ ⊆ ({i, j} : Finset (Fin n)) := fun a _ => by
        rcases hcov a with h | h <;> simp [h]
      have c1 := Finset.card_le_card hle
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hne] at c1
      have c2 : 2 ≤ n := by
        have := Finset.card_le_univ ({i, j} : Finset (Fin n))
        rw [Finset.card_pair hne, Fintype.card_fin] at this; exact this
      omega
    subst hn2
    have h01 : |B 0 1| = 2 := by
      fin_cases i <;> fin_cases j <;> simp_all <;> (rw [hB, abs_neg]; exact h3)
    refine ⟨.A1, rfl, 1, fun a b => ?_⟩
    have hd : ∀ k, B k k = 0 := fun k => by have := hB k k; omega
    fin_cases a <;> fin_cases b
    · simp [hd, AffFamily.quiver, AffFamily.kron]
    · simpa [AffFamily.quiver, AffFamily.kron] using h01
    · simp only [Equiv.Perm.one_apply, AffFamily.quiver, AffFamily.kron]; rw [hB, abs_neg]; simpa using h01
    · simp [hd, AffFamily.quiver, AffFamily.kron]
  push Not at hmult
  -- (c) at least two vertices
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := by
    rcases n with _ | _ | N
    · exact absurd (funext fun i => i.elim0) hu0
    · exfalso
      have h0 : u 0 ≠ 0 := fun h => hu0 (funext fun i => by fin_cases i; exact h)
      rw [bil_eq_sum] at hq
      simp [cartan] at hq
      exact h0 hq
    · exact ⟨N, rfl⟩
  -- (d) delete a non-cut vertex
  obtain ⟨σ0, hσ0⟩ := exists_relabel_connected_restrict hB hconn (by omega)
  set B1 := relabel σ0 B with hB1def
  have hB1 : IsSkew B1 := fun i j => hB _ _
  have hconn1 : IsConnected B1 := isConnected_relabel hconn σ0
  have hpsd1 : ∀ x : Vec (N + 2), 0 ≤ bil (cartan B1) x x := (psd_relabel_iff σ0).2 hpsd
  suffices h : IsAffOrient B1 from h.of_relabel σ0
  have hH : IsSkew (dropLast B1) := fun i j => hB1 _ _
  have hpdH : FiniteType.PosDef (cartan (dropLast B1)) := by
    intro y hy
    by_contra hle
    push Not at hle
    have hy' := push_ne_zero (Fin.castSucc_injective (N + 1)) hy
    have hbil : bil (cartan B1) (push Fin.castSucc y) (push Fin.castSucc y) = 0 := by
      rw [bil_push, cartan_submatrix (Fin.castSucc_injective _)]
      exact le_antisymm hle (psd_submatrix hpsd1 (Fin.castSucc_injective _) y)
    exact isotropic_full_support hB1 hconn1 hpsd1 hy' hbil (Fin.last (N + 1))
      (push_apply_of_notMem y fun i => Fin.castSucc_ne_last i)
  obtain ⟨X, hX, σ, hσ⟩ := isDynOrient_of_posDef N (dropLast B1) hH hσ0 hpdH
  rcases last_cases hB1 hconn1 hσ0 with ⟨a, ha⟩ | hsum | ⟨w, hw1, hother⟩
  · have := hmult (σ0 (Fin.last (N + 1))) (σ0 (Fin.castSucc a))
    simp only [B1, relabel, submatrix_apply] at ha
    omega
  · exfalso
    apply not_isAcyclic_of_sum hB hconn hpsd (fun i j => by have := hmult i j; omega) _ hnf
    rw [← sum_abs_relabel σ0 B]
    linarith
  have hleaf := leaf_abs hB1 hσ hw1 hother
  rcases leaf_dich_aff X (N + 1) hX (σ.symm w) with ⟨Y, hY, τ, hτ⟩ | ⟨Y, m, hYm, f, hf, habs⟩
  · exfalso
    have hdyn : IsDynOrient B1 := ⟨Y, hY, τ.trans (extLast σ), fun i j => by
      rw [Equiv.trans_apply, Equiv.trans_apply, hleaf]; exact hτ i j⟩
    exact hnpd ((posDef_relabel_iff σ0).1 (posDef_of_isDynOrient hdyn))
  -- the affine subgraph is everything
  set g := extLast σ ∘ f with hg
  have hginj : Function.Injective g := (extLast σ).injective.comp hf
  have hgabs : ∀ i j, |Y.quiver m i j| = |B1 (g i) (g j)| := fun i j => by
    rw [habs]; exact (hleaf _ _).symm
  have hδne : Y.delta m ≠ 0 := by
    intro h
    have hm : 0 < m := by
      rcases Y <;> simp only [AffFamily.Valid] at hYm <;> omega
    have := AffFamily.delta_pos hYm ⟨0, hm⟩
    rw [h] at this; exact lt_irrefl _ this
  have hiso := bil_push_null (AffFamily.cartan_mulVec_delta hYm) hginj hgabs
  have hfull := isotropic_full_support hB1 hconn1 hpsd1 (push_ne_zero hginj hδne) hiso
  have hgsurj : Function.Surjective g := fun a => by
    by_contra hc
    push Not at hc
    exact hfull a (push_apply_of_notMem _ hc)
  have hm : m = N + 2 := by
    have := Fintype.card_of_bijective ⟨hginj, hgsurj⟩
    simpa using this
  subst hm
  exact ⟨Y, hYm, Equiv.ofBijective g ⟨hginj, hgsurj⟩, fun i j => (hgabs i j).symm⟩

/-- **Classification of connected positive semidefinite singular simply-laced diagrams** (the simply-laced
part of Kac, *Infinite-dimensional Lie algebras*, 3rd ed., Theorem 4.8, Table Aff 1, with the marks as null roots):
if `B` is skew-symmetric and connected and `cartan B` is positive semidefinite but not positive definite, then
the underlying weighted graph of `B` is `Ã₁` (double edge, `n = 2`), `Ã_{n−1}` (`n`-cycle, `n ≥ 3`),
`D̃_{n−1}` (`n ≥ 5`), `Ẽ₆`, `Ẽ₇` or `Ẽ₈`, and the integer radical of `cartan B` is `ℤ δ` for the transported
null root `δ` of that diagram. -/
theorem affine_of_psd {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan B) x x) (hnpd : ¬ FiniteType.PosDef (cartan B)) :
    ∃ Y : AffFamily, Y.Valid n ∧ ∃ σ : Equiv.Perm (Fin n), (∀ i j, |B (σ i) (σ j)| = |Y.quiver n i j|) ∧
      ∀ x : Vec n, cartan B *ᵥ x = 0 ↔ ∃ c : ℤ, x = c • fun i => Y.delta n (σ.symm i) := by
  obtain ⟨Y, hY, σ, habs⟩ := isAffOrient_of_psd hB hconn hpsd hnpd
  exact ⟨Y, hY, σ, habs, radical_eq hB hconn hpsd hY habs⟩

end QuiverMutation.AffClass
