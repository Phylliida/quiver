import QuiverMutation.AffClass.Basic

/-!
# AFFCLASS part 1: a connected quiver with positive definite Cartan form is Dynkin

`isDynOrient_of_posDef`: if `B : Mat (n + 1)` is skew-symmetric, connected and `cartan B` is positive definite,
then the underlying weighted graph of `B` is a Dynkin diagram `A_n`, `D_n`, `E_6`, `E_7`, `E_8`
(`Gabriel.IsDynOrient B`, after relabelling). With `FiniteType.DynkinFamily.posDef_cartan` this is an iff
(`posDef_iff_isDynOrient`).

Proof (the form version of `Gabriel.classify`): delete a non-cut vertex (`exists_relabel_connected_restrict`);
the rest is positive definite, hence Dynkin by induction. The new vertex `v`
* has a multiple edge: `e_v + e_a` has norm `4 − 2|b_va| ≤ 0` (`not_posDef_of_double`);
* has two neighbours: the edge count gives `Σ|b_ij| ≥ 2N`, so the all-ones vector has norm `≤ 0`
  (`not_posDef_of_sum`);
* is a leaf: `Gabriel.leaf_dich` gives a Dynkin diagram, or a full subgraph with a positive radical vector,
  whose extension by zero has norm `0` (`not_posDef_of_nullRoot`).
-/

namespace QuiverMutation.AffClass

open Matrix FiniteType Gabriel

variable {n m : ℕ}

/-! ### Three witnesses of non-definiteness -/

lemma inj_pair {i j : Fin n} (hij : i ≠ j) : Function.Injective ![i, j] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- The norm of `e_i + e_j`. -/
lemma bil_pair {B : Mat n} (hB : IsSkew B) {i j : Fin n} (hij : i ≠ j) :
    bil (cartan B) (push ![i, j] 1) (push ![i, j] 1) = 4 - 2 * |B i j| := by
  rw [bil_push_one hB (inj_pair hij)]
  have h1 : B i i = 0 := by have := hB i i; omega
  have h2 : B j j = 0 := by have := hB j j; omega
  have h3 : |B j i| = |B i j| := by rw [hB, abs_neg]
  simp [Fin.sum_univ_two, h1, h2, h3]
  ring

lemma not_posDef_of_double {B : Mat n} (hB : IsSkew B) {i j : Fin n} (hij : i ≠ j) (h : 2 ≤ |B i j|) :
    ¬ FiniteType.PosDef (cartan B) := fun hpd => by
  have hne : (1 : Vec 2) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have := hpd _ (push_ne_zero (inj_pair hij) hne)
  rw [bil_pair hB hij] at this
  linarith

/-- The norm of the all-ones vector. -/
lemma bil_one {B : Mat n} (hB : IsSkew B) :
    bil (cartan B) (push id 1) (push id 1) = 2 * n - ∑ i, ∑ j, |B i j| := by
  rw [bil_push_one hB Function.injective_id]; rfl

lemma not_posDef_of_sum {B : Mat (n + 1)} (hB : IsSkew B) (h : 2 * ((n : ℤ) + 1) ≤ ∑ i, ∑ j, |B i j|) :
    ¬ FiniteType.PosDef (cartan B) := fun hpd => by
  have hne : (1 : Vec (n + 1)) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have := hpd _ (push_ne_zero Function.injective_id hne)
  rw [bil_one hB] at this
  push_cast at this
  linarith

/-- The extension by zero of a radical vector of a full subgraph is isotropic. -/
lemma bil_push_null {B : Mat n} {E : Mat m} {δ : Vec m} (hδ : cartan E *ᵥ δ = 0) {f : Fin m → Fin n}
    (hf : Function.Injective f) (habs : ∀ i j, |E i j| = |B (f i) (f j)|) :
    bil (cartan B) (push f δ) (push f δ) = 0 := by
  rw [bil_push, cartan_submatrix hf, ← cartan_congr_abs (B := E) (fun i j => by rw [habs]; rfl)]
  simp [bil, hδ]

lemma not_posDef_of_nullRoot {B : Mat n} (hm : 0 < m) {E : Mat m} (hE : HasNullRoot E)
    {f : Fin m → Fin n} (hf : Function.Injective f) (habs : ∀ i j, |E i j| = |B (f i) (f j)|) :
    ¬ FiniteType.PosDef (cartan B) := fun hpd => by
  obtain ⟨δ, hpos, hδ⟩ := hE
  have hne : δ ≠ 0 := fun h => by have := hpos ⟨0, hm⟩; rw [h] at this; simp at this
  have := hpd _ (push_ne_zero hf hne)
  rw [bil_push_null hδ hf habs] at this
  exact lt_irrefl _ this

/-! ### The new vertex -/

/-- **How a vertex attaches to a connected rest**: by a multiple edge, or with two neighbours (and then the
edge count is `≥ 2N`), or as a leaf. -/
lemma last_cases {B1 : Mat (n + 2)} (hB1 : IsSkew B1) (hconn1 : IsConnected B1)
    (hH : IsConnected (dropLast B1)) :
    (∃ a, 2 ≤ |B1 (Fin.last (n + 1)) (Fin.castSucc a)|) ∨
    (2 * ((n : ℤ) + 1 + 1) ≤ ∑ i, ∑ j, |B1 i j|) ∨
    ∃ u, |B1 (Fin.last (n + 1)) (Fin.castSucc u)| = 1 ∧
      ∀ a, a ≠ u → B1 (Fin.last (n + 1)) (Fin.castSucc a) = 0 := by
  set r : Fin (n + 1) → ℤ := fun a => B1 (Fin.last (n + 1)) (Fin.castSucc a) with hr
  by_cases hmult : ∃ a, 2 ≤ |r a|
  · exact Or.inl hmult
  push Not at hmult
  by_cases htwo : ∃ a b, a ≠ b ∧ r a ≠ 0 ∧ r b ≠ 0
  · obtain ⟨a, b, hab, ha, hb⟩ := htwo
    refine Or.inr (Or.inl ?_)
    rw [sum_abs_split hB1]
    have h1 := two_mul_le_sum_abs n (dropLast B1) (fun i j => hB1 _ _) hH
    have h2 : 2 ≤ ∑ c, |r c| := by
      calc (2 : ℤ) ≤ |r a| + |r b| := by linarith [Int.one_le_abs ha, Int.one_le_abs hb]
        _ = ∑ c ∈ {a, b}, |r c| := (Finset.sum_pair (f := fun c => |r c|) hab).symm
        _ ≤ ∑ c, |r c| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => abs_nonneg _)
    simp only [hr] at h2
    linarith
  push Not at htwo
  obtain ⟨u, hu⟩ := exists_last_adj hB1 hconn1
  refine Or.inr (Or.inr ⟨u, ?_, fun a ha => by_contra fun h => hu (htwo a u ha h)⟩)
  have h1 : |r u| < 2 := hmult u
  have h2 : 1 ≤ |r u| := Int.one_le_abs hu
  change |r u| = 1
  omega

/-- The weights of a leaf extension of a Dynkin quiver (as in `Gabriel.classify`). -/
lemma leaf_abs {B1 : Mat (n + 2)} (hB1 : IsSkew B1) {X : DynkinFamily} {σ : Equiv.Perm (Fin (n + 1))}
    (hσ : ∀ i j, |dropLast B1 (σ i) (σ j)| = |X.quiver (n + 1) i j|) {u : Fin (n + 1)}
    (hu1 : |B1 (Fin.last (n + 1)) (Fin.castSucc u)| = 1)
    (hother : ∀ a, a ≠ u → B1 (Fin.last (n + 1)) (Fin.castSucc a) = 0) :
    ∀ i j, |B1 (extLast σ i) (extLast σ j)| = |leafQ X (n + 1) (σ.symm u) i j| := by
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [extLast_last, leafQ_last_last]
      have := hB1 (Fin.last (n + 1)) (Fin.last (n + 1)); simp; omega
    | cast b =>
      rw [extLast_last, extLast_castSucc, leafQ_last_cs]
      by_cases hb : σ b = u
      · rw [hb, hu1, if_pos (by rw [← hb, Equiv.symm_apply_apply])]; simp
      · rw [hother _ hb, if_neg (fun h => hb (by rw [h, Equiv.apply_symm_apply]))]
  | cast a =>
    induction j using Fin.lastCases with
    | last =>
      rw [extLast_last, extLast_castSucc, leafQ_cs_last, hB1, abs_neg]
      by_cases ha : σ a = u
      · rw [ha, hu1, if_pos (by rw [← ha, Equiv.symm_apply_apply])]; simp
      · rw [hother _ ha, if_neg (fun h => ha (by rw [h, Equiv.apply_symm_apply]))]
    | cast b =>
      rw [extLast_castSucc, extLast_castSucc, leafQ_castSucc]
      exact hσ a b

/-! ### Part 1 -/

/-- **A connected quiver whose Cartan form is positive definite is an orientation of a Dynkin diagram**
`A_n`, `D_n`, `E_6`, `E_7`, `E_8` (the form version of Gabriel's theorem; the simply-laced part of Kac,
*Infinite-dimensional Lie algebras*, 3rd ed., Theorem 4.8, Table Fin). -/
theorem isDynOrient_of_posDef : ∀ (n : ℕ) (B : Mat (n + 1)), IsSkew B → IsConnected B →
    FiniteType.PosDef (cartan B) → IsDynOrient B := by
  intro n
  induction n with
  | zero => intro B hB _ _; exact isDynOrient_one B hB
  | succ n ih =>
    intro B hB hconn hpd
    obtain ⟨σ0, hσ0⟩ := exists_relabel_connected_restrict hB hconn (by omega)
    set B1 := relabel σ0 B with hB1def
    have hB1 : IsSkew B1 := fun i j => hB _ _
    have hconn1 : IsConnected B1 := isConnected_relabel hconn σ0
    have hpd1 : FiniteType.PosDef (cartan B1) := (posDef_relabel_iff σ0).2 hpd
    suffices h : IsDynOrient B1 from h.of_relabel σ0
    have hH : IsSkew (dropLast B1) := fun i j => hB1 _ _
    obtain ⟨X, hX, σ, hσ⟩ := ih (dropLast B1) hH hσ0 (posDef_submatrix hpd1 (Fin.castSucc_injective _))
    rcases last_cases hB1 hconn1 hσ0 with ⟨a, ha⟩ | hsum | ⟨u, hu1, hother⟩
    · exact absurd hpd1 (not_posDef_of_double hB1 (Fin.castSucc_ne_last a).symm ha)
    · exact absurd hpd1 (not_posDef_of_sum hB1 (by push_cast at hsum ⊢; linarith))
    have hleaf := leaf_abs hB1 hσ hu1 hother
    rcases leaf_dich X (n + 1) hX (σ.symm u) with ⟨Y, hY, τ, hτ⟩ | ⟨m, hm, E, hE, f, hf, habs⟩
    · exact ⟨Y, hY, τ.trans (extLast σ), fun i j => by
        rw [Equiv.trans_apply, Equiv.trans_apply, hleaf]; exact hτ i j⟩
    · exact absurd hpd1 (not_posDef_of_nullRoot hm hE ((extLast σ).injective.comp hf)
        (fun i j => by rw [habs]; exact (hleaf _ _).symm))

/-- Dynkin orientations have positive definite Cartan forms. -/
theorem posDef_of_isDynOrient {B : Mat n} (h : IsDynOrient B) : FiniteType.PosDef (cartan B) := by
  obtain ⟨X, hX, σ, hσ⟩ := h
  have h1 : cartan (relabel σ B) = cartan (X.quiver n) := cartan_congr_abs hσ
  rw [← posDef_relabel_iff σ, h1]
  exact DynkinFamily.posDef_cartan hX

/-- **Connected quivers: positive definite Cartan form ⟺ Dynkin.** -/
theorem posDef_iff_isDynOrient {B : Mat (n + 1)} (hB : IsSkew B) (hconn : IsConnected B) :
    FiniteType.PosDef (cartan B) ↔ IsDynOrient B :=
  ⟨isDynOrient_of_posDef n B hB hconn, posDef_of_isDynOrient⟩

end QuiverMutation.AffClass
