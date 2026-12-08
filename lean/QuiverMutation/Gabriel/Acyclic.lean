import QuiverMutation.Gabriel.Jordan
import QuiverMutation.FiniteType.LeafE

/-!
# Orientations of Dynkin trees are acyclic (GAB)

`isAcyclic_of_orientation`: every skew-symmetric `B` whose underlying graph is a Dynkin diagram `X_n` (after a
relabelling) is acyclic. Every vertex `j ≠ 0` of the standard `X_n` has a parent `par j < j`, and the edges are
exactly the pairs `{par j, j}`; the signed distance from `0` is a height function increasing along all arrows.
`isAcyclic_addLeaf`: adding a leaf to an acyclic quiver keeps it acyclic.
-/

namespace QuiverMutation.Gabriel

open Matrix FiniteType FPSTData

variable {n : ℕ}

/-- A height function strictly increasing along all arrows makes a skew quiver acyclic (as in
`FNPair/Fork.lean`). -/
lemma isAcyclic_of_zheight {B : Mat n} (hs : IsSkew B) (h : Fin n → ℤ)
    (hh : ∀ i j, 0 < B i j → h i < h j) : IsAcyclic B := by
  refine ⟨Tuple.sort h, fun a b hab => ?_⟩
  have hle : h (Tuple.sort h a) ≤ h (Tuple.sort h b) := Tuple.monotone_sort h hab.le
  simp only [relabel_apply]
  by_contra hneg
  push Not at hneg
  have hpos : 0 < B (Tuple.sort h b) (Tuple.sort h a) := by rw [hs]; omega
  have := hh _ _ hpos
  omega

/-! ### Parents in the standard Dynkin trees -/

/-- The parent of `j` in the standard tree `X_n`. -/
def par : DynkinFamily → ℕ → ℕ → ℕ
  | .A, _, j => j - 1
  | .D, n, j => if j + 1 = n then n - 3 else j - 1
  | .E, n, j => if j + 1 = n then n - 4 else j - 1

lemma par_lt {X : DynkinFamily} {n : ℕ} (hX : X.Valid n) {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    par X n j < j := by
  cases X <;> simp only [par, DynkinFamily.Valid] at hX ⊢ <;> (try split_ifs) <;> omega

/-- The edges of `X_n` are the pairs `{par j, j}`. -/
lemma gr_iff {X : DynkinFamily} {n : ℕ} (hX : X.Valid n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    gr X n i j ↔ (0 < j ∧ i = par X n j) ∨ (0 < i ∧ j = par X n i) := by
  cases X <;> simp only [gr, par, adjD, adjE, DynkinFamily.Valid] at hX ⊢ <;> (try split_ifs) <;> omega

section Height

variable {B : Mat n} (X : DynkinFamily) (σ : Equiv.Perm (Fin n))

/-- The signed distance from `0` along the standard tree, for the orientation `B`. -/
def sdist (j : ℕ) : ℤ :=
  if h : 0 < j ∧ j < n then
    have : par X n j < j := by
      cases X <;> simp only [par] <;> (try split_ifs) <;> omega
    sdist (par X n j) +
      (if 0 < B (σ ⟨par X n j, by cases X <;> simp only [par] <;> (try split_ifs) <;> omega⟩) (σ ⟨j, h.2⟩)
        then 1 else -1)
  else 0
termination_by j

lemma sdist_eq {j : ℕ} (h0 : 0 < j) (hjn : j < n) (hp : par X n j < n) :
    sdist (B := B) X σ j = sdist (B := B) X σ (par X n j) +
      (if 0 < B (σ ⟨par X n j, hp⟩) (σ ⟨j, hjn⟩) then 1 else -1) := by
  rw [sdist, dif_pos ⟨h0, hjn⟩]

end Height

/-- **Orientations of Dynkin trees are acyclic.** -/
theorem isAcyclic_of_orientation {B : Mat n} (hB : IsSkew B) {X : DynkinFamily} (hX : X.Valid n)
    (σ : Equiv.Perm (Fin n)) (habs : ∀ i j, |B (σ i) (σ j)| = |X.quiver n i j|) : IsAcyclic B := by
  refine isAcyclic_of_zheight hB (fun v => sdist (B := B) X σ (σ.symm v : ℕ)) fun v w hvw => ?_
  obtain ⟨i, rfl⟩ := σ.surjective v
  obtain ⟨j, rfl⟩ := σ.surjective w
  simp only [Equiv.symm_apply_apply]
  have hne : |X.quiver n i j| ≠ 0 := by rw [← habs]; exact abs_ne_zero.2 (ne_of_gt hvw)
  rw [abs_quiver] at hne
  have hgr : gr X n i j := by by_contra h; rw [if_neg h] at hne; exact hne rfl
  rcases (gr_iff hX i.2 j.2).1 hgr with ⟨hj0, hij⟩ | ⟨hi0, hji⟩
  · have hp : par X n j < n := hij ▸ i.2
    rw [sdist_eq X σ hj0 j.2 hp]
    have e : (⟨par X n j, hp⟩ : Fin n) = i := Fin.ext hij.symm
    rw [e, if_pos hvw, ← hij]
    omega
  · have hp : par X n i < n := hji ▸ j.2
    rw [sdist_eq X σ hi0 i.2 hp]
    have e : (⟨par X n i, hp⟩ : Fin n) = j := Fin.ext hji.symm
    have hneg : ¬ 0 < B (σ j) (σ i) := by rw [hB]; omega
    rw [e, if_neg hneg, ← hji]
    omega

/-! ### Adding a leaf -/

/-- The quiver `B1` on `n + 1` vertices whose last vertex is joined only to `u`, by one arrow, is acyclic
when `dropLast B1` is. -/
theorem isAcyclic_addLeaf {B1 : Mat (n + 1)} (hB : IsSkew B1) (hH : IsAcyclic (dropLast B1)) (u : Fin n)
    (hother : ∀ a : Fin n, a ≠ u → B1 (Fin.last n) (Fin.castSucc a) = 0) : IsAcyclic B1 := by
  obtain ⟨h, -, hh⟩ := height_of_isAcyclic (fun i j => hB _ _) hH
  let H : Fin (n + 1) → ℤ := Fin.lastCases
    (if 0 < B1 (Fin.last n) (Fin.castSucc u) then (h u : ℤ) - 1 else (h u : ℤ) + 1)
    (fun a => (h a : ℤ))
  refine isAcyclic_of_zheight hB H fun v w hvw => ?_
  have hll : B1 (Fin.last n) (Fin.last n) = 0 := by have := hB (Fin.last n) (Fin.last n); omega
  induction v using Fin.lastCases with
  | last =>
    induction w using Fin.lastCases with
    | last => omega
    | cast b =>
      by_cases hb : b = u
      · subst hb
        simp only [H, Fin.lastCases_last, Fin.lastCases_castSucc, if_pos hvw]
        omega
      · rw [hother b hb] at hvw; omega
  | cast a =>
    induction w using Fin.lastCases with
    | last =>
      by_cases ha : a = u
      · subst ha
        have hneg : ¬ 0 < B1 (Fin.last n) (Fin.castSucc a) := by rw [hB]; omega
        simp only [H, Fin.lastCases_last, Fin.lastCases_castSucc, if_neg hneg]
        omega
      · have := hother a ha
        rw [← neg_eq_zero, ← hB] at this
        rw [this] at hvw; omega
    | cast b =>
      simp only [H, Fin.lastCases_castSucc]
      exact_mod_cast hh a b hvw

end QuiverMutation.Gabriel
