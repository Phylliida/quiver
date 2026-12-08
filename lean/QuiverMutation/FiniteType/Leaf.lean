import QuiverMutation.FiniteType.Affine
import QuiverMutation.FiniteType.DynkinTwoFinite

/-!
# Attaching a leaf to a Dynkin quiver (FZFT, milestone M6)

`leafQ X n u` is the standard Dynkin quiver `X_n` with a new last vertex `n` and an arrow `u → n`. If it is
2-finite, it is mutation equivalent to a Dynkin quiver of rank `n + 1` (`leaf_classify`): either its graph is
a Dynkin diagram (`good_of_relabel`: orientations of a tree are reflection equivalent, `CKFin.bgp`), or it
contains a full subquiver with the graph of an affine tree `D̃_m`, `Ẽ₆`, `Ẽ₇`, `Ẽ₈` (`bad_of_embed`), which is
impossible ([FZII, Prop. 9.3], `Affine.lean`).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-! ### General tools -/

/-- A full subquiver of an acyclic quiver is acyclic. -/
lemma isAcyclic_submatrix {m : ℕ} {B : Mat n} (hB : IsSkew B) (ha : IsAcyclic B) {f : Fin m → Fin n}
    (hf : Function.Injective f) : IsAcyclic (B.submatrix f f) := by
  obtain ⟨h, hinj, hh⟩ := height_of_isAcyclic hB ha
  exact isAcyclic_of_height (isSkew_submatrix hB f) (h ∘ f) (hinj.comp hf) fun i j hij => hh _ _ hij

/-- **A forbidden full subquiver.** An acyclic quiver containing a full subquiver with the graph of a quiver
that is not 2-finite is not 2-finite. -/
theorem bad_of_embed {m : ℕ} {B : Mat n} {A : Mat m} (hB : IsSkew B) (ha : IsAcyclic B) (hA : IsSkew A)
    (hnA : ¬ TwoFinite A) {f : Fin m → Fin n} (hf : Function.Injective f)
    (habs : ∀ i j, |A i j| = |B (f i) (f j)|) : ¬ TwoFinite B := fun h2 =>
  not_twoFinite_of_abs_eq hnA (isSkew_submatrix hB f) (isAcyclic_submatrix hB ha hf) hA habs
    (h2.submatrix hf)

/-- **A good relabelling.** A 2-finite acyclic quiver with the graph of `Y` (after relabelling) is mutation
equivalent to `Y`. -/
theorem good_of_relabel {B Y : Mat n} (hB : IsSkew B) (ha : IsAcyclic B) (h2 : TwoFinite B) (hY : IsSkew Y)
    (σ : Equiv.Perm (Fin n)) (habs : ∀ i j, |B (σ i) (σ j)| = |Y i j|) : MutEquiv B Y := by
  have hBs : IsSkew (relabel σ B) := fun i j => hB _ _
  have has : IsAcyclic (relabel σ B) := (isAcyclic_relabel_iff σ B).2 ha
  have h2s : TwoFinite (relabel σ B) := h2.relabel σ
  have hf := forest_of_twoFinite_acyclic hBs h2s has
  obtain ⟨ks, hks⟩ := CKFin.mutEquiv_of_reflTransGen (CKFin.bgp hBs has hf hY fun i j => (habs i j).symm)
  exact (mutEquiv_relabel B σ).symm.trans ⟨ks, 1, by rw [hks, relabel_one]⟩

/-- 2-finiteness passes along a good relabelling (both quivers acyclic forests). -/
theorem twoFinite_of_relabel {B Y : Mat n} (hB : IsSkew B) (ha : IsAcyclic B) (h2 : TwoFinite B) (hY : IsSkew Y)
    (σ : Equiv.Perm (Fin n)) (habs : ∀ i j, |B (σ i) (σ j)| = |Y i j|) : TwoFinite Y :=
  h2.of_mutEquiv (good_of_relabel hB ha h2 hY σ habs)

/-! ### The leaf quiver -/

/-- `X_n` with a new last vertex `n` and an arrow `u → n`. -/
def leafQ (X : DynkinFamily) (n : ℕ) (u : Fin n) : Mat (n + 1) := fun i j =>
  if hi : (i : ℕ) < n then
    if hj : (j : ℕ) < n then X.quiver n ⟨i, hi⟩ ⟨j, hj⟩ else if (i : ℕ) = u then 1 else 0
  else if (j : ℕ) < n then (if (j : ℕ) = u then -1 else 0) else 0

lemma leafQ_castSucc (X : DynkinFamily) (n : ℕ) (u : Fin n) (a b : Fin n) :
    leafQ X n u (Fin.castSucc a) (Fin.castSucc b) = X.quiver n a b := by
  simp [leafQ]

lemma dropLast_leafQ (X : DynkinFamily) (n : ℕ) (u : Fin n) : dropLast (leafQ X n u) = X.quiver n := by
  ext a b; exact leafQ_castSucc X n u a b

lemma leafQ_isSkew (X : DynkinFamily) (n : ℕ) (u : Fin n) : IsSkew (leafQ X n u) := fun i j => by
  have hs := X.quiver_isSkew n
  unfold leafQ
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · simp only [hi, hj, dite_true]; exact hs _ _
  · simp only [hi, hj, dite_true, dite_false, if_true]; split_ifs <;> simp
  · simp only [hi, hj, dite_true, dite_false, if_true]; split_ifs <;> simp
  · simp [hi, hj]

lemma leafQ_upper (X : DynkinFamily) (n : ℕ) (u : Fin n) : UpperLabelled (leafQ X n u) := fun i j hij => by
  have hu := X.quiver_upper n
  unfold leafQ
  rw [Fin.lt_def] at hij
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · simp only [hi, hj, dite_true]; exact hu _ _ (by rw [Fin.lt_def]; exact hij)
  · simp only [hi, hj, dite_true, dite_false]; split_ifs <;> simp
  · omega
  · simp [hi, hj]

lemma leafQ_isAcyclic (X : DynkinFamily) (n : ℕ) (u : Fin n) : IsAcyclic (leafQ X n u) :=
  (leafQ_upper X n u).isAcyclic

/-! ### Closed forms -/

section Closed

open FPSTData

/-- The (unoriented) graph of `A_n`, `D_n`, `E_n` on labels `< n`. -/
def gr : DynkinFamily → ℕ → ℕ → ℕ → Prop
  | .A, _, i, j => i + 1 = j ∨ j + 1 = i
  | .D, n, i, j => adjD n i j ∨ adjD n j i
  | .E, n, i, j => adjE n i j ∨ adjE n j i

instance (X : DynkinFamily) (n i j : ℕ) : Decidable (gr X n i j) := by
  cases X <;> unfold gr <;> infer_instance

lemma abs_quiver (X : DynkinFamily) (n : ℕ) (i j : Fin n) :
    |X.quiver n i j| = if gr X n i j then 1 else 0 := by
  cases X
  · simp only [DynkinFamily.quiver, dynA, gr]; split_ifs <;> simp_all
  · simp only [DynkinFamily.quiver, dynD, gr]; split_ifs <;> simp_all
  · simp only [DynkinFamily.quiver, dynE, gr]; split_ifs <;> simp_all

/-- The graph of `X_n` plus a leaf `n` at `u`. -/
def grL (X : DynkinFamily) (n u i j : ℕ) : Prop :=
  (i < n ∧ j < n ∧ gr X n i j) ∨ (i < n ∧ j = n ∧ i = u) ∨ (i = n ∧ j < n ∧ j = u)

instance (X : DynkinFamily) (n u i j : ℕ) : Decidable (grL X n u i j) := by unfold grL; infer_instance

lemma abs_leafQ (X : DynkinFamily) (n : ℕ) (u : Fin n) (i j : Fin (n + 1)) :
    |leafQ X n u i j| = if grL X n u i j then 1 else 0 := by
  have hi := i.isLt; have hj := j.isLt
  unfold leafQ grL
  by_cases h1 : (i : ℕ) < n <;> by_cases h2 : (j : ℕ) < n
  · simp only [h1, h2, dite_true, abs_quiver, true_and]
    split_ifs <;> simp_all <;> omega
  · simp only [h1, h2, dite_true, dite_false]
    split_ifs <;> simp_all <;> omega
  · simp only [h1, h2, dite_false, if_true]
    split_ifs <;> simp_all <;> omega
  · simp only [h1, h2, dite_false, if_false]
    split_ifs <;> simp_all <;> omega

end Closed

/-! ### Type `A` -/

section TypeA

open FPSTData

/-- The reversal of the path `0, …, n-1`, fixing `n`. -/
def revA (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : (i : ℕ) < n then ⟨n - 1 - i, by omega⟩ else i

lemma revA_val (n : ℕ) (i : Fin (n + 1)) : (revA n i : ℕ) = if (i : ℕ) < n then n - 1 - i else i := by
  unfold revA; split_ifs <;> rfl

lemma revA_invol (n : ℕ) : Function.Involutive (revA n) := fun i => by
  apply Fin.ext; rw [revA_val, revA_val]; split_ifs <;> omega

/-- **Reversal symmetry** of the leaf quivers of type `A`. -/
lemma abs_leafQ_A_rev (n : ℕ) (u : Fin n) (i j : Fin (n + 1)) :
    |leafQ .A n u ((revA_invol n).toPerm _ i) ((revA_invol n).toPerm _ j)| =
      |leafQ .A n ⟨n - 1 - u, by omega⟩ i j| := by
  rw [abs_leafQ, abs_leafQ]
  simp only [Function.Involutive.coe_toPerm, revA_val, grL, gr]
  have := u.isLt; have := i.isLt; have := j.isLt
  split_ifs <;> omega

lemma abs_leafQ_A_last (n : ℕ) (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    |leafQ .A n ⟨n - 1, by omega⟩ i j| = |DynkinFamily.A.quiver (n + 1) i j| := by
  rw [abs_leafQ, abs_quiver]; simp only [grL, gr]
  have := i.isLt; have := j.isLt
  split_ifs <;> omega

lemma abs_leafQ_A_D (n : ℕ) (hn : 3 ≤ n) (i j : Fin (n + 1)) :
    |leafQ .A n ⟨n - 2, by omega⟩ i j| = |DynkinFamily.D.quiver (n + 1) i j| := by
  rw [abs_leafQ, abs_quiver]; simp only [grL, gr, adjD]
  have := i.isLt; have := j.isLt
  split_ifs <;> omega

lemma abs_leafQ_A_E (n : ℕ) (hn : 4 ≤ n) (i j : Fin (n + 1)) :
    |leafQ .A n ⟨n - 3, by omega⟩ i j| = |DynkinFamily.E.quiver (n + 1) i j| := by
  rw [abs_leafQ, abs_quiver]; simp only [grL, gr, adjE]
  have := i.isLt; have := j.isLt
  split_ifs <;> omega

/-- The `Ẽ₇ = T₁,₃,₃` inside `A_n` with a leaf at `u` (`3 ≤ u ≤ n − 4`), centre `u`. -/
def fE7A (n u : ℕ) (h1 : 3 ≤ u) (h2 : u + 4 ≤ n) : Fin 8 → Fin (n + 1) :=
  ![⟨u, by omega⟩, ⟨n, by omega⟩, ⟨u + 1, by omega⟩, ⟨u + 2, by omega⟩, ⟨u + 3, by omega⟩,
    ⟨u - 1, by omega⟩, ⟨u - 2, by omega⟩, ⟨u - 3, by omega⟩]

lemma fE7A_inj (n u : ℕ) (h1 : 3 ≤ u) (h2 : u + 4 ≤ n) : Function.Injective (fE7A n u h1 h2) := by
  intro a b hab
  have := congrArg Fin.val hab
  fin_cases a <;> fin_cases b <;> simp [fE7A] at this ⊢ <;> omega

set_option maxHeartbeats 1000000 in
lemma fE7A_abs (n u : ℕ) (h1 : 3 ≤ u) (h2 : u + 4 ≤ n) (i j : Fin 8) :
    |et7 i j| = |leafQ .A n ⟨u, by omega⟩ (fE7A n u h1 h2 i) (fE7A n u h1 h2 j)| := by
  rw [abs_leafQ]
  fin_cases i <;> fin_cases j <;> simp [fE7A, grL, gr, et7] <;> omega

/-- The `Ẽ₈ = T₁,₂,₅` inside `A_n` with a leaf at `n − 3` (`n ≥ 8`), centre `n − 3`. -/
def fE8A (n : ℕ) (h : 8 ≤ n) : Fin 9 → Fin (n + 1) :=
  ![⟨n - 3, by omega⟩, ⟨n, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩, ⟨n - 4, by omega⟩,
    ⟨n - 5, by omega⟩, ⟨n - 6, by omega⟩, ⟨n - 7, by omega⟩, ⟨n - 8, by omega⟩]

lemma fE8A_inj (n : ℕ) (h : 8 ≤ n) : Function.Injective (fE8A n h) := by
  intro a b hab
  have := congrArg Fin.val hab
  fin_cases a <;> fin_cases b <;> simp [fE8A] at this ⊢ <;> omega

set_option maxHeartbeats 1000000 in
lemma fE8A_abs (n : ℕ) (h : 8 ≤ n) (i j : Fin 9) :
    |et8 i j| = |leafQ .A n ⟨n - 3, by omega⟩ (fE8A n h i) (fE8A n h j)| := by
  rw [abs_leafQ]
  fin_cases i <;> fin_cases j <;> simp [fE8A, grL, gr, et8] <;> omega

/-- The main case `n − 1 ≤ 2u`. -/
lemma leaf_classify_A_main (n : ℕ) (u : Fin n) (hu : n - 1 ≤ 2 * (u : ℕ))
    (h2 : TwoFinite (leafQ .A n u)) :
    ∃ Y : DynkinFamily, Y.Valid (n + 1) ∧ MutEquiv (leafQ .A n u) (Y.quiver (n + 1)) := by
  have hs := leafQ_isSkew .A n u
  have ha := leafQ_isAcyclic .A n u
  have hun := u.isLt
  by_cases e1 : (u : ℕ) = n - 1
  · have hu' : u = ⟨n - 1, by omega⟩ := Fin.ext e1
    rw [hu'] at h2 hs ha ⊢
    exact ⟨.A, by simp only [DynkinFamily.Valid]; omega,
      good_of_relabel hs ha h2 (DynkinFamily.quiver_isSkew _ _) 1 (abs_leafQ_A_last n (by omega))⟩
  by_cases e2 : (u : ℕ) = n - 2
  · have hu' : u = ⟨n - 2, by omega⟩ := Fin.ext e2
    rw [hu'] at h2 hs ha ⊢
    exact ⟨.D, by simp only [DynkinFamily.Valid]; omega,
      good_of_relabel hs ha h2 (DynkinFamily.quiver_isSkew _ _) 1 (abs_leafQ_A_D n (by omega))⟩
  by_cases e3 : (u : ℕ) = n - 3
  · have hu' : u = ⟨n - 3, by omega⟩ := Fin.ext e3
    rw [hu'] at h2 hs ha ⊢
    by_cases h8 : 8 ≤ n
    · exact absurd h2 (bad_of_embed hs ha et8_isSkew et8_not_twoFinite (fE8A_inj n h8) (fE8A_abs n h8))
    · exact ⟨.E, by simp only [DynkinFamily.Valid]; omega,
        good_of_relabel hs ha h2 (DynkinFamily.quiver_isSkew _ _) 1 (abs_leafQ_A_E n (by omega))⟩
  · exact absurd h2 (bad_of_embed hs ha et7_isSkew et7_not_twoFinite (fE7A_inj n u (by omega) (by omega))
      (fE7A_abs n u (by omega) (by omega)))

/-- **Leaves on `A_n`.** -/
theorem leaf_classify_A (n : ℕ) (u : Fin n) (h2 : TwoFinite (leafQ .A n u)) :
    ∃ Y : DynkinFamily, Y.Valid (n + 1) ∧ MutEquiv (leafQ .A n u) (Y.quiver (n + 1)) := by
  by_cases hu : n - 1 ≤ 2 * (u : ℕ)
  · exact leaf_classify_A_main n u hu h2
  · have hs := leafQ_isSkew .A n u
    have ha := leafQ_isAcyclic .A n u
    set u' : Fin n := ⟨n - 1 - u, by omega⟩
    have hrel := abs_leafQ_A_rev n u
    have h2' : TwoFinite (leafQ .A n u') :=
      twoFinite_of_relabel hs ha h2 (leafQ_isSkew _ _ _) _ hrel
    obtain ⟨Y, hY, hm⟩ := leaf_classify_A_main n u' (by simp only [u']; omega) h2'
    exact ⟨Y, hY, (good_of_relabel hs ha h2 (leafQ_isSkew _ _ _) _ hrel).trans hm⟩

end TypeA

end FiniteType

end QuiverMutation
