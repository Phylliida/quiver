import QuiverMutation.FiniteType.Graph
import QuiverMutation.ConnMut

/-!
# Connectivity plumbing (FZFT, milestone M2)

* `isConnected_iff_connected`: `IsConnected B` (`Spectral.lean`) is connectivity of `CKFin.ugraph B`;
* `exists_relabel_connected_restrict`: a connected quiver on `n + 1 ≥ 2` vertices can be relabelled so that
  deleting the last vertex leaves a connected quiver (Mathlib's non-cut vertex,
  `SimpleGraph.Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`);
* the standard Dynkin quivers are connected (`DynkinFamily.quiver_connected`).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- The quiver obtained by deleting the last vertex. -/
def dropLast (B : Mat (n + 1)) : Mat n := B.submatrix Fin.castSucc Fin.castSucc

lemma adj_iff_ugraph {B : Mat n} (hB : IsSkew B) (i j : Fin n) : Adj B i j ↔ (CKFin.ugraph B).Adj i j :=
  (CKFin.ugraph_adj_iff hB).symm

lemma isConnected_iff_preconnected {B : Mat n} (hB : IsSkew B) :
    IsConnected B ↔ (CKFin.ugraph B).Preconnected := by
  unfold IsConnected SimpleGraph.Preconnected
  have e : Adj B = (CKFin.ugraph B).Adj := by
    funext i j; exact propext (adj_iff_ugraph hB i j)
  simp only [SimpleGraph.reachable_iff_reflTransGen, e]

/-- A path-connectivity criterion: every vertex is joined to `0` by edges `B i j ≠ 0`. -/
lemma isConnected_of_reach_zero {B : Mat n} (hB : IsSkew B) (hn : 0 < n)
    (h : ∀ i : Fin n, Relation.ReflTransGen (Adj B) ⟨0, hn⟩ i) : IsConnected B := by
  intro i j
  have hsymm : ∀ a b, Relation.ReflTransGen (Adj B) a b → Relation.ReflTransGen (Adj B) b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hadj ih =>
      refine Relation.ReflTransGen.head ?_ ih
      unfold Adj at hadj ⊢; rw [hB]; exact neg_ne_zero.2 hadj
  exact (hsymm _ _ (h i)).trans (h j)

/-- **Relabelling to delete a non-cut vertex.** -/
theorem exists_relabel_connected_restrict {B : Mat (n + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    (hn : 1 ≤ n) : ∃ σ : Equiv.Perm (Fin (n + 1)), IsConnected (dropLast (relabel σ B)) := by
  classical
  haveI : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hG : (CKFin.ugraph B).Connected :=
    ⟨(isConnected_iff_preconnected hB).1 hconn⟩
  obtain ⟨v, hv⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
  set σ := Equiv.swap v (Fin.last n) with hσ
  refine ⟨σ, ?_⟩
  have hBσ : IsSkew (dropLast (relabel σ B)) := fun a b => hB _ _
  -- the map `Fin n → {v}ᶜ`
  have hne : ∀ a : Fin n, σ (Fin.castSucc a) ≠ v := fun a e => by
    have : Fin.castSucc a = σ.symm v := by rw [← e, Equiv.symm_apply_apply]
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_left] at this
    exact (Fin.castSucc_lt_last a).ne this
  have hpre : ∀ x : Fin (n + 1), x ≠ v → σ x ≠ Fin.last n := fun x hx e => by
    have : x = σ.symm (Fin.last n) := by rw [← e, Equiv.symm_apply_apply]
    rw [hσ, Equiv.symm_swap, Equiv.swap_apply_right] at this
    exact hx this
  let back : ({v}ᶜ : Set (Fin (n + 1))) → Fin n := fun x =>
    (σ x.1).castPred (hpre x.1 (Set.mem_compl_singleton_iff.1 x.2))
  have hback : ∀ x : ({v}ᶜ : Set (Fin (n + 1))), σ (Fin.castSucc (back x)) = x.1 := fun x => by
    simp only [back, Fin.castSucc_castPred, hσ, Equiv.swap_apply_self]
  intro a b
  have hr := (hv.preconnected ⟨σ (Fin.castSucc a), by simpa using hne a⟩
    ⟨σ (Fin.castSucc b), by simpa using hne b⟩)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have hlift := Relation.ReflTransGen.lift (p := Adj (dropLast (relabel σ B))) back (fun x y hxy => by
    show dropLast (relabel σ B) (back x) (back y) ≠ 0
    simp only [dropLast, submatrix_apply, relabel_apply, hback]
    exact (CKFin.ugraph_adj_iff hB).1 hxy) hr
  have ea : back ⟨σ (Fin.castSucc a), by simpa using hne a⟩ = a := by
    apply Fin.castSucc_injective
    have := hback ⟨σ (Fin.castSucc a), by simpa using hne a⟩
    exact σ.injective this
  have eb : back ⟨σ (Fin.castSucc b), by simpa using hne b⟩ = b := by
    apply Fin.castSucc_injective
    have := hback ⟨σ (Fin.castSucc b), by simpa using hne b⟩
    exact σ.injective this
  rw [ea, eb] at hlift
  exact hlift

/-! ### The standard Dynkin quivers are connected -/

lemma reach_path {B : Mat n} (hn : 0 < n) {m : ℕ}
    (hpath : ∀ i : ℕ, (hi : i + 1 ≤ m) → (hm : m < n) → B ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ≠ 0)
    (hm : m < n) : ∀ i : ℕ, (hi : i ≤ m) → Relation.ReflTransGen (Adj B) ⟨0, hn⟩ ⟨i, by omega⟩ := by
  intro i hi
  induction i with
  | zero => exact .refl
  | succ i ih => exact (ih (by omega)).tail (hpath i hi hm)

lemma dynA_connected (n : ℕ) (hn : 0 < n) : IsConnected (FPSTData.dynA n) := by
  refine isConnected_of_reach_zero (FPSTData.dynA_isSkew n) hn fun i => ?_
  have := reach_path (B := FPSTData.dynA n) hn (m := n - 1) (fun j hj hm => by
    simp [FPSTData.dynA]) (by omega) i.val (by omega)
  simpa using this

lemma dynD_connected (n : ℕ) (hn : 4 ≤ n) : IsConnected (FPSTData.dynD n) := by
  refine isConnected_of_reach_zero (FPSTData.dynD_isSkew n) (by omega) fun i => ?_
  have hp := reach_path (B := FPSTData.dynD n) (by omega) (m := n - 2) (fun j hj hm => by
    simp only [FPSTData.dynD, FPSTData.adjD, true_and]; split_ifs <;> omega)
    (by omega)
  by_cases hi : i.val ≤ n - 2
  · simpa using hp i.val hi
  · have hiv : i.val = n - 1 := by omega
    have h3 := hp (n - 3) (by omega)
    refine h3.tail ?_
    show FPSTData.dynD n ⟨n - 3, _⟩ i ≠ 0
    simp only [FPSTData.dynD, FPSTData.adjD, hiv]; split_ifs <;> omega

lemma dynE_connected (n : ℕ) (hn : 4 ≤ n) : IsConnected (FPSTData.dynE n) := by
  refine isConnected_of_reach_zero (FPSTData.dynE_isSkew n) (by omega) fun i => ?_
  have hp := reach_path (B := FPSTData.dynE n) (by omega) (m := n - 2) (fun j hj hm => by
    simp only [FPSTData.dynE, FPSTData.adjE, true_and]; split_ifs <;> omega)
    (by omega)
  by_cases hi : i.val ≤ n - 2
  · simpa using hp i.val hi
  · have hiv : i.val = n - 1 := by omega
    have h4 := hp (n - 4) (by omega)
    refine h4.tail ?_
    show FPSTData.dynE n ⟨n - 4, _⟩ i ≠ 0
    simp only [FPSTData.dynE, FPSTData.adjE, hiv]; split_ifs <;> omega

lemma DynkinFamily.quiver_connected {X : DynkinFamily} {n : ℕ} (hX : X.Valid n) :
    IsConnected (X.quiver n) := by
  cases X
  · exact dynA_connected n hX
  · exact dynD_connected n hX
  · exact dynE_connected n (by rcases hX with h | h | h <;> omega)

end FiniteType

end QuiverMutation
