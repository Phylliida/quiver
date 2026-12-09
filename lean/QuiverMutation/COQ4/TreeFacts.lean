import QuiverMutation.COQ4.TreeEnum
import QuiverMutation.COQ4.MinorComp
import QuiverMutation.COQ3.Cosquare

/-!
# Tools for the examples of [FN, §10]

* `iso_of_perm`: an isomorphism `G ≅ parGraph n T` from a permutation (list) certificate.
* `alexPoly_tree`: `Δ` of any quiver with single arrows whose underlying graph is isomorphic to that
  of a reference quiver `Q ≅ parGraph n T`, for every linear ordering.
* `isTreeQuiver_of_iso`, `isForest_of_iso`.
* Order independence of Alexander lattices and of cosquare conjugacy classes for forest quivers.
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial SimpleGraph

variable {n : ℕ}

/-- An isomorphism certificate `σ : G ≅ parGraph n T`. -/
lemma iso_of_perm {G : SimpleGraph (Fin n)} {T σ : List ℕ} (hlen : σ.length = n)
    (hlt : ∀ x ∈ σ, x < n) (hnd : σ.Nodup)
    (hadj : ∀ i j : Fin n, G.Adj i j ↔ adjB T (σ.getD i 0) (σ.getD j 0) = true) :
    Nonempty (G ≃g parGraph n T) := by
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
  rw [parGraph_adj_iff, Equiv.ofBijective_apply, Equiv.ofBijective_apply, hadj a b]

/-- **`Δ` of a tree quiver** with underlying graph isomorphic to that of a reference quiver `Q`,
`Γ_Q ≅ parGraph n T`: for every linear ordering, `Δ = toPoly (treePoly n T)`. -/
theorem alexPoly_tree {B Q : Mat n} {T : List ℕ} (hB : IsSkew B) (h1 : ∀ a b, |B a b| ≤ 1)
    (hv : ValidPar n T) (hQ : Nonempty (ugraph Q ≃g parGraph n T))
    (hBQ : Nonempty (ugraph B ≃g ugraph Q)) (o : Equiv.Perm (Fin n)) :
    alexPoly (companionAt B o) = toPoly (treePoly n T) := by
  obtain ⟨φ⟩ := hQ
  obtain ⟨ψ⟩ := hBQ
  exact alexPoly_eq_treePoly hB h1 hv (ψ.trans φ) o

lemma isTreeQuiver_of_iso {Q : Mat (n + 1)} {T : List ℕ} (hQs : IsSkew Q) (h1 : ∀ a b, |Q a b| ≤ 1)
    (hT : T.length = n) (hv : ValidPar (n + 1) T) (hQ : Nonempty (ugraph Q ≃g parGraph (n + 1) T)) :
    IsTreeQuiver Q := by
  obtain ⟨φ⟩ := hQ
  exact ⟨hQs, h1, (Iso.isTree_iff φ).2 (parGraph_isTree n T hT hv)⟩

/-- A quiver whose underlying graph is isomorphic to a parent-array tree is a forest. -/
lemma isForest_of_iso {Q : Mat n} {T : List ℕ} (hQs : IsSkew Q) (hv : ValidPar n T)
    (hQ : Nonempty (ugraph Q ≃g parGraph n T)) : IsForest Q := by
  obtain ⟨φ⟩ := hQ
  set e : Equiv.Perm (Fin n) := φ.toEquiv
  set Q' : Mat n := Q.submatrix e.symm e.symm
  have hQ's : IsSkew Q' := fun i j => hQs _ _
  have hpo : ParOrd Q' (paf T) := by
    intro i j hij
    rw [← parGraph_adj_of_lt hv hij]
    have hadj : (parGraph n T).Adj i j ↔ (ugraph Q).Adj (e.symm i) (e.symm j) := by
      rw [← φ.map_rel_iff]
      show _ ↔ (parGraph n T).Adj (e (e.symm i)) (e (e.symm j))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hadj]
    simp only [ugraph, SimpleGraph.fromRel_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro h; exact ⟨ne_of_lt hij, Or.inl h⟩
    · rintro ⟨-, h | h⟩
      · exact h
      · rwa [hQs, neg_eq_zero] at h
  intro ℓ w hw
  refine isForest_of_parOrd hQ's hpo ℓ (e ∘ w) ⟨hw.three, e.injective.comp hw.inj, fun i => ?_⟩
  simp only [Function.comp_apply, Q', submatrix_apply, Equiv.symm_apply_apply]
  exact hw.adj i

/-- Alexander lattices of a forest quiver do not depend on the linear ordering. -/
lemma alexLattice_forest {B : Mat n} (hB : IsSkew B) (hF : IsForest B) (o : Equiv.Perm (Fin n))
    (k : ℕ) : alexLattice (companionAt B o) k = alexLattice (companion B) k := by
  rw [alexLattice_congr (forest_companion_congr hB hF 1 o).1, QuiverMutation.COQ2.companionAt_one]

lemma IntConj.trans' {X Y Z : Mat n} (h1 : IntConj X Y) (h2 : IntConj Y Z) : IntConj X Z := by
  obtain ⟨H1, rfl⟩ := h1
  obtain ⟨H2, rfl⟩ := h2
  refine ⟨H2 * H1, ?_⟩
  simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

/-- Cosquare conjugacy classes of a forest quiver do not depend on the linear ordering. -/
lemma cosquare_conj_forest {B : Mat n} (hB : IsSkew B) (hF : IsForest B) (o : Equiv.Perm (Fin n)) :
    IntConj (cosquare (companion B)) (cosquare (companionAt B o)) := by
  have := fn_lemma_4_8 (forest_companion_congr hB hF 1 o).1
  rwa [QuiverMutation.COQ2.companionAt_one] at this

/-- Coefficient list evaluation, for converting computed lists to polynomials. -/
lemma toPoly_eval_list (l : List ℤ) : toPoly l = ∑ k ∈ Finset.range l.length, C (l.getD k 0) * X ^ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [toPoly_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

end QuiverMutation.COQ4
