import QuiverMutation.DyadicDecide.Basic
import QuiverMutation.ConnMut

/-!
# Paper §8.1: components

"If a quiver is the disjoint union of two quivers, mutations at vertices of one part do not affect the
other, and the union is acyclic exactly when both parts are. Mutation never connects or disconnects
vertices: an arrow `i → j` either survives mutation at `k`, or is cancelled by the path through `k`, and
then `i` and `j` are joined through `k` afterwards. So a quiver is mutation-acyclic if and only if each
connected component is, and we may treat the components separately."

A part is a vertex set `C` with no arrows between `C` and its complement (`Comp.Closed B C`); its quiver is
the submatrix `Comp.subM B C` (vertices of `C` in increasing order).
* `text_8_1_local`: mutations at vertices outside `C` do not affect the part on `C`; those inside act on it.
* `text_8_1_acyclic`: the union is acyclic iff both parts are.
* `text_8_1_reach`: mutation never connects or disconnects vertices (the reachability relation of the
  underlying graph is unchanged).
* `text_8_1`: the quiver is mutation-acyclic iff both parts are; the component `Comp.closure B r` of a vertex
  is such a part, and its quiver is connected.
* `text_8_1_components`: a quiver is mutation-acyclic iff each connected component is (iff the quiver on every
  vertex set without arrows leaving it, on which it is connected, is mutation-acyclic). The recursion over components is `Dyadic.decideCompD`
  (correct by `Dyadic.decideCompD_iff`), used for Theorem 1.1 in `Paper/Main/Thm82.lean`.
-/

namespace QuiverMutation.Paper

open Comp

variable {n : ℕ}

/-- **§8.1**: mutations at vertices of one part do not affect the other part: for a part `C`, the
quiver on `C` after the mutations `ks` is obtained from the quiver on `C` by the mutations of `ks` that
lie in `C`. -/
theorem text_8_1_local {B : Mat n} {C : Finset (Fin n)} (h : Closed B C) (ks : List (Fin n)) :
    subM (mutateSeq ks B) C = mutateSeq (Comp.projL C ks) (subM B C) :=
  subM_mutateSeq h ks

/-- **§8.1**: the disjoint union of two quivers is acyclic exactly when both parts are. -/
theorem text_8_1_acyclic {B : Mat n} (hB : IsSkew B) {C : Finset (Fin n)} (h : Closed B C) :
    IsAcyclic B ↔ IsAcyclic (subM B C) ∧ IsAcyclic (subM B Cᶜ) :=
  ⟨fun hac => ⟨isAcyclic_subM hB hac C, isAcyclic_subM hB hac Cᶜ⟩,
    fun ⟨h1, h2⟩ => isAcyclic_of_blocks hB h h1 h2⟩

/-- **§8.1**: mutation never connects or disconnects vertices: `i` and `j` are joined by a path in the
underlying graph of `μ_k(B)` iff they are joined in `B`. -/
theorem text_8_1_reach (B : Mat n) (k i j : Fin n) :
    Relation.ReflTransGen (Adj (mutate k B)) i j ↔ Relation.ReflTransGen (Adj B) i j := by
  have key : ∀ M : Mat n, Relation.ReflTransGen (Adj M) i j → Relation.ReflTransGen (Adj (mutate k M)) i j :=
    fun M h => by
      induction h with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.trans (adj_path_mutate M k hadj)
  exact ⟨fun h => by simpa using key (mutate k B) h, key B⟩

/-- **§8.1**: a quiver is mutation-acyclic iff both parts of a splitting are; the connected component
`Comp.closure B r` of a vertex `r` is a part, its quiver is connected, and it contains `r`. -/
theorem text_8_1 {B : Mat n} (hB : IsSkew B) :
    (∀ C : Finset (Fin n), Closed B C →
      (MutationAcyclic B ↔ MutationAcyclic (subM B C) ∧ MutationAcyclic (subM B Cᶜ))) ∧
    ∀ r : Fin n, r ∈ closure B r ∧ Closed B (closure B r) ∧ IsConnected (subM B (closure B r)) :=
  ⟨fun _ h => mutationAcyclic_iff_split hB h,
    fun r => ⟨mem_closure_self B r, closed_closure hB r, isConnected_subM_closure hB r⟩⟩

/-! ### Each connected component -/

/-- Mutation-acyclicity is invariant under relabelling. -/
lemma mutationAcyclic_relabel' {B : Mat n} (h : MutationAcyclic B) (σ : Equiv.Perm (Fin n)) :
    MutationAcyclic (relabel σ B) := by
  obtain ⟨ks, hks⟩ := h
  refine ⟨ks.map σ.symm, ?_⟩
  rw [← relabel_mutateSeq, List.map_map, Equiv.self_comp_symm, List.map_id, isAcyclic_relabel_iff]
  exact hks

/-- Transport along a bijection of index types `Fin a ≃ Fin b` (then `a = b`). -/
lemma transport_reindex {a b : ℕ} (e : Fin a ≃ Fin b) {M : Mat a} {N : Mat b}
    (h : ∀ i j, M i j = N (e i) (e j)) :
    (MutationAcyclic N → MutationAcyclic M) ∧ (IsConnected M → IsConnected N) ∧ (IsSkew N → IsSkew M) := by
  have hab : a = b := by simpa using Fintype.card_congr e
  subst hab
  have hM : M = relabel e N := by ext i j; exact h i j
  subst hM
  refine ⟨fun hN => mutationAcyclic_relabel' hN e, fun hc => ?_, fun hN i j => hN _ _⟩
  have := isConnected_relabel hc e.symm
  rw [relabel_relabel] at this
  have e1 : relabel (e.symm.trans e) N = N := by ext i j; simp
  rwa [e1] at this

/-- The image of a vertex set of the part on `C` in the whole quiver. -/
def liftSet (C : Finset (Fin n)) (D' : Finset (Fin (vlist C).length)) : Finset (Fin n) :=
  D'.map ⟨emb C, emb_injective C⟩

lemma range_emb (C : Finset (Fin n)) : Set.range (emb C) = (C : Set (Fin n)) := by
  ext x; constructor
  · rintro ⟨a, rfl⟩; exact emb_mem C a
  · intro hx; exact exists_emb hx

/-- **The part on `D'` of the part on `C` is the part on the image of `D'`**, up to the bijection of the
sorted vertex lists. -/
lemma subM_subM (B : Mat n) (C : Finset (Fin n)) (D' : Finset (Fin (vlist C).length)) :
    ∃ e : Fin (vlist D').length ≃ Fin (vlist (liftSet C D')).length,
      ∀ i j, subM (subM B C) D' i j = subM B (liftSet C D') (e i) (e j) := by
  have hinj : Function.Injective (emb C ∘ emb D') := (emb_injective C).comp (emb_injective D')
  have hrange : Set.range (emb C ∘ emb D') = Set.range (emb (liftSet C D')) := by
    rw [range_emb, Set.range_comp, range_emb]
    ext x; simp [liftSet]
  set e : Fin (vlist D').length ≃ Fin (vlist (liftSet C D')).length :=
    (Equiv.ofInjective _ hinj).trans ((Equiv.setCongr hrange).trans
      (Equiv.ofInjective _ (emb_injective (liftSet C D'))).symm)
  have he : ∀ i, emb (liftSet C D') (e i) = emb C (emb D' i) := fun i => by
    simp only [e, Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm (emb_injective (liftSet C D'))]
    rfl
  exact ⟨e, fun i j => by simp only [subM, he]⟩

lemma closed_liftSet {B : Mat n} {C : Finset (Fin n)} (hC : Closed B C) {D' : Finset (Fin (vlist C).length)}
    (hD : Closed (subM B C) D') : Closed B (liftSet C D') := by
  intro x y hxy
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · obtain ⟨x', rfl⟩ := exists_emb hx
      obtain ⟨y', rfl⟩ := exists_emb hy
      have : (x' ∈ D' ↔ y' ∉ D') := by
        simpa [liftSet, (emb_injective C).eq_iff] using hxy
      exact hD x' y' this
    · exact hC x y (by tauto)
  · have hxD : x ∉ liftSet C D' := fun h => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 h; exact hx (emb_mem C a)
    have hyD : y ∈ liftSet C D' := by tauto
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hyD
    exact hC _ _ ⟨fun h => absurd h hx, fun h => absurd (emb_mem C b) h⟩

/-- **§8.1: a quiver is mutation-acyclic iff each connected component is**: iff the quiver on every vertex
set `D` with no arrows leaving it (`Closed B D`) on which it is connected is mutation-acyclic. -/
theorem text_8_1_components {B : Mat n} (hB : IsSkew B) :
    MutationAcyclic B ↔ ∀ D : Finset (Fin n), Closed B D → IsConnected (subM B D) →
      MutationAcyclic (subM B D) := by
  refine ⟨fun h D hD _ => mutationAcyclic_subM hB hD h, ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hall
  cases n with
  | zero => exact ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    set C := closure B 0
    rw [mutationAcyclic_iff_split hB (closed_closure hB 0)]
    refine ⟨hall C (closed_closure hB 0) (isConnected_subM_closure hB 0), ?_⟩
    refine ih _ (length_compl_lt B) (subM_skew hB _) fun D' hD' hconn => ?_
    obtain ⟨e, he⟩ := subM_subM B Cᶜ D'
    have hcl := closed_liftSet (closed_compl (closed_closure hB 0)) hD'
    obtain ⟨hma, hc, -⟩ := transport_reindex e he
    exact hma (hall _ hcl (hc hconn))

/-- A vertex set without arrows leaving it, on which the quiver is connected, is the component of each of
its vertices. -/
lemma closure_eq_of_connected {B : Mat n} {D : Finset (Fin n)} (hD : Closed B D) (hc : IsConnected (subM B D))
    {r : Fin n} (hr : r ∈ D) : closure B r = D := by
  apply Finset.Subset.antisymm
  · have : ∀ k, (stepS B)^[k] {r} ⊆ D := by
      intro k
      induction k with
      | zero => simpa using hr
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro y hy
        rcases Finset.mem_union.1 hy with hy | hy
        · exact ih hy
        · obtain ⟨-, x, hx, hxy⟩ := Finset.mem_filter.1 hy
          by_contra hyD
          exact hxy (hD x y ⟨fun _ => hyD, fun _ => ih hx⟩)
    exact this n
  · intro d hd
    obtain ⟨a, rfl⟩ := exists_emb hr
    obtain ⟨b, rfl⟩ := exists_emb hd
    have h := hc a b
    clear hd
    induction h with
    | refl => exact mem_closure_self B _
    | tail _ hxy ih => exact closure_adj ih hxy

/-- **§8.1, with the components `Comp.closure B r`**: a quiver is mutation-acyclic iff the component of every
vertex is. -/
theorem text_8_1_components' {B : Mat n} (hB : IsSkew B) :
    MutationAcyclic B ↔ ∀ r : Fin n, MutationAcyclic (subM B (closure B r)) := by
  refine ⟨fun h r => mutationAcyclic_subM hB (closed_closure hB r) h, fun h => ?_⟩
  refine (text_8_1_components hB).2 fun D hD hc => ?_
  rcases D.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact ⟨[], 1, fun i => absurd i.isLt (by simp [vlist])⟩
  · rw [← closure_eq_of_connected hD hc hr]; exact h r

end QuiverMutation.Paper
