import QuiverMutation.ConnMut
import QuiverMutation.ReflClass
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The subdivision half of GI-hardness (survey §1.3)

`docs/mutation-equivalence/PAPER-DRAFT.md`, section "Lower bound (GI-hardness)".

* `abs_mutate_of_isSinkOrSource`, `reflEquiv_abs`: a reflection at a sink or a source only negates
  row and column `k`, so it preserves the entrywise absolute value `|B|` (the underlying weighted
  graph, ingredient 3 of the paper); hence reflection-equivalent quivers have relabelled `|B|`.
* `quiverOfGraph G e`: for a simple graph `G` on `Fin p` with an enumeration `e : Fin m ≃ G.edgeSet`
  of its edges, the quiver `Q_G` on `p + m` vertices (vertex nodes `0, …, p-1`, edge nodes
  `p, …, p+m-1`) with three arrows `v → e` whenever `v ∈ e`. It is skew (`quiverOfGraph_isSkew`),
  acyclic (`quiverOfGraph_isAcyclic`), and connected when `G` is (`quiverOfGraph_isConnected`).
* `reflEquiv_quiverOfGraph_iff`: for `G, H` with `m` edges and minimum degree `≥ 3`,
  `ReflEquiv Q_G Q_H ↔ G ≃g H`. The proof of (⇒): `|Q_G|` is (three times) the subdivision graph
  `S(G)`; in `S(G)` vertex nodes have degree `≥ 3` and edge nodes degree `2`, so the relabelling maps
  vertex nodes to vertex nodes and induces a graph isomorphism.

The `MutEquiv` version needs Caldero–Keller and is not proved here.
-/

namespace QuiverMutation.Inv

open Matrix

/-! ### Reflections preserve `|B|` -/

section Abs

variable {n : ℕ}

theorem abs_mutate_of_isSinkOrSource {B : Mat n} (hB : IsSkew B) {k : Fin n}
    (hk : IsSinkOrSource B k) (i j : Fin n) : |mutate k B i j| = |B i j| := by
  unfold mutate
  split_ifs with h
  · exact abs_neg _
  · have hi : i ≠ k := fun e => h (Or.inl e)
    have hik : B i k = -B k i := hB k i
    rcases hk with hk | hk
    · have h1 : pos (B i k) = 0 := max_eq_right (by rw [hik]; linarith [hk i])
      have h2 : pos (-B k j) = 0 := max_eq_right (by linarith [hk j])
      rw [h1, h2]; simp
    · have h1 : pos (B k j) = 0 := max_eq_right (hk j)
      have h2 : pos (-B i k) = 0 := max_eq_right (by rw [hik]; linarith [hk i])
      rw [h1, h2]; simp

theorem reflStep_abs {B B' : Mat n} (hB : IsSkew B) (h : ReflStep B B') :
    IsSkew B' ∧ ∀ i j, |B' i j| = |B i j| := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨mutate_isSkew hB, abs_mutate_of_isSinkOrSource hB hk⟩

theorem reflTransGen_abs {B B' : Mat n} (hB : IsSkew B)
    (h : Relation.ReflTransGen ReflStep B B') : IsSkew B' ∧ ∀ i j, |B' i j| = |B i j| := by
  induction h with
  | refl => exact ⟨hB, fun _ _ => rfl⟩
  | tail _ hstep ih =>
    obtain ⟨hs, ha⟩ := reflStep_abs ih.1 hstep
    exact ⟨hs, fun i j => (ha i j).trans (ih.2 i j)⟩

/-- **Reflections preserve the underlying weighted graph** (PAPER-DRAFT, ingredient 3). If
`ReflEquiv B B'` then `|B'|` is a relabelling of `|B|`. -/
theorem reflEquiv_abs {B B' : Mat n} (hB : IsSkew B) (h : ReflEquiv B B') :
    ∃ π : Equiv.Perm (Fin n), ∀ i j, |B' (π i) (π j)| = |B i j| := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, (reflTransGen_abs hB hπ).2⟩

end Abs

/-! ### The quiver `Q_G` -/

section Construction

variable {p m : ℕ} (G : SimpleGraph (Fin p)) (e : Fin m ≃ G.edgeSet)

/-- `Q_G` indexed by `Fin p ⊕ Fin m` (vertex nodes `inl v`, edge nodes `inr i`): three arrows
`v → e i` whenever `v ∈ e i`. -/
def subdivBlock : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℤ := fun x y =>
  match x, y with
  | Sum.inl v, Sum.inr i => if v ∈ (e i : Sym2 (Fin p)) then 3 else 0
  | Sum.inr i, Sum.inl v => if v ∈ (e i : Sym2 (Fin p)) then -3 else 0
  | Sum.inl _, Sum.inl _ => 0
  | Sum.inr _, Sum.inr _ => 0

/-- **The quiver `Q_G`** (PAPER-DRAFT, "Lower bound"): vertices `Fin (p + m)`, where `Fin.castAdd m v`
is the vertex `v` of `G` and `Fin.natAdd p i` is the edge `e i`; three arrows `v → e i` whenever
`v ∈ e i`, and no other arrows. -/
def quiverOfGraph : Mat (p + m) := reindex finSumFinEquiv finSumFinEquiv (subdivBlock G e)

variable {G e}

@[simp] lemma quiverOfGraph_apply (x y : Fin p ⊕ Fin m) :
    quiverOfGraph G e (finSumFinEquiv x) (finSumFinEquiv y) = subdivBlock G e x y := by
  simp [quiverOfGraph]

lemma subdivBlock_skew (x y : Fin p ⊕ Fin m) : subdivBlock G e y x = -subdivBlock G e x y := by
  rcases x with v | i <;> rcases y with w | j <;> simp only [subdivBlock] <;> (try split_ifs) <;> simp

lemma subdivBlock_inl_inr_ne_zero (v : Fin p) (i : Fin m) :
    subdivBlock G e (Sum.inl v) (Sum.inr i) ≠ 0 ↔ v ∈ (e i : Sym2 (Fin p)) := by
  simp only [subdivBlock]; split_ifs with h <;> simp [h]

lemma subdivBlock_ne_zero_iff (x y : Fin p ⊕ Fin m) : subdivBlock G e x y ≠ 0 ↔
    ∃ v i, ((x = Sum.inl v ∧ y = Sum.inr i) ∨ (x = Sum.inr i ∧ y = Sum.inl v)) ∧
      v ∈ (e i : Sym2 (Fin p)) := by
  rcases x with v | i <;> rcases y with w | j <;> simp only [subdivBlock]
  · simp
  · split_ifs with h
    · simp [h]
    · simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
      rintro a b (⟨⟨rfl⟩, ⟨rfl⟩⟩ | ⟨h1, _⟩) hab
      · exact h hab
      · cases h1
  · split_ifs with h
    · simp [h]
    · simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
      rintro a b (⟨h1, _⟩ | ⟨⟨rfl⟩, ⟨rfl⟩⟩) hab
      · cases h1
      · exact h hab
  · simp

theorem quiverOfGraph_isSkew : IsSkew (quiverOfGraph G e) := by
  intro a b
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
  rw [quiverOfGraph_apply, quiverOfGraph_apply, subdivBlock_skew]

/-- `Q_G` is upper labelled: every arrow goes from a vertex node to a larger edge node. -/
theorem quiverOfGraph_upperLabelled : UpperLabelled (quiverOfGraph G e) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
  rw [quiverOfGraph_apply]
  rcases x with v | i <;> rcases y with w | j <;> simp only [subdivBlock]
  · exact le_rfl
  · split_ifs <;> norm_num
  · exfalso
    rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def] at hab
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hab
    have := w.isLt
    omega
  · exact le_rfl

theorem quiverOfGraph_isAcyclic : IsAcyclic (quiverOfGraph G e) :=
  quiverOfGraph_upperLabelled.isAcyclic

/-- `Q_G` is connected when `G` is. -/
theorem quiverOfGraph_isConnected (hG : G.Connected) : IsConnected (quiverOfGraph G e) := by
  -- connectivity of the `Fin p ⊕ Fin m` version
  let R : Fin p ⊕ Fin m → Fin p ⊕ Fin m → Prop := fun x y => subdivBlock G e x y ≠ 0
  have hRsymm : Symmetric (Relation.ReflTransGen R) := by
    refine Relation.ReflTransGen.symmetric fun x y h => ?_
    simp only [R, ne_eq] at h ⊢
    rw [subdivBlock_skew, neg_eq_zero]; exact h
  have hvv : ∀ u v, Relation.ReflTransGen R (Sum.inl u) (Sum.inl v) := by
    intro u v
    have := (SimpleGraph.reachable_iff_reflTransGen u v).mp (hG.preconnected u v)
    refine Relation.ReflTransGen.lift' Sum.inl (fun a b hab => ?_) this
    set i := e.symm ⟨s(a, b), (SimpleGraph.mem_edgeSet G).mpr hab⟩
    have hi : (e i : Sym2 (Fin p)) = s(a, b) := by simp [i]
    have h1 : R (Sum.inl a) (Sum.inr i) := by
      simp only [R]; rw [subdivBlock_inl_inr_ne_zero, hi]; exact Sym2.mem_mk_left a b
    have h2 : R (Sum.inr i) (Sum.inl b) := by
      simp only [R, ne_eq]; rw [subdivBlock_skew, neg_eq_zero, ← ne_eq,
        subdivBlock_inl_inr_ne_zero, hi]
      exact Sym2.mem_mk_right a b
    exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)
  have v0 : Fin p := hG.nonempty.some
  have hto : ∀ x, Relation.ReflTransGen R x (Sum.inl v0) := by
    rintro (u | i)
    · exact hvv u v0
    · set u := (Quot.out (e i : Sym2 (Fin p))).1
      have hu : u ∈ (e i : Sym2 (Fin p)) := Sym2.out_fst_mem _
      have h1 : R (Sum.inr i) (Sum.inl u) := by
        simp only [R, ne_eq]; rw [subdivBlock_skew, neg_eq_zero, ← ne_eq,
          subdivBlock_inl_inr_ne_zero]
        exact hu
      exact Relation.ReflTransGen.head h1 (hvv u v0)
  have hall : ∀ x y, Relation.ReflTransGen R x y := fun x y => (hto x).trans (hRsymm (hto y))
  intro a b
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
  refine Relation.ReflTransGen.lift finSumFinEquiv (fun c d hcd => ?_) (hall x y)
  simp only [Adj, quiverOfGraph_apply]; exact hcd

end Construction

/-! ### Neighbour counts in the subdivision graph -/

section Counts

variable {p m : ℕ} {G : SimpleGraph (Fin p)} {e : Fin m ≃ G.edgeSet}

/-- Neighbours of `x` in the underlying graph of `Q_G` (the subdivision graph `S(G)`). -/
def nbrs (G : SimpleGraph (Fin p)) (e : Fin m ≃ G.edgeSet) (x : Fin p ⊕ Fin m) :
    Finset (Fin p ⊕ Fin m) :=
  Finset.univ.filter fun y => subdivBlock G e x y ≠ 0

/-- An edge node has at most two neighbours. -/
lemma card_nbrs_inr_le (i : Fin m) : (nbrs G e (Sum.inr i)).card ≤ 2 := by
  obtain ⟨u, w, huw⟩ : ∃ u w, (e i : Sym2 (Fin p)) = s(u, w) := by
    induction (e i : Sym2 (Fin p)) using Sym2.ind with
    | h u w => exact ⟨u, w, rfl⟩
  have hsub : nbrs G e (Sum.inr i) ⊆ {Sum.inl u, Sum.inl w} := by
    intro y hy
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases y with v | j
    · rw [ne_eq, subdivBlock_skew, neg_eq_zero, ← ne_eq, subdivBlock_inl_inr_ne_zero, huw,
        Sym2.mem_iff] at hy
      rcases hy with rfl | rfl <;> simp
    · simp [subdivBlock] at hy
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- A vertex node `v` has at least `deg v` neighbours. -/
lemma degree_le_card_nbrs_inl [DecidableRel G.Adj] (v : Fin p) :
    G.degree v ≤ (nbrs G e (Sum.inl v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : Fin p → Fin p ⊕ Fin m := fun w =>
    if h : G.Adj v w then Sum.inr (e.symm ⟨s(v, w), (SimpleGraph.mem_edgeSet G).mpr h⟩)
    else Sum.inl v
  refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w1 hw1 w2 hw2 h12 => ?_)
  · have hw' : G.Adj v w := by simpa using hw
    simp only [nbrs, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, f,
      dif_pos hw']
    rw [subdivBlock_inl_inr_ne_zero]
    simp
  · have h1 : G.Adj v w1 := by simpa using hw1
    have h2 : G.Adj v w2 := by simpa using hw2
    simp only [f, dif_pos h1, dif_pos h2, Sum.inr.injEq, EmbeddingLike.apply_eq_iff_eq,
      Subtype.mk.injEq] at h12
    exact Sym2.congr_right.mp h12

/-- Adjacency in `G` via edge nodes. -/
lemma adj_iff_exists_edge (u v : Fin p) (huv : u ≠ v) :
    G.Adj u v ↔ ∃ i, subdivBlock G e (Sum.inl u) (Sum.inr i) ≠ 0 ∧
      subdivBlock G e (Sum.inl v) (Sum.inr i) ≠ 0 := by
  simp only [subdivBlock_inl_inr_ne_zero]
  constructor
  · intro h
    refine ⟨e.symm ⟨s(u, v), (SimpleGraph.mem_edgeSet G).mpr h⟩, ?_, ?_⟩ <;> simp
  · rintro ⟨i, hu, hv⟩
    have := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
    have hmem := (e i).2
    rw [this] at hmem
    exact (SimpleGraph.mem_edgeSet G).mp hmem

end Counts

/-! ### The isomorphism theorem -/

section Iso

variable {p m : ℕ}

/-- The combinatorial core of (⇒): a relabelling of `Fin p ⊕ Fin m` that matches the supports of the
two subdivision matrices induces an isomorphism `G ≃g H`, provided `G` has minimum degree `≥ 3`. -/
theorem nonempty_iso_of_support {G H : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    {eG : Fin m ≃ G.edgeSet} {eH : Fin m ≃ H.edgeSet} (hG : ∀ v, 3 ≤ G.degree v)
    (τ : Equiv.Perm (Fin p ⊕ Fin m))
    (hτ : ∀ x y, subdivBlock H eH (τ x) (τ y) ≠ 0 ↔ subdivBlock G eG x y ≠ 0) :
    Nonempty (G ≃g H) := by
  -- neighbour counts are preserved
  have hcard : ∀ x, (nbrs H eH (τ x)).card = (nbrs G eG x).card := by
    intro x
    refine (Finset.card_bij (fun y _ => τ.symm y) (fun y hy => ?_) (fun y1 _ y2 _ h => ?_)
      (fun y hy => ⟨τ y, ?_, by simp⟩))
    · simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [← hτ, Equiv.apply_symm_apply]; exact hy
    · exact τ.symm.injective h
    · simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hτ]; exact hy
  -- vertex nodes go to vertex nodes
  have hvert : ∀ v, ∃ w, τ (Sum.inl v) = Sum.inl w := by
    intro v
    rcases h : τ (Sum.inl v) with w | j
    · exact ⟨w, rfl⟩
    · exfalso
      have h1 := hcard (Sum.inl v)
      rw [h] at h1
      have h2 := card_nbrs_inr_le (e := eH) j
      have h3 := degree_le_card_nbrs_inl (e := eG) v
      have h4 := hG v
      omega
  let φ : Fin p → Fin p := fun v => (τ (Sum.inl v)).elim id (fun _ => v)
  have hφ : ∀ v, τ (Sum.inl v) = Sum.inl (φ v) := by
    intro v
    obtain ⟨w, hw⟩ := hvert v
    simp only [φ, hw, Sum.elim_inl, id]
  have hinj : Function.Injective φ := by
    intro a b hab
    have : τ (Sum.inl a) = τ (Sum.inl b) := by rw [hφ, hφ, hab]
    simpa using this
  have hsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp hinj
  -- edge nodes come from edge nodes
  have hedge : ∀ j, ∃ i, τ (Sum.inr i) = Sum.inr j := by
    intro j
    obtain ⟨y, hy⟩ := τ.surjective (Sum.inr j)
    rcases y with v | i
    · rw [hφ] at hy; cases hy
    · exact ⟨i, hy⟩
  let φe : Fin p ≃ Fin p := Equiv.ofBijective φ ⟨hinj, hsurj⟩
  refine ⟨⟨φe, fun {u v} => ?_⟩⟩
  show H.Adj (φ u) (φ v) ↔ G.Adj u v
  constructor
  · intro h
    have huv : u ≠ v := by rintro rfl; exact H.irrefl h
    rw [adj_iff_exists_edge (e := eH) _ _ (hinj.ne huv)] at h
    obtain ⟨j, hu, hv⟩ := h
    obtain ⟨i, hi⟩ := hedge j
    rw [adj_iff_exists_edge (e := eG) _ _ huv]
    refine ⟨i, ?_, ?_⟩
    · rw [← hτ, hφ, hi]; exact hu
    · rw [← hτ, hφ, hi]; exact hv
  · intro h
    have huv : u ≠ v := G.ne_of_adj h
    rw [adj_iff_exists_edge (e := eG) _ _ huv] at h
    obtain ⟨i, hu, hv⟩ := h
    rw [adj_iff_exists_edge (e := eH) _ _ (hinj.ne huv)]
    rcases hi : τ (Sum.inr i) with w | j
    · obtain ⟨u', hu'⟩ := hsurj w
      have : τ (Sum.inr i) = τ (Sum.inl u') := by rw [hi, hφ, hu']
      cases τ.injective this
    · refine ⟨j, ?_, ?_⟩
      · rw [← hφ, ← hi, hτ]; exact hu
      · rw [← hφ, ← hi, hτ]; exact hv

/-- A graph isomorphism induces a relabelling of the subdivision matrices. -/
theorem subdivBlock_relabel_of_iso {G H : SimpleGraph (Fin p)} (eG : Fin m ≃ G.edgeSet)
    (eH : Fin m ≃ H.edgeSet) (φ : G ≃g H) :
    ∃ τ : Equiv.Perm (Fin p ⊕ Fin m), ∀ x y, subdivBlock H eH (τ x) (τ y) = subdivBlock G eG x y := by
  let ψ : Fin m ≃ Fin m := (eG.trans φ.mapEdgeSet).trans eH.symm
  have hψ : ∀ i, (eH (ψ i) : Sym2 (Fin p)) = Sym2.map φ (eG i) := by
    intro i; simp [ψ]
  have hmem : ∀ v i, φ.toEquiv v ∈ (eH (ψ i) : Sym2 (Fin p)) ↔ v ∈ (eG i : Sym2 (Fin p)) := by
    intro v i
    show φ v ∈ _ ↔ _
    rw [hψ, Sym2.mem_map]
    constructor
    · rintro ⟨a, ha, hav⟩
      rw [φ.injective hav] at ha; exact ha
    · intro hv; exact ⟨v, hv, rfl⟩
  refine ⟨Equiv.sumCongr φ.toEquiv ψ, ?_⟩
  rintro (v | i) (w | j) <;> simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    subdivBlock]
  · simp only [hmem]
  · simp only [hmem]

/-- **The subdivision half of GI-hardness** (PAPER-DRAFT, "Lower bound"; the (⇒) direction there is
stated for `MutEquiv` and uses Caldero–Keller, this is the reflection version without it). For simple
graphs `G, H` on `Fin p`, both with `m` edges (enumerated by `eG`, `eH`) and minimum degree `≥ 3`,
the quivers `Q_G` and `Q_H` are reflection equivalent iff `G ≃ H`. -/
theorem reflEquiv_quiverOfGraph_iff {G H : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (eG : Fin m ≃ G.edgeSet) (eH : Fin m ≃ H.edgeSet)
    (hG : ∀ v, 3 ≤ G.degree v) (_hH : ∀ v, 3 ≤ H.degree v) :
    ReflEquiv (quiverOfGraph G eG) (quiverOfGraph H eH) ↔ Nonempty (G ≃g H) := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := reflEquiv_abs quiverOfGraph_isSkew h
    let τ : Equiv.Perm (Fin p ⊕ Fin m) := (finSumFinEquiv.trans π).trans finSumFinEquiv.symm
    refine nonempty_iso_of_support (eG := eG) (eH := eH) hG τ fun x y => ?_
    have := hπ (finSumFinEquiv x) (finSumFinEquiv y)
    have e1 : ∀ z, π (finSumFinEquiv z) = finSumFinEquiv (τ z) := by
      intro z; simp [τ]
    rw [e1, e1, quiverOfGraph_apply, quiverOfGraph_apply] at this
    rw [ne_eq, ne_eq, ← abs_eq_zero, this, abs_eq_zero]
  · rintro ⟨φ⟩
    obtain ⟨τ, hτ⟩ := subdivBlock_relabel_of_iso eG eH φ
    refine ⟨(finSumFinEquiv.symm.trans τ).trans finSumFinEquiv, ?_⟩
    have : relabel ((finSumFinEquiv.symm.trans τ).trans finSumFinEquiv) (quiverOfGraph H eH) =
        quiverOfGraph G eG := by
      ext a b
      obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective a
      obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective b
      simp only [relabel_apply, Equiv.trans_apply, Equiv.symm_apply_apply, quiverOfGraph_apply]
      exact hτ x y
    rw [this]

end Iso

end QuiverMutation.Inv
