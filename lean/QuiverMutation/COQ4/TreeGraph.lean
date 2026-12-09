import QuiverMutation.COQ4.TreeDefs

/-!
# Trees as parent arrays

* `parGraph_isTree`: the graph of a parent array is a tree (Mathlib `SimpleGraph.IsTree`).
* `exists_parGraph_iso`: every tree on `Fin (k+1)` is isomorphic to the graph of a parent array
  (remove a leaf, induct, put the leaf last).
* `extIso`: extending an isomorphism by a leaf (used for both directions and for the enumeration).
* `iso_degree`, `leaf12_iso`: degrees, and the number of (leaf, degree-2 vertex) adjacent pairs, are
  isomorphism invariants.
-/

namespace QuiverMutation.COQ4

open SimpleGraph

variable {n : ℕ}

/-- `G - v`, as a graph on `Fin n` (along `v.succAbove`), is isomorphic to the induced subgraph. -/
def delIso (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    G.comap v.succAbove ≃g G.induce {v}ᶜ where
  toEquiv := (finSuccAboveEquiv v).trans (Equiv.subtypeEquivRight (fun x => by simp))
  map_rel_iff' := by
    intro a b
    simp [finSuccAboveEquiv_apply]

/-- The inclusion `G - v → G`. -/
def succAboveHom (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) : G.comap v.succAbove →g G :=
  ⟨v.succAbove, fun h => h⟩

lemma isTree_del {G : SimpleGraph (Fin (n + 1))} [DecidableRel G.Adj] (hG : G.IsTree)
    {v : Fin (n + 1)} (hdeg : G.degree v = 1) : (G.comap v.succAbove).IsTree :=
  ⟨(delIso G v).connected_iff.2 (hG.connected.induce_compl_singleton_of_degree_eq_one hdeg),
    hG.isAcyclic.comap (succAboveHom G v) (Fin.succAbove_right_injective)⟩

lemma succAbove_of_adj {G : SimpleGraph (Fin (n + 1))} {v u : Fin (n + 1)} (hu : G.Adj v u) :
    ∃ u', u = v.succAbove u' :=
  (Fin.eq_self_or_eq_succAbove v u).resolve_left (fun e => G.irrefl (e ▸ hu))

/-- Adding a leaf to a tree gives a tree. -/
lemma isTree_of_leaf {G : SimpleGraph (Fin (n + 1))} {v : Fin (n + 1)}
    (h' : (G.comap v.succAbove).IsTree) {u : Fin (n + 1)} (hu : G.Adj v u)
    (huniq : ∀ w, G.Adj v w → w = u) : G.IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · rw [connected_iff]
    refine ⟨fun x y => ?_, ⟨v⟩⟩
    suffices hx : ∀ x, G.Reachable x u from (hx x).trans (hx y).symm
    intro x
    rcases Fin.eq_self_or_eq_succAbove v x with rfl | ⟨x', rfl⟩
    · exact hu.reachable
    · obtain ⟨u', rfl⟩ := succAbove_of_adj hu
      exact (h'.connected.preconnected x' u').map (succAboveHom G v)
  · have h1 := h'.card_edgeFinset
    have h2 := (delIso G v).card_edgeFinset_eq
    have h3 := card_edgeFinset_induce_compl_singleton G v
    have h4 := card_edgeFinset_deleteIncidenceSet G v
    have hdeg : G.degree v = 1 := degree_eq_one_iff_existsUnique_adj.2 ⟨u, hu, huniq⟩
    have h5 : G.degree v ≤ G.edgeFinset.card := by
      rw [← card_incidenceFinset_eq_degree]; exact Finset.card_le_card (incidenceFinset_subset G v)
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [Fintype.card_fin] at h1
    omega

/-! ### Parent arrays -/

lemma paf_append_lt {par : List ℕ} {p k : ℕ} (hk : k ≤ par.length) (hk0 : 0 < k) :
    paf (par ++ [p]) k = paf par k := by
  unfold paf
  exact List.getD_append _ _ _ _ (by omega)

lemma paf_append_last (par : List ℕ) (p : ℕ) : paf (par ++ [p]) (par.length + 1) = p := by
  unfold paf
  rw [Nat.add_sub_cancel, List.getD_append_right _ _ _ _ le_rfl]
  simp

lemma parGraph_castSucc_adj {par : List ℕ} {p : ℕ} (hlen : par.length + 1 = n) (a b : Fin n) :
    (parGraph (n + 1) (par ++ [p])).Adj a.castSucc b.castSucc ↔ (parGraph n par).Adj a b := by
  simp only [parGraph, fromRel_adj, ne_eq, Fin.castSucc_inj, Fin.val_castSucc]
  have ha : (a : ℕ) ≤ par.length := by have := a.isLt; omega
  have hb : (b : ℕ) ≤ par.length := by have := b.isLt; omega
  constructor
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inl ⟨h.1, by rw [← paf_append_lt hb h.1]; exact h.2⟩⟩
    · exact ⟨h0, Or.inr ⟨h.1, by rw [← paf_append_lt ha h.1]; exact h.2⟩⟩
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inl ⟨h.1, by rw [paf_append_lt hb h.1]; exact h.2⟩⟩
    · exact ⟨h0, Or.inr ⟨h.1, by rw [paf_append_lt ha h.1]; exact h.2⟩⟩

lemma parGraph_last_adj {par : List ℕ} {p : ℕ} (hv : ValidPar n par) (hlen : par.length + 1 = n)
    (b : Fin n) : (parGraph (n + 1) (par ++ [p])).Adj (Fin.last n) b.castSucc ↔ (b : ℕ) = p := by
  simp only [parGraph, fromRel_adj, ne_eq, Fin.val_castSucc, Fin.val_last]
  have hb : (b : ℕ) ≤ par.length := by have := b.isLt; omega
  have hlast : paf (par ++ [p]) n = p := by rw [← hlen]; exact paf_append_last par p
  constructor
  · rintro ⟨-, h | h⟩
    · exfalso
      have := hv b b.isLt h.1
      rw [paf_append_lt hb h.1] at h
      have := b.isLt; omega
    · rw [hlast] at h; exact h.2.symm
  · intro h
    refine ⟨fun e => ?_, Or.inr ⟨by omega, by rw [hlast, h]⟩⟩
    have := congrArg Fin.val e; simp at this; omega

lemma comap_castSucc_parGraph {par : List ℕ} {p : ℕ} (hlen : par.length + 1 = n) :
    (parGraph (n + 1) (par ++ [p])).comap Fin.castSucc = parGraph n par := by
  ext a b
  rw [comap_adj, parGraph_castSucc_adj hlen]

lemma validPar_append {par : List ℕ} {p : ℕ} (hlen : par.length + 1 = n) (hv : ValidPar n par)
    (hp : p < n) : ValidPar (n + 1) (par ++ [p]) := by
  intro w hw h0
  by_cases hwn : w < n
  · rw [paf_append_lt (by omega) h0]; exact hv w hwn h0
  · obtain rfl : w = n := by omega
    rw [← hlen, paf_append_last]; omega

lemma validPar_dropLast {par : List ℕ} {p : ℕ} (hlen : par.length + 1 = n)
    (hv : ValidPar (n + 1) (par ++ [p])) : ValidPar n par ∧ p < n := by
  refine ⟨fun w hw h0 => ?_, ?_⟩
  · rw [← paf_append_lt (p := p) (by omega) h0]; exact hv w (by omega) h0
  · have := hv n (by omega) (by omega)
    rwa [← hlen, paf_append_last, hlen] at this

/-- **Extension of an isomorphism by a leaf.** -/
lemma extIso {G : SimpleGraph (Fin (n + 1))} {v : Fin (n + 1)} {par : List ℕ}
    (ψ : G.comap v.succAbove ≃g parGraph n par) (hv : ValidPar n par) (hlen : par.length + 1 = n)
    {u' : Fin n} (hu : ∀ b, G.Adj v (v.succAbove b) ↔ b = u') :
    Nonempty (G ≃g parGraph (n + 1) (par ++ [((ψ u' : Fin n) : ℕ)])) := by
  let f : Fin (n + 1) ≃ Fin (n + 1) :=
    (finSuccEquiv' v).trans ((Equiv.optionCongr ψ.toEquiv).trans (finSuccEquiv' (Fin.last n)).symm)
  have fv : f v = Fin.last n := by simp [f]
  have fs : ∀ a, f (v.succAbove a) = (ψ a).castSucc := fun a => by
    simp [f, Fin.succAbove_last]
  refine ⟨⟨f, ?_⟩⟩
  intro a b
  have key : ∀ b : Fin n, (parGraph (n + 1) (par ++ [((ψ u' : Fin n) : ℕ)])).Adj (Fin.last n)
      (ψ b).castSucc ↔ G.Adj v (v.succAbove b) := by
    intro b
    rw [parGraph_last_adj hv hlen, hu, ← Fin.ext_iff, ψ.injective.eq_iff]
  rcases Fin.eq_self_or_eq_succAbove v a with ha | ⟨a', ha⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove v b with hb | ⟨b', hb⟩ <;> rw [ha, hb]
  · simp only [fv, SimpleGraph.irrefl]
  · rw [fv, fs]; exact key b'
  · rw [fv, fs, adj_comm, key a', adj_comm]
  · rw [fs, fs, parGraph_castSucc_adj hlen, ψ.map_rel_iff, comap_adj]

/-- **The graph of a parent array is a tree.** -/
theorem parGraph_isTree : ∀ (k : ℕ) (par : List ℕ), par.length = k → ValidPar (k + 1) par →
    (parGraph (k + 1) par).IsTree
  | 0, par, hl, _ => by
    have hsub : ∀ a b : Fin (0 + 1), a = b := fun a b =>
      Fin.ext (by have := a.isLt; have := b.isLt; omega)
    refine ⟨(connected_iff _).2 ⟨fun a b => hsub a b ▸ Reachable.refl a, ⟨0⟩⟩, ?_⟩
    exact isAcyclic_bot.anti (fun a b h => absurd (hsub a b) (SimpleGraph.ne_of_adj _ h))
  | k + 1, par, hl, hv => by
    have hne : par ≠ [] := by intro h; rw [h] at hl; simp at hl
    have hdec := List.dropLast_append_getLast hne
    set par0 := par.dropLast
    set p := par.getLast hne
    have hl0 : par0.length + 1 = k + 1 := by simp [par0, hl]
    rw [← hdec] at hv ⊢
    obtain ⟨hv0, hp⟩ := validPar_dropLast hl0 hv
    have ih := parGraph_isTree k par0 (by omega) hv0
    refine isTree_of_leaf (v := Fin.last (k + 1)) (u := (⟨p, hp⟩ : Fin (k + 1)).castSucc) ?_ ?_ ?_
    · rw [Fin.succAbove_last, comap_castSucc_parGraph hl0]; exact ih
    · rw [parGraph_last_adj hv0 hl0]
    · intro w hw
      rcases Fin.eq_self_or_eq_succAbove (Fin.last (k + 1)) w with rfl | ⟨b, rfl⟩
      · exact absurd hw (SimpleGraph.irrefl _)
      · rw [Fin.succAbove_last] at hw ⊢
        rw [parGraph_last_adj hv0 hl0] at hw
        congr 1; exact Fin.ext hw

/-- **Every tree on `k+1` vertices is isomorphic to the graph of a parent array.** -/
theorem exists_parGraph_iso : ∀ (k : ℕ) (G : SimpleGraph (Fin (k + 1))), G.IsTree →
    ∃ par : List ℕ, par.length = k ∧ ValidPar (k + 1) par ∧ Nonempty (G ≃g parGraph (k + 1) par)
  | 0, G, _ => by
    refine ⟨[], rfl, fun w hw h0 => by omega, ⟨⟨Equiv.refl _, ?_⟩⟩⟩
    intro a b
    have : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    subst this
    simp only [Equiv.refl_apply, SimpleGraph.irrefl]
  | k + 1, G, hG => by
    classical
    obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
    obtain ⟨par0, hl0, hval0, ⟨ψ⟩⟩ := exists_parGraph_iso k _ (isTree_del hG hv)
    obtain ⟨u, hu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.1 hv
    obtain ⟨u', rfl⟩ := succAbove_of_adj hu
    have hu' : ∀ b, G.Adj v (v.succAbove b) ↔ b = u' := fun b =>
      ⟨fun h => Fin.succAbove_right_injective (huniq _ h), fun h => h ▸ hu⟩
    refine ⟨par0 ++ [((ψ u' : Fin (k + 1)) : ℕ)], by simp [hl0], ?_, extIso ψ hval0 (by omega) hu'⟩
    exact validPar_append (by omega) hval0 (ψ u').isLt

/-! ### Isomorphism invariants -/

lemma iso_degree {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (v : Fin n) : H.degree (φ v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have : H.neighborFinset (φ v) = (G.neighborFinset v).map φ.toEquiv.toEmbedding := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro h
      refine ⟨φ.symm w, ?_, by simp⟩
      rw [← φ.map_rel_iff]
      simpa using h
    · rintro ⟨a, ha, rfl⟩
      exact φ.map_rel_iff.2 ha
  rw [this, Finset.card_map]

/-- The number of ordered adjacent pairs `(leaf, vertex of degree 2)`. -/
def leaf12 (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    G.Adj p.1 p.2 ∧ G.degree p.1 = 1 ∧ G.degree p.2 = 2)).card

lemma leaf12_iso {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : leaf12 H = leaf12 G := by
  unfold leaf12
  set e := (φ.toEquiv.prodCongr φ.toEquiv).toEmbedding with he
  have hset : (Finset.univ.filter (fun p : Fin n × Fin n =>
      H.Adj p.1 p.2 ∧ H.degree p.1 = 1 ∧ H.degree p.2 = 2)) =
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        G.Adj p.1 p.2 ∧ G.degree p.1 = 1 ∧ G.degree p.2 = 2)).map e := by
    ext ⟨a, b⟩
    rw [Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨(φ.symm a, φ.symm b), ?_, ?_⟩
      · have h1 : H.Adj (φ (φ.symm a)) (φ (φ.symm b)) := by simpa using h.1
        have h2 : H.degree (φ (φ.symm a)) = 1 := by simpa using h.2.1
        have h3 : H.degree (φ (φ.symm b)) = 2 := by simpa using h.2.2
        rw [iso_degree φ] at h2 h3
        exact ⟨φ.map_rel_iff.1 h1, h2, h3⟩
      · simp [he]
    · rintro ⟨⟨x, y⟩, hxy, hexy⟩
      simp only [he, Equiv.toEmbedding_apply, Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq] at hexy
      obtain ⟨rfl, rfl⟩ := hexy
      refine ⟨φ.map_rel_iff.2 hxy.1, ?_, ?_⟩
      · show H.degree (φ x) = 1
        rw [iso_degree φ]; exact hxy.2.1
      · show H.degree (φ y) = 2
        rw [iso_degree φ]; exact hxy.2.2
  rw [hset, Finset.card_map]

end QuiverMutation.COQ4
