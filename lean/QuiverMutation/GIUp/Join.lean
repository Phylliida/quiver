import QuiverMutation.GIUp.GraphEnc
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graph isomorphism reduces to graph isomorphism with minimum degree at least 3

`plusG G` adds one vertex adjacent to all others. **`G ≅ H` iff `plusG G ≅ plusG H`** (`plus_iff`): an isomorphism
of the extended graphs maps the new vertex to a universal vertex; composing with the transposition of two universal
vertices (an automorphism, `swap_iso`) makes it fix the new vertex, and removing it gives `G ≅ H`
(`Equiv.removeNone`).

`join4 A` (adjacency matrices, `Mat (p + 4)`) adds four universal vertices. Then `G ≅ H` iff
`join4 G ≅ join4 H` (`join4_iff`), and every vertex of `join4 A` has degree `≥ 3` (`three_le_degree_join4`): it is
adjacent to the universal vertices other than itself.
-/

namespace QuiverMutation

namespace GIUp

open Matrix SimpleGraph

variable {α β : Type}

/-- One new vertex `none`, adjacent to all others. -/
def plusG (G : SimpleGraph α) : SimpleGraph (Option α) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
  symm := by
    intro x y h
    cases x <;> cases y <;> simp_all [G.adj_comm]
  loopless := ⟨by intro x h; cases x <;> simp_all⟩

instance (G : SimpleGraph α) [DecidableRel G.Adj] : DecidableRel (plusG G).Adj := by
  intro x y
  cases x <;> cases y <;> simp only [plusG] <;> infer_instance

@[simp] lemma plusG_none_none (G : SimpleGraph α) : ¬ (plusG G).Adj none none := fun h => h
@[simp] lemma plusG_none_some (G : SimpleGraph α) (a : α) : (plusG G).Adj none (some a) := trivial
@[simp] lemma plusG_some_none (G : SimpleGraph α) (a : α) : (plusG G).Adj (some a) none := trivial
@[simp] lemma plusG_some_some (G : SimpleGraph α) (a b : α) : (plusG G).Adj (some a) (some b) ↔ G.Adj a b :=
  Iff.rfl

/-- `u` is adjacent to every other vertex. -/
def IsUniv (G : SimpleGraph α) (u : α) : Prop := ∀ y, y ≠ u → G.Adj u y

lemma IsUniv.adj' {G : SimpleGraph α} {u : α} (h : IsUniv G u) {y : α} (hy : y ≠ u) : G.Adj y u :=
  (h y hy).symm

/-- **Transposing two universal vertices is an automorphism.** -/
lemma swap_adj {G : SimpleGraph α} [DecidableEq α] {u v : α} (hu : IsUniv G u) (hv : IsUniv G v) (a b : α) :
    G.Adj (Equiv.swap u v a) (Equiv.swap u v b) ↔ G.Adj a b := by
  by_cases huv : u = v
  · subst huv; simp
  have key : ∀ x y, x ≠ y → (x = u ∨ x = v) → G.Adj x y := by
    intro x y hxy hx
    rcases hx with rfl | rfl
    · exact hu y (Ne.symm hxy)
    · exact hv y (Ne.symm hxy)
  have hadj : ∀ x y, x ≠ y → (x = u ∨ x = v ∨ y = u ∨ y = v) → G.Adj x y := by
    intro x y hxy h
    rcases h with h | h | h | h
    · exact key x y hxy (Or.inl h)
    · exact key x y hxy (Or.inr h)
    · exact (key y x (Ne.symm hxy) (Or.inl h)).symm
    · exact (key y x (Ne.symm hxy) (Or.inr h)).symm
  have hne : ∀ x y, Equiv.swap u v x = Equiv.swap u v y ↔ x = y := fun x y => (Equiv.swap u v).injective.eq_iff
  by_cases hab : a = b
  · subst hab; simp
  have hab' : Equiv.swap u v a ≠ Equiv.swap u v b := fun h => hab ((hne a b).1 h)
  by_cases hs : a = u ∨ a = v ∨ b = u ∨ b = v
  · have h2 : Equiv.swap u v a = u ∨ Equiv.swap u v a = v ∨ Equiv.swap u v b = u ∨ Equiv.swap u v b = v := by
      rcases hs with rfl | rfl | rfl | rfl <;> simp
    exact iff_of_true (hadj _ _ hab' h2) (hadj _ _ hab hs)
  · push Not at hs
    rw [Equiv.swap_apply_of_ne_of_ne hs.1 hs.2.1, Equiv.swap_apply_of_ne_of_ne hs.2.2.1 hs.2.2.2]

/-- The transposition of two universal vertices, as an automorphism. -/
def swapIso (G : SimpleGraph α) [DecidableEq α] {u v : α} (hu : IsUniv G u) (hv : IsUniv G v) : G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' := swap_adj hu hv _ _

/-- Isomorphic graphs stay isomorphic after adding a universal vertex. -/
def plusIso {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) : plusG G ≃g plusG H where
  toEquiv := Equiv.optionCongr φ.toEquiv
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [φ.map_rel_iff]

/-- An isomorphism fixing the new vertex restricts. -/
def unplusIso {G : SimpleGraph α} {H : SimpleGraph β} (ψ : plusG G ≃g plusG H) (h : ψ none = none) : G ≃g H where
  toEquiv := Equiv.removeNone ψ.toEquiv
  map_rel_iff' := by
    intro a b
    have hs : ∀ x, some (Equiv.removeNone ψ.toEquiv x) = ψ (some x) := by
      intro x
      apply Equiv.removeNone_some
      cases hx : ψ (some x) with
      | none => exact absurd (ψ.injective (hx.trans h.symm)) (by simp)
      | some y => exact ⟨y, rfl⟩
    have := ψ.map_rel_iff (a := some a) (b := some b)
    rw [← hs, ← hs, plusG_some_some, plusG_some_some] at this
    exact this

/-- **Adding a universal vertex preserves and reflects isomorphism.** -/
theorem plus_iff [DecidableEq β] {G : SimpleGraph α} {H : SimpleGraph β} :
    Nonempty (G ≃g H) ↔ Nonempty (plusG G ≃g plusG H) := by
  constructor
  · rintro ⟨φ⟩; exact ⟨plusIso φ⟩
  · rintro ⟨ψ⟩
    cases hψ : ψ none with
    | none => exact ⟨unplusIso ψ hψ⟩
    | some w =>
      have hw : IsUniv (plusG H) (some w) := by
        intro y hy
        have hx : ψ.symm y ≠ none := by
          intro h0
          apply hy
          rw [← hψ, ← h0, RelIso.apply_symm_apply]
        have h1 : (plusG G).Adj none (ψ.symm y) := by
          cases hc : ψ.symm y with
          | none => exact absurd hc hx
          | some a => exact plusG_none_some G a
        have := ψ.map_rel_iff.2 h1
        rwa [hψ, RelIso.apply_symm_apply] at this
      have hn : IsUniv (plusG H) none := by
        intro y hy
        cases y with
        | none => exact absurd rfl hy
        | some b => exact plusG_none_some H b
      let ψ' := ψ.trans (swapIso (plusG H) hn hw)
      have h' : ψ' none = none := by
        show Equiv.swap none (some w) (ψ none) = none
        rw [hψ, Equiv.swap_apply_right]
      exact ⟨unplusIso ψ' h'⟩

/-! ### On adjacency matrices -/

variable {p : ℕ}

/-- **Add a universal vertex** (the last one) to the graph of `A`. -/
def joinU (A : Mat p) : Mat (p + 1) := adjMat (plusG (sgOf A)) finSuccEquivLast.symm

/-- **Add four universal vertices.** -/
def join4 (A : Mat p) : Mat (p + 1 + 1 + 1 + 1) := joinU (joinU (joinU (joinU A)))

lemma isAdjMat_joinU (A : Mat p) : IsAdjMat (joinU A) := isAdjMat_adjMat _ _

lemma isAdjMat_join4 (A : Mat p) : IsAdjMat (join4 A) := isAdjMat_joinU _

lemma joinU_iff (A A' : Mat p) :
    Nonempty (sgOf A ≃g sgOf A') ↔ Nonempty (sgOf (joinU A) ≃g sgOf (joinU A')) := by
  rw [plus_iff]
  unfold joinU
  rw [nonempty_iso_adjMat_iff]

/-- **Graph isomorphism is preserved and reflected by `join4`.** -/
theorem join4_iff (A A' : Mat p) :
    Nonempty (sgOf A ≃g sgOf A') ↔ Nonempty (sgOf (join4 A) ≃g sgOf (join4 A')) := by
  unfold join4
  rw [joinU_iff, joinU_iff, joinU_iff, joinU_iff]

lemma sgOf_joinU_adj (A : Mat p) (i j : Fin (p + 1)) :
    (sgOf (joinU A)).Adj i j ↔ (plusG (sgOf A)).Adj (finSuccEquivLast i) (finSuccEquivLast j) :=
  (sgOf_adjMat_iso (plusG (sgOf A)) finSuccEquivLast.symm).map_rel_iff.symm

lemma isUniv_last (A : Mat p) : IsUniv (sgOf (joinU A)) (Fin.last p) := by
  intro y hy
  rw [sgOf_joinU_adj, finSuccEquivLast_last]
  cases hc : finSuccEquivLast y with
  | none =>
    exfalso; apply hy
    have := finSuccEquivLast.injective (hc.trans finSuccEquivLast_last.symm)
    exact this
  | some b => exact plusG_none_some _ b

lemma isUniv_castSucc (A : Mat p) {x : Fin p} (hx : IsUniv (sgOf A) x) :
    IsUniv (sgOf (joinU A)) (Fin.castSucc x) := by
  intro y hy
  rw [sgOf_joinU_adj, finSuccEquivLast_castSucc]
  cases hc : finSuccEquivLast y with
  | none => exact plusG_some_none _ x
  | some b =>
    rw [plusG_some_some]
    apply hx b
    intro e
    apply hy
    apply finSuccEquivLast.injective
    rw [hc, e, finSuccEquivLast_castSucc]

/-- The four new vertices of `join4 A` are universal. -/
lemma isUniv_join4 (A : Mat p) :
    IsUniv (sgOf (join4 A)) (Fin.last _) ∧ IsUniv (sgOf (join4 A)) (Fin.castSucc (Fin.last _)) ∧
      IsUniv (sgOf (join4 A)) (Fin.castSucc (Fin.castSucc (Fin.last _))) ∧
      IsUniv (sgOf (join4 A)) (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last p)))) :=
  ⟨isUniv_last _, isUniv_castSucc _ (isUniv_last _), isUniv_castSucc _ (isUniv_castSucc _ (isUniv_last _)),
    isUniv_castSucc _ (isUniv_castSucc _ (isUniv_castSucc _ (isUniv_last _)))⟩

/-- **Minimum degree at least 3.** -/
theorem three_le_degree_join4 (A : Mat p) (x : Fin (p + 1 + 1 + 1 + 1)) : 3 ≤ (sgOf (join4 A)).degree x := by
  obtain ⟨h1, h2, h3, h4⟩ := isUniv_join4 A
  set u1 : Fin (p + 1 + 1 + 1 + 1) := Fin.last _
  set u2 : Fin (p + 1 + 1 + 1 + 1) := Fin.castSucc (Fin.last _)
  set u3 : Fin (p + 1 + 1 + 1 + 1) := Fin.castSucc (Fin.castSucc (Fin.last _))
  set u4 : Fin (p + 1 + 1 + 1 + 1) := Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last p)))
  have v1 : u1.val = p + 3 := by simp [u1]
  have v2 : u2.val = p + 2 := by simp [u2]
  have v3 : u3.val = p + 1 := by simp [u3]
  have v4 : u4.val = p := by simp [u4]
  have hsub : ({u1, u2, u3, u4} : Finset _).erase x ⊆ (sgOf (join4 A)).neighborFinset x := by
    intro y hy
    rw [Finset.mem_erase] at hy
    obtain ⟨hyx, hy⟩ := hy
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h1.adj' (Ne.symm hyx)
    · exact h2.adj' (Ne.symm hyx)
    · exact h3.adj' (Ne.symm hyx)
    · exact h4.adj' (Ne.symm hyx)
  have hcard : ({u1, u2, u3, u4} : Finset (Fin (p + 1 + 1 + 1 + 1))).card = 4 := by
    have n12 : u1 ≠ u2 := fun h => by have := congrArg Fin.val h; omega
    have n13 : u1 ≠ u3 := fun h => by have := congrArg Fin.val h; omega
    have n14 : u1 ≠ u4 := fun h => by have := congrArg Fin.val h; omega
    have n23 : u2 ≠ u3 := fun h => by have := congrArg Fin.val h; omega
    have n24 : u2 ≠ u4 := fun h => by have := congrArg Fin.val h; omega
    have n34 : u3 ≠ u4 := fun h => by have := congrArg Fin.val h; omega
    rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]), Finset.card_insert_of_notMem (by simp [n23, n24]),
      Finset.card_pair n34]
  have h3' : 3 ≤ (({u1, u2, u3, u4} : Finset _).erase x).card := by
    have := Finset.pred_card_le_card_erase (s := ({u1, u2, u3, u4} : Finset _)) (a := x)
    omega
  rw [← card_neighborFinset_eq_degree]
  exact h3'.trans (Finset.card_le_card hsub)

end GIUp

end QuiverMutation
