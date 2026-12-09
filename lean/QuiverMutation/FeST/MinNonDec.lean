import QuiverMutation.FeST.Twin
import QuiverMutation.FeST.Enum.Frame

/-!
# Minimal non-decomposable quivers: basic facts (SURF4)

* `Decomposable.union`: a quiver whose vertex set splits into two parts with no arrows between them is
  block-decomposable if both parts are (fibre systems side by side) — the "disjoint union" clause of
  [FeST, Def 4.1].
* `MinNonDec S` ([FeST, Def 5.1]): `S` is non-decomposable and every `S ∖ u` is decomposable.
* `exists_minNonDec`: every non-decomposable quiver contains a minimal non-decomposable full subquiver.
* `MinNonDec.connected`: minimal non-decomposable quivers are connected ([FeST, after Def 5.1]).
-/

namespace QuiverMutation.FeST

open QuiverMutation

variable {V : Type} [DecidableEq V]

/-- Push a fibre system forward along an embedding. -/
noncomputable def FibSys.map {W : Type} [DecidableEq W] (S : FibSys W) (e : W ↪ V) : FibSys V where
  J := S.J
  F := fun j i => (S.F j i).map e
  card_le := fun j i => by rw [Finset.card_map]; exact S.card_le j i
  disj := by
    intro j i i' h
    rw [Finset.disjoint_map]; exact S.disj j i i' h
  single := by
    intro j j' i i' v hjj h1 h2
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨w', hw', he⟩ := Finset.mem_map.1 h2
    have : w' = w := e.injective he
    subst this
    rw [Finset.card_map]; exact S.single j j' i i' w' hjj hw hw'
  three := by
    intro j1 j2 j3 i1 i2 i3 v h12 h13 h23 m1 m2 m3
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 m1
    obtain ⟨w2, hw2, he2⟩ := Finset.mem_map.1 m2
    obtain ⟨w3, hw3, he3⟩ := Finset.mem_map.1 m3
    rw [e.injective he2] at hw2; rw [e.injective he3] at hw3
    exact S.three j1 j2 j3 i1 i2 i3 w h12 h13 h23 hw hw2 hw3

/-- Two fibre systems on complementary parts, side by side. -/
noncomputable def FibSys.sum (p : V → Prop) [DecidablePred p] (S₁ : FibSys {v // p v})
    (S₂ : FibSys {v // ¬ p v}) : FibSys V where
  J := S₁.J ⊕ S₂.J
  F := fun j i => match j with
    | .inl j => (S₁.F j i).map ⟨Subtype.val, Subtype.val_injective⟩
    | .inr j => (S₂.F j i).map ⟨Subtype.val, Subtype.val_injective⟩
  card_le := fun j i => by cases j <;> simp only [Finset.card_map] <;> apply FibSys.card_le
  disj := by
    intro j i i' h
    cases j <;> (rw [Finset.disjoint_map]; apply FibSys.disj; exact h)
  single := by
    intro j j' i i' v hjj h1 h2
    cases j with
    | inl j => cases j' with
      | inl j' =>
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 h1
        obtain ⟨w', hw', he⟩ := Finset.mem_map.1 h2
        have : w' = w := Subtype.ext he
        subst this
        rw [Finset.card_map]; exact S₁.single j j' i i' w' (fun h => hjj (congrArg _ h)) hw hw'
      | inr j' =>
        obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 h1
        obtain ⟨w', -, he⟩ := Finset.mem_map.1 h2
        have he' : (w' : V) = w := he
        exact absurd (he' ▸ w.2) w'.2
    | inr j => cases j' with
      | inl j' =>
        obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 h1
        obtain ⟨w', -, he⟩ := Finset.mem_map.1 h2
        have he' : (w' : V) = w := he
        exact absurd (he' ▸ w'.2) w.2
      | inr j' =>
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 h1
        obtain ⟨w', hw', he⟩ := Finset.mem_map.1 h2
        have : w' = w := Subtype.ext he
        subst this
        rw [Finset.card_map]; exact S₂.single j j' i i' w' (fun h => hjj (congrArg _ h)) hw hw'
  three := by
    intro j1 j2 j3 i1 i2 i3 v h12 h13 h23 m1 m2 m3
    by_cases hv : p v
    · have side : ∀ (j : S₁.J ⊕ S₂.J) (i : Fin 3), v ∈ (match j with
          | .inl j => (S₁.F j i).map ⟨Subtype.val, Subtype.val_injective⟩
          | .inr j => (S₂.F j i).map ⟨Subtype.val, Subtype.val_injective⟩) →
          ∃ j₀, j = .inl j₀ ∧ (⟨v, hv⟩ : {v // p v}) ∈ S₁.F j₀ i := by
        intro j i hm
        cases j with
        | inl j₀ =>
          obtain ⟨w, hw, he⟩ := Finset.mem_map.1 hm
          refine ⟨j₀, rfl, ?_⟩
          have : w = ⟨v, hv⟩ := Subtype.ext he
          rwa [← this]
        | inr j₀ =>
          obtain ⟨w, -, he⟩ := Finset.mem_map.1 hm
          have he' : (w : V) = v := he
          exact absurd (he' ▸ hv) w.2
      obtain ⟨a, rfl, ha⟩ := side j1 i1 m1
      obtain ⟨b, rfl, hb⟩ := side j2 i2 m2
      obtain ⟨c, rfl, hc⟩ := side j3 i3 m3
      exact S₁.three a b c i1 i2 i3 _ (fun h => h12 (congrArg _ h)) (fun h => h13 (congrArg _ h))
        (fun h => h23 (congrArg _ h)) ha hb hc
    · have side : ∀ (j : S₁.J ⊕ S₂.J) (i : Fin 3), v ∈ (match j with
          | .inl j => (S₁.F j i).map ⟨Subtype.val, Subtype.val_injective⟩
          | .inr j => (S₂.F j i).map ⟨Subtype.val, Subtype.val_injective⟩) →
          ∃ j₀, j = .inr j₀ ∧ (⟨v, hv⟩ : {v // ¬ p v}) ∈ S₂.F j₀ i := by
        intro j i hm
        cases j with
        | inr j₀ =>
          obtain ⟨w, hw, he⟩ := Finset.mem_map.1 hm
          refine ⟨j₀, rfl, ?_⟩
          have : w = ⟨v, hv⟩ := Subtype.ext he
          rwa [← this]
        | inl j₀ =>
          obtain ⟨w, -, he⟩ := Finset.mem_map.1 hm
          have he' : (w : V) = v := he
          exact absurd (he' ▸ w.2) hv
      obtain ⟨a, rfl, ha⟩ := side j1 i1 m1
      obtain ⟨b, rfl, hb⟩ := side j2 i2 m2
      obtain ⟨c, rfl, hc⟩ := side j3 i3 m3
      exact S₂.three a b c i1 i2 i3 _ (fun h => h12 (congrArg _ h)) (fun h => h13 (congrArg _ h))
        (fun h => h23 (congrArg _ h)) ha hb hc

lemma ind01_map_val {p : V → Prop} {s : Finset {v // p v}} {v : V} (hv : ¬ p v) :
    ind01 (v ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩) = 0 := by
  unfold ind01
  rw [if_neg]
  intro h
  obtain ⟨w, -, he⟩ := Finset.mem_map.1 h
  exact hv (he ▸ w.2)

lemma ind01_map_val' {p : V → Prop} {s : Finset {v // p v}} {v : V} (hv : p v) :
    ind01 (v ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩) = ind01 ((⟨v, hv⟩ : {v // p v}) ∈ s) := by
  unfold ind01
  congr 1
  apply propext
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := Finset.mem_map.1 h
    have : w = ⟨v, hv⟩ := Subtype.ext he
    rwa [← this]
  · intro h; exact Finset.mem_map.2 ⟨_, h, rfl⟩

/-- **Disjoint unions of decomposable quivers are decomposable.** -/
theorem Decomposable.union [Fintype V] {B : Matrix V V ℤ} (p : V → Prop) [DecidablePred p]
    (hpq : ∀ v w, p v → ¬ p w → B v w = 0) (hqp : ∀ v w, ¬ p v → p w → B v w = 0)
    (h₁ : Decomposable (B.submatrix (Subtype.val : {v // p v} → V) Subtype.val))
    (h₂ : Decomposable (B.submatrix (Subtype.val : {v // ¬ p v} → V) Subtype.val)) : Decomposable B := by
  obtain ⟨S₁, hS₁⟩ := h₁.exists_fibSys
  obtain ⟨S₂, hS₂⟩ := h₂.exists_fibSys
  have hm : (FibSys.sum p S₁ S₂).mat = B := by
    funext v w
    have key : (FibSys.sum p S₁ S₂).mat v w =
        (∑ j : S₁.J, ∑ i : Fin 3, (ind01 (v ∈ (S₁.F j i).map ⟨Subtype.val, Subtype.val_injective⟩) * ind01 (w ∈ (S₁.F j (i + 1)).map ⟨Subtype.val, Subtype.val_injective⟩) -
          ind01 (w ∈ (S₁.F j i).map ⟨Subtype.val, Subtype.val_injective⟩) * ind01 (v ∈ (S₁.F j (i + 1)).map ⟨Subtype.val, Subtype.val_injective⟩))) +
        (∑ j : S₂.J, ∑ i : Fin 3, (ind01 (v ∈ (S₂.F j i).map ⟨Subtype.val, Subtype.val_injective⟩) * ind01 (w ∈ (S₂.F j (i + 1)).map ⟨Subtype.val, Subtype.val_injective⟩) -
          ind01 (w ∈ (S₂.F j i).map ⟨Subtype.val, Subtype.val_injective⟩) * ind01 (v ∈ (S₂.F j (i + 1)).map ⟨Subtype.val, Subtype.val_injective⟩))) :=
      Fintype.sum_sum_type (fun j : S₁.J ⊕ S₂.J => ∑ i : Fin 3,
        (ind01 (v ∈ (FibSys.sum p S₁ S₂).F j i) * ind01 (w ∈ (FibSys.sum p S₁ S₂).F j (i + 1)) -
          ind01 (w ∈ (FibSys.sum p S₁ S₂).F j i) * ind01 (v ∈ (FibSys.sum p S₁ S₂).F j (i + 1))))
    rw [key]
    by_cases hv : p v <;> by_cases hw : p w
    · simp only [ind01_map_val (p := fun v => ¬ p v) (not_not.2 hv), ind01_map_val (p := fun v => ¬ p v)
        (not_not.2 hw), ind01_map_val' hv, ind01_map_val' hw, mul_zero, zero_mul, sub_zero,
        Finset.sum_const_zero, add_zero]
      have := congrFun (congrFun hS₁ ⟨v, hv⟩) ⟨w, hw⟩
      simpa [FibSys.mat] using this
    · simp only [ind01_map_val (p := p) hw, ind01_map_val (p := fun v => ¬ p v) (not_not.2 hv),
        mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, add_zero]
      exact (hpq v w hv hw).symm
    · simp only [ind01_map_val (p := p) hv, ind01_map_val (p := fun v => ¬ p v) (not_not.2 hw),
        mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, zero_add]
      exact (hqp v w hv hw).symm
    · simp only [ind01_map_val (p := p) hv, ind01_map_val (p := p) hw, ind01_map_val' (p := fun v => ¬ p v) hv,
        ind01_map_val' (p := fun v => ¬ p v) hw, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, zero_add]
      have := congrFun (congrFun hS₂ ⟨v, hv⟩) ⟨w, hw⟩
      simpa [FibSys.mat] using this
  rw [← hm]; exact FibSys.decomposable _

/-- Decomposability is invariant under reindexing along an equivalence. -/
lemma Decomposable.reindex_equiv {W : Type} [DecidableEq W] [Fintype W] {B : Matrix V V ℤ} (h : Decomposable B)
    (e : W ≃ V) : Decomposable (B.submatrix e e) := h.submatrix e.toEmbedding

/-- **Minimal non-decomposable quivers** ([FeST, Def 5.1]). -/
def MinNonDec [Fintype V] (S : Matrix V V ℤ) : Prop :=
  ¬ Decomposable S ∧ ∀ u : V, Decomposable (S.submatrix (Subtype.val : {v // v ≠ u} → V) Subtype.val)

/-- The full subquiver on a finite set of vertices. -/
abbrev restr {n : ℕ} (S : Mat n) (U : Finset (Fin n)) : Matrix U U ℤ :=
  S.submatrix (Subtype.val : U → Fin n) Subtype.val

/-- Every non-decomposable quiver contains a minimal non-decomposable full subquiver. -/
theorem exists_minNonDec {n : ℕ} (S : Mat n) (hS : ¬ Decomposable S) :
    ∃ U : Finset (Fin n), MinNonDec (restr S U) := by
  classical
  have hne : ∃ U : Finset (Fin n), ¬ Decomposable (restr S U) := by
    refine ⟨Finset.univ, fun h => hS ?_⟩
    have := h.reindex_equiv (Equiv.subtypeUnivEquiv (fun x : Fin n => Finset.mem_univ x)).symm
    convert this using 1
  obtain ⟨U, hU, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun U : Finset (Fin n) =>
    ¬ Decomposable (restr S U))) Finset.card (by
      obtain ⟨U, hU⟩ := hne; exact ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU hmin
  refine ⟨U, hU, fun u => ?_⟩
  by_contra hu
  have hlt : (U.erase u.1).card < U.card := Finset.card_erase_lt_of_mem u.2
  have hd : Decomposable (restr S (U.erase u.1)) := by
    by_contra h; exact absurd (hmin _ h) (not_le.2 hlt)
  apply hu
  let f : {v : U // v ≠ u} ↪ (U.erase u.1) := ⟨fun v => ⟨v.1.1, Finset.mem_erase.2 ⟨fun h => v.2 (Subtype.ext h),
    v.1.2⟩⟩, fun a b h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext h)⟩
  exact hd.submatrix f

/-- Minimal non-decomposable quivers are connected. -/
theorem MinNonDec.qconn [Fintype V] {S : Matrix V V ℤ} (hS : ∀ v w, S w v = -S v w) (h : MinNonDec S) :
    QConn S := by
  classical
  by_contra hc
  simp only [QConn, not_forall] at hc
  obtain ⟨v0, w0, hvw⟩ := hc
  let p : V → Prop := fun v => Relation.ReflTransGen (fun a b => S a b ≠ 0) v0 v
  have hpq : ∀ v w, p v → ¬ p w → S v w = 0 := by
    intro v w hv hw; by_contra h0; exact hw (Relation.ReflTransGen.tail hv h0)
  have hqp : ∀ v w, ¬ p v → p w → S v w = 0 := by
    intro v w hv hw; by_contra h0
    apply hv
    refine Relation.ReflTransGen.tail hw ?_
    rw [hS]; exact neg_ne_zero.2 h0
  apply h.1
  refine Decomposable.union p hpq hqp ?_ ?_
  · have := h.2 w0
    let f : {v // p v} ↪ {v // v ≠ w0} := ⟨fun v => ⟨v.1, fun h' => hvw (h' ▸ v.2)⟩,
      fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
    exact this.submatrix f
  · have := h.2 v0
    let f : {v // ¬ p v} ↪ {v // v ≠ v0} := ⟨fun v => ⟨v.1, fun h' => v.2 (h' ▸ Relation.ReflTransGen.refl)⟩,
      fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
    exact this.submatrix f

end QuiverMutation.FeST
