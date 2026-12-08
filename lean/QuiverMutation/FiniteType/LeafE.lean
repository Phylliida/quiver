import QuiverMutation.FiniteType.Leaf

/-!
# Leaves on `E₆`, `E₇`, `E₈` (FZFT, milestone M6)

Finitely many concrete cases, all checked by `decide`: `E_n` with a leaf at `u` is `E_{n+1}` (an explicit
relabelling) or contains a full subquiver with the graph of `D̃_m`, `Ẽ₆`, `Ẽ₇` or `Ẽ₈` (an explicit embedding).
The relabellings and embeddings were found by computer search.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

private def leafE_6_0_σ : Equiv.Perm (Fin 7) where
  toFun := ![6, 0, 1, 2, 3, 4, 5]
  invFun := ![1, 2, 3, 4, 5, 6, 0]
  left_inv := by decide
  right_inv := by decide

private lemma leafE_6_0 (h2 : TwoFinite (leafQ .E 6 ⟨0, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 7 ∧ MutEquiv (leafQ .E 6 ⟨0, by decide⟩) (Y.quiver 7) :=
  ⟨.E, by simp [DynkinFamily.Valid],
    good_of_relabel (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) h2 (DynkinFamily.quiver_isSkew _ _) leafE_6_0_σ
      (by decide)⟩

private lemma leafE_6_1 (h2 : TwoFinite (leafQ .E 6 ⟨1, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 7 ∧ MutEquiv (leafQ .E 6 ⟨1, by decide⟩) (Y.quiver 7) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 5) (dtil_not_twoFinite 5 (by norm_num))
    (f := (![0, 6, 1, 2, 3, 5] : Fin 6 → Fin 7)) (by decide) (by decide))

private lemma leafE_6_2 (h2 : TwoFinite (leafQ .E 6 ⟨2, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 7 ∧ MutEquiv (leafQ .E 6 ⟨2, by decide⟩) (Y.quiver 7) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 4) (dtil_not_twoFinite 4 (by norm_num))
    (f := (![1, 3, 2, 5, 6] : Fin 5 → Fin 7)) (by decide) (by decide))

private lemma leafE_6_3 (h2 : TwoFinite (leafQ .E 6 ⟨3, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 7 ∧ MutEquiv (leafQ .E 6 ⟨3, by decide⟩) (Y.quiver 7) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 5) (dtil_not_twoFinite 5 (by norm_num))
    (f := (![1, 5, 2, 3, 4, 6] : Fin 6 → Fin 7)) (by decide) (by decide))

private def leafE_6_4_σ : Equiv.Perm (Fin 7) where
  toFun := ![6, 4, 3, 2, 1, 0, 5]
  invFun := ![5, 4, 3, 2, 1, 6, 0]
  left_inv := by decide
  right_inv := by decide

private lemma leafE_6_4 (h2 : TwoFinite (leafQ .E 6 ⟨4, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 7 ∧ MutEquiv (leafQ .E 6 ⟨4, by decide⟩) (Y.quiver 7) :=
  ⟨.E, by simp [DynkinFamily.Valid],
    good_of_relabel (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) h2 (DynkinFamily.quiver_isSkew _ _) leafE_6_4_σ
      (by decide)⟩

private lemma leafE_6_5 (h2 : TwoFinite (leafQ .E 6 ⟨5, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 7 ∧ MutEquiv (leafQ .E 6 ⟨5, by decide⟩) (Y.quiver 7) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (et6_isSkew) (et6_not_twoFinite)
    (f := (![2, 1, 0, 3, 4, 5, 6] : Fin 7 → Fin 7)) (by decide) (by decide))

private def leafE_7_0_σ : Equiv.Perm (Fin 8) where
  toFun := ![7, 0, 1, 2, 3, 4, 5, 6]
  invFun := ![1, 2, 3, 4, 5, 6, 7, 0]
  left_inv := by decide
  right_inv := by decide

private lemma leafE_7_0 (h2 : TwoFinite (leafQ .E 7 ⟨0, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 8 ∧ MutEquiv (leafQ .E 7 ⟨0, by decide⟩) (Y.quiver 8) :=
  ⟨.E, by simp [DynkinFamily.Valid],
    good_of_relabel (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) h2 (DynkinFamily.quiver_isSkew _ _) leafE_7_0_σ
      (by decide)⟩

private lemma leafE_7_1 (h2 : TwoFinite (leafQ .E 7 ⟨1, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 8 ∧ MutEquiv (leafQ .E 7 ⟨1, by decide⟩) (Y.quiver 8) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 6) (dtil_not_twoFinite 6 (by norm_num))
    (f := (![0, 7, 1, 2, 3, 4, 6] : Fin 7 → Fin 8)) (by decide) (by decide))

private lemma leafE_7_2 (h2 : TwoFinite (leafQ .E 7 ⟨2, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 8 ∧ MutEquiv (leafQ .E 7 ⟨2, by decide⟩) (Y.quiver 8) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 5) (dtil_not_twoFinite 5 (by norm_num))
    (f := (![1, 7, 2, 3, 4, 6] : Fin 6 → Fin 8)) (by decide) (by decide))

private lemma leafE_7_3 (h2 : TwoFinite (leafQ .E 7 ⟨3, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 8 ∧ MutEquiv (leafQ .E 7 ⟨3, by decide⟩) (Y.quiver 8) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 4) (dtil_not_twoFinite 4 (by norm_num))
    (f := (![2, 4, 3, 6, 7] : Fin 5 → Fin 8)) (by decide) (by decide))

private lemma leafE_7_4 (h2 : TwoFinite (leafQ .E 7 ⟨4, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 8 ∧ MutEquiv (leafQ .E 7 ⟨4, by decide⟩) (Y.quiver 8) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 5) (dtil_not_twoFinite 5 (by norm_num))
    (f := (![2, 6, 3, 4, 5, 7] : Fin 6 → Fin 8)) (by decide) (by decide))

private lemma leafE_7_5 (h2 : TwoFinite (leafQ .E 7 ⟨5, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 8 ∧ MutEquiv (leafQ .E 7 ⟨5, by decide⟩) (Y.quiver 8) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (et7_isSkew) (et7_not_twoFinite)
    (f := (![3, 6, 2, 1, 0, 4, 5, 7] : Fin 8 → Fin 8)) (by decide) (by decide))

private lemma leafE_7_6 (h2 : TwoFinite (leafQ .E 7 ⟨6, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 8 ∧ MutEquiv (leafQ .E 7 ⟨6, by decide⟩) (Y.quiver 8) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (et6_isSkew) (et6_not_twoFinite)
    (f := (![3, 2, 1, 4, 5, 6, 7] : Fin 7 → Fin 8)) (by decide) (by decide))

private lemma leafE_8_0 (h2 : TwoFinite (leafQ .E 8 ⟨0, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 9 ∧ MutEquiv (leafQ .E 8 ⟨0, by decide⟩) (Y.quiver 9) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (et8_isSkew) (et8_not_twoFinite)
    (f := (![4, 7, 5, 6, 3, 2, 1, 0, 8] : Fin 9 → Fin 9)) (by decide) (by decide))

private lemma leafE_8_1 (h2 : TwoFinite (leafQ .E 8 ⟨1, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 9 ∧ MutEquiv (leafQ .E 8 ⟨1, by decide⟩) (Y.quiver 9) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 7) (dtil_not_twoFinite 7 (by norm_num))
    (f := (![0, 8, 1, 2, 3, 4, 5, 7] : Fin 8 → Fin 9)) (by decide) (by decide))

private lemma leafE_8_2 (h2 : TwoFinite (leafQ .E 8 ⟨2, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 9 ∧ MutEquiv (leafQ .E 8 ⟨2, by decide⟩) (Y.quiver 9) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 6) (dtil_not_twoFinite 6 (by norm_num))
    (f := (![1, 8, 2, 3, 4, 5, 7] : Fin 7 → Fin 9)) (by decide) (by decide))

private lemma leafE_8_3 (h2 : TwoFinite (leafQ .E 8 ⟨3, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 9 ∧ MutEquiv (leafQ .E 8 ⟨3, by decide⟩) (Y.quiver 9) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 5) (dtil_not_twoFinite 5 (by norm_num))
    (f := (![2, 8, 3, 4, 5, 7] : Fin 6 → Fin 9)) (by decide) (by decide))

private lemma leafE_8_4 (h2 : TwoFinite (leafQ .E 8 ⟨4, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 9 ∧ MutEquiv (leafQ .E 8 ⟨4, by decide⟩) (Y.quiver 9) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 4) (dtil_not_twoFinite 4 (by norm_num))
    (f := (![3, 5, 4, 7, 8] : Fin 5 → Fin 9)) (by decide) (by decide))

private lemma leafE_8_5 (h2 : TwoFinite (leafQ .E 8 ⟨5, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 9 ∧ MutEquiv (leafQ .E 8 ⟨5, by decide⟩) (Y.quiver 9) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (dtil_isSkew 5) (dtil_not_twoFinite 5 (by norm_num))
    (f := (![3, 7, 4, 5, 6, 8] : Fin 6 → Fin 9)) (by decide) (by decide))

private lemma leafE_8_6 (h2 : TwoFinite (leafQ .E 8 ⟨6, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 9 ∧ MutEquiv (leafQ .E 8 ⟨6, by decide⟩) (Y.quiver 9) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (et7_isSkew) (et7_not_twoFinite)
    (f := (![4, 7, 3, 2, 1, 5, 6, 8] : Fin 8 → Fin 9)) (by decide) (by decide))

private lemma leafE_8_7 (h2 : TwoFinite (leafQ .E 8 ⟨7, by decide⟩)) :
    ∃ Y : DynkinFamily, Y.Valid 9 ∧ MutEquiv (leafQ .E 8 ⟨7, by decide⟩) (Y.quiver 9) :=
  absurd h2 (bad_of_embed (leafQ_isSkew _ _ _) (leafQ_isAcyclic _ _ _) (et6_isSkew) (et6_not_twoFinite)
    (f := (![4, 3, 2, 5, 6, 7, 8] : Fin 7 → Fin 9)) (by decide) (by decide))


/-- **Leaves on `E₆`, `E₇`, `E₈`.** -/
theorem leaf_classify_E (n : ℕ) (hn : DynkinFamily.E.Valid n) (u : Fin n) (h2 : TwoFinite (leafQ .E n u)) :
    ∃ Y : DynkinFamily, Y.Valid (n + 1) ∧ MutEquiv (leafQ .E n u) (Y.quiver (n + 1)) := by
  obtain ⟨k, hk⟩ := u
  rcases hn with rfl | rfl | rfl
  · interval_cases k
    exacts [leafE_6_0 h2, leafE_6_1 h2, leafE_6_2 h2, leafE_6_3 h2, leafE_6_4 h2, leafE_6_5 h2]
  · interval_cases k
    exacts [leafE_7_0 h2, leafE_7_1 h2, leafE_7_2 h2, leafE_7_3 h2, leafE_7_4 h2, leafE_7_5 h2, leafE_7_6 h2]
  · interval_cases k
    exacts [leafE_8_0 h2, leafE_8_1 h2, leafE_8_2 h2, leafE_8_3 h2, leafE_8_4 h2, leafE_8_5 h2, leafE_8_6 h2,
      leafE_8_7 h2]

end FiniteType

end QuiverMutation
