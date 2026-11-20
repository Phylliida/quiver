import QuiverMutation.FK.Defs
import QuiverMutation.NegPattern
import QuiverMutation.LeftEnd

/-!
# NZ basics at any root (Phase I, M1)

Closure properties of the hypotheses `RootSC`, `SCBoth`, and the statements of
[NZ, Prop 1.3, Thm 1.2 (1.11)] and [FZ IV, (6.14)] at an arbitrary skew root `R` satisfying
`RootSC R`. The proofs are those of `GMat.lean` (`gmat_transpose_mul_cmat`), `NZ.lean`
(`exchange_eq_cT_mul_mul_c`) and `NegPattern.lean` (`gmat_mul_B`, `coherent_neg_round`), with
`cvec_signCoherent` (available only at an upper-labelled acyclic root) replaced by the hypothesis
`RootSC R`.

* `G_qᵀ C_q = 1`, `C_q G_qᵀ = 1` (`gmat_transpose_mul_cmat'`, `cmat_mul_gmat_transpose'`);
* `B_q = C_qᵀ R C_q` (`exchange_eq'`) and `G_q B_q = R C_q` (`gmat_mul_B'`);
* every path is coherent in the sense of `ClusterDegree.lean` (`coherentPath'`);
* `C_q` is unimodular (`cmat_det_isUnit`).
-/

namespace QuiverMutation.FK

open Matrix

variable {n : ℕ} {R : Mat n}

/-! ### Closure properties of the hypotheses -/

lemma isSkew_neg {B : Mat n} (h : IsSkew B) : IsSkew (-B) := fun i j => by
  simp only [Matrix.neg_apply, h i j]

theorem SCBoth.rootSC (h : SCBoth R) : RootSC R := (h []).1

theorem SCBoth.mutate (h : SCBoth R) (k : Fin n) : SCBoth (QuiverMutation.mutate k R) := by
  intro ks
  refine ⟨(h (k :: ks)).1, ?_⟩
  have h2 := (h (k :: ks)).2
  rwa [mutateSeq_cons, mutate_neg] at h2

/-- `SCBoth` is closed under mutation sequences. -/
theorem SCBoth.mutSeq (h : SCBoth R) (q : List (Fin n)) :
    SCBoth (QuiverMutation.mutateSeq q R) := by
  induction q generalizing R with
  | nil => exact h
  | cons k q ih => exact ih (h.mutate k)

theorem SCBoth.neg (h : SCBoth R) : SCBoth (-R) := fun ks =>
  ⟨(h ks).2, by rw [neg_neg]; exact (h ks).1⟩

theorem SCBoth.negSeq (h : SCBoth R) (q : List (Fin n)) :
    SCBoth (-(QuiverMutation.mutateSeq q R)) := by
  rw [← mutateSeq_neg]; exact h.neg.mutSeq q

/-- `-B⁰` is acyclic if `B⁰` is: relabel by a topological order, then reverse the order
(`isAcyclic_neg`). -/
lemma isAcyclic_neg_of_isAcyclic {B0 : Mat n} (hskew : IsSkew B0) (hacyc : IsAcyclic B0) :
    IsAcyclic (-B0) := by
  obtain ⟨σ, hσ⟩ := hacyc
  have hs : IsSkew (relabel σ B0) := fun i j => hskew (σ i) (σ j)
  rw [← isAcyclic_relabel_iff σ]
  exact isAcyclic_neg hs hσ

theorem scBoth_of_scMutAcyclic (hSC : SCMutAcyclic) {B0 : Mat n} (hskew : IsSkew B0)
    (hacyc : IsAcyclic B0) : SCBoth B0 := fun ks =>
  ⟨hSC n B0 hskew hacyc ks,
    hSC n (-B0) (isSkew_neg hskew) (isAcyclic_neg_of_isAcyclic hskew hacyc) ks⟩

/-- Sign-coherence at an upper-labelled acyclic root ([ST], via `cvec_signCoherent`). -/
theorem rootSC_of_upperLabelled {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    RootSC B0 := fun q a => cvec_signCoherent hskew hup q a

theorem mutateSeq_append_reverse (R : Mat n) (q : List (Fin n)) :
    mutateSeq (q ++ q.reverse) R = R := by
  rw [mutateSeq_append, mutateSeq_reverse]

/-- The exchange matrix of the pattern defining `oppC R q`, at `t₀`, is `-R`. -/
lemma seedOf_oppC_B (R : Mat n) (q : List (Fin n)) :
    (seedOf (-(mutateSeq q R)) q.reverse).B = -R := by
  rw [seedOf_B, ← mutateSeq_neg, mutateSeq_reverse]

/-- The columns of `oppC R q` are sign-coherent under `SCBoth R`. -/
theorem SCBoth.oppC_signCoherent (h : SCBoth R) (q : List (Fin n)) (a : Fin n) :
    (∀ i, 0 ≤ oppC R q i a) ∨ (∀ i, oppC R q i a ≤ 0) :=
  (h.negSeq q).rootSC q.reverse a

/-! ### NZ basics at a root with `RootSC` -/

/-- The right-end step `C' = C F` with `F = 1 + rowE (sgnCol C k) k B` ([NZ, Prop 1.3]). -/
theorem cmat_append_singleton' (hsc : RootSC R) (q : List (Fin n)) (k : Fin n) :
    (seedOf R (q ++ [k])).C =
      (seedOf R q).C * (1 + rowE (sgnCol (seedOf R q).C k) k (seedOf R q).B) := by
  obtain ⟨hs, hsign⟩ := sgnCol_spec (hsc q k)
  rw [seedOf_append_singleton]
  exact mutate_C_eq_mul _ k hs hsign

/-- **[NZ, Thm 1.2 (1.11)]** at any root with `RootSC`: `G_qᵀ C_q = I`. -/
theorem gmat_transpose_mul_cmat' (_hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) :
    (gmat R q)ᵀ * (seedOf R q).C = 1 := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q k ih =>
    rw [gmat_append_singleton, cmat_append_singleton' hsc]
    exact leftInv_mul ih (one_add_rowE_sq _ _ _)

theorem cmat_mul_gmat_transpose' (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) :
    (seedOf R q).C * (gmat R q)ᵀ = 1 :=
  mul_eq_one_comm.1 (gmat_transpose_mul_cmat' hR hsc q)

/-- `B_q = C_qᵀ R C_q` at any skew root with `RootSC`. -/
theorem exchange_eq' (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) :
    (seedOf R q).B = (seedOf R q).Cᵀ * R * (seedOf R q).C := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q k ih =>
    set t := seedOf R q
    have hBskew : IsSkew t.B := by rw [seedOf_B]; exact mutateSeq_isSkew q hR
    obtain ⟨hs, hsign⟩ := sgnCol_spec (hsc q k)
    rw [seedOf_append_singleton]
    change QuiverMutation.mutate k t.B = (t.mutate k).Cᵀ * R * (t.mutate k).C
    rw [mutate_eq_transpose_mul_mul hBskew k hs, mutate_C_eq_mul t k hs hsign, ih,
      transpose_mul]
    simp only [Matrix.mul_assoc]

/-- **[FZ IV, (6.14)]**: `G_q B_q = R C_q`. -/
theorem gmat_mul_B' (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) :
    gmat R q * (seedOf R q).B = R * (seedOf R q).C := by
  have hCG := cmat_mul_gmat_transpose' hR hsc q
  have hGC : gmat R q * (seedOf R q).Cᵀ = 1 := by
    have := congrArg transpose hCG
    rwa [transpose_mul, transpose_transpose, transpose_one] at this
  rw [exchange_eq' hR hsc q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGC, Matrix.one_mul]

/-- The `c`-vectors are nonzero (`C_q` is invertible). -/
lemma cmat_col_ne_zero' (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) (k : Fin n) :
    ∃ i, (seedOf R q).C i k ≠ 0 := by
  by_contra h
  push Not at h
  have := congrFun (congrFun (gmat_transpose_mul_cmat' hR hsc q) k) k
  rw [mul_apply] at this
  simp [h] at this

/-- Every path is coherent at a skew root with `RootSC`. -/
theorem coherentPath' (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) : CoherentPath R q := by
  intro q' k _
  refine ⟨⟨hsc q' k, cmat_col_ne_zero' hR hsc q' k⟩, fun r => ?_⟩
  have := congrFun (congrFun (gmat_mul_B' hR hsc q') r) k
  simpa only [mul_apply] using this

/-- `C_q` is unimodular. -/
theorem cmat_det_isUnit (hR : IsSkew R) (hsc : RootSC R) (q : List (Fin n)) :
    IsUnit (seedOf R q).C.det :=
  Matrix.isUnit_det_of_right_inverse (cmat_mul_gmat_transpose' hR hsc q)

end QuiverMutation.FK
