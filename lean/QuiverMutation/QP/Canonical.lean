import QuiverMutation.QP.SplitThm
import QuiverMutation.QP.Casals

/-!
# DWZ's normalization (4.2) and existence of graded QP-mutations

* `CPA.NoCycRepeats S` is DWZ's condition (4.2): no two cyclically equivalent cyclic paths occur in `S`.
* `CPA.canon S`: the push-forward of `S` along a choice of orbit representatives; it is cyclically equivalent to
  `S`, satisfies (4.2), and has the same homogeneity, order and cyclic derivatives (`canon_*`).
* `GQP.exists_isGradedMutL`: every graded QP has a left graded QP-mutation at every vertex on no 2-cycle (AO Thm
  6.6 applied to `μ̃^L_v`), so `GQP.IsGradedMutL.fpst` is never vacuous.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]
  {r : G}

namespace CPA

variable {Q : Quiv V}

/-- **DWZ (4.2)**: no two cyclically equivalent cyclic paths occur in the decomposition of `S`. -/
def NoCycRepeats (S : CPA Q k) : Prop :=
  ∀ p q : Path Q, S.coeff p ≠ 0 → S.coeff q ≠ 0 → q ∈ p.orbit → p = q

/-- The canonical representative of the cyclic equivalence class of `S`: all coefficients of an orbit are moved
to its representative `rep`. -/
noncomputable def canon (S : CPA Q k) : CPA Q k := pushF Path.rep S

lemma rep_rep (p : Path Q) : p.rep.rep = p.rep := rep_eq_of_orbit_eq (orbit_eq_of_mem (rep_mem p))

lemma canon_cycEquiv {S : CPA Q k} (hS : S.IsPot) : CycEquiv (canon S) S := cycEquiv_pushF rep_mem hS

lemma canon_isPot {S : CPA Q k} (hS : S.IsPot) : (canon S).IsPot := hS.pushF rep_mem

lemma canon_homog {d : Q.Arr → G} {g : G} {S : CPA Q k} (hS : IsHomog d g S) : IsHomog d g (canon S) :=
  hS.pushF fun p => by
    obtain ⟨n, hn⟩ := mem_orbit.mp (rep_mem p)
    rw [← hn]; clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', deg_rot, ih]

lemma canon_noCycRepeats (S : CPA Q k) : NoCycRepeats (canon S) := by
  intro p q hp hq hqp
  obtain ⟨p', hp', -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨q', hq', -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  simp only [mem_filter] at hp' hq'
  rw [← hp'.2, ← hq'.2]
  have h1 : p = p'.rep := hp'.2.symm
  have h2 : q = q'.rep := hq'.2.symm
  have hpo : p'.orbit = p.orbit := by rw [h1, orbit_eq_of_mem (rep_mem p')]
  have hqo : q'.orbit = q.orbit := by rw [h2, orbit_eq_of_mem (rep_mem q')]
  apply rep_eq_of_orbit_eq
  rw [hpo, hqo, orbit_eq_of_mem hqp]

lemma canon_lenComp (n : ℕ) (S : CPA Q k) : lenComp n (canon S) = canon (lenComp n S) := by
  ext q
  simp only [canon, pushF, coeff_lenComp]
  split_ifs with h
  · refine Finset.sum_congr rfl fun p hp => ?_
    simp only [mem_filter] at hp
    rw [if_pos (by rw [← len_of_mem_orbit (rep_mem p), hp.2, h])]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [mem_filter] at hp
    rw [if_neg (by rw [← len_of_mem_orbit (rep_mem p), hp.2]; exact h)]

end CPA

/-! ### Existence of graded QP-mutations -/

/-- **Existence of left graded QP-mutations** (AO Def. 6.8 is well-posed): by the graded splitting theorem, every
graded QP has a left graded QP-mutation at every vertex on no oriented 2-cycle. -/
theorem GQP.exists_isGradedMutL (P : GQP V k G r) (v : V) (h2 : P.Q.NoTwoCycleAt v) :
    ∃ P' : GQP V k G r, P.IsGradedMutL v h2 P' := by
  obtain ⟨Pt, Pr, hPt, hPr, he⟩ := GQP.exists_split (P.preMutL v h2)
  exact ⟨Pr, hPr, Pt, hPt, he.trans (GRightEquiv.sum_comm Pt Pr)⟩

/-- **Existence of right graded QP-mutations** ([C, Rem. 2.14]). -/
theorem GQP.exists_isGradedMutR (P : GQP V k G r) (v : V) (h2 : P.Q.NoTwoCycleAt v) :
    ∃ P' : GQP V k G r, P.IsGradedMutR v h2 P' := by
  obtain ⟨Pt, Pr, hPt, hPr, he⟩ := GQP.exists_split (P.preMutR v h2)
  exact ⟨Pr, hPr, Pt, hPt, he.trans (GRightEquiv.sum_comm Pt Pr)⟩

end QuiverMutation.QP
