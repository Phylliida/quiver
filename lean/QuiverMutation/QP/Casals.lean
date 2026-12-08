import QuiverMutation.QP.PreMut
import QuiverMutation.FPST.Graded

/-!
# Graded QP-mutation and Casals' graded Euler matrix

[C] R. Casals, *Monodromy of plane curve singularities and quiver mutation*, arXiv:2608.12484.
[AO] C. Amiot, S. Oppermann, *Cluster equivalence and graded derived equivalence*, Doc. Math. 19 (2014).
EULER-NOTE = `docs/formalization-survey/fpst/EULER-NOTE.md`.

Agent FPA proved (`FPST/Graded.lean`) that Casals' graded Euler matrix is invariant under the combinatorial relation
`FPST.IsGradedMutL` ("graded pre-mutation of arrow degrees minus balanced pairs"), and EULER-NOTE Lemma 2.3 argued
on paper that genuine graded QP-mutation satisfies this relation. Here this link is a theorem:

* `GQP.IsGradedMutL.fpst`: if `P'` is a left graded QP-mutation of `P` at `v` ([AO, Def. 6.8], [C, Def. 2.13];
  `G = ℤ`, potentials homogeneous of degree `1`), then the graded arrow multisets satisfy
  `FPST.IsGradedMutL v`; likewise for right mutations (`IsGradedMutR.fpst`, [C, Rem. 2.14]).
* `GQP.IsGradedMutL.euler_eq`, `.cokerEquiv`, `.det_euler`: **Casals' invariance theorem [C, Prop. 3.12] for graded
  QP-mutation itself**: `E(P') = M† E(P) M` with `M ∈ GL_n(ℤ[t^{±1}])`, `coker E(P') ≅ coker E(P)`,
  `det E(P') = det E(P)`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA

variable {n : ℕ} {k : Type} [Field k]

/-- The graded arrow multisets of the left pre-mutation (`r = 1`) are `FPST.preMutDegL` of those of `P`
(EULER-NOTE Lemma 2.2(6), [C, (2.2)–(2.4)]). -/
theorem gArrows_preMutL (P : GQP (Fin n) k ℤ 1) (v : Fin n) (h2 : P.Q.NoTwoCycleAt v) :
    gArrows (P.preMutL v h2).Q (P.preMutL v h2).d = FPST.preMutDegL v (gArrows P.Q P.d) := by
  funext i j
  show gArrows (preMutQuiv P.Q v) (pmDeg P.Q v P.d 1 0) i j = _
  rw [gArrows_preMut v P.noLoops]
  simp only [FPST.preMutDegL, zero_sub]

/-- The graded arrow multisets of the right pre-mutation are `FPST.preMutDegR` of those of `P`
([C, Rem. 2.14]). -/
theorem gArrows_preMutR (P : GQP (Fin n) k ℤ 1) (v : Fin n) (h2 : P.Q.NoTwoCycleAt v) :
    gArrows (P.preMutR v h2).Q (P.preMutR v h2).d = FPST.preMutDegR v (gArrows P.Q P.d) := by
  funext i j
  show gArrows (preMutQuiv P.Q v) (pmDeg P.Q v P.d 0 1) i j = _
  rw [gArrows_preMut v P.noLoops]
  simp only [FPST.preMutDegR, zero_sub]

lemma gArrows_self_eq_zero {V : Type} [Fintype V] [DecidableEq V] {G : Type} [AddCommGroup G] (Q : Quiv V)
    (hQ : Q.NoLoops) (d : Q.Arr → G) (i : V) : gArrows Q d i i = 0 := by
  rw [gArrows, Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff]
  rintro a - ⟨h1, h2⟩
  exact hQ a (h2.trans h1.symm)

/-- **The arrows of a trivial graded QP form balanced pairs** (EULER-NOTE Lemma 2.2(2), `r = 1`): its graded arrow
multisets are `FPST.pairsDeg Pm` for some `Pm` — pairs `x : i → j`, `y : j → i` with `d x + d y = 1`. -/
theorem gArrows_trivial (T : GQP (Fin n) k ℤ 1) (hT : T.IsTrivial) :
    ∃ Pm : FPST.GArrows n, ∀ i j, gArrows T.Q T.d i j = FPST.pairsDeg Pm i j := by
  refine ⟨fun i j => if i < j then gArrows T.Q T.d i j else 0, fun i j => ?_⟩
  simp only [FPST.pairsDeg]
  rcases lt_trichotomy i j with hij | hij | hij
  · rw [if_pos hij, if_neg (not_lt.mpr hij.le), Multiset.map_zero, add_zero]
  · subst hij
    rw [if_neg (lt_irrefl i), Multiset.map_zero, add_zero, gArrows_self_eq_zero _ T.noLoops]
  · rw [if_neg (not_lt.mpr hij.le), if_pos hij, zero_add]
    ext g
    have hc := Multiset.count_map_eq_count' (fun x : ℤ => 1 - x) (gArrows T.Q T.d j i) sub_right_injective (1 - g)
    simp only [sub_sub_cancel] at hc
    rw [hc, count_gArrows, count_gArrows, card_trivial_block hT j i (1 - g), sub_sub_cancel]

namespace GQP

variable {P P' : GQP (Fin n) k ℤ 1} {v : Fin n} {h2 : P.Q.NoTwoCycleAt v}

/-- **Graded QP-mutation is pre-mutation minus balanced pairs** (EULER-NOTE Lemma 2.3, now a theorem): if `P'`
is a left graded QP-mutation of `P` at `v` ([AO, Def. 6.8], [C, Def. 2.13]), then for any `FPST.GradedQuiver`s
`G, G'` recording the graded arrows of `P, P'`, `FPST.IsGradedMutL v G G'` holds. -/
theorem IsGradedMutL.fpst (h : P.IsGradedMutL v h2 P') {G G' : FPST.GradedQuiver n}
    (hG : G.deg = gArrows P.Q P.d) (hG' : G'.deg = gArrows P'.Q P'.d) : FPST.IsGradedMutL v G G' := by
  obtain ⟨-, T, hT, hre⟩ := h
  have e1 := gArrows_eq_of_rightEquiv hre
  obtain ⟨Pm, hPm⟩ := gArrows_trivial T hT
  refine ⟨Pm, fun i j => ?_⟩
  rw [hG, hG', ← gArrows_preMutL P v h2, e1, gArrows_sum, hPm]

/-- The right-mutation version ([C, Rem. 2.14]). -/
theorem IsGradedMutR.fpst (h : P.IsGradedMutR v h2 P') {G G' : FPST.GradedQuiver n}
    (hG : G.deg = gArrows P.Q P.d) (hG' : G'.deg = gArrows P'.Q P'.d) : FPST.IsGradedMutR v G G' := by
  obtain ⟨-, T, hT, hre⟩ := h
  have e1 := gArrows_eq_of_rightEquiv hre
  obtain ⟨Pm, hPm⟩ := gArrows_trivial T hT
  refine ⟨Pm, fun i j => ?_⟩
  rw [hG, hG', ← gArrows_preMutR P v h2, e1, gArrows_sum, hPm]

/-- **Casals' invariance theorem [C, Prop. 3.12] for graded QP-mutation.** If `P'` is a left graded QP-mutation of
`P` at `v`, then Casals' graded Euler matrices satisfy `E(P') = M† E(P) M` with the explicit
`M = FPST.mutMat v (arrowPoly G.deg)` (`det M = -1`). -/
theorem IsGradedMutL.euler_eq (h : P.IsGradedMutL v h2 P') {G G' : FPST.GradedQuiver n}
    (hG : G.deg = gArrows P.Q P.d) (hG' : G'.deg = gArrows P'.Q P'.d) :
    G'.euler = FPST.dagger (FPST.mutMat v (FPST.arrowPoly G.deg)) * G.euler *
      FPST.mutMat v (FPST.arrowPoly G.deg) :=
  (h.fpst hG hG').euler_eq

/-- **[C, Prop. 3.12] for graded QP-mutation**: the cokernels of Casals' graded Euler matrices before and after a
left graded QP-mutation are isomorphic `ℤ[t^{±1}]`-modules. -/
noncomputable def IsGradedMutL.cokerEquiv (h : P.IsGradedMutL v h2 P') {G G' : FPST.GradedQuiver n}
    (hG : G.deg = gArrows P.Q P.d) (hG' : G'.deg = gArrows P'.Q P'.d) :
    FPST.Coker G.euler ≃ₗ[FPST.Λ] FPST.Coker G'.euler :=
  (h.fpst hG hG').cokerEquiv

/-- `det E(t)` is invariant under left graded QP-mutation. -/
theorem IsGradedMutL.det_euler (h : P.IsGradedMutL v h2 P') {G G' : FPST.GradedQuiver n}
    (hG : G.deg = gArrows P.Q P.d) (hG' : G'.deg = gArrows P'.Q P'.d) : G'.euler.det = G.euler.det :=
  (h.fpst hG hG').det_euler

/-- `det E(t)` is invariant under right graded QP-mutation. -/
theorem IsGradedMutR.det_euler (h : P.IsGradedMutR v h2 P') {G G' : FPST.GradedQuiver n}
    (hG : G.deg = gArrows P.Q P.d) (hG' : G'.deg = gArrows P'.Q P'.d) : G'.euler.det = G.euler.det :=
  (h.fpst hG hG').det_euler

end GQP

/-! ### The `FPST.GradedQuiver` of a 2-acyclic graded QP -/

/-- The quiver has no oriented 2-cycles (DWZ Def. 4.14) and no loops. -/
def Quiv.TwoAcyclic {V : Type} (Q : Quiv V) : Prop := ∀ a b : Q.Arr, Q.tl a = Q.hd b → Q.hd a ≠ Q.tl b

/-- The exchange matrix `B i j = #(i → j) - #(j → i)` with its graded arrows: the `FPST.GradedQuiver` of a
2-acyclic graded QP. -/
noncomputable def GQP.toGradedQuiver (P : GQP (Fin n) k ℤ 1) (h : P.Q.TwoAcyclic) : FPST.GradedQuiver n where
  B := Matrix.of fun i j => ((gArrows P.Q P.d i j).card : ℤ) - (gArrows P.Q P.d j i).card
  skew i j := by simp
  deg := gArrows P.Q P.d
  card_deg i j := by
    simp only [Matrix.of_apply, QuiverMutation.pos]
    have hzero : (gArrows P.Q P.d i j).card = 0 ∨ (gArrows P.Q P.d j i).card = 0 := by
      by_contra hc
      push_neg at hc
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hc.1)
      obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hc.2)
      simp only [gArrows, Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      obtain ⟨a, ⟨ha1, ha2⟩, -⟩ := hx
      obtain ⟨b, ⟨hb1, hb2⟩, -⟩ := hy
      exact h a b (ha1.trans hb2.symm) (ha2.trans hb1.symm)
    rcases hzero with h0 | h0 <;> rw [h0] <;> simp

theorem GQP.toGradedQuiver_deg (P : GQP (Fin n) k ℤ 1) (h : P.Q.TwoAcyclic) :
    (P.toGradedQuiver h).deg = gArrows P.Q P.d := rfl

end QuiverMutation.QP
