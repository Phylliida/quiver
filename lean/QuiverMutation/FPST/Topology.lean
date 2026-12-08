import QuiverMutation.Inv.Congruence

/-!
# The FPST topological invariants as mutation invariants of `B`

[FPST] S. Fomin, P. Pylyavskyy, E. Shustin, D. Thurston, *Morsifications and mutations*, arXiv:1711.10598,
Prop. 4.8 (`pr:top-inv-from-B`): for the quiver `Q` of a real morsification of an isolated plane curve singularity,
with `B = B(Q)` of size `n`,

* the Milnor number is `μ = n`;
* the number of complex local branches is `r = n - rank B + 1`;
* the `δ`-invariant is `δ = n - rank(B) / 2`.

The topological statement itself (vanishing cycles, Milnor fibre) is outside the library; what is formalized is
that the right-hand sides are invariants of mutation equivalence (they depend only on `n` and the rank of `B`
over `ℚ`, which is invariant by `Inv.mutEquiv_rank`), as remarked in [FPST] (citing [BFZ, Lemma 3.2]), and that they
satisfy Milnor's formula `μ = 2δ - r + 1` identically.
-/

namespace QuiverMutation.FPST

open Matrix QuiverMutation

variable {n : ℕ}

/-- The rank of `B` over `ℚ`. -/
noncomputable def rankQ (B : Mat n) : ℕ := (B.map (Int.cast : ℤ → ℚ)).rank

/-- The FPST "Milnor number" `μ = n` [FPST, Prop. 4.8]. -/
def fpstMilnor (_B : Mat n) : ℕ := n

/-- The FPST "number of branches" `r = n - rank B + 1` [FPST, Prop. 4.8]. -/
noncomputable def fpstBranches (B : Mat n) : ℤ := (n : ℤ) - rankQ B + 1

/-- The FPST "`δ`-invariant" `δ = n - rank(B)/2` [FPST, Prop. 4.8] (as a rational number). -/
noncomputable def fpstDelta (B : Mat n) : ℚ := (n : ℚ) - (rankQ B : ℚ) / 2

theorem rankQ_eq_of_mutEquiv {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') :
    rankQ B' = rankQ B :=
  Inv.mutEquiv_rank hB h

/-- **[FPST, Prop. 4.8], branch number, mutation invariance.** -/
theorem fpstBranches_eq_of_mutEquiv {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') :
    fpstBranches B' = fpstBranches B := by
  simp only [fpstBranches, rankQ_eq_of_mutEquiv hB h]

/-- **[FPST, Prop. 4.8], `δ`-invariant, mutation invariance.** -/
theorem fpstDelta_eq_of_mutEquiv {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') :
    fpstDelta B' = fpstDelta B := by
  simp only [fpstDelta, rankQ_eq_of_mutEquiv hB h]

/-- Milnor's formula `μ = 2δ - r + 1` holds identically for the FPST expressions. -/
theorem milnor_formula (B : Mat n) :
    (fpstMilnor B : ℚ) = 2 * fpstDelta B - (fpstBranches B : ℚ) + 1 := by
  simp only [fpstMilnor, fpstDelta, fpstBranches]
  push_cast; ring

/-- All three FPST invariants of [FPST, Prop. 4.8] are invariants of mutation equivalence. -/
theorem fpst_invariants_of_mutEquiv {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') :
    fpstMilnor B' = fpstMilnor B ∧ fpstBranches B' = fpstBranches B ∧ fpstDelta B' = fpstDelta B :=
  ⟨rfl, fpstBranches_eq_of_mutEquiv hB h, fpstDelta_eq_of_mutEquiv hB h⟩

end QuiverMutation.FPST
