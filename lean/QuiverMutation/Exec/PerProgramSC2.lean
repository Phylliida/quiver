import QuiverMutation.Tang.InstanceSC2
import QuiverMutation.Exec.PerProgramS

/-!
# Per-program theorems with the self-cancelling architecture, stage 2 (milestone SC2-6)

`docs/size-reduction/SELF-CANCEL.md`, stage 2. The stage-2 instance (`Tang.quiverOfSC2`,
`Tang.isTrivial_iff_mutEquivSC2N`, `Tang.NSC2_eq : NSC2 = 4 mTP + 4`; no markers, no guard), combined with (B) two
generators and (C) standard machines, as in `Exec/PerProgramS.lean`:

* presentations: **`isTrivial_iff_mutEquivSC2two`** with `NSC2_twoGen : NSC2 (twoGenRels rels) = 24 r + 28`;
* standard machines: **`std_halts_iff_mutEquivSC2`** with **`NStdSC2_eq : N = 192 (Q + 1)(nS + 1) + 76`**
  (equivalently `96 q + 76`);
* Antihydra `4108`, K211 `122764`, K215 `125068` (`antihydraSC2_N`, `k211SC2_N`, `k215SC2_N`), and the same
  statements for the committed TM0 tables.
-/

namespace Exec

open WordProblem Tang QuiverMutation

section Pres

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- The stage-2 source quiver of the two-generator presentation (computable). -/
def srcQSC2two : Mat (NSC2 (twoGenRels rels)) :=
  quiverOfSC2 (repNP 1) (twoGenRels rels) (XTP (repNP 1) (twoGenRels rels))

/-- The stage-2 target quiver (computable). -/
def tgtQSC2two (u : WordProblem.Word k) : Mat (NSC2 (twoGenRels rels)) :=
  quiverOfSC2 (repNP 1) (twoGenRels rels) (YTP (repNP 1) (twoGenRels rels) (twoGenWord u))

/-- **`u = 1` in the presented group iff the two stage-2 quivers of the two-generator presentation are
mutation equivalent.** -/
theorem isTrivial_iff_mutEquivSC2two (u : WordProblem.Word k) :
    IsTrivial rels u ↔ MutEquiv (srcQSC2two rels) (tgtQSC2two rels u) :=
  (isTrivial_twoGen_iff rels u).symm.trans
    (isTrivial_iff_mutEquivSC2N (twoGenRels rels) (twoGenWord u))

theorem NSC2_twoGen : NSC2 (twoGenRels rels) = 24 * rels.length + 28 := by
  rw [NSC2_eq', twoGenRels_length]; ring

end Pres

section Std

variable (T : StdTM)

/-- The stage-2 source quiver of the standard machine `T` (computable). -/
def srcQuiverSC2 (T : StdTM) : Mat (NSC2 (twoGenRels (presRels (StdSim.simStd T)))) :=
  srcQSC2two (presRels (StdSim.simStd T))

/-- The stage-2 target quiver of `T` on the tape `l` (computable). -/
def tgtQuiverSC2 (T : StdTM) (l : List ℕ) : Mat (NSC2 (twoGenRels (presRels (StdSim.simStd T)))) :=
  tgtQSC2two (presRels (StdSim.simStd T))
    (commWord (StdSim.simStd T).quads.length (StdSim.stD T 0) (StdSim.tapeValS T l))

/-- **A standard machine halts iff its two stage-2 quivers are mutation equivalent.** -/
theorem std_halts_iff_mutEquivSC2 (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQuiverSC2 T) (tgtQuiverSC2 T l) :=
  (StdSim.simStd_halts_iff T l hl).symm.trans
    ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquivSC2two _ _))

/-- **The size: `192 (Q + 1)(nS + 1) + 76`.** -/
theorem NStdSC2_eq :
    NSC2 (twoGenRels (presRels (StdSim.simStd T))) = 192 * ((T.nQ + 1) * (T.nS + 1)) + 76 := by
  rw [NSC2_twoGen, presRels_length, StdSim.simStd_quads_length]; ring

theorem NStdSC2_eq_quads :
    NSC2 (twoGenRels (presRels (StdSim.simStd T))) = 96 * (StdSim.simStd T).quads.length + 76 := by
  rw [NSC2_twoGen, presRels_length]; ring

end Std

/-- **Antihydra halts iff two explicit `4108 × 4108` stage-2 quivers are mutation equivalent.** -/
theorem antihydraSC2_halts_iff :
    antihydraTM.Halts [] ↔ MutEquiv (srcQuiverSC2 antihydraTM) (tgtQuiverSC2 antihydraTM []) :=
  std_halts_iff_mutEquivSC2 antihydraTM [] (by simp)

theorem antihydraSC2_N : NSC2 (twoGenRels (presRels (StdSim.simStd antihydraTM))) = 4108 := by
  rw [NStdSC2_eq]; rfl

theorem antihydra_halts_iffSC2 :
    antihydra.Halts [] ↔ MutEquiv (srcQuiverSC2 antihydraTM) (tgtQuiverSC2 antihydraTM []) :=
  antihydra_std_iff.symm.trans antihydraSC2_halts_iff

/-- **K211 halts iff two explicit `122764 × 122764` stage-2 quivers are mutation equivalent.** -/
theorem k211SC2_halts_iff :
    k211TM.Halts [] ↔ MutEquiv (srcQuiverSC2 k211TM) (tgtQuiverSC2 k211TM []) :=
  std_halts_iff_mutEquivSC2 k211TM [] (by simp)

theorem k211SC2_N : NSC2 (twoGenRels (presRels (StdSim.simStd k211TM))) = 122764 := by
  rw [NStdSC2_eq]; rfl

theorem zf_halts_iffSC2 :
    zfTable.Halts [] ↔ MutEquiv (srcQuiverSC2 k211TM) (tgtQuiverSC2 k211TM []) :=
  k211_std_iff.symm.trans k211SC2_halts_iff

/-- **K215 halts iff two explicit `125068 × 125068` stage-2 quivers are mutation equivalent.** -/
theorem k215SC2_halts_iff :
    k215TM.Halts [] ↔ MutEquiv (srcQuiverSC2 k215TM) (tgtQuiverSC2 k215TM []) :=
  std_halts_iff_mutEquivSC2 k215TM [] (by simp)

theorem k215SC2_N : NSC2 (twoGenRels (presRels (StdSim.simStd k215TM))) = 125068 := by
  rw [NStdSC2_eq]; rfl

theorem zf215_halts_iffSC2 :
    zfTable215.Halts [] ↔ MutEquiv (srcQuiverSC2 k215TM) (tgtQuiverSC2 k215TM []) :=
  k215_std_iff.symm.trans k215SC2_halts_iff

/- `[4108, 122764, 125068]` -/
#eval [192 * ((antihydraTM.nQ + 1) * (antihydraTM.nS + 1)) + 76,
  192 * ((k211TM.nQ + 1) * (k211TM.nS + 1)) + 76,
  192 * ((k215TM.nQ + 1) * (k215TM.nS + 1)) + 76]

end Exec

/-
Axiom check (`lean/scratch-M/AxiomsSC2.lean`, 2026-11-30): `isTrivial_iff_mutEquivSC2two`,
`std_halts_iff_mutEquivSC2`, `NStdSC2_eq`, `antihydraSC2_halts_iff`, `antihydraSC2_N`, `antihydra_halts_iffSC2`,
`k211SC2_halts_iff`, `k211SC2_N`, `zf_halts_iffSC2`, `k215SC2_halts_iff`, `k215SC2_N`, `zf215_halts_iffSC2` depend
on [propext, Classical.choice, Quot.sound]; `NSC2_twoGen` on [propext, Quot.sound].
-/
