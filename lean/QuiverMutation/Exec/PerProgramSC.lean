import QuiverMutation.Tang.InstanceSC1
import QuiverMutation.Exec.PerProgramS

/-!
# Per-program theorems with the self-cancelling architecture, stage 1 (milestone SC6)

`docs/size-reduction/SELF-CANCEL.md`, stage 1. The self-cancelling instance (`Tang.quiverOfSC1`,
`Tang.isTrivial_iff_mutEquivSC1N`, `Tang.NSC1_eq : NSC1 = 4 mTP + 7`, the paddings as `t₀, s₀` with the
letters `repNP`), combined with (B) two generators (`WordProblem.isTrivial_twoGen_iff`) and (C) standard
machines (`StdSim.simStd_halts_iff`, `StdSim.simStd_quads_length`), as in `Exec/PerProgramS.lean`:

* presentations: **`isTrivial_iff_mutEquivSC2`** with `NSC1_twoGen : NSC1 (twoGenRels rels) = 24 r + 31`;
* standard machines: **`std_halts_iff_mutEquivSC1`** with
  **`NStdSC1_eq : N = 192 (Q + 1)(nS + 1) + 79`** (equivalently `96 q + 79`, `q = (2Q + 2)(nS + 1)`);
* Antihydra, K211, K215: `antihydraSC_halts_iff` with `antihydraSC_N = 4111`, `k211SC_halts_iff` with
  `k211SC_N = 122767`, `k215SC_halts_iff` with `k215SC_N = 125071`, and the same statements for the
  committed TM0 tables `antihydra`, `zfTable`, `zfTable215`.
-/

namespace Exec

open WordProblem Tang QuiverMutation

/-! ## Presentations -/

section Pres

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- The self-cancelling source quiver of the two-generator presentation (computable). -/
def srcQSC2 : Mat (NSC1 (twoGenRels rels)) :=
  quiverOfSC1 (repNP 1) (twoGenRels rels) (XTP (repNP 1) (twoGenRels rels))

/-- The self-cancelling target quiver (computable). -/
def tgtQSC2 (u : WordProblem.Word k) : Mat (NSC1 (twoGenRels rels)) :=
  quiverOfSC1 (repNP 1) (twoGenRels rels) (YTP (repNP 1) (twoGenRels rels) (twoGenWord u))

/-- **`u = 1` in the presented group iff the two self-cancelling quivers of the two-generator
presentation are mutation equivalent.** -/
theorem isTrivial_iff_mutEquivSC2 (u : WordProblem.Word k) :
    IsTrivial rels u ↔ MutEquiv (srcQSC2 rels) (tgtQSC2 rels u) :=
  (isTrivial_twoGen_iff rels u).symm.trans
    (isTrivial_iff_mutEquivSC1N (twoGenRels rels) (twoGenWord u))

/-- The size of the self-cancelling quivers of the two-generator presentation: `24 r + 31`. -/
theorem NSC1_twoGen : NSC1 (twoGenRels rels) = 24 * rels.length + 31 := by
  rw [NSC1_eq', twoGenRels_length]; ring

end Pres

/-! ## Standard machines -/

section Std

variable (T : StdTM)

/-- The self-cancelling source quiver of the standard machine `T` (computable). -/
def srcQuiverSC (T : StdTM) : Mat (NSC1 (twoGenRels (presRels (StdSim.simStd T)))) :=
  srcQSC2 (presRels (StdSim.simStd T))

/-- The self-cancelling target quiver of `T` on the tape `l` (computable). -/
def tgtQuiverSC (T : StdTM) (l : List ℕ) : Mat (NSC1 (twoGenRels (presRels (StdSim.simStd T)))) :=
  tgtQSC2 (presRels (StdSim.simStd T))
    (commWord (StdSim.simStd T).quads.length (StdSim.stD T 0) (StdSim.tapeValS T l))

/-- **A standard machine halts iff its two self-cancelling quivers are mutation equivalent.** -/
theorem std_halts_iff_mutEquivSC1 (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQuiverSC T) (tgtQuiverSC T l) :=
  (StdSim.simStd_halts_iff T l hl).symm.trans
    ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquivSC2 _ _))

/-- **The size of the self-cancelling quivers of a standard machine: `192 (Q + 1)(nS + 1) + 79`.** -/
theorem NStdSC1_eq :
    NSC1 (twoGenRels (presRels (StdSim.simStd T))) = 192 * ((T.nQ + 1) * (T.nS + 1)) + 79 := by
  rw [NSC1_twoGen, presRels_length, StdSim.simStd_quads_length]; ring

/-- The same in terms of the number `q = (2Q + 2)(nS + 1)` of quadruples: `96 q + 79`. -/
theorem NStdSC1_eq_quads :
    NSC1 (twoGenRels (presRels (StdSim.simStd T))) = 96 * (StdSim.simStd T).quads.length + 79 := by
  rw [NSC1_twoGen, presRels_length]; ring

end Std

/-! ## The headline instances -/

/-- **Antihydra halts iff two explicit `4111 × 4111` self-cancelling quivers are mutation
equivalent.** -/
theorem antihydraSC_halts_iff :
    antihydraTM.Halts [] ↔ MutEquiv (srcQuiverSC antihydraTM) (tgtQuiverSC antihydraTM []) :=
  std_halts_iff_mutEquivSC1 antihydraTM [] (by simp)

theorem antihydraSC_N : NSC1 (twoGenRels (presRels (StdSim.simStd antihydraTM))) = 4111 := by
  rw [NStdSC1_eq]; rfl

/-- The same for the committed TM0 table `antihydra`. -/
theorem antihydra_halts_iffSC :
    antihydra.Halts [] ↔ MutEquiv (srcQuiverSC antihydraTM) (tgtQuiverSC antihydraTM []) :=
  antihydra_std_iff.symm.trans antihydraSC_halts_iff

/-- **K211 halts iff two explicit `122767 × 122767` self-cancelling quivers are mutation
equivalent.** -/
theorem k211SC_halts_iff :
    k211TM.Halts [] ↔ MutEquiv (srcQuiverSC k211TM) (tgtQuiverSC k211TM []) :=
  std_halts_iff_mutEquivSC1 k211TM [] (by simp)

theorem k211SC_N : NSC1 (twoGenRels (presRels (StdSim.simStd k211TM))) = 122767 := by
  rw [NStdSC1_eq]; rfl

/-- The same for the committed TM0 table `zfTable`. -/
theorem zf_halts_iffSC :
    zfTable.Halts [] ↔ MutEquiv (srcQuiverSC k211TM) (tgtQuiverSC k211TM []) :=
  k211_std_iff.symm.trans k211SC_halts_iff

/-- **K215 halts iff two explicit `125071 × 125071` self-cancelling quivers are mutation
equivalent.** -/
theorem k215SC_halts_iff :
    k215TM.Halts [] ↔ MutEquiv (srcQuiverSC k215TM) (tgtQuiverSC k215TM []) :=
  std_halts_iff_mutEquivSC1 k215TM [] (by simp)

theorem k215SC_N : NSC1 (twoGenRels (presRels (StdSim.simStd k215TM))) = 125071 := by
  rw [NStdSC1_eq]; rfl

/-- The same for the committed TM0 table `zfTable215`. -/
theorem zf215_halts_iffSC :
    zfTable215.Halts [] ↔ MutEquiv (srcQuiverSC k215TM) (tgtQuiverSC k215TM []) :=
  k215_std_iff.symm.trans k215SC_halts_iff

/- Closed forms (instant): `[4111, 122767, 125071]`. -/
#eval [192 * ((antihydraTM.nQ + 1) * (antihydraTM.nS + 1)) + 79,
  192 * ((k211TM.nQ + 1) * (k211TM.nS + 1)) + 79,
  192 * ((k215TM.nQ + 1) * (k215TM.nS + 1)) + 79]

end Exec

/-
Axiom check (`lean/scratch-M/AxiomsSC.lean`, 2026-11-30): `isTrivial_iff_mutEquivSC2`,
`std_halts_iff_mutEquivSC1`, `NStdSC1_eq`, `antihydraSC_halts_iff`, `antihydraSC_N`, `antihydra_halts_iffSC`,
`k211SC_halts_iff`, `k211SC_N`, `zf_halts_iffSC`, `k215SC_halts_iff`, `k215SC_N`, `zf215_halts_iffSC` depend on
[propext, Classical.choice, Quot.sound]; `NSC1_twoGen` on [propext, Quot.sound].
-/
