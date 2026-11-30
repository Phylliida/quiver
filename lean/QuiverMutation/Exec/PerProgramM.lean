import QuiverMutation.Tang.InstanceM
import QuiverMutation.Exec.PerProgramS

/-!
# Per-program theorems with mirrored components (mirror variant, milestone M5)

`docs/size-reduction/MIRROR.md`, §"Size" and milestone M5. The mirrored instance
(`Tang.quiverOfM`, `Tang.isTrivial_iff_mutEquivMN`, `Tang.NM_eq : NM = 10 mTP + 10`, the paddings as
`t₀, s₀` with the letters `repNP`), combined with (B) two generators (`WordProblem.isTrivial_twoGen_iff`)
and (C) standard machines (`StdSim.simStd_halts_iff`, `StdSim.simStd_quads_length`), as in
`Exec/PerProgramS.lean`:

* presentations: **`isTrivial_iff_mutEquivM2`** with `NM_twoGen : NM (twoGenRels rels) = 60 r + 70`;
* standard machines: **`std_halts_iff_mutEquivM`** with **`NStdM_eq : N = 480 (Q + 1)(nS + 1) + 190`**
  (equivalently `240 q + 190`, `q = (2Q + 2)(nS + 1)` quadruples);
* Antihydra, K211, K215 (`antihydraTM`, `k211TM`, `k215TM`): `antihydraMM_halts_iff` with
  `antihydraMM_N = 10270`, `k211MM_halts_iff` with `k211MM_N = 306910`, `k215MM_halts_iff` with
  `k215MM_N = 312670`, and the same statements for the committed TM0 tables `antihydra`, `zfTable`,
  `zfTable215`.
-/

namespace Exec

open WordProblem Tang QuiverMutation

/-! ## Presentations: (B) + mirrored instance -/

section Pres

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- The mirrored source quiver of the two-generator presentation (computable). -/
def srcQM2 : Mat (NM (twoGenRels rels)) :=
  quiverOfM (repNP 1) (twoGenRels rels) (XTP (repNP 1) (twoGenRels rels))

/-- The mirrored target quiver (computable). -/
def tgtQM2 (u : WordProblem.Word k) : Mat (NM (twoGenRels rels)) :=
  quiverOfM (repNP 1) (twoGenRels rels) (YTP (repNP 1) (twoGenRels rels) (twoGenWord u))

/-- **`u = 1` in the presented group iff the two mirrored quivers of the two-generator presentation
are mutation equivalent.** -/
theorem isTrivial_iff_mutEquivM2 (u : WordProblem.Word k) :
    IsTrivial rels u ↔ MutEquiv (srcQM2 rels) (tgtQM2 rels u) :=
  (isTrivial_twoGen_iff rels u).symm.trans (isTrivial_iff_mutEquivMN (twoGenRels rels) (twoGenWord u))

/-- The size of the mirrored quivers of the two-generator presentation: `60 r + 70`. -/
theorem NM_twoGen : NM (twoGenRels rels) = 60 * rels.length + 70 := by
  rw [NM_eq', twoGenRels_length]; ring

end Pres

/-! ## Standard machines: (B) + (C) + mirrored instance -/

section Std

variable (T : StdTM)

/-- The mirrored source quiver of the standard machine `T` (computable). -/
def srcQuiverM (T : StdTM) : Mat (NM (twoGenRels (presRels (StdSim.simStd T)))) :=
  srcQM2 (presRels (StdSim.simStd T))

/-- The mirrored target quiver of `T` on the tape `l` (computable). -/
def tgtQuiverM (T : StdTM) (l : List ℕ) : Mat (NM (twoGenRels (presRels (StdSim.simStd T)))) :=
  tgtQM2 (presRels (StdSim.simStd T))
    (commWord (StdSim.simStd T).quads.length (StdSim.stD T 0) (StdSim.tapeValS T l))

/-- **A standard machine halts iff its two mirrored quivers are mutation equivalent.** -/
theorem std_halts_iff_mutEquivM (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQuiverM T) (tgtQuiverM T l) :=
  (StdSim.simStd_halts_iff T l hl).symm.trans
    ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquivM2 _ _))

/-- **The size of the mirrored quivers of a standard machine: `480 (Q + 1)(nS + 1) + 190`.** -/
theorem NStdM_eq :
    NM (twoGenRels (presRels (StdSim.simStd T))) = 480 * ((T.nQ + 1) * (T.nS + 1)) + 190 := by
  rw [NM_twoGen, presRels_length, StdSim.simStd_quads_length]; ring

/-- The same in terms of the number `q = (2Q + 2)(nS + 1)` of quadruples: `240 q + 190`. -/
theorem NStdM_eq_quads :
    NM (twoGenRels (presRels (StdSim.simStd T))) = 240 * (StdSim.simStd T).quads.length + 190 := by
  rw [NM_twoGen, presRels_length]; ring

end Std

/-! ## The headline instances -/

/-- **Antihydra halts iff two explicit `10270 × 10270` mirrored quivers are mutation equivalent.** -/
theorem antihydraMM_halts_iff :
    antihydraTM.Halts [] ↔ MutEquiv (srcQuiverM antihydraTM) (tgtQuiverM antihydraTM []) :=
  std_halts_iff_mutEquivM antihydraTM [] (by simp)

theorem antihydraMM_N : NM (twoGenRels (presRels (StdSim.simStd antihydraTM))) = 10270 := by
  rw [NStdM_eq]; rfl

/-- The same for the committed TM0 table `antihydra`. -/
theorem antihydra_halts_iffMM :
    antihydra.Halts [] ↔ MutEquiv (srcQuiverM antihydraTM) (tgtQuiverM antihydraTM []) :=
  antihydra_std_iff.symm.trans antihydraMM_halts_iff

/-- **K211 halts iff two explicit `306910 × 306910` mirrored quivers are mutation equivalent.** -/
theorem k211MM_halts_iff :
    k211TM.Halts [] ↔ MutEquiv (srcQuiverM k211TM) (tgtQuiverM k211TM []) :=
  std_halts_iff_mutEquivM k211TM [] (by simp)

theorem k211MM_N : NM (twoGenRels (presRels (StdSim.simStd k211TM))) = 306910 := by
  rw [NStdM_eq]; rfl

/-- The same for the committed TM0 table `zfTable`. -/
theorem zf_halts_iffMM :
    zfTable.Halts [] ↔ MutEquiv (srcQuiverM k211TM) (tgtQuiverM k211TM []) :=
  k211_std_iff.symm.trans k211MM_halts_iff

/-- **K215 halts iff two explicit `312670 × 312670` mirrored quivers are mutation equivalent.** -/
theorem k215MM_halts_iff :
    k215TM.Halts [] ↔ MutEquiv (srcQuiverM k215TM) (tgtQuiverM k215TM []) :=
  std_halts_iff_mutEquivM k215TM [] (by simp)

theorem k215MM_N : NM (twoGenRels (presRels (StdSim.simStd k215TM))) = 312670 := by
  rw [NStdM_eq]; rfl

/-- The same for the committed TM0 table `zfTable215`. -/
theorem zf215_halts_iffMM :
    zfTable215.Halts [] ↔ MutEquiv (srcQuiverM k215TM) (tgtQuiverM k215TM []) :=
  k215_std_iff.symm.trans k215MM_halts_iff

/- Closed forms (instant): `[10270, 306910, 312670]`. -/
#eval [480 * ((antihydraTM.nQ + 1) * (antihydraTM.nS + 1)) + 190,
  480 * ((k211TM.nQ + 1) * (k211TM.nS + 1)) + 190,
  480 * ((k215TM.nQ + 1) * (k215TM.nS + 1)) + 190]

end Exec

/-
Axiom check (`lean/scratch-M/AxiomsM45.lean`, 2026-11-30): `isTrivial_iff_mutEquivM2`,
`std_halts_iff_mutEquivM`, `NStdM_eq`, `antihydraMM_halts_iff`, `antihydraMM_N`, `antihydra_halts_iffMM`,
`k211MM_halts_iff`, `k211MM_N`, `zf_halts_iffMM`, `k215MM_halts_iff`, `k215MM_N`, `zf215_halts_iffMM`
depend on [propext, Classical.choice, Quot.sound]; `NM_twoGen`, `NStdM_eq_quads` on [propext, Quot.sound].
-/
