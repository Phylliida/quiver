import QuiverMutation.Tang.InstanceS
import QuiverMutation.WordProblem.TwoGen
import QuiverMutation.Exec.PerProgramC

/-!
# Per-program theorems with all three size reductions (milestone S-E1, covering S-E2)

`docs/size-reduction/BLUEPRINT-S.md`, §5.2. The three reductions are committed:
(A) slim gadgets (`Tang.quiverOfS`, `Tang.isTrivial_iff_mutEquivS`, `Tang.NTS_eq : NTS = 50 mT + 52`),
(B) two generators (`WordProblem.isTrivial_twoGen_iff`), (C) standard machines
(`StdSim.simStd_halts_iff`, `StdSim.simStd_quads_length`). Here they are combined.

* Presentations: `isTrivial_iff_mutEquivB` (B), **`isTrivial_iff_mutEquiv2`** (A+B) with
  `NTS_twoGen : NTS (twoGenRels rels) = 400 r + 452` (`r` relators).
* TM0 tables: `halts_iff_mutEquivS` (A, `NS_eq`) and `halts_iff_mutEquivAB` (A+B,
  `NAB_eq : N = 1600 q + 1252`, `q = (3 nQ + 2)(nS + 1)`).
* Standard machines: **`std_halts_iff_mutEquiv`** (A+B+C) with
  **`NStd_eq : N = 3200 (Q + 1)(nS + 1) + 1252`**.
* Instances (`antihydraTM`, `k211TM`, `k215TM` of `Exec/StdMachines.lean`; the blueprint's
  `antihydraM`/`zfStd`/`zf215Std`): `antihydraM_halts_iff` with `antihydraM_N = 68452`,
  `k211M_halts_iff` with `k211M_N = 2046052`, `k215M_halts_iff` with `k215M_N = 2084452`, and the
  same statements for the committed TM0 tables `antihydra`, `zfTable`, `zfTable215`
  (through `antihydra_std_iff`, `k211_std_iff`, `k215_std_iff`).
-/

namespace Exec

open WordProblem Tang QuiverMutation

/-! ## Presentations -/

section Pres

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- (B) source quiver: Tang's quiver of the two-generator presentation. -/
def srcQB : Mat (NT (twoGenRels rels)) := quiverOf _ (XT _)

/-- (B) target quiver. -/
def tgtQB (u : WordProblem.Word k) : Mat (NT (twoGenRels rels)) :=
  quiverOf _ (YT _ (twoGenWord u))

theorem isTrivial_iff_mutEquivB (u : WordProblem.Word k) :
    IsTrivial rels u ↔ MutEquiv (srcQB rels) (tgtQB rels u) :=
  (isTrivial_twoGen_iff rels u).symm.trans (isTrivial_iff_mutEquiv _ _)

/-- (A)+(B) source quiver: the slim quiver of the two-generator presentation. -/
def srcQ2 : Mat (NTS (twoGenRels rels)) := quiverOfS _ (XT _)

/-- (A)+(B) target quiver. -/
def tgtQ2 (u : WordProblem.Word k) : Mat (NTS (twoGenRels rels)) :=
  quiverOfS _ (YT _ (twoGenWord u))

/-- **`u = 1` in the presented group iff the two (A)+(B) quivers are mutation equivalent.** -/
theorem isTrivial_iff_mutEquiv2 (u : WordProblem.Word k) :
    IsTrivial rels u ↔ MutEquiv (srcQ2 rels) (tgtQ2 rels u) :=
  (isTrivial_twoGen_iff rels u).symm.trans (isTrivial_iff_mutEquivS _ _)

theorem mT_twoGen : mT (twoGenRels rels) = 8 * (1 + rels.length) := by
  rw [mT_eq, twoGenRels_length]

/-- The size of the (A)+(B) quivers: `400 r + 452`. -/
theorem NTS_twoGen : NTS (twoGenRels rels) = 400 * rels.length + 452 := by
  rw [NTS_eq, mT_twoGen]; ring

/-- The size of the (B) quivers. -/
theorem NT_twoGen : NT (twoGenRels rels) = ntOf (8 * (1 + rels.length)) := by
  rw [NT_eq, mT_twoGen]

end Pres

/-! ## TM0 tables -/

section TM0

variable (T : UnivTable)

/-- (A): slim quivers of the presentation of `simMachine T`. -/
theorem halts_iff_mutEquivS (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (quiverOfS (presRels (simMachine T)) (XT _))
      (quiverOfS (presRels (simMachine T))
        (YT _ (commWord (simMachine T).quads.length (stD T 0) (tapeVal T l)))) :=
  (sim_halts_iff T l hl).symm.trans
    ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquivS _ _))

theorem NS_eq : NTS (presRels (simMachine T)) =
    50 * ((4 + 2 * ((3 * T.nQ + 2) * (T.nS + 1) + 4)) * (1 + (4 * ((3 * T.nQ + 2) * (T.nS + 1)) + 2)))
      + 52 := by
  rw [NTS_eq, mT_eq, presRels_length, quads_length]

/-- (A)+(B). -/
theorem halts_iff_mutEquivAB (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQ2 (presRels (simMachine T)))
      (tgtQ2 (presRels (simMachine T))
        (commWord (simMachine T).quads.length (stD T 0) (tapeVal T l))) :=
  (sim_halts_iff T l hl).symm.trans
    ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquiv2 _ _))

/-- The size of the (A)+(B) quivers of a TM0 table: `1600 q + 1252`. -/
theorem NAB_eq :
    NTS (twoGenRels (presRels (simMachine T))) = 1600 * ((3 * T.nQ + 2) * (T.nS + 1)) + 1252 := by
  rw [NTS_twoGen, presRels_length, quads_length]; ring

end TM0

/-! ## Standard machines: (A)+(B)+(C) -/

section Std

variable (T : StdTM)

/-- The (A)+(B)+(C) source quiver of the standard machine `T` (computable). -/
def srcQuiverStd : Mat (NTS (twoGenRels (presRels (StdSim.simStd T)))) :=
  srcQ2 (presRels (StdSim.simStd T))

/-- The (A)+(B)+(C) target quiver of `T` on the tape `l` (computable). -/
def tgtQuiverStd (l : List ℕ) : Mat (NTS (twoGenRels (presRels (StdSim.simStd T)))) :=
  tgtQ2 (presRels (StdSim.simStd T))
    (commWord (StdSim.simStd T).quads.length (StdSim.stD T 0) (StdSim.tapeValS T l))

/-- **A standard machine halts iff its two (A)+(B)+(C) quivers are mutation equivalent.** -/
theorem std_halts_iff_mutEquiv (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQuiverStd T) (tgtQuiverStd T l) :=
  (StdSim.simStd_halts_iff T l hl).symm.trans
    ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquiv2 _ _))

/-- **The size of the (A)+(B)+(C) quivers: `3200 (Q + 1)(nS + 1) + 1252`.** -/
theorem NStd_eq :
    NTS (twoGenRels (presRels (StdSim.simStd T))) = 3200 * ((T.nQ + 1) * (T.nS + 1)) + 1252 := by
  rw [NTS_twoGen, presRels_length, StdSim.simStd_quads_length]; ring

end Std

/-! ## The headline instances -/

/-- **Antihydra halts iff two explicit `68452 × 68452` quivers are mutation equivalent.** -/
theorem antihydraM_halts_iff :
    antihydraTM.Halts [] ↔ MutEquiv (srcQuiverStd antihydraTM) (tgtQuiverStd antihydraTM []) :=
  std_halts_iff_mutEquiv antihydraTM [] (by simp)

theorem antihydraM_N : NTS (twoGenRels (presRels (StdSim.simStd antihydraTM))) = 68452 := by
  rw [NStd_eq]; rfl

/-- The same for the committed TM0 table `antihydra`. -/
theorem antihydra_halts_iffM :
    antihydra.Halts [] ↔ MutEquiv (srcQuiverStd antihydraTM) (tgtQuiverStd antihydraTM []) :=
  antihydra_std_iff.symm.trans antihydraM_halts_iff

/-- **K211 halts iff two explicit `2046052 × 2046052` quivers are mutation equivalent.** With the
external theorem "K211 halts ⟺ ZFC is inconsistent" (`Exec/ZFMachine.lean`), the two quivers are
mutation equivalent iff ZFC is inconsistent. -/
theorem k211M_halts_iff :
    k211TM.Halts [] ↔ MutEquiv (srcQuiverStd k211TM) (tgtQuiverStd k211TM []) :=
  std_halts_iff_mutEquiv k211TM [] (by simp)

theorem k211M_N : NTS (twoGenRels (presRels (StdSim.simStd k211TM))) = 2046052 := by
  rw [NStd_eq]; rfl

/-- The same for the committed TM0 table `zfTable`. -/
theorem zf_halts_iffM :
    zfTable.Halts [] ↔ MutEquiv (srcQuiverStd k211TM) (tgtQuiverStd k211TM []) :=
  k211_std_iff.symm.trans k211M_halts_iff

/-- **K215 halts iff two explicit `2084452 × 2084452` quivers are mutation equivalent.** -/
theorem k215M_halts_iff :
    k215TM.Halts [] ↔ MutEquiv (srcQuiverStd k215TM) (tgtQuiverStd k215TM []) :=
  std_halts_iff_mutEquiv k215TM [] (by simp)

theorem k215M_N : NTS (twoGenRels (presRels (StdSim.simStd k215TM))) = 2084452 := by
  rw [NStd_eq]; rfl

/-- The same for the committed TM0 table `zfTable215`. -/
theorem zf215_halts_iffM :
    zfTable215.Halts [] ↔ MutEquiv (srcQuiverStd k215TM) (tgtQuiverStd k215TM []) :=
  k215_std_iff.symm.trans k215M_halts_iff

/- Cross-check against BLUEPRINT-S §5.3 (closed forms, instant): the (A)+(B) sizes of the committed
TM0 tables (Antihydra `270052`, K211 `9169252`, K215 `9342052`) and the (A)+(B)+(C) sizes. -/
#eval [1600 * ((3 * antihydra.nQ + 2) * (antihydra.nS + 1)) + 1252,
  1600 * ((3 * zfTable.nQ + 2) * (zfTable.nS + 1)) + 1252,
  1600 * ((3 * zfTable215.nQ + 2) * (zfTable215.nS + 1)) + 1252]
#eval [3200 * ((antihydraTM.nQ + 1) * (antihydraTM.nS + 1)) + 1252,
  3200 * ((k211TM.nQ + 1) * (k211TM.nS + 1)) + 1252,
  3200 * ((k215TM.nQ + 1) * (k215TM.nS + 1)) + 1252]

end Exec

/-
Axiom check (`lean/scratch-SE/Axioms.lean`, 2026-11-30): `isTrivial_iff_mutEquivB`,
`isTrivial_iff_mutEquiv2`, `halts_iff_mutEquivS`, `NS_eq`, `halts_iff_mutEquivAB`, `NAB_eq`,
`std_halts_iff_mutEquiv`, `NStd_eq`, `antihydraM_halts_iff`, `antihydraM_N`, `antihydra_halts_iffM`,
`k211M_halts_iff`, `k211M_N`, `zf_halts_iffM`, `k215M_halts_iff`, `k215M_N`, `zf215_halts_iffM`
depend on [propext, Classical.choice, Quot.sound]; `NTS_twoGen` on [propext, Quot.sound].
-/
