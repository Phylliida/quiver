import QuiverMutation.WordProblem.SimulateStd
import QuiverMutation.Exec.StdMachines

/-!
# Per-program instances through standard machines (reduction (C) alone)

`docs/size-reduction/BLUEPRINT-S.md`, §4 and the "C" rows of §5.3. For a standard machine
`T : StdTM`, `StdSim.simStd T` (`WordProblem/SimulateStd.lean`) replaces `simMachine` of a TM0 table:
`(2 nQ + 2)(nS + 1)` quadruples instead of `(3 nQ' + 2)(nS + 1)` with `nQ' = 3 nQ`.

* `std_halts_iff_mutEquivC`: `T.Halts l ↔ MutEquiv (srcQuiverC T) (tgtQuiverC T l)`, chaining
  `StdSim.simStd_halts_iff` (S-C2), `WordProblem.isTrivial_commWord` (N7) and
  `Tang.isTrivial_iff_mutEquiv` (Q11);
* `sizesC_spec : sizesDefC T = sizesOfC T.nQ T.nS` (closed forms, instant `#eval`);
* Antihydra, K211, K215 (`antihydraTM`, `k211TM`, `k215TM` of `Exec/StdMachines.lean`): the theorems
  and their exact sizes, equal to the "C" rows of BLUEPRINT-S §5.3.

The names carry a `C` suffix; the combined (A)+(B)+(C) statements of §5.2 (S-E1) are separate.
-/

namespace Exec

open WordProblem Tang QuiverMutation

/-- **Per-program reduction for standard machines**: `T` halts on `l` iff the two instance quivers
of the presentation of `simStd T` are mutation equivalent. -/
theorem std_halts_iff_mutEquivC (T : StdTM) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (quiverOf (presRels (StdSim.simStd T)) (XT _))
      (quiverOf (presRels (StdSim.simStd T))
        (YT _ (commWord (StdSim.simStd T).quads.length (StdSim.stD T 0) (StdSim.tapeValS T l)))) :=
  (StdSim.simStd_halts_iff T l hl).symm.trans
    ((isTrivial_commWord _ _ _).symm.trans (isTrivial_iff_mutEquiv _ _))

/-- The source quiver of the standard machine `T` (computable). -/
def srcQuiverC (T : StdTM) : Mat (NT (presRels (StdSim.simStd T))) :=
  quiverOf (presRels (StdSim.simStd T)) (XT _)

/-- The target quiver of `T` on the tape `l` (computable). -/
def tgtQuiverC (T : StdTM) (l : List ℕ) : Mat (NT (presRels (StdSim.simStd T))) :=
  quiverOf (presRels (StdSim.simStd T))
    (YT _ (commWord (StdSim.simStd T).quads.length (StdSim.stD T 0) (StdSim.tapeValS T l)))

theorem std_halts_iff_mutEquivC' (T : StdTM) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQuiverC T) (tgtQuiverC T l) :=
  std_halts_iff_mutEquivC T l hl

/-! ### Sizes -/

/-- The closed forms for a standard machine with `Q` states and `nS` symbols. -/
def sizesOfC (Q nS : ℕ) : Sizes :=
  let quads := (2 * Q + 2) * (nS + 1)
  let k := quads + 4
  let R := 4 * quads + 2
  let m := (4 + 2 * k) * (1 + R)
  ⟨Q, nS, nS + Q + 3, quads, k, R, m, ntOf m⟩

/-- The sizes as defined. -/
def sizesDefC (T : StdTM) : Sizes :=
  ⟨T.nQ, T.nS, (StdSim.simStd T).M, (StdSim.simStd T).quads.length,
    (StdSim.simStd T).quads.length + 4, (presRels (StdSim.simStd T)).length,
    mT (presRels (StdSim.simStd T)), NT (presRels (StdSim.simStd T))⟩

/-- **The closed forms are the sizes.** -/
theorem sizesC_spec (T : StdTM) : sizesDefC T = sizesOfC T.nQ T.nS := by
  simp only [sizesDefC, sizesOfC, NT_eq, mT_eq, presRels_length, StdSim.simStd_quads_length]
  rfl

/-! ### Antihydra, K211, K215 -/

/-- **Antihydra halts iff its two (C) quivers are mutation equivalent.** -/
theorem antihydraTM_halts_iff_mutEquivC :
    antihydraTM.Halts [] ↔ MutEquiv (srcQuiverC antihydraTM) (tgtQuiverC antihydraTM []) :=
  std_halts_iff_mutEquivC' antihydraTM [] (by simp)

theorem antihydraTM_sizesC :
    sizesDefC antihydraTM = ⟨6, 2, 11, 42, 46, 170, 16416, 4313107100⟩ := by
  rw [sizesC_spec]; rfl

/-- **K211 halts iff its two (C) quivers are mutation equivalent.** -/
theorem k211TM_halts_iff_mutEquivC :
    k211TM.Halts [] ↔ MutEquiv (srcQuiverC k211TM) (tgtQuiverC k211TM []) :=
  std_halts_iff_mutEquivC' k211TM [] (by simp)

theorem k211TM_sizesC :
    sizesDefC k211TM = ⟨212, 2, 217, 1278, 1282, 5114, 13135320, 2760587181134732⟩ := by
  rw [sizesC_spec]; rfl

/-- **K215 halts iff its two (C) quivers are mutation equivalent.** -/
theorem k215TM_halts_iff_mutEquivC :
    k215TM.Halts [] ↔ MutEquiv (srcQuiverC k215TM) (tgtQuiverC k215TM []) :=
  std_halts_iff_mutEquivC' k215TM [] (by simp)

theorem k215TM_sizesC :
    sizesDefC k215TM = ⟨216, 2, 221, 1302, 1306, 5210, 13631976, 2973293432455340⟩ := by
  rw [sizesC_spec]; rfl

/- Closed forms (instant), and a cross-check of the quadruple count of Antihydra by evaluating the
definition (`42`). -/
#eval [sizesOfC antihydraTM.nQ antihydraTM.nS, sizesOfC k211TM.nQ k211TM.nS,
  sizesOfC k215TM.nQ k215TM.nS]
#eval (StdSim.simStd antihydraTM).quads.length

end Exec

/-
Axiom check (`lean/scratch-SC/Axioms2.lean`, 2026-11-30): `std_halts_iff_mutEquivC`, `sizesC_spec`,
`antihydraTM_halts_iff_mutEquivC`, `antihydraTM_sizesC`, `k211TM_halts_iff_mutEquivC`,
`k211TM_sizesC`, `k215TM_halts_iff_mutEquivC`, `k215TM_sizesC` depend on
[propext, Classical.choice, Quot.sound].
-/
