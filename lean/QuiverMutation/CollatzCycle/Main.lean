import QuiverMutation.CollatzCycle.Sim
import QuiverMutation.Exec.PerProgramSC2
import QuiverMutation.Exec.PerProgramSC
import QuiverMutation.Exec.PerProgramM

/-!
# A 16-state machine and two quivers for the existence of a nontrivial Collatz cycle

**Source.** The machine `cycle16TM` (`CollatzCycle/Machine.lean`) is the 16-state binary "Collatz cycle detector"
of `github.com/Mira-Cult/math` (`src/turing-machines/collatz/cycle16/`), adapted there from Charlie Reams's 23-state
weak-Collatz machine (`github.com/calr3/tinycryptids`, `weakcollatz`). The table is transcribed; the proofs in
`QuiverMutation/CollatzCycle/` are our own (rounds `CollatzCycle/Arith.lean`, simulation `CollatzCycle/Sim.lean`).

* **`cycle16_halts_iff`**: `cycle16TM` halts on the blank tape iff there is a nontrivial positive Collatz cycle:
  `∃ n k, 0 < n ∧ 0 < k ∧ collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4` (`Collatz.collatz`, `n ↦ n/2` or `3n+1`);
  `cycle16_halts_iff_shortcut` is the same for the shortcut map `T` (`∃ n ≥ 3, ∃ k > 0, T^[k] n = n`).
* **`collatzCycle_iff_mutEquiv`**: a nontrivial positive Collatz cycle exists iff the two explicit computable stage-2
  quivers `srcQuiverSC2 cycle16TM`, `tgtQuiverSC2 cycle16TM []` are mutation equivalent; **`cycle16SC2_N`**: they
  are `9868 × 9868` (`192 · 17 · 3 + 76`, `Exec/PerProgramSC2.lean`).
* The same through the other per-program pipelines: stage 1 (`9871`), mirrored (`24670`), (A)+(B)+(C)
  (`164452`), and (C) alone.
* `cycle16Z_halts_iff_collatz`: the same for the literal table with the halting state `Z` (`0RZ`, 26 state labels
  `A … Z`; `cycle16Z_halts_iff` in `CollatzCycle/Machine.lean`).
-/

namespace CollatzCycle

open WordProblem Exec Tang QuiverMutation

/-! ### Rounds as a refinement of the machine -/

/-- Rounds `(M, v)` (with `2 ≤ M`, `1 ≤ v ≤ M`) are the configurations `cfgC M v`; the halted round is any
halting configuration. -/
def MTr : Option (ℕ × ℕ) → ACfg → Prop
  | none, c => astep cycle16TM c = none
  | some (M, v), c => c = cfgC M v ∧ 2 ≤ M ∧ 1 ≤ v ∧ v ≤ M

/-- **One round step is one or more machine steps; the halting round reaches a halting configuration.** -/
theorem mstep_respects : StateTransition.Respects mstep (astep cycle16TM) MTr := by
  intro a c hac
  rcases a with _ | ⟨M, v⟩
  · exact hac
  obtain ⟨rfl, hM, hv1, hvM⟩ := hac
  by_cases h1 : v = 1
  · subst h1
    have hm : mstep (some (M, 1)) = some (some (M + 1, M + 1)) := by simp [mstep]
    rw [hm]
    refine ⟨cfgC (M + 1) (M + 1), ⟨rfl, by omega, by omega, le_rfl⟩, ?_⟩
    rw [cfgC_succ]
    exact Relation.TransGen.head' (astep_cfgC_one (by omega)) (fromP (by omega) (by omega) (by omega))
  have hv2 : 2 ≤ v := by omega
  have hout := round hv2 hvM
  have hfirst := astep_cfgC (M := M) (by omega) hv2
  rcases lt_trichotomy (sc v) M with h2 | h2 | h2
  · have hm : mstep (some (M, v)) = some (some (M, sc v)) := by simp [mstep, h1, h2]
    rw [hm]
    exact ⟨cfgC M (sc v), ⟨rfl, hM, sc_pos (by omega), by omega⟩,
      Relation.TransGen.head' hfirst (hout.1 (by exact_mod_cast h2))⟩
  · have hm : mstep (some (M, v)) = some none := by simp [mstep, h1, h2]
    rw [hm]
    obtain ⟨c', hc', hn⟩ := hout.2.1 (by exact_mod_cast h2)
    exact ⟨c', hn, Relation.TransGen.head' hfirst hc'⟩
  · have hm : mstep (some (M, v)) = some (some (M + 1, M + 1)) := by
      simp [mstep, h1, show ¬sc v < M by omega, show sc v ≠ M by omega]
    rw [hm]
    refine ⟨cfgC (M + 1) (M + 1), ⟨rfl, by omega, by omega, le_rfl⟩, ?_⟩
    rw [cfgC_succ]
    exact Relation.TransGen.head' hfirst (hout.2.2 (by exact_mod_cast h2))

/-- From the blank tape, four steps reach the round `(2, 2)`. -/
theorem init_reaches : RR ⟨0, 0, fun _ => 0⟩ (cfgC 2 2) :=
  -- A: `1RP`
  rstep (s := 0) 1 (holes 2 1 1) rfl rfl rfl (by hu) <|
  -- P: `0LC`
  rstep_same (s := 0) 0 (by hv) rfl (by simp) <|
  -- C: `1LC`
  rstep_same (s := 1) (-1) (by hv) rfl (by simp) <|
  -- C: `0RD`
  rstep_same (s := 0) 0 (by hv) rfl (by simp) <|
  by
    rw [cfgC, holes_eq (show (1 : ℤ) = ((2 : ℕ) : ℤ) - 1 by norm_num) rfl,
      holes_eq rfl (show (1 : ℤ) = ((2 : ℕ) : ℤ) - 1 by norm_num)]
    exact Relation.ReflTransGen.refl

/-- From the blank tape the machine halts iff the rounds from `(2, 2)` halt. -/
theorem aeval_iff_mstep :
    (StateTransition.eval (astep cycle16TM) ⟨0, 0, fun _ => 0⟩).Dom ↔
      (StateTransition.eval mstep (some (2, 2))).Dom := by
  rw [StateTransition.reaches_eval init_reaches]
  exact StateTransition.tr_eval_dom mstep_respects ⟨rfl, le_rfl, by norm_num, le_rfl⟩

/-! ### The headline theorems -/

/-- **The 16-state machine halts iff the shortcut Collatz map `T` has a periodic point `n ≥ 3`.** -/
theorem cycle16_halts_iff_shortcut :
    cycle16TM.Halts [] ↔ ∃ n k : ℕ, 3 ≤ n ∧ 0 < k ∧ sc^[k] n = n :=
  (halts_iff_aeval _).trans (aeval_iff_mstep.trans mstep_dom_iff)

/-- **The 16-state Collatz-cycle machine** (Mira-Cult/math, adapted from C. Reams; our proof) **halts on the blank
tape iff there is a nontrivial positive Collatz cycle**: a positive `n ∉ {1, 2, 4}` with `collatz^[k] n = n` for
some `k > 0`. -/
theorem cycle16_halts_iff :
    cycle16TM.Halts [] ↔
      ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ Collatz.collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 :=
  cycle16_halts_iff_shortcut.trans shortcutCycle_iff

/-- The same for the literal table with the halting state `Z` (`cycle16ZTM`, `cycle16Z_halts_iff`). -/
theorem cycle16Z_halts_iff_collatz :
    cycle16ZTM.Halts [] ↔
      ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ Collatz.collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 :=
  cycle16Z_halts_iff.trans cycle16_halts_iff

/-- **The 16-state machine halts iff its two stage-2 quivers are mutation equivalent.** -/
theorem cycle16SC2_halts_iff :
    cycle16TM.Halts [] ↔ MutEquiv (srcQuiverSC2 cycle16TM) (tgtQuiverSC2 cycle16TM []) :=
  std_halts_iff_mutEquivSC2 cycle16TM [] (by simp)

/-- **The stage-2 quivers are `9868 × 9868`** (`192 · (16 + 1)(2 + 1) + 76`). -/
theorem cycle16SC2_N : NSC2 (twoGenRels (presRels (StdSim.simStd cycle16TM))) = 9868 := by
  rw [NStdSC2_eq]; rfl

/-- **A nontrivial positive Collatz cycle exists iff two explicit computable `9868 × 9868` quivers are mutation
equivalent** (`cycle16SC2_N`). -/
theorem collatzCycle_iff_mutEquiv :
    (∃ n k : ℕ, 0 < n ∧ 0 < k ∧ Collatz.collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) ↔
      MutEquiv (srcQuiverSC2 cycle16TM) (tgtQuiverSC2 cycle16TM []) :=
  cycle16_halts_iff.symm.trans cycle16SC2_halts_iff

/-! ### The other per-program pipelines -/

/-- Stage 1 of the self-cancelling architecture (`Exec/PerProgramSC.lean`): `9871 × 9871`. -/
theorem collatzCycle_iff_mutEquivSC1 :
    (∃ n k : ℕ, 0 < n ∧ 0 < k ∧ Collatz.collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) ↔
      MutEquiv (srcQuiverSC cycle16TM) (tgtQuiverSC cycle16TM []) :=
  cycle16_halts_iff.symm.trans (std_halts_iff_mutEquivSC1 cycle16TM [] (by simp))

theorem cycle16SC1_N : NSC1 (twoGenRels (presRels (StdSim.simStd cycle16TM))) = 9871 := by
  rw [NStdSC1_eq]; rfl

/-- The mirrored architecture (`Exec/PerProgramM.lean`): `24670 × 24670`. -/
theorem collatzCycle_iff_mutEquivM :
    (∃ n k : ℕ, 0 < n ∧ 0 < k ∧ Collatz.collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) ↔
      MutEquiv (srcQuiverM cycle16TM) (tgtQuiverM cycle16TM []) :=
  cycle16_halts_iff.symm.trans (std_halts_iff_mutEquivM cycle16TM [] (by simp))

theorem cycle16M_N : NM (twoGenRels (presRels (StdSim.simStd cycle16TM))) = 24670 := by
  rw [NStdM_eq]; rfl

/-- The (A)+(B)+(C) quivers (`Exec/PerProgramS.lean`): `164452 × 164452`. -/
theorem collatzCycle_iff_mutEquivS :
    (∃ n k : ℕ, 0 < n ∧ 0 < k ∧ Collatz.collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) ↔
      MutEquiv (srcQuiverStd cycle16TM) (tgtQuiverStd cycle16TM []) :=
  cycle16_halts_iff.symm.trans (std_halts_iff_mutEquiv cycle16TM [] (by simp))

theorem cycle16S_N : NTS (twoGenRels (presRels (StdSim.simStd cycle16TM))) = 164452 := by
  rw [NStd_eq]; rfl

/-- Reduction (C) alone (`Exec/PerProgramC.lean`). -/
theorem collatzCycle_iff_mutEquivC :
    (∃ n k : ℕ, 0 < n ∧ 0 < k ∧ Collatz.collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) ↔
      MutEquiv (srcQuiverC cycle16TM) (tgtQuiverC cycle16TM []) :=
  cycle16_halts_iff.symm.trans (std_halts_iff_mutEquivC' cycle16TM [] (by simp))

theorem cycle16_sizesC :
    sizesDefC cycle16TM = ⟨16, 2, 21, 102, 106, 410, 88776, 126106130540⟩ := by
  rw [sizesC_spec]; rfl

end CollatzCycle
