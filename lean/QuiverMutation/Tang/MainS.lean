import QuiverMutation.Tang.Main
import QuiverMutation.Tang.ComputabilityS
import QuiverMutation.WordProblem.TwoGen
import QuiverMutation.Exec.PerProgram

/-!
# Undecidability with the smaller universal quivers (size reduction, milestone S-A7, part 2)

`docs/size-reduction/BLUEPRINT-S.md`, §5.2 (S-A7). Slim and slim-two-generator analogues of the
Track Q exports of `Tang/Main.lean` (`tangN`, `tangB0`, `tangQuiver`, …):

* reduction (A) alone: `tangNA = NTS nbRels`, `tangB0A`, `tangQuiverA`, `tangQuiverA_spec`,
  `tangQuiverA_computable`, `mutEquiv_undecidableA`;
* reductions (A) + (B): the universal presentation is first moved to two generators
  (`WordProblem.twoGenRels`, `isTrivial_twoGen_iff`), then the slim instance is taken:
  `tangNS = NTS (twoGenRels nbRels)`, `tangB0S`, `tangQuiverS`, **`tangQuiverS_spec`**,
  **`tangQuiverS_computable`**, **`mutEquiv_undecidableS`**, `mutEquiv_reCompleteS`,
  **`exists_undecidable_sourceS`**;
* sizes: `tangNS_eq : tangNS = 1600 · ((3 nQ + 2)(nS + 1)) + 1252` for the universal table, with
  `univTable_nS : univTable.nS = 1250`, hence `tangNS_eq' : tangNS = 6004800 · nQ + 4004452`, where
  `nQ = univTable.nQ = (Exec.S₀L Exec.univCodeE).length` (`univTable_nQ`). With `nQ = 416006`
  (computed by `#eval`, milestone E4) this is **2,498,036,833,252** (`tangNS_of_nQ`); the full
  instance has `≈ 6.08 · 10³⁹` vertices. The number `416006` itself is not proved here: its kernel
  evaluation needs the deduplication of the 16,817 TM2 labels of `univCodeE` (see the note at the
  end of the file).
-/

namespace Tang

open QuiverMutation WordProblem

/-! ### Words on two generators are computable -/

theorem primrec_twoGenWord (k : ℕ) : Primrec (twoGenWord : Word k → Word 2) := by
  have h : Primrec fun p : Fin k × Bool =>
      if p.2 then wW (p.1.val + 1) else invWord (wW (p.1.val + 1)) := Primrec.dom_finite _
  exact (Primrec.list_flatMap Primrec.id (h.comp Primrec.snd).to₂).of_eq fun u => rfl

/-! ### Reduction (A): the slim universal instance -/

/-- The size of the slim universal quiver. -/
def tangNA : ℕ := NTS nbRels

/-- The fixed slim source quiver. -/
def tangB0A : Mat tangNA := quiverOfS nbRels (XT _)

/-- The slim quiver encoding "program `c` halts on input `n`". -/
def tangQuiverA (c : Nat.Partrec.Code) (n : ℕ) : Mat tangNA := quiverOfS nbRels (YT _ (nbWord c n))

theorem tangB0A_skew : IsSkew tangB0A := quiverOfS_skew _ _

theorem tangQuiverA_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ MutEquiv tangB0A (tangQuiverA c n) :=
  (nbWord_spec c n).trans (isTrivial_iff_mutEquivS _ _)

theorem tangQuiverA_computable : Computable₂ tangQuiverA :=
  (primrec_quiverOfS_YT nbRels).to_comp.comp₂ nbWord_computable

theorem mutEquiv_undecidableA : ¬ ComputablePred (fun B : Mat tangNA => MutEquiv tangB0A B) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀
      (fun B : Mat tangNA => MutEquiv tangB0A B) :=
    ⟨fun c => tangQuiverA c 0, tangQuiverA_computable.comp Computable.id (Computable.const 0),
      fun c => tangQuiverA_spec c 0⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred h)

/-! ### Reductions (A) + (B): the slim two-generator universal instance -/

/-- The universal presentation on two generators. -/
def tangRels2 : List (Word 2) := twoGenRels nbRels

/-- The size of the slim two-generator universal quiver. -/
def tangNS : ℕ := NTS tangRels2

/-- The fixed source quiver. -/
def tangB0S : Mat tangNS := quiverOfS tangRels2 (XT _)

/-- The quiver encoding "program `c` halts on input `n`". -/
def tangQuiverS (c : Nat.Partrec.Code) (n : ℕ) : Mat tangNS :=
  quiverOfS tangRels2 (YT _ (twoGenWord (nbWord c n)))

theorem tangB0S_skew : IsSkew tangB0S := quiverOfS_skew _ _

theorem tangQuiverS_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ MutEquiv tangB0S (tangQuiverS c n) :=
  (nbWord_spec c n).trans ((isTrivial_twoGen_iff nbRels (nbWord c n)).symm.trans
    (isTrivial_iff_mutEquivS _ _))

theorem tangQuiverS_computable : Computable₂ tangQuiverS :=
  (primrec_quiverOfS_YT tangRels2).to_comp.comp₂
    ((primrec_twoGenWord nbGens).to_comp.comp₂ nbWord_computable)

theorem mutEquiv_undecidableS : ¬ ComputablePred (fun B : Mat tangNS => MutEquiv tangB0S B) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀
      (fun B : Mat tangNS => MutEquiv tangB0S B) :=
    ⟨fun c => tangQuiverS c 0, tangQuiverS_computable.comp Computable.id (Computable.const 0),
      fun c => tangQuiverS_spec c 0⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred h)

theorem mutEquiv_reCompleteS :
    REPred (fun B : Mat tangNS => MutEquiv tangB0S B) ∧
    ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (fun B : Mat tangNS => MutEquiv tangB0S B) := by
  refine ⟨rePred_mutEquiv tangB0S, fun A hA => ?_⟩
  let g : ℕ →. ℕ := fun n => (Part.assert (A n) fun _ => Part.some ()).map fun _ => 0
  have hg : Partrec g := Partrec.map hA (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨tangQuiverS c, tangQuiverS_computable.comp (Computable.const c) Computable.id,
    fun n => ?_⟩
  show A n ↔ MutEquiv tangB0S (tangQuiverS c n)
  rw [← tangQuiverS_spec, hc]
  simp [g, Part.assert]

theorem exists_undecidable_sourceS :
    ∃ (N : ℕ) (B₀ : Mat N), IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B) :=
  ⟨tangNS, tangB0S, tangB0S_skew, mutEquiv_undecidableS⟩

/-! ### Sizes -/

theorem univTable_nS : univTable.nS = 1250 := by
  rw [univTable, Exec.univTableE_eq]; rfl

theorem univTable_nQ : univTable.nQ = (Exec.S₀L Exec.univCodeE).length := by
  rw [univTable, Exec.univTableE_eq]; rfl

theorem nbRels_length :
    nbRels.length = 4 * ((3 * univTable.nQ + 2) * (univTable.nS + 1)) + 2 := by
  have h : nbRels.length = 4 * univMM.quads.length + 2 := Exec.presRels_length univMM
  rw [h, show univMM = simMachine univTable from rfl, Exec.quads_length]

/-- The size of the slim universal quiver (reduction (A)). -/
theorem tangNA_eq : tangNA = 50 * ((4 + 2 * nbGens) * (1 + nbRels.length)) + 52 := by
  rw [tangNA, NTS_eq, Exec.mT_eq]

/-- **The size of the slim two-generator universal quiver** (reductions (A) + (B)). -/
theorem tangNS_eq : tangNS = 1600 * ((3 * univTable.nQ + 2) * (univTable.nS + 1)) + 1252 := by
  rw [tangNS, NTS_eq, tangRels2, Exec.mT_eq, twoGenRels_length, nbRels_length]
  ring

theorem tangNS_eq' : tangNS = 6004800 * univTable.nQ + 4004452 := by
  rw [tangNS_eq, univTable_nS]; ring

/-- With the number of states `416006` of the universal table (computed by `#eval`, milestone E4),
the slim two-generator universal quiver has `2,498,036,833,252` vertices. -/
theorem tangNS_of_nQ (h : univTable.nQ = 416006) : tangNS = 2498036833252 := by
  rw [tangNS_eq', h]

end Tang

/-
Note on `univTable.nQ = 416006` (2026-11-30). `#eval (Exec.S₀L Exec.univCodeE).length` returns
`416006` in 52 s (`lean/scratch-SA/NQEval.lean`). The kernel proof `by decide`
(`lean/scratch-SA/NQKernel.lean`, `maxHeartbeats 0`) had not finished after 20 minutes (26 GB): the
list involves `List.dedup` of 16,817 TM2 labels (`Exec/Supports.lean`). Hence the exact number is
stated as `tangNS_of_nQ` and as the closed form `tangNS_eq'`; no `native_decide` is used.

Axiom check (`lean/scratch-SA/AxiomsA7.lean`, 2026-11-30): `primrec_twoGenWord`, `tangQuiverA_spec`,
`tangQuiverA_computable`, `mutEquiv_undecidableA`, `tangB0S_skew`, `tangQuiverS_spec`,
`tangQuiverS_computable`, `mutEquiv_undecidableS`, `mutEquiv_reCompleteS`,
`exists_undecidable_sourceS`, `univTable_nS`, `tangNS_eq`, `tangNS_eq'`, `tangNS_of_nQ` depend on
[propext, Classical.choice, Quot.sound].
-/
