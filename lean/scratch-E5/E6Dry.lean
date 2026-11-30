import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import QuiverMutation.WordProblem.Simulate
import QuiverMutation.WordProblem.Presentation
import QuiverMutation.WordProblem.Computability
import QuiverMutation.Tang.InstanceIff
import QuiverMutation.Tang.Computability
import QuiverMutation.Exec.Table

/-! Dry run of E6: the bodies of WordProblem/Main.lean and Tang/Main.lean with
`univTable := Exec.univTableE` and without `noncomputable`. -/

namespace E6Dry
open WordProblem

def univTable : UnivTable := Exec.univTableE
theorem univTable_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ univTable.Halts (univTable.input (Nat.pair (Encodable.encode c) n)) :=
  Exec.univTableE_spec c n

def univMM : ModMachine := simMachine univTable
def nbGens : ℕ := univMM.quads.length + 4
def nbRels : List (Word nbGens) := presRels univMM
def nbWord (c : Nat.Partrec.Code) (n : ℕ) : Word nbGens :=
  commWord univMM.quads.length (stD univTable 0)
    (tapeVal univTable (univTable.input (Nat.pair (Encodable.encode c) n)))

theorem nbWord_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ IsTrivial nbRels (nbWord c n) :=
  (univTable_spec c n).trans ((sim_halts_iff univTable _ (input_lt univTable _)).symm.trans
    (isTrivial_commWord univMM _ _).symm)

theorem nbWord_computable : Computable₂ nbWord := by
  have h : Primrec₂ nbWord :=
    (primrec_commWord univMM.quads.length).comp (Primrec.const (stD univTable 0))
      ((primrec_tapeVal univTable).comp ((primrec_input univTable).comp
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)))
  exact h.to_comp

open QuiverMutation Tang

def tangN : ℕ := NT nbRels
def tangB0 : Mat tangN := quiverOf nbRels (XT _)
def tangQuiver (c : Nat.Partrec.Code) (n : ℕ) : Mat tangN :=
  quiverOf nbRels (YT _ (nbWord c n))

theorem tangQuiver_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ MutEquiv tangB0 (tangQuiver c n) :=
  (nbWord_spec c n).trans (isTrivial_iff_mutEquiv _ _)

theorem tangQuiver_computable : Computable₂ tangQuiver :=
  (primrec_quiverOf_YT nbRels).to_comp.comp₂ nbWord_computable

theorem mutEquiv_undecidable : ¬ ComputablePred (fun B : Mat tangN => MutEquiv tangB0 B) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ (fun B : Mat tangN => MutEquiv tangB0 B) :=
    ⟨fun c => tangQuiver c 0, tangQuiver_computable.comp Computable.id (Computable.const 0),
      fun c => tangQuiver_spec c 0⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred h)

theorem novikovBoone : ∃ (k : ℕ) (rels : List (Word k)),
    ∀ A : ℕ → Prop, REPred A →
      ∃ f : ℕ → Word k, Computable f ∧ ∀ n, A n ↔ IsTrivial rels (f n) := by
  refine ⟨nbGens, nbRels, fun A hA => ?_⟩
  let g : ℕ →. ℕ := fun n => (Part.assert (A n) fun _ => Part.some ()).map fun _ => 0
  have hg : Partrec g := Partrec.map hA (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨nbWord c, nbWord_computable.comp (Computable.const c) Computable.id, fun n => ?_⟩
  rw [← nbWord_spec, hc]
  simp [g, Part.assert]

theorem tangB0_skew : IsSkew tangB0 :=
  quiverOf_skew _ _

theorem mutEquiv_reComplete :
    REPred (fun B : Mat tangN => MutEquiv tangB0 B) ∧
    ∀ A : ℕ → Prop, REPred A → ManyOneReducible A (fun B : Mat tangN => MutEquiv tangB0 B) := by
  refine ⟨rePred_mutEquiv tangB0, fun A hA => ?_⟩
  let g : ℕ →. ℕ := fun n => (Part.assert (A n) fun _ => Part.some ()).map fun _ => 0
  have hg : Partrec g := Partrec.map hA (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hg)
  refine ⟨tangQuiver c, tangQuiver_computable.comp (Computable.const c) Computable.id, fun n => ?_⟩
  show A n ↔ MutEquiv tangB0 (tangQuiver c n)
  rw [← tangQuiver_spec, hc]
  simp [g, Part.assert]

theorem exists_undecidable_source :
    ∃ (N : ℕ) (B₀ : Mat N), IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B) :=
  ⟨tangN, tangB0, tangB0_skew, mutEquiv_undecidable⟩

end E6Dry

#print axioms E6Dry.mutEquiv_undecidable
#print axioms E6Dry.mutEquiv_reComplete
#print axioms E6Dry.novikovBoone
#print axioms E6Dry.exists_undecidable_source
