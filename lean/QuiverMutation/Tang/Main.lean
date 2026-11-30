import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import QuiverMutation.Tang.InstanceIff
import QuiverMutation.Tang.Computability
import QuiverMutation.WordProblem.Main

/-!
# Track Q exports: mutation equivalence of quivers is undecidable (Tang)

The statements are those of `docs/tang-undecidability/INTERFACE.md` (Track Q), with `tangN`, `tangB0`,
`tangQuiver` as `noncomputable def` (the refinement accepted for Track N: the only noncomputable
ingredient is Track N's universal table; every construction here is a computable function of the
presentation and the word). Proofs follow `BLUEPRINT-Q.md` §2.9.5.

* `tangQuiver c n` is mutation equivalent to the fixed quiver `tangB0` iff program `c` halts on `n`
  (Track N's `nbWord_spec` + Tang's reduction `isTrivial_iff_mutEquiv`);
* `tangQuiver` is computable (`primrec_quiverOf_YT` ∘ `nbWord_computable`);
* hence mutation equivalence to `tangB0` is undecidable, and r.e.-complete.
-/

namespace Tang

open QuiverMutation

/-- The size of the fixed quiver. -/
noncomputable def tangN : ℕ := NT WordProblem.nbRels

/-- The fixed source quiver. -/
noncomputable def tangB0 : Mat tangN := quiverOf WordProblem.nbRels (XT _)

/-- The quiver encoding "program `c` halts on input `n`". -/
noncomputable def tangQuiver (c : Nat.Partrec.Code) (n : ℕ) : Mat tangN :=
  quiverOf WordProblem.nbRels (YT _ (WordProblem.nbWord c n))

theorem tangB0_skew : IsSkew tangB0 :=
  quiverOf_skew _ _

theorem tangQuiver_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ MutEquiv tangB0 (tangQuiver c n) :=
  (WordProblem.nbWord_spec c n).trans (isTrivial_iff_mutEquiv _ _)

theorem tangQuiver_computable : Computable₂ tangQuiver :=
  (primrec_quiverOf_YT WordProblem.nbRels).to_comp.comp₂ WordProblem.nbWord_computable

theorem mutEquiv_undecidable : ¬ ComputablePred (fun B : Mat tangN => MutEquiv tangB0 B) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ (fun B : Mat tangN => MutEquiv tangB0 B) :=
    ⟨fun c => tangQuiver c 0, tangQuiver_computable.comp Computable.id (Computable.const 0),
      fun c => tangQuiver_spec c 0⟩
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred h)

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

end Tang

/-
Axiom check (`lean/scratch-Q12/Axioms.lean`, 2026-11-29):
  'Tang.tangB0_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tang.tangQuiver_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tang.tangQuiver_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tang.mutEquiv_undecidable' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tang.mutEquiv_reComplete' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tang.exists_undecidable_source' depends on axioms: [propext, Classical.choice, Quot.sound]
The INTERFACE.md statements are restated verbatim there as `example`s and accepted.
-/
