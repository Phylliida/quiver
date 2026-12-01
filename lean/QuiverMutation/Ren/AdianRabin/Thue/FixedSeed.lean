/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/AdianRabin/Thue/FixedSeed.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

/-
Ported from `GroupUndecidability/Thue/FixedSeed.lean` in 32805433/Adian-Rabin,
commit fb4a401e8fbdba36e7b35c11fde2baa15592e185.
Port: module/public imports/exposed declarations, local import paths, and ite lemma names.
See `provenance.json` for source hashes and any additional API changes.
-/

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.AdianRabin.Machine.FixedTuringMachine
public import QuiverMutation.Ren.AdianRabin.Machine.SupportedTM1Thue
public import QuiverMutation.Ren.AdianRabin.Thue.FiniteReindex

@[expose] public section

set_option autoImplicit true

namespace Ren

namespace UniversalGroup
namespace FixedMachine

open Turing

/-- The canonical binary block code used to feed the finite Post bridge. -/
noncomputable def thueBinaryCode : TM1BinaryAdapter.Code TapeSymbol :=
  TM1BinaryAdapter.canonicalCode TapeSymbol

noncomputable abbrev ThueAlphabet (c : ToPartrec.Code) :=
  SupportedTM1Thue.Alphabet thueBinaryCode oneTapeProgram (oneTapeSupport c)

noncomputable def thuePostMachine (c : ToPartrec.Code) :
    PostMachine.Machine
      (TM0PostAdapter.Phase
        (SupportedTM1Thue.State thueBinaryCode oneTapeProgram
          (oneTapeSupport c))) := by
  letI : Inhabited OneTapeState := oneTapeStateInhabited c
  exact SupportedTM1Thue.postMachine thueBinaryCode oneTapeProgram
    (oneTapeSupport c) (oneTapeProgram_supports c)

noncomputable def thueSystem (c : ToPartrec.Code) :
    ThueSystem (ThueAlphabet c) :=
  PostMachine.system (thuePostMachine c)

noncomputable def thueStart (c : ToPartrec.Code) (input : List TapeSymbol) :
    List (ThueAlphabet c) := by
  letI : Inhabited OneTapeState := oneTapeStateInhabited c
  exact SupportedTM1Thue.start thueBinaryCode oneTapeProgram
    (oneTapeSupport c) (oneTapeProgram_supports c) input

theorem thue_iff_oneTape_eval_dom (c : ToPartrec.Code)
    (input : List TapeSymbol) :
    ThueEq (thueSystem c) (thueStart c input)
        (PostMachine.target : List (ThueAlphabet c)) ↔
      letI : Inhabited OneTapeState := oneTapeStateInhabited c
      (TM1.eval oneTapeProgram input).Dom := by
  let : Inhabited OneTapeState := oneTapeStateInhabited c
  exact SupportedTM1Thue.thue_iff_eval_dom thueBinaryCode oneTapeProgram
    (oneTapeSupport c) (oneTapeProgram_supports c) input

theorem thueSystem_finite (c : ToPartrec.Code) : (thueSystem c).Finite := by
  let : Inhabited OneTapeState := oneTapeStateInhabited c
  exact SupportedTM1Thue.system_finite thueBinaryCode oneTapeProgram
    (oneTapeSupport c) (oneTapeProgram_supports c)

noncomputable instance thueAlphabetFintype (c : ToPartrec.Code) :
    Fintype (ThueAlphabet c) := Fintype.ofFinite _

instance thueAlphabetNonempty (c : ToPartrec.Code) :
    Nonempty (ThueAlphabet c) := ⟨PostMachine.Symbol.leftMarker⟩

noncomputable instance thueAlphabetPrimcodable (c : ToPartrec.Code) :
    Primcodable (ThueAlphabet c) :=
  Primcodable.ofEquiv (Fin (Fintype.card (ThueAlphabet c)))
    (Fintype.equivFin (ThueAlphabet c))

theorem thueStart_computable (c : ToPartrec.Code) :
    Computable (thueStart c) := by
  let : Inhabited OneTapeState := oneTapeStateInhabited c
  exact SupportedTM1Thue.start_computable thueBinaryCode oneTapeProgram
    (oneTapeSupport c) (oneTapeProgram_supports c)

theorem thue_target_not_computable (c : ToPartrec.Code)
    (hc : ∀ n, (c.eval [n]).Dom ↔ (fixedUniversalEval n).Dom) :
    ¬ ComputablePred fun Q : List (ThueAlphabet c) =>
      ThueEq (thueSystem c) Q
        (PostMachine.target : List (ThueAlphabet c)) := by
  apply not_computablePred_of_manyOneReducible
    (oneTape_halting_not_computable c hc)
  exact ⟨thueStart c, thueStart_computable c,
    fun input => (thue_iff_oneTape_eval_dom c input).symm⟩

/-- A finite fixed-target Thue seed obtained from
Mathlib's universal partial-recursive evaluator and the explicit Post
simulation. -/
theorem exists_finiteFixedTargetSeed :
    Nonempty Thue.Matiyasevich1993.FiniteFixedTargetSeed := by
  obtain ⟨c, hc⟩ := exists_fixed_universal_code
  obtain ⟨seed, _, _⟩ :=
    Thue.Matiyasevich1993.FiniteReindex.seed_of_finite_system
      (thueSystem c) (thueSystem_finite c)
      (PostMachine.target : List (ThueAlphabet c))
      (thue_target_not_computable c hc)
  exact ⟨seed⟩

end FixedMachine
end UniversalGroup

end Ren
