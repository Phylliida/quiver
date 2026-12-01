/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Higman/Recognizer/CodeRecognizer.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Higman.Recognizer.Code
public import QuiverMutation.Ren.UniversalGroup.Simulator.Recognition.FiniteRank.Intersection
public import QuiverMutation.Ren.UniversalGroup.Higman.PositiveKernel

@[expose] public section

set_option autoImplicit true

namespace Ren

/-! The fixed-boundary code recognizer supplies the simulator's exact accepted set. -/
namespace UniversalGroup.HigmanCodeRecognizer
noncomputable section

variable {k r : ℕ} (I : HigmanCode.Input (Fin k) r) (u : ℕ)
  (W : CodeWords) (hF : ∀ i,ContainsBoth (W.F i)) (hE : ∀ i,ContainsBoth (W.E i))

def words : CodeWords := { W with P := I.marker u }

@[simp] theorem words_rules : (words I u W).rules=W.rules := rfl
@[simp] theorem words_marker : (words I u W).P=I.marker u := rfl

/-- The three compiler rules, the fixed-boundary marker, and the injected
conjugated input code form the simulator's full input data. -/
def data : HigmanSimulatorB.Data k where
  words := words I u W
  F_support := hF
  E_support := hE
  code := I.hom
  code_injective := I.hom_injective

theorem positive_eq (w : List (Fin k)) : HigmanCode.positive w=PositiveKernel.positive w :=
  (PositiveKernel.positive_eq_mk w).symm

/-- The group-theoretic accepted predicate has exactly the desired positive
fixed-boundary word interpretation. -/
theorem accepted_iff (g : FreeGroup (Fin k)) :
    HigmanSimulatorB.Accepted (data I u W hF hE) g ↔
      ∃ w : List (Fin k),g=PositiveKernel.positive w ∧
        PositiveEq W.rules (I.spelling u w) (I.marker u) := by
  constructor
  · rintro ⟨Q,hQ,hrec⟩
    have hQ' : I.hom g*CodeSubgroups.positiveFree (I.marker u)=CodeSubgroups.positiveFree Q := by
      simpa only [data,words,BorisovCStage.positiveFree_eq_eval,CodeSubgroups.positiveFree] using hQ
    obtain ⟨w,hg,hw⟩ := I.hom_mul_marker_positive u g Q hQ'
    refine ⟨w,hg.trans (positive_eq w),?_⟩
    simpa only [data,words,hw,CodeWords.rules] using hrec
  · rintro ⟨w,hg,hrec⟩
    refine ⟨I.spelling u w,?_,hrec⟩
    have h := I.positive_spelling u w
    rw [positive_eq,←hg] at h
    simpa only [data,words,BorisovCStage.positiveFree_eq_eval,CodeSubgroups.positiveFree] using h

/-- A literal recognizer for the positive word problem recognizes exactly
the positive elements of the kernel, including arbitrary signed outer inputs. -/
theorem accepted_iff_elements {G : Type*} [Group G] (π : FreeGroup (Fin k) →* G)
    (hrec : ∀ w : List (Fin k),
      PositiveEq W.rules (I.spelling u w) (I.marker u) ↔ π (PositiveKernel.positive w)=1)
    (g : FreeGroup (Fin k)) :
    HigmanSimulatorB.Accepted (data I u W hF hE) g ↔ g∈PositiveKernel.elements π := by
  rw [accepted_iff]
  constructor
  · rintro ⟨w,rfl,hw⟩
    exact ⟨w,rfl,(hrec w).mp hw⟩
  · rintro ⟨w,hw,hg⟩
    exact ⟨w,hw.symm,(hrec w).mpr (hw ▸ hg)⟩

end
end UniversalGroup.HigmanCodeRecognizer

end Ren
