import QuiverMutation.KLR.Explicit.Seed
import QuiverMutation.KLR.Explicit.Code

/-!
# The explicit Kegel–Li–Ren relators and the explicit undecidable 244-vertex quiver (KLR port, milestone B5)

New file (not backported). Kegel–Li–Ren's construction (`QuiverMutation/KLR/`, MIT License, © 2026 Qiuyu Ren)
run, choice-free, on the explicit universal program `Exec.univCodeE`:

* source: Mathlib's one-tape compilation `FixedMachine.oneTapeProgram` of `PartrecToTM2.tr`, started at
  `trNormal univCodeE halt`, with the explicit support list `Exec.S₁L univCodeE`;
* binary block code: the explicit 11-bit code `codeΓ₁`;
* alphabet and rule enumeration: the explicit lists of `Explicit/Support.lean`, `Explicit/Rules.lean`;
* compression and host presentation: their (computable) definitions.

Results:

* **`klrRels : List (WordProblem.Word 3)`**, nine relators, with **`klrRels_undecidable`**;
* **`klrSource : Mat 244`**, skew-symmetric, with **`klrSource_undecidable`**: its mutation class is
  undecidable.
-/

namespace Undecidability
namespace Explicit

open Turing QuiverMutation Tang Exec WordProblem

/-- The start label of the source program for the explicit universal code. -/
@[reducible] def instOTE : Inhabited FixedMachine.OneTapeState :=
  FixedMachine.oneTapeStateInhabited Exec.univCodeE

section Concrete

attribute [local instance high] instOTE

/-- The source support as a computable finset (from the explicit list `Exec.S₁L univCodeE`). -/
def S₁F : Finset FixedMachine.OneTapeState := (Exec.S₁L Exec.univCodeE).toFinset

theorem mem_S₁F (x : FixedMachine.OneTapeState) : x ∈ Exec.S₁L Exec.univCodeE ↔ x ∈ S₁F :=
  List.mem_toFinset.symm

theorem S₁F_eq : S₁F = FixedMachine.oneTapeSupport Exec.univCodeE :=
  Finset.ext fun x => (mem_S₁F x).symm.trans (mem_S₁L Exec.univCodeE x)

theorem S₁F_supports : TM1.Supports FixedMachine.oneTapeProgram S₁F :=
  S₁F_eq ▸ FixedMachine.oneTapeProgram_supports Exec.univCodeE

/-- **The explicit nine relators** of Kegel–Li–Ren's 3-generator presentation, for the explicit universal
program. -/
def klrRels : List (WordProblem.Word 3) :=
  relsG codeΓ₁ FixedMachine.oneTapeProgram S₁F_supports mem_G₁L Exec.mem_optΓL mem_S₁F

theorem klrRels_length : klrRels.length = 9 := relsG_length _ _ _ _ _ _

/-- **The explicit relators have undecidable word problem.** -/
theorem klrRels_undecidable :
    ¬ ComputablePred fun u : WordProblem.Word 3 => WordProblem.IsTrivial klrRels u :=
  relsG_undecidable _ _ _ _ _ _
    (oneTapeHalting_not_computable Exec.univCodeE univ_halting_not_computable)

end Concrete

theorem NSC2_klr : NSC2 (twoGenRels klrRels) = 244 := by
  rw [NSC2_twoGen, klrRels_length]

/-- **The explicit undecidable 244-vertex quiver**: the stage-2 source quiver of the two-generator
presentation of `klrRels`. -/
def klrSource : Mat 244 := NSC2_klr ▸ srcQSC2two klrRels

private lemma transport_cast {N N' : ℕ} (h : N = N') (B₀ : Mat N)
    (hB : IsSkew B₀ ∧ ¬ ComputablePred (fun B : Mat N => MutEquiv B₀ B)) :
    IsSkew (h ▸ B₀ : Mat N') ∧ ¬ ComputablePred (fun B : Mat N' => MutEquiv (h ▸ B₀ : Mat N') B) := by
  subst h; exact hB

/-- **The mutation class of the explicit 244-vertex quiver `klrSource` is undecidable.** -/
theorem klrSource_undecidable :
    IsSkew klrSource ∧ ¬ ComputablePred (fun B : Mat 244 => MutEquiv klrSource B) :=
  transport_cast NSC2_klr _ (Tang.undecidable_quiver_of_rels klrRels klrRels_undecidable)

end Explicit
end Undecidability
