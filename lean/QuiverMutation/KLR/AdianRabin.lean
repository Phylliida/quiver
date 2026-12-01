import QuiverMutation.KLR.AdianRabin.MillerTancer.Family
import QuiverMutation.KLR.AdianRabin.Gordon.Family

/-
Backported from https://github.com/32805433/Adian-Rabin, commit fb4a401e8fbdba36e7b35c11fde2baa15592e185,
original path `GroupUndecidability/AdianRabin.lean`. MIT License, © 2026 Qiuyu Ren (see `QuiverMutation/KLR/LICENSE`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits.
-/

set_option autoImplicit true

/-!
# Two explicit Adian--Rabin constructions

This file is the statement-level interface for the two constructions
formalized in this project.  The Miller--Tancer construction is generic in
the number of generators and relators, subject to the normal-weight-one
hypothesis.  Gordon's Lemma 2.1 is generic in the host presentation and its
abelian-order data.
-/

namespace Undecidability.AdianRabin

/-- The compressed Miller--Tancer construction produces an Adian--Rabin
family with one additional generator and two additional relators when the
normal generator is a displayed presentation generator. -/
theorem exists_miller_tancer_family
    (P : FP n m) (k : Fin n)
    (hP : ¬ ComputablePred P.wordProblem)
    (hk : P.NormallyGenerates (Word.generator k)) :
    ∃ A : ℕ → FP (n + 1) (m + 2),
      FP.IsAdianRabinFamily A :=
  ⟨MillerTancer.Compressed.family P k,
    MillerTancer.Compressed.family_isAdianRabin P k hP hk⟩

/-- Gordon's Lemma 2.1 produces a two-generator Adian--Rabin family with
one more relator than the host presentation. -/
theorem exists_gordon_family
    (P : FP n m) (condition : Gordon.Condition21 P)
    (hP : ¬ ComputablePred P.wordProblem) :
    ∃ A : ℕ → FP 2 (m + 1),
      FP.IsAdianRabinFamily A :=
  Gordon.lemma_2_1 P condition hP

end Undecidability.AdianRabin
