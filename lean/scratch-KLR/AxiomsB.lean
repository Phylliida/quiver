import QuiverMutation.KLR.Explicit.Datum
open Undecidability.Explicit
#print axioms klrRels_undecidable
#print axioms klrSource_undecidable
#print axioms klrRels
#print axioms klrSource
#print axioms univ_halting_not_computable
#print axioms codeΓ₁
-- computability: these compile (no `noncomputable`), so they can be evaluated in principle
#check (klrRels : List (WordProblem.Word 3))
#check (klrSource : QuiverMutation.Mat 244)
