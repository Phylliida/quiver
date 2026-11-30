import QuiverMutation.Tang.InstanceT
open Tang
#print axioms Tang.isTrivial_iff_mutEquivT
#print axioms Tang.isTrivial_iff_mutEquivTN
#print axioms Tang.refl_iff_mutEquivTm
#print axioms Tang.quiverOfT_skew
#print axioms Tang.NTT_eq
#print axioms Tang.NTT_eq'
#print axioms Tang.mTP_eq
#print axioms Tang.LetterRep.isTrivial_iff_reflP
#print axioms Tang.isTrivial_iff_mem_NP
#print axioms Tang.repNP
#print axioms Tang.repNP_letter
#print axioms Tang.quiverOfT
-- letters of a two-generator presentation under T1 + repNP
#eval (repNP 1).wmat (substWP [((0 : Fin 2), true)])
#eval (repNP 1).wmat (substWP [((1 : Fin 2), true)])
#eval (repNP 1).wmat (substWP [((0 : Fin 2), true), (0, true), (0, true), (1, false)])
-- normals for <a | > (k = 0): mTP = 4
#eval mTP ([] : List (WordProblem.Word 1))
#eval (List.finRange 4).map fun i => [(repNP 0).vTP ([] : List (WordProblem.Word 1)) i (0,0), (repNP 0).vTP [] i (0,1), (repNP 0).vTP [] i (1,0), (repNP 0).vTP [] i (1,1)]
-- entries of the trimmed quiver for <a | >, N = 186
#eval (List.range 8).map fun j => (quiverOfT (repNP 0) ([] : List (WordProblem.Word 1)) (XTP (repNP 0) _)) ⟨0, by decide⟩ ⟨j % 186, Nat.mod_lt _ (by decide)⟩
#eval (List.range 6).map fun j => (quiverOfT (repNP 0) ([] : List (WordProblem.Word 1)) (XTP (repNP 0) _)) ⟨180, by decide⟩ ⟨(180 + j) % 186, Nat.mod_lt _ (by decide)⟩
#eval (List.range 6).map fun j => (quiverOfT (repTang 0) ([] : List (WordProblem.Word 1)) (XTP (repTang 0) _)) ⟨0, by decide⟩ ⟨j % 186, Nat.mod_lt _ (by decide)⟩
