import QuiverMutation.Tang.FrameP
import QuiverMutation.Tang.Instance
open Tang
def r0 : List (WordProblem.Word 1) := []
def f0 : Fin (mT r0) := ⟨0, by decide⟩
#eval (List.finRange (mT r0)).map fun j => (EmatP (vT r0) (f0, false) (j, false),
  EmatP (vT r0) (f0, false) (j, true), Emat (vT r0) (f0, false) (j, false))
