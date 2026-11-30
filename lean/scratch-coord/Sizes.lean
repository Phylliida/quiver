import QuiverMutation.Tang.Instance
open Tang

def a : Fin 2 × Bool := (0, true)
def A : Fin 2 × Bool := (0, false)
def b : Fin 2 × Bool := (1, true)
def B : Fin 2 × Bool := (1, false)
def a1 : Fin 1 × Bool := (0, true)

def trivial1 : List (WordProblem.Word 1) := []
def z2 : List (WordProblem.Word 1) := [[a1, a1]]
def free2 : List (WordProblem.Word 2) := []
def zz : List (WordProblem.Word 2) := [[a, b, A, B]]
def s3 : List (WordProblem.Word 2) := [[a, a], [b, b, b], [a, b, a, b]]
def z2z2 : List (WordProblem.Word 2) := [[a, a], [b, b], [a, b, A, B]]

#eval [(mT trivial1, NT trivial1), (mT z2, NT z2)]
#eval [(mT free2, NT free2), (mT zz, NT zz), (mT s3, NT s3), (mT z2z2, NT z2z2)]
