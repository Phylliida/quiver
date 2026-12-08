import QuiverMutation.GIUp.Final
/-! Scratch: wild example (not part of the build). -/
open QuiverMutation GIUp
def isoBF (m : ℕ) (A A' : Mat m) : Bool := decide (∃ π : Equiv.Perm (Fin m), relabel π A = A')
def K3 : Mat 2 := !![0, 3; -3, 0]
def K3r : Mat 2 := !![0, -3; 3, 0]
#eval (meqViaIso isoBF K3 K3r).val
