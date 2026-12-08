import QuiverMutation.GIUp.Final
/-! Scratch: `meqViaIso` is computable (brute-force oracle on tiny inputs). Not part of the build. -/
open QuiverMutation GIUp

def isoBF (m : ℕ) (A A' : Mat m) : Bool := decide (∃ π : Equiv.Perm (Fin m), relabel π A = A')

def A2 : Mat 2 := !![0, 1; -1, 0]
def A2r : Mat 2 := !![0, -1; 1, 0]
def A1A1 : Mat 2 := !![0, 0; 0, 0]
-- A3 linear vs A3 with a source in the middle
def A3a : Mat 3 := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
def A3b : Mat 3 := !![0, -1, 0; 1, 0, 1; 0, -1, 0]
-- Kronecker (double arrow) and a 3-cycle (mutation class of A3)
def K2 : Mat 2 := !![0, 2; -2, 0]
def C3 : Mat 3 := !![0, 1, -1; -1, 0, 1; 1, -1, 0]

#eval (meqViaIso isoBF A2 A2r).val        -- true
#eval (meqViaIso isoBF A2 A1A1).val       -- false
#eval (meqViaIso isoBF A3a A3b).val       -- true
#eval (meqViaIso isoBF A3a C3).val        -- true (oriented 3-cycle is in the class of A3)
#eval (meqViaIso isoBF K2 A2).val         -- false
#eval ((meqViaIso isoBF A3a C3).cost, (meqViaIso isoBF A3a C3).queries.length)
