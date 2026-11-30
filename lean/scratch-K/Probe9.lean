import QuiverMutation.Basic
open QuiverMutation
variable {n : ℕ}
def memoVec (v : Vec n) : Vec n :=
  let a : Array ℤ := Array.ofFn v
  fun i => a[i.val]'(by simp [a])
#print axioms memoVec
