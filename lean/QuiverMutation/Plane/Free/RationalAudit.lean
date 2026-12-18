import QuiverMutation.Plane.Free.RationalWords
/-! Reproducible audit. The short dyadic examples below test the cached
move code; they do not replace the all-input proof of precision. -/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Laurent Costed
#print axioms rebuild_eq
#print axioms choose_eq
#print axioms Game.run_eq
#print axioms Game.run_bound
#print axioms Sample.trace_zero
#print axioms Sample.one_sample
#print axioms Words.sample_certificate
#print axioms Fast.sampled_seven
#print axioms part_bound
#print axioms Free.rationalC_eq
#print axioms Free.rationalC_iff
#print axioms Free.rationalC_cost
#print axioms Free.rational_seven

private def tri (a b c : ℤ) : Mat 3 := !![0,a,-c; -a,0,b; c,-b,0]
#guard (rationalC (0 : Mat 0)).val
#guard (rationalC (0 : Mat 4)).val
#guard (rationalC (tri 1 1 1)).val
#guard !(rationalC (tri 2 2 2)).val
#guard !(rationalC (tri 3 3 3)).val
#guard !(rationalC (!![0,0,0,0;0,0,3,-3;0,-3,0,3;0,3,-3,0] : Mat 4)).val
#guard 0 < (rationalC (tri 1 1 1)).cost
#guard precision 3 4 = 14651070

/-- A separate diagnostic for the two sweeps and terminal scan in the
opening family. In this test alone use a 192-step sample instead of
computing the very conservative uniform precision at rank three. -/
private def exampleCharges (B : Mat 3) : Option (ℕ × ℕ × ℕ) := do
  let K := (tree B).val
  let (f,ord) := (choose B K (fromSym B K) 0).val
  let o ← ord
  let U := companionAt B o
  let data := (setup U).val
  let z ← (check ⟨1,1,1⟩ data 0 f).val
  let r := (bisC 0 (positive data.d.f) data.p.1 data.p.2 192).val.1
  let E := Fast.env z.d ⟨r,1/2^96⟩
  let (b,ok) := (Fast.seed U z.d E).val
  guard ok
  let x := Fast.go E ⟨b,b⟩
  let .more s := x.val | none
  let y := Fast.go E s
  let .more t := y.val | none
  let u := Fast.go E t
  let .finish := u.val | none
  return (x.cost,y.cost,u.cost)
#guard exampleCharges (tri 12 2 10) = some (133,92,13)
#guard exampleCharges (tri 202 2 200) = some (133,100,13)
end QuiverMutation.Plane.Free.Arithmetic
