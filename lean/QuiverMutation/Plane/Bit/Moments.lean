import QuiverMutation.Plane.Bit.Buffers
import QuiverMutation.Plane.Bit.LaurentSize
open QuiverMutation
namespace QuiverMutation.Plane.Bit
open Laurent Dyadic
variable {n : ℕ}

def itArr (A : PMat n) (v : Fin n → Poly) : ℕ → Array Poly
  | 0 => Array.ofFn v
  | k+1 =>
    let a := itArr A v k
    Array.ofFn fun i => sumF fun j => LP.mul (A i j) (fromArr (n:=n) a j)
@[simp] theorem itArr_eq (A : PMat n) (v : Fin n → Poly) (k) :
    (fromArr (itArr A v k) : Fin n → Poly) = iterateV A v k := by
  induction k with
  | zero => rw [iterateV,itArr,fromArr_eq]
  | succ k ih => rw [iterateV,timesV,collect_eq,itArr,fromArr_eq,ih]

def fastMoment (A : PMat n) (r v : Fin n → Poly) (k : ℕ) :=
  let w := itArr A v k
  sumF fun i => LP.mul (r i) (fromArr (n:=n) w i)
@[csimp] theorem moment_fast_eq : @pmoment = @fastMoment := by
  funext n A r v k; simp only [fastMoment,itArr_eq,pmoment]
end QuiverMutation.Plane.Bit
