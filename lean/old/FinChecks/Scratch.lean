import QuiverMutation.Basic
import QuiverMutation.Tang.GMat

namespace FinChecks
open QuiverMutation Matrix

def P5 : Mat 5 := !![0,0,6,6,-6; 0,0,-6,-6,6; -6,6,0,0,0; -6,6,0,0,0; 6,-6,0,0,0]

def TM {n : ℕ} : List (Fin n) → Mat n → Mat n
  | [], _ => 1
  | k :: ks, B => TM ks (mutate k B) * Tang.Fmat k B

def E5 : Matrix (Fin 5) (Fin 3) ℤ := !![1,0,0; 1,0,0; 0,1,0; 0,0,1; 0,1,1]
def RU : Matrix (Fin 3) (Fin 3) ℤ := !![-35, 204, 210; -204, 1189, 1224; 0, 0, 1]

theorem test : TM [0,1,2,4,0,1,2,4] P5 * E5 = E5 * RU := by decide +kernel

end FinChecks
