import QuiverMutation.WordProblem.Simulate
import QuiverMutation.WordProblem.Presentation
import QuiverMutation.Tang.InstanceIff
open WordProblem Tang
def ntOf (m : ℕ) : ℕ :=
  ((m * 2 * 2 + (m * 2 + 2 * 2) * (m * 2 + 2 * 2) * 4) + (m * 2 + 2 * 2)) + (m * 2 + 2 * 2) * (2 * 3)
#eval ntOf 234900
