import QuiverMutation.Exec.Table
set_option maxHeartbeats 0
set_option maxRecDepth 100000
example : (Exec.S₀L Exec.univCodeE).length = 416006 := by decide
