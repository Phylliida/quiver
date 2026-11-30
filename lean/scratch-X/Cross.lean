import QuiverMutation.Exec.Export
open WordProblem Tang Exec
set_option profiler true
def relsF : List (Word 1) := []
def relsZ2 : List (Word 1) := [[(0, true), (0, true)]]
def uA : Word 1 := [(0, true)]
def ent {k : ℕ} (rels : List (Word k)) (d : V4 → KT rels → ℤ) (i j : ℕ) : ℤ :=
  if h : i < NT rels ∧ j < NT rels then quiverOf rels d ⟨i, h.1⟩ ⟨j, h.2⟩ else 12345
def check {k : ℕ} (rels : List (Word k)) (d : V4 → KT rels → ℤ) (l : List (ℕ × ℕ × ℤ)) :
    ℕ × List (ℕ × ℕ × ℤ × ℤ) :=
  (l.length, l.filterMap fun e => let v := ent rels d e.1 e.2.1; if v = e.2.2 then none else some (e.1, e.2.1, e.2.2, v))
-- free1, B_G (direct quiverOf; (#checked, mismatches))
#eval check relsF (XT relsF) [(4, 11, -8328), (600, 1057, -41096), (1020, 1021, 2), (381, 1053, 41080), (145, 146, 2), (8, 20, 7046), (549, 550, 2), (398, 1061, 41112), (148, 151, -2), (208, 211, -2), (1142, 1143, 422549136), (1142, 1144, -422549136), (54, 160, 0), (108, 489, 0), (774, 1085, 0), (494, 902, 0), (12, 487, 0), (1060, 714, -41108), (714, 714, 0)]
-- free1, X_u for u = a
#eval check relsF (YT relsF uA) [(1092, 1093, 421809444), (540, 541, 2), (10, 1061, -339001043131584), (3, 22, -8198), (833, 1058, -41100), (617, 618, 2), (728, 729, 2), (0, 6, 8200), (1142, 1143, 422549136), (1142, 1144, -422549136), (1006, 1125, 0), (711, 971, 0), (191, 809, 0), (1053, 348, 41080), (348, 348, 0)]
-- Z/2, B_G
#eval check relsZ2 (XT relsZ2) [(1399, 3196, 2637977796), (1374, 1375, 2), (4, 19, -527596680), (19, 37, 538129032), (1346, 1347, 2), (1734, 3199, -2637977808), (3362, 3363, 1739731781634677776), (3362, 3364, -1739731781634677776), (1308, 2016, 0), (743, 1739, 0), (860, 1903, 0), (1022, 1021, -2), (1021, 1021, 0)]
