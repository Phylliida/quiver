import QuiverMutation.FPSTConj.Lissajous
open QuiverMutation.FPSTConj
example (l l' : List ℕ) (n : ℕ) (h : n < l.length) : (l ++ l').getD n 0 = l.getD n 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
example (l l' : List ℕ) (n : ℕ) (h : l.length ≤ n) : (l ++ l').getD n 0 = l'.getD (n - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
example (l : List ℕ) (x : ℕ) : (σL l).getD x ⟨true, 0⟩ = ⟨true, l.getD x 0⟩ := by
  simp [σL, List.getD_eq_getElem?_getD]
  cases l[x]? <;> rfl
