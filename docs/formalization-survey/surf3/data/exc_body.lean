/-- `E₆`: the Dynkin tree with branch vertex `0` and arms of lengths `1, 2, 2` (arrows away from `0`). -/
def qE6 : Mat 6 := ofArrows 6 [(0, 1, 1), (0, 2, 1), (2, 3, 1), (0, 4, 1), (4, 5, 1)]

/-- `E₇`: the Dynkin tree with arms of lengths `1, 2, 3`. -/
def qE7 : Mat 7 := ofArrows 7 [(0, 1, 1), (0, 2, 1), (2, 3, 1), (0, 4, 1), (4, 5, 1), (5, 6, 1)]

/-- `E₈`: the Dynkin tree with arms of lengths `1, 2, 4`. -/
def qE8 : Mat 8 := ofArrows 8 [(0, 1, 1), (0, 2, 1), (2, 3, 1), (0, 4, 1), (4, 5, 1), (5, 6, 1), (6, 7, 1)]

/-- `Ẽ₆`: the affine tree with arms of lengths `2, 2, 2`. -/
def qtE6 : Mat 7 := ofArrows 7 [(0, 1, 1), (1, 2, 1), (0, 3, 1), (3, 4, 1), (0, 5, 1), (5, 6, 1)]

/-- `Ẽ₇`: the affine tree with arms of lengths `1, 3, 3`. -/
def qtE7 : Mat 8 := ofArrows 8 [(0, 1, 1), (0, 2, 1), (2, 3, 1), (3, 4, 1), (0, 5, 1), (5, 6, 1), (6, 7, 1)]

/-- `Ẽ₈`: the affine tree with arms of lengths `1, 2, 5`. -/
def qtE8 : Mat 9 := ofArrows 9 [(0, 1, 1), (0, 2, 1), (2, 3, 1), (0, 4, 1), (4, 5, 1), (5, 6, 1), (6, 7, 1), (7, 8, 1)]

/-- `X₆` [DO, §3]: `x = 0`, `y₁ = 1`, `z₁ = 2`, `y₂ = 3`, `z₂ = 4`, `w = 5`; `x → yᵢ ⇉ zᵢ → x`, `w → x`. -/
def qX6 : Mat 6 := ofArrows 6 [(0, 1, 1), (1, 2, 2), (2, 0, 1), (0, 3, 1), (3, 4, 2), (4, 0, 1), (5, 0, 1)]

theorem qE6_mutFinite : MutFinite qE6 :=
  mutFinite_of_sub Cert.E6ell_mutFinite ![0, 6, 2, 3, 4, 5] (by decide) [3, 5] (by decide +kernel)

theorem qE7_mutFinite : MutFinite qE7 :=
  mutFinite_of_sub Cert.E7ell_mutFinite ![0, 5, 6, 7, 2, 4, 3] (by decide) [3, 5, 6] (by decide +kernel)

theorem qE8_mutFinite : MutFinite qE8 :=
  mutFinite_of_sub Cert.E8ell_mutFinite ![0, 4, 2, 3, 5, 8, 7, 6] (by decide) [3, 5, 6, 7] (by decide +kernel)

theorem qtE6_mutFinite : MutFinite qtE6 :=
  mutFinite_of_sub Cert.E6ell_mutFinite ![0, 2, 3, 4, 5, 6, 7] (by decide) [2, 4, 6] (by decide +kernel)

theorem qtE7_mutFinite : MutFinite qtE7 :=
  mutFinite_of_sub Cert.E7ell_mutFinite ![0, 5, 2, 4, 3, 6, 8, 7] (by decide) [3, 4, 6, 7] (by decide +kernel)

theorem qtE8_mutFinite : MutFinite qtE8 :=
  mutFinite_of_sub Cert.E8ell_mutFinite ![0, 4, 2, 3, 5, 9, 8, 7, 6] (by decide) [3, 5, 6, 7, 8] (by decide +kernel)

theorem qX6_mutFinite : MutFinite qX6 :=
  mutFinite_of_sub Cert.X7_mutFinite ![0, 1, 2, 3, 4, 6] (by decide) [] (by decide +kernel)
