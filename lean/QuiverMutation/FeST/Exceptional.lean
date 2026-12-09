import QuiverMutation.FeST.CertX7
import QuiverMutation.FeST.CertE6ell
import QuiverMutation.FeST.E7ell.All
import QuiverMutation.FeST.E8ell.All

/-!
# The eleven exceptional mutation-finite quivers (SURF3, FeST part (2))

[FeST, Thm 6.1 and Fig. 6.1]; [DO] H. Derksen, T. Owen, *New graphs of finite mutation type*, arXiv:0804.0787
(§1.5 for `E_k^{(1,1)}`, §3 for `X₆`, `X₇`; transcribed from the LaTeX source).  The trees `E_k`, `Ẽ_k` are
given with all arrows pointing away from the branch vertex (all orientations of a tree are mutation
equivalent; the class does not depend on the orientation).

* `exceptional`: the list `E₆, E₇, E₈, Ẽ₆, Ẽ₇, Ẽ₈, E₆^(1,1), E₇^(1,1), E₈^(1,1), X₆, X₇`.
* `exceptional_mutFinite`: all eleven are mutation-finite.  `E_k^{(1,1)}` and `X₇` by certified closed
  classes (`Cert*`, 49, 506, 5739, 2 quivers up to relabelling); `E_k`, `Ẽ_k`, `X₆` because a mutation of each
  is a full subquiver of `E_k^{(1,1)}` resp. `X₇` (`mutFinite_of_sub`).
* `MutEquivTo B B'`: mutation equivalence between quivers on `Fin n` and `Fin m` (forcing `n = m`).
-/

namespace QuiverMutation.FeST

open Cert

/-- `E₆^(1,1)` [DO, §1.5]: `a = 0`, `c = 1`, `c ⇉ a`, arms `a → b → c` with `b = 2, 4, 6` and tails
`3 → 2`, `5 → 4`, `7 → 6`. -/
abbrev qE6ell : Mat 8 := Cert.E6ellQ

/-- `E₇^(1,1)` [DO, §1.5]: `a = 0`, `c = 1`, `c ⇉ a`, arms `a → b → c` with `b = 2, 5, 6` and tails
`4 → 3 → 2`, `8 → 7 → 6`. -/
abbrev qE7ell : Mat 9 := Cert.E7ellQ

/-- `E₈^(1,1)` [DO, §1.5]: `a = 0`, `c = 1`, `c ⇉ a`, arms `a → b → c` with `b = 2, 4, 5` and tails `3 → 2`,
`9 → 8 → 7 → 6 → 5`. -/
abbrev qE8ell : Mat 10 := Cert.E8ellQ

/-- `X₇` [DO, §3]: `x = 0`; `x → 1 ⇉ 2 → x`, `x → 3 ⇉ 4 → x`, `x → 5 ⇉ 6 → x`. -/
abbrev qX7 : Mat 7 := Cert.X7Q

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

theorem qE6ell_mutFinite : MutFinite qE6ell := Cert.E6ell_mutFinite
theorem qE7ell_mutFinite : MutFinite qE7ell := Cert.E7ell_mutFinite
theorem qE8ell_mutFinite : MutFinite qE8ell := Cert.E8ell_mutFinite
theorem qX7_mutFinite : MutFinite qX7 := Cert.X7_mutFinite

/-- The eleven exceptional quivers of [FeST, Thm 6.1]. -/
def exceptional : List (Σ m, Mat m) :=
  [⟨6, qE6⟩, ⟨7, qE7⟩, ⟨8, qE8⟩, ⟨7, qtE6⟩, ⟨8, qtE7⟩, ⟨9, qtE8⟩, ⟨8, qE6ell⟩, ⟨9, qE7ell⟩, ⟨10, qE8ell⟩,
    ⟨6, qX6⟩, ⟨7, qX7⟩]

/-- **The eleven exceptional quivers are mutation-finite** ([DO, §1.5, Prop 5]; certified enumeration). -/
theorem exceptional_mutFinite : ∀ q ∈ exceptional, MutFinite q.2 := by
  intro q hq
  simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [qE6_mutFinite, qE7_mutFinite, qE8_mutFinite, qtE6_mutFinite, qtE7_mutFinite, qtE8_mutFinite,
    qE6ell_mutFinite, qE7ell_mutFinite, qE8ell_mutFinite, qX6_mutFinite, qX7_mutFinite]

/-- Mutation equivalence (up to relabelling) of quivers on `Fin n` and `Fin m`. -/
def MutEquivTo {n m : ℕ} (B : Mat n) (B' : Mat m) : Prop :=
  ∃ e : Fin m ≃ Fin n, MutEquiv (fun i j => B (e i) (e j)) B'

/-- `B` is mutation equivalent to one of the eleven exceptional quivers. -/
def IsExceptionalType {n : ℕ} (B : Mat n) : Prop := ∃ q ∈ exceptional, MutEquivTo B q.2

lemma MutFinite.of_mutEquivTo {n m : ℕ} {B : Mat n} {B' : Mat m} (h : MutEquivTo B B') (hB' : MutFinite B') :
    MutFinite B := by
  obtain ⟨e, ks, π, hks⟩ := h
  have h1 : MutFinite (fun i j => B (e i) (e j) : Mat m) := MutFinite.of_gmutateSeq_eq ks π hks hB'
  have h2 := h1.submatrix e.symm.toEmbedding
  have : (Matrix.submatrix (fun i j => B (e i) (e j) : Mat m) e.symm.toEmbedding e.symm.toEmbedding) = B := by
    funext i j; simp
  rwa [this] at h2

/-- Quivers of the eleven exceptional types are mutation-finite. -/
theorem IsExceptionalType.mutFinite {n : ℕ} {B : Mat n} (h : IsExceptionalType B) : MutFinite B := by
  obtain ⟨q, hq, hB⟩ := h
  exact MutFinite.of_mutEquivTo hB (exceptional_mutFinite q hq)

end QuiverMutation.FeST
