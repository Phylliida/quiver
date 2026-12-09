import QuiverMutationHeavy.Ell.E6All
import QuiverMutationHeavy.Ell.E7All
import QuiverMutationHeavy.Ell.E8All

/-!
# Total properness of the elliptic types `E_k^{(1,1)}` ([FN, Prop 16.12])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).
[DO] H. Derksen, T. Owen, *New graphs of finite mutation type*, arXiv:0804.0787, §1.5 (the quivers
`E_6^{(1,1)}`, `E_7^{(1,1)}`, `E_8^{(1,1)}`, transcribed from the source `mutationfinite.tex`).

[FN, Prop 16.12] states that quivers of finite mutation types `E_k`, `E_k^{(1)}`, `E_k^{(1,1)}`
(`k = 6, 7, 8`) are totally proper ("verified on a computer"). The types `E_k`, `E_k^{(1)}` are done in
`COQ2/Exceptional.lean`. Here the elliptic types are proved by kernel-checked certificates
(`EllCert.lean`, data in `Ell/`): the mutation class of `E_k^{(1,1)}` is listed up to relabelling
(49, 506, 5739 quivers), each with a cyclic ordering (lying in `Λ`), and for each quiver and vertex the
proper mutation is matched, up to relabelling and wiggles, with a listed COQ. Every check is decided by
the Lean kernel (`decide +kernel`; no `native_decide`).
-/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

/-- A quiver given by weighted arrows `(i, j, w)`: `w` arrows `i → j`. -/
def arrowsW (n : ℕ) (L : List (Fin n × Fin n × ℤ)) : Mat n :=
  fun i j => (L.map fun a => (if a.1 = i ∧ a.2.1 = j then a.2.2 else 0) -
    (if a.1 = j ∧ a.2.1 = i then a.2.2 else 0)).sum

/-- `E_6^{(1,1)}` [DO, §1.5]: vertices `0` (top), `1, …, 6` (middle row), `7` (bottom); arrows
`0 → 2, 0 → 3, 0 → 5`, `1 → 2`, `2 → 7`, `3 → 7`, `4 → 3`, `5 → 7`, `6 → 5`, and a double arrow
`7 ⇒ 0`. -/
def ellE6 : Mat 8 := arrowsW 8 [(0, 2, 1), (0, 3, 1), (0, 5, 1), (1, 2, 1), (2, 7, 1), (3, 7, 1),
  (4, 3, 1), (5, 7, 1), (6, 5, 1), (7, 0, 2)]

lemma ellE6_eq : ellE6 = e6cert.C 0 := by decide

/-- **[FN, Prop 16.12]**, type `E_6^{(1,1)}`: every quiver mutation equivalent to `E_6^{(1,1)}` is
totally proper. -/
theorem fn_prop_16_12_E6_11 {B : Mat 8} (hm : MutEquiv B ellE6) : IsTotallyProperQuiver B := by
  rw [ellE6_eq] at hm
  exact e6cert.isTotallyProperQuiver e6check hm

/-- `E_7^{(1,1)}` [DO, §1.5]: vertices `0` (top), `1, …, 7` (middle row), `8` (bottom); arrows
`0 → 3, 0 → 4, 0 → 5`, `1 → 2 → 3`, `3 → 8`, `4 → 8`, `5 → 8`, `7 → 6 → 5`, and a double arrow
`8 ⇒ 0`. -/
def ellE7 : Mat 9 := arrowsW 9 [(0, 3, 1), (0, 4, 1), (0, 5, 1), (1, 2, 1), (2, 3, 1), (3, 8, 1),
  (4, 8, 1), (5, 8, 1), (6, 5, 1), (7, 6, 1), (8, 0, 2)]

lemma ellE7_eq : ellE7 = e7cert.C 0 := by decide

/-- **[FN, Prop 16.12]**, type `E_7^{(1,1)}`: every quiver mutation equivalent to `E_7^{(1,1)}` is
totally proper. -/
theorem fn_prop_16_12_E7_11 {B : Mat 9} (hm : MutEquiv B ellE7) : IsTotallyProperQuiver B := by
  rw [ellE7_eq] at hm
  exact e7cert.isTotallyProperQuiver e7check hm

/-- `E_8^{(1,1)}` [DO, §1.5]: vertices `0` (top), `1, …, 8` (middle row), `9` (bottom); arrows
`0 → 2, 0 → 3, 0 → 4`, `1 → 2`, `2 → 9`, `3 → 9`, `4 → 9`, `8 → 7 → 6 → 5 → 4`, and a double arrow
`9 ⇒ 0`. -/
def ellE8 : Mat 10 := arrowsW 10 [(0, 2, 1), (0, 3, 1), (0, 4, 1), (1, 2, 1), (2, 9, 1), (3, 9, 1),
  (4, 9, 1), (5, 4, 1), (6, 5, 1), (7, 6, 1), (8, 7, 1), (9, 0, 2)]

lemma ellE8_eq : ellE8 = e8cert.C 0 := by decide

/-- **[FN, Prop 16.12]**, type `E_8^{(1,1)}`: every quiver mutation equivalent to `E_8^{(1,1)}` is
totally proper. -/
theorem fn_prop_16_12_E8_11 {B : Mat 10} (hm : MutEquiv B ellE8) : IsTotallyProperQuiver B := by
  rw [ellE8_eq] at hm
  exact e8cert.isTotallyProperQuiver e8check hm

end QuiverMutation.COQ3
