import QuiverMutation.TLPSurf.DFlipMut

/-!
# Reference degrees of tagged triangulations (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Model and degrees":
"For the numbered representatives define `m(u,v) = min{s ∈ ℤ : u ≤ T^s v}`. Only `0,1,2` need be
tried. On every arrow `u → v`, (D1) equals `m(u,v) + p(v) - p(u)`."

* `mD n x y`: the bound (coordinatewise order on `(a, b)`, distinct tags incomparable at identical
  coordinates; `T(a, b) = (a + n, b + n)`).
* `cnt n s`: the number of periods in a shift `s ∈ {0, n, …, 4n}`.
* `mD_eq`: `mD x y = cnt t - cnt s` when the lifts `x + s ≤ y + t` and `x + s ≰ y + t - n`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

variable (n) in
/-- **The bound of the pairwise test**: `min {r : x ≤ T^r y}` for numbered arcs (`0`, `1` or `2`). -/
def mD (x y : DArc) : ℤ :=
  if x.a ≤ y.a ∧ x.b ≤ y.b ∧ (x.a = y.a ∧ x.b = y.b → x.t = y.t) then 0
  else if x.a ≤ y.a + n ∧ x.b ≤ y.b + n then 1 else 2

variable (n) in
/-- The number of periods in a shift. -/
def cnt (s : ℕ) : ℤ :=
  if s = 0 then 0 else if s = n then 1 else if s = 2 * n then 2 else if s = 3 * n then 3 else 4

lemma cnt_cases (hn : 0 < n) {s : ℕ} (hs : Sh n s) :
    (s = 0 ∧ cnt n s = 0) ∨ (s = n ∧ cnt n s = 1) ∨ (s = 2 * n ∧ cnt n s = 2) ∨
      (s = 3 * n ∧ cnt n s = 3) ∨ (s = 4 * n ∧ cnt n s = 4) := by
  unfold Sh at hs; unfold cnt
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega

lemma mD_nonneg (x y : DArc) : 0 ≤ mD n x y := by unfold mD; split_ifs <;> norm_num

lemma mD_le_two (x y : DArc) : mD n x y ≤ 2 := by unfold mD; split_ifs <;> norm_num

lemma mD_self (x : DArc) : mD n x x = 0 := by unfold mD; simp

/-- `mD` from a pair of lifts with distinct numbered coordinates. -/
lemma mD_eq (hn : 0 < n) {x y : DArc} (hx : x.a < n) (hy : y.a < n) (hxb : x.b ≤ x.a + n)
    (hyb : y.b ≤ y.a + n) {s t : ℕ} (hs : Sh n s) (ht : Sh n t)
    (hne : ¬ (x.a = y.a ∧ x.b = y.b)) (h1 : x.a + s ≤ y.a + t) (h2 : x.b + s ≤ y.b + t)
    (h3 : ¬ (x.a + s + n ≤ y.a + t ∧ x.b + s + n ≤ y.b + t)) : mD n x y = cnt n t - cnt n s := by
  have htag : (x.a = y.a ∧ x.b = y.b → x.t = y.t) := fun h => absurd h hne
  have e : mD n x y = if x.a ≤ y.a ∧ x.b ≤ y.b then 0
      else if x.a ≤ y.a + n ∧ x.b ≤ y.b + n then 1 else 2 := by
    unfold mD
    by_cases c1 : x.a ≤ y.a ∧ x.b ≤ y.b
    · rw [if_pos ⟨c1.1, c1.2, htag⟩, if_pos c1]
    · rw [if_neg (fun h => c1 ⟨h.1, h.2.1⟩), if_neg c1]
  rw [e]
  rcases cnt_cases hn hs with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;>
  rcases cnt_cases hn ht with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ <;>
  simp only [e1, e2] <;> split_ifs <;> omega

end QuiverMutation.TLP.Punctured
