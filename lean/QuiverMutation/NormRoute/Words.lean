import QuiverMutation.NormRoute.SymCEP
import QuiverMutation.SmallCancel.TheoremJ

/-!
# Words in `R = ⟨cd, dc⟩ ⊆ C₂ * C₂ * C₂` (norm route, N1)

`docs/size-reduction/NORM-ROUTE-BRIEF.md`. With `c = s₁s₀`, `d = s₂s₀` (`iota : α ↦ t₁t₀, β ↦ t₂t₀` of Theorem J,
`α = c`, `β = d`), the subgroup `R = ⟨X, Y⟩`, `X = cd = s₁s₀s₂s₀`, `Y = dc = s₂s₀s₁s₀`.

* `XYWord` (letters coded `0 = X, 1 = Y, 2 = X⁻¹, 3 = Y⁻¹`), `cdW` (the `F(c, d)`-word), `blockJ`/`expandJ` (the
  `J`-letters), **`iota_cdW : iota (cdW ξ) = hJ (expandJ ξ)`**;
* `jred` (free cancellation in `J`, a stack), **`hJ_jred`**; the certificate words are `jred (expandJ ξ)`.
-/

namespace NormRoute

open SmallCancel SmallCancel.Embed SmallCancel.TheoremJ Tang WordProblem

/-- Words over `X = cd`, `Y = dc` and inverses: `0 = X`, `1 = Y`, `2 = X⁻¹`, `3 = Y⁻¹`. -/
abbrev XYWord := List (Fin 4)

/-- The `F(c, d)`-word of a letter (`c = α = 0`, `d = β = 1`). -/
def cdL : Fin 4 → W2
  | 0 => [(0, true), (1, true)]
  | 1 => [(1, true), (0, true)]
  | 2 => [(1, false), (0, false)]
  | 3 => [(0, false), (1, false)]

/-- The `F(c, d)`-word of an `XY`-word. -/
def cdW (ξ : XYWord) : W2 := ξ.flatMap cdL

/-- The `J`-letters of a letter. -/
def blockJ : Fin 4 → List (Fin 3)
  | 0 => [1, 0, 2, 0]
  | 1 => [2, 0, 1, 0]
  | 2 => [0, 2, 0, 1]
  | 3 => [0, 1, 0, 2]

/-- The `J`-letters of an `XY`-word (unreduced). -/
def expandJ (ξ : XYWord) : List (Fin 3) := ξ.flatMap blockJ

theorem hJ_append (w w' : List (Fin 3)) : hJ (w ++ w') = hJ w * hJ w' := by
  simp [hJ, List.map_append, List.prod_append]

theorem iota_cdL (q : Fin 4) : iota (FreeGroup.mk (cdL q)) = hJ (blockJ q) := by
  have hα : iota (FreeGroup.of 0) = tJ 1 * tJ 0 := by simp [iota]
  have hβ : iota (FreeGroup.of 1) = tJ 2 * tJ 0 := by simp [iota]
  fin_cases q
  · show iota (FreeGroup.of 0 * FreeGroup.of 1) = _
    rw [map_mul, hα, hβ]; simp [hJ, blockJ, mul_assoc]
  · show iota (FreeGroup.of 1 * FreeGroup.of 0) = _
    rw [map_mul, hα, hβ]; simp [hJ, blockJ, mul_assoc]
  · show iota ((FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹) = _
    rw [map_mul, map_inv, map_inv, hα, hβ]; simp [hJ, blockJ, mul_assoc, tJ_inv]
  · show iota ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = _
    rw [map_mul, map_inv, map_inv, hα, hβ]; simp [hJ, blockJ, mul_assoc, tJ_inv]

/-- **The `J`-image of an `XY`-word.** -/
theorem iota_cdW (ξ : XYWord) : iota (FreeGroup.mk (cdW ξ)) = hJ (expandJ ξ) := by
  induction ξ with
  | nil => rfl
  | cons q ξ ih =>
    rw [cdW, List.flatMap_cons, ← FreeGroup.mul_mk, map_mul, ← cdW, ih, iota_cdL]
    show _ = hJ (blockJ q ++ expandJ ξ)
    rw [hJ_append]

/-! ### Free cancellation in `J` -/

/-- Push a letter onto a reversed reduced word. -/
def jpush (w : List (Fin 3)) (a : Fin 3) : List (Fin 3) :=
  match w with
  | b :: w' => if a = b then w' else a :: b :: w'
  | [] => [a]

/-- Free cancellation (`s_i s_i = 1`). -/
def jred (l : List (Fin 3)) : List (Fin 3) := (l.foldl jpush []).reverse

theorem hJ_jpush (w : List (Fin 3)) (a : Fin 3) : hJ (jpush w a).reverse = hJ w.reverse * tJ a := by
  cases w with
  | nil => simp [jpush, hJ]
  | cons b w' =>
    by_cases h : a = b
    · subst h
      simp only [jpush, if_true, List.reverse_cons, hJ_append]
      simp [hJ, mul_assoc, tJ_mul_self]
    · simp [jpush, h, hJ, mul_assoc]

theorem hJ_foldl (l acc : List (Fin 3)) : hJ (l.foldl jpush acc).reverse = hJ acc.reverse * hJ l := by
  induction l generalizing acc with
  | nil => simp [hJ]
  | cons a l ih =>
    rw [List.foldl_cons, ih, hJ_jpush]
    simp [hJ, mul_assoc]

/-- **Free cancellation does not change the value.** -/
theorem hJ_jred (l : List (Fin 3)) : hJ (jred l) = hJ l := by
  rw [jred, hJ_foldl]; simp [hJ]

end NormRoute
