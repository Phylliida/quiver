import QuiverMutation.NormRoute.Cert

/-!
# The norm-route presentation: normals and words (norm route, N2)

`docs/size-reduction/NORM-ROUTE-BRIEF.md`. `F = F(T, G)` is `FreeGroup (Fin 2)` with `T = 0`, `G = 1`; `θ = thetaA`
inverts both letters. `F(c, d)` (also `FreeGroup (Fin 2)`, `c = 0`, `d = 1`) maps to `F` by
`κ : c ↦ TGT⁻¹, d ↦ T⁻¹GT` (`tgW` on words) and to `J` by `iota` (Theorem J).

* `hFn ξ` (twisted generator words in `R = ⟨cd, dc⟩ ⊆ F(c, d)`; `x ↦ ξ_x`, `g_j ↦ ξ_j ξ_x⁻¹`), `hJn ξ`
  (their `J`-forms); **`iota_sigma : iota ∘ σ_{hFn} = subst (hJn ξ) ∘ tau`**;
* the normals **`TLN rels ξ`**: `T, G, T⁴G, acd, adc`, and `q_r T` with `q_r = κ(r(hFn))`;
  `length_TLN : r + 5` (so `[] :: TLN` has `r + 6` entries);
* `zW u = κ([h_x, u(hFn)])`.
-/

namespace NormRoute

open SmallCancel SmallCancel.Embed SmallCancel.TheoremJ Tang WordProblem
open scoped commutatorElement

/-! ### `κ : F(c, d) → F(T, G)` -/

/-- `c ↦ TGT⁻¹`, `d ↦ T⁻¹GT` on letters. -/
def tgL : Fin 2 × Bool → W2
  | (0, true) => [(0, true), (1, true), (0, false)]
  | (0, false) => [(0, true), (1, false), (0, false)]
  | (1, true) => [(0, false), (1, true), (0, true)]
  | (1, false) => [(0, false), (1, false), (0, true)]

/-- `κ` on words. -/
def tgW (w : W2) : W2 := w.flatMap tgL

/-- `κ` on the free group. -/
def κ : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift fun i => FreeGroup.mk (tgL (i, true))

theorem mk_tgL (q : Fin 2 × Bool) :
    FreeGroup.mk (tgL q) = if q.2 then κ (FreeGroup.of q.1) else (κ (FreeGroup.of q.1))⁻¹ := by
  obtain ⟨i, b⟩ := q
  fin_cases i <;> cases b <;> simp [κ, tgL, FreeGroup.inv_mk] <;> rfl

theorem mk_tgW (w : W2) : FreeGroup.mk (tgW w) = κ (FreeGroup.mk w) := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rw [tgW, List.flatMap_cons, ← FreeGroup.mul_mk, ← tgW, ih, mk_tgL]
    obtain ⟨i, b⟩ := q
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [show FreeGroup.mk ((i, false) :: w) = (FreeGroup.of i)⁻¹ * FreeGroup.mk w by
        rw [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.mul_mk]; rfl, map_mul, map_inv]
    · simp only [if_true]
      rw [show FreeGroup.mk ((i, true) :: w) = FreeGroup.of i * FreeGroup.mk w by
        rw [FreeGroup.of, FreeGroup.mul_mk]; rfl, map_mul]

/-! ### The twisted words -/

variable {k : ℕ}

/-- The `J`-forms of the certificate words. -/
def hJn (ξ : Fin (k + 1) → XYWord) (j : Fin (k + 1)) : List (Fin 3) := jred (expandJ (ξ j))

/-- `x ↦ ξ_x`, `g_j ↦ ξ_j ξ_x⁻¹` (as words in `c, d`). -/
def hFn (ξ : Fin (k + 1) → XYWord) : Fin (k + 1) → W2 :=
  Fin.lastCases (cdW (ξ (Fin.last k))) fun j => cdW (ξ j.castSucc) ++ invA (cdW (ξ (Fin.last k)))

theorem iota_cdW' (ξ : XYWord) : iota (FreeGroup.mk (cdW ξ)) = hJ (jred (expandJ ξ)) := by
  rw [iota_cdW, hJ_jred]

theorem iota_hFn (ξ : Fin (k + 1) → XYWord) (g : Fin (k + 1)) :
    iota (FreeGroup.mk (hFn ξ g)) = ((subst (hJn ξ)).comp tau) (FreeGroup.of g) := by
  induction g using Fin.lastCases with
  | last =>
    simp only [hFn, Fin.lastCases_last, MonoidHom.comp_apply, tau, FreeGroup.lift_apply_of, if_true,
      Embed.subst, hJn]
    rw [iota_cdW']
  | cast j =>
    have hne : j.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j
    simp only [hFn, Fin.lastCases_castSucc, MonoidHom.comp_apply, tau, FreeGroup.lift_apply_of, hne,
      if_false, map_mul, map_inv, Embed.subst, hJn]
    rw [← FreeGroup.mul_mk, map_mul, mk_invA, map_inv, iota_cdW', iota_cdW']

/-- **`iota ∘ σ = ψ`.** -/
theorem iota_sigma (ξ : Fin (k + 1) → XYWord) :
    iota.comp (sigma (hFn ξ)) = (subst (hJn ξ)).comp tau := by
  refine FreeGroup.ext_hom _ _ fun g => ?_
  rw [MonoidHom.comp_apply, sigma, FreeGroup.lift_apply_of, iota_hFn]

/-! ### The normals -/

/-- `T⁴G`. -/
def t4gW : W2 := [(0, true), (0, true), (0, true), (0, true), (1, true)]

/-- `a c d = G · TGT⁻¹ · T⁻¹GT`. -/
def acdW : W2 := (1, true) :: tgW [(0, true), (1, true)]

/-- `a d c`. -/
def adcW : W2 := (1, true) :: tgW [(1, true), (0, true)]

/-- `q_r T`. -/
def qTW (ξ : Fin (k + 1) → XYWord) (r : Word k) : W2 := tgW (relJW (hFn ξ) r) ++ [(0, true)]

/-- **The normals** (without the leading `1`). -/
def TLN (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) : List W2 :=
  [(0, true)] :: [(1, true)] :: t4gW :: acdW :: adcW :: rels.map (qTW ξ)

theorem length_TLN (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) :
    (TLN rels ξ).length = rels.length + 5 := by
  simp [TLN]

theorem hasGensJ_TLN (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) : HasGensJ (TLN rels ξ) := by
  intro q
  fin_cases q <;> simp [TLN]

/-- `z_u = κ([h_x, u(hFn)])`. -/
def zW (ξ : Fin (k + 1) → XYWord) (u : Word k) : W2 := tgW (commJW (hFn ξ) u)

end NormRoute
