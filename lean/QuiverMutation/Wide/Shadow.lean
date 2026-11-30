import QuiverMutation.Wide.RunLift
import QuiverMutation.UserImpl.ShadowSound

/-!
# S2: Statement S (the obtuse shadow) at root level

`docs/lean-ug/ROUTE-A-WIDE-SUBCATEGORIES.md` §0 (S2), in the form consumed by WP4
(`UserImpl/ShadowSound.lean`, `prefix_silent_of_shadow`).

**`shadow_of_visited`**: let `U` be unitriangular, and let `C` and `CT` be visited families of the
adjacent program, `CT` obtuse with unitriangular Gram matrix and positive heights (the hypotheses of
`allRules_contra`). Then for every `S : Finset (Fin n)` the family `v = subFam C S rfl` (the members of
`C` indexed by `S`, in state order) has a `Shadow`: a family `σ` with
`χ(σ_a, σ_b) = δ_ab - N_ab`, `N ≥ 0` strictly upper triangular, `v = C σ` with `C ≥ 0` integral and
`det C = ±1`, and `ψ(σ_a) > 0`.

Proof: S0 (`visited_lift`, over `ℚ`) writes `C` as `M [E]` for an exceptional sequence of modules `E`
over the slice quiver; the members indexed by `S` form an exceptional sequence `X`; Theorem W gives
the simples `Y` of `C(X)`; `σ_a = M [Y_a]`, `N_ab = dim Ext¹(Y_a, Y_b)`, and `C` comes from (W4).

**`prefix_silent_of_visited`**: hence J, the `b < 0` clause and path shadow never fire at such `C`.
-/

namespace QuiverMutation.ST

open Matrix QuiverMutation.UserImpl QuiverMutation.AdjDescent QuiverMutation.InfRun

variable {n : ℕ}

/-- `ψ(M x) > 0` for `M = colMat CT`, `x ≥ 0`, `x ≠ 0`, when all `ψ(CT b) > 0`. -/
lemma ev_colMat_mulVec_pos {ψ : Fin n → ℝ} {CT : Fin n → Vec n} (hposT : ∀ a, 0 < ev ψ (CT a))
    {x : Vec n} (hx0 : ∀ i, 0 ≤ x i) (hx : x ≠ 0) : 0 < ev ψ (colMat CT *ᵥ x) := by
  have hev : ev ψ (colMat CT *ᵥ x) = ∑ b, (x b : ℝ) * ev ψ (CT b) := by
    simp only [ev, colMat, mulVec, dotProduct, of_apply, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hev]
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext hcon)
  have hnn : ∀ c, (0 : ℝ) ≤ (x c : ℝ) := fun c => by exact_mod_cast hx0 c
  refine Finset.sum_pos' (fun c _ => mul_nonneg (hnn c) (hposT c).le) ⟨b, Finset.mem_univ _, ?_⟩
  refine mul_pos (lt_of_le_of_ne (hnn b) ?_) (hposT b)
  exact_mod_cast hb.symm

/-- **S2 (Statement S)**: every subfamily of a visited family of a run ending obtuse with positive
heights has an obtuse shadow. -/
theorem shadow_of_visited {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C CT : Fin n → Vec n}
    (hv : Visited U ψ C) (hvT : Visited U ψ CT) (hgT : IsUnitri (gram U CT))
    (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0) (hposT : ∀ a, 0 < ev ψ (CT a))
    (S : Finset (Fin n)) : Nonempty (Shadow U ψ (subFam C S rfl)) := by
  obtain ⟨E, hE, hC⟩ := visited_lift ℚ hU hv hvT hgT hobT hposT
  have hskew := sliceB_skew U CT
  have hup := sliceB_upper U hobT
  have hcomp : (colMat CT)ᵀ * U * colMat CT = companion (sliceB U CT) := by
    rw [companion_sliceB U hgT, colMat_gram]
  set f := S.orderEmbOfFin rfl
  let X : Fin S.card → Rep ℚ (sliceB U CT) := fun a => E (f a)
  have hX : IsExcSeq fun a => (⟨X a, 0⟩ : SRep ℚ (sliceB U CT)) :=
    ⟨fun a => hE.1 _, fun a b hab => hE.2 _ _ (f.strictMono hab)⟩
  obtain ⟨Y, -, hYexc, hYhom, hYext, -, Cm, hC0, hCu, hXY⟩ := theoremW hskew hup X hX
  refine ⟨{
    σ := fun a => colMat CT *ᵥ (Y a).dimv
    N := fun a b => (extDim1 (Y a) (Y b) : ℤ)
    C := Cm
    N_nonneg := fun a b => Nat.cast_nonneg _
    N_upper := fun a b hba => ?_
    gram := fun a b => ?_
    C_nonneg := hC0
    C_unit := hCu
    v_eq := ?_
    ht_pos := fun a => ?_ }⟩
  · rcases hba.lt_or_eq with h | rfl
    · rw [hYext b a h, Nat.cast_zero]
    · rw [(hYexc b).2, Nat.cast_zero]
  · rw [bil_mulVec_mulVec, hcomp, ← euler hskew hup]
    by_cases hab : a = b
    · subst hab
      rw [(hYexc a).1, if_pos rfl]
      push_cast
      ring
    · rw [hYhom a b hab, if_neg hab]
      push_cast
      ring
  · funext a
    simp only [subFam]
    rw [hC (f a), show (E (f a)).dimv = (X a).dimv from rfl, hXY a, mulVec_sum]
    simp only [mulVec_smul]
  · refine ev_colMat_mulVec_pos hposT (fun i => ?_) (hYexc a).dimv_ne_zero
    simp only [Rep.dimv]
    positivity

/-- **Soundness of J, the `b < 0` clause and path shadow** at every visited family of a run ending
obtuse with positive heights (S2 + WP4's `prefix_silent_of_shadow`). -/
theorem prefix_silent_of_visited {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ}
    {C CT : Fin n → Vec n} (hv : Visited U ψ C) (hvT : Visited U ψ CT) (hgT : IsUnitri (gram U CT))
    (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0) (hposT : ∀ a, 0 < ev ψ (CT a)) :
    ¬ JFires U ψ C ∧ ¬ BFires U ψ C ∧ ¬ PSFires U ψ C :=
  prefix_silent_of_shadow (shadow_of_visited hU hv hvT hgT hobT hposT)

end QuiverMutation.ST
