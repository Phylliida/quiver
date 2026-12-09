import QuiverMutation.SkewUG.RootsG

/-!
# The polynomial method for separated vector families (SKEWUG, M4)

`card_le_sep`: let `M` be an integer matrix, `Q = UGFinite.Q M`, and `T` a finite set of integer vectors with
`Q(u,u) = 2 d_u`, `d_u > 0`. Suppose a finite set `Ks ∌ 2` of integers separates `T`: for `u ≠ v` in `T`,
`Q(u,v) = a·d_u` with `a ∈ Ks`, or `a = 2` and `Q(v,v) = 4 d_u`. Then `|T| ≤ (s+1)^{|Ks|+2}`.
The functions `f_u(w) = ∏_{k ∈ Ks} (Q(u,w)/d_u - k) · (Q(w,w) - 4 d_u)` are polynomials of degree `|Ks| + 2`
with `f_u(v) = 0` for `v ≠ u` and `f_u(u) ≠ 0`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The polynomial method.** -/
theorem card_le_sep (M : Matrix ι ι ℤ) (T : Finset (ι → ℤ)) (du : (ι → ℤ) → ℤ)
    (hdu : ∀ u ∈ T, 0 < du u) (hnorm : ∀ u ∈ T, Q M u u = 2 * du u) (Ks : Finset ℤ) (h2 : (2 : ℤ) ∉ Ks)
    (hsep : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      ∃ a : ℤ, Q M u v = a * du u ∧ (a ∈ Ks ∨ (a = 2 ∧ Q M v v = 4 * du u))) :
    T.card ≤ (Fintype.card ι + 1) ^ (Ks.card + 2) := by
  classical
  let val : Option ι → (T → ℚ) := fun o w => o.elim 1 fun k => ((w.1 k : ℤ) : ℚ)
  let s : Finset (T → ℚ) := Finset.univ.image val
  let V : Submodule ℚ (T → ℚ) := Submodule.span ℚ (s : Set (T → ℚ))
  have hs : s.card ≤ Fintype.card ι + 1 :=
    Finset.card_image_le.trans (by simp [Fintype.card_option])
  have hval : ∀ o, val o ∈ V := fun o =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem val (Finset.mem_univ o)))
  have hlin : ∀ (c : ι → ℚ) (c0 : ℚ), (fun w : T => ∑ k, c k * ((w.1 k : ℤ) : ℚ) + c0) ∈ V := by
    intro c c0
    have : (fun w : T => ∑ k, c k * ((w.1 k : ℤ) : ℚ) + c0) =
        ∑ k, c k • val (some k) + c0 • val none := by
      funext w
      simp [val, Finset.sum_apply]
    rw [this]
    exact V.add_mem (V.sum_mem fun k _ => V.smul_mem _ (hval _)) (V.smul_mem _ (hval _))
  have hdup : ∀ u : T, 0 < du u.1 := fun u => hdu u.1 u.2
  let L : T → T → ℚ := fun u w => (Q M u.1 w.1 : ℚ) / du u.1
  let N2 : T → ℚ := fun w => (Q M w.1 w.1 : ℚ)
  let f : T → T → ℚ := fun u => (∏ k ∈ Ks, fun w => L u w - k) * fun w => N2 w - 4 * du u.1
  have hL : ∀ u (c : ℚ), (fun w => L u w - c) ∈ V := by
    intro u c
    have : (fun w => L u w - c) =
        fun w : T => ∑ k, ((∑ i, u.1 i * M i k : ℤ) : ℚ) / du u.1 * ((w.1 k : ℤ) : ℚ) + (-c) := by
      funext w
      simp only [L, Q]
      push_cast
      rw [sub_eq_add_neg]
      congr 1
      simp only [Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]; exact hlin _ _
  have hN2 : ∀ u : T, (fun w => N2 w - 4 * du u.1) ∈ V ^ 2 := by
    intro u
    have : (fun w => N2 w - 4 * du u.1) =
        ∑ i, val (some i) * (fun w : T => ∑ k, ((M i k : ℤ) : ℚ) * ((w.1 k : ℤ) : ℚ) + 0) +
          (-(4 * (du u.1 : ℚ))) • (val none * val none) := by
      funext w
      simp only [N2, Q, val, Option.elim, Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_zero, mul_one]
      push_cast
      rw [sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this, pow_two]
    exact (V * V).add_mem ((V * V).sum_mem fun i _ => Submodule.mul_mem_mul (hval _) (hlin _ _))
      ((V * V).smul_mem _ (Submodule.mul_mem_mul (hval _) (hval _)))
  have hprod : ∀ u : T, ∀ S : Finset ℤ, (∏ k ∈ S, fun w => L u w - k) ∈ V ^ S.card := by
    intro u S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.card_empty, pow_zero]
      exact Submodule.mem_one.2 ⟨1, by simp⟩
    | insert k S hk ih =>
      rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, pow_succ']
      exact Submodule.mul_mem_mul (hL u k) ih
  have hf : ∀ u, f u ∈ V ^ (Ks.card + 2) := by
    intro u
    rw [pow_add]
    exact Submodule.mul_mem_mul (hprod u Ks) (hN2 u)
  have hfapp : ∀ u w, f u w = (∏ k ∈ Ks, (L u w - k)) * (N2 w - 4 * du u.1) := by
    intro u w
    simp only [f, Pi.mul_apply, Finset.prod_apply]
  have hdiag : ∀ u, f u u ≠ 0 := by
    intro u
    have hLu : L u u = 2 := by
      simp only [L]; rw [hnorm u.1 u.2]; push_cast
      field_simp [(show (du u.1 : ℚ) ≠ 0 by exact_mod_cast (hdup u).ne')]
    have hNu : N2 u = 2 * du u.1 := by simp only [N2]; rw [hnorm u.1 u.2]; push_cast; rfl
    rw [hfapp, hLu, hNu]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => ?_) ?_
    · intro h0
      have : (k : ℚ) = 2 := by linarith
      have hk2 : k = 2 := by exact_mod_cast this
      exact h2 (hk2 ▸ hk)
    · have : (0 : ℚ) < du u.1 := by exact_mod_cast hdup u
      intro h0; linarith
  have hoff : ∀ u v, u ≠ v → f u v = 0 := by
    intro u v huv
    have huv' : u.1 ≠ v.1 := fun h' => huv (Subtype.ext h')
    obtain ⟨a, ha, hor⟩ := hsep u.1 u.2 v.1 v.2 huv'
    have hLv : L u v = a := by
      simp only [L]; rw [ha]; push_cast
      field_simp [(show (du u.1 : ℚ) ≠ 0 by exact_mod_cast (hdup u).ne')]
    rw [hfapp, hLv]
    rcases hor with hK | ⟨-, h4⟩
    · rw [Finset.prod_eq_zero hK (by ring), zero_mul]
    · have : N2 v = 4 * du u.1 := by simp only [N2]; rw [h4]; push_cast; ring
      rw [this]; ring
  let g : T → (V ^ (Ks.card + 2) : Submodule ℚ (T → ℚ)) := fun u => ⟨f u, hf u⟩
  have hli : LinearIndependent ℚ g := by
    rw [linearIndependent_iff']
    intro t c hc u hu
    have := congr_arg (fun x : (V ^ (Ks.card + 2) : Submodule ℚ (T → ℚ)) => (x : T → ℚ) u) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply, g] at this
    rw [Finset.sum_eq_single u (fun v _ hvu => by rw [hoff v u hvu, mul_zero])
      (fun hu' => absurd hu hu')] at this
    exact (mul_eq_zero.1 this).resolve_right (hdiag u)
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at h1
  have h2' : Module.finrank ℚ (V ^ (Ks.card + 2) : Submodule ℚ (T → ℚ)) ≤ (s ^ (Ks.card + 2)).card := by
    have e : (V ^ (Ks.card + 2) : Submodule ℚ (T → ℚ)) =
        Submodule.span ℚ ((s ^ (Ks.card + 2) : Finset (T → ℚ)) : Set (T → ℚ)) := by
      rw [Submodule.span_pow, Finset.coe_pow]
    rw [e]
    exact finrank_span_finset_le_card _
  have h3 : (s ^ (Ks.card + 2)).card ≤ s.card ^ (Ks.card + 2) := Finset.card_pow_le
  calc T.card ≤ _ := h1
    _ ≤ _ := h2'
    _ ≤ _ := h3
    _ ≤ _ := Nat.pow_le_pow_left hs _

end SkewUG

end QuiverMutation
