import QuiverMutation.SignCoherence.Kernel

/-!
# Kernel vectors at checkpoints are block-constant (sign-coherence counterexample, S2)

Step 3 (a) of `ESC-COUNTEREXAMPLE-PROOF.md`: for `det X ≠ 0` and `π = ±1`, every `v` with `ck16 X π v = 0` is
constant on each block. Subtracting the two `ε`-equations of a site gives `H w = 0` (`H` invertible), so `v` is
constant on sites; then the left (right) panel equations give `X z = 0` (`Xᵀ z = 0`).
-/

namespace SignCoherence

open QuiverMutation Tang Matrix

set_option maxHeartbeats 1000000 in
theorem ker_blockConst (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ) (hdet : X.det ≠ 0)
    (hπ : ∀ Q, π Q = 1 ∨ π Q = -1) (v : Fin 16 → ℤ) (hv : ck16 X π *ᵥ v = 0) :
    ∀ a : MI, v (enc16 a) = v (enc16 (a.1, a.2.1, 0, 0)) := by
  have hk : ∀ a : MI, ∑ b : MI, mm X π a b * v (enc16 b) = 0 := fun a => by
    rw [← mulVec_ck16, hv]; rfl
  rw [Matrix.det_fin_two] at hdet
  have h0000 := hk (0, 0, 0, 0)
  have h0001 := hk (0, 0, 0, 1)
  have h0010 := hk (0, 0, 1, 0)
  have h0011 := hk (0, 0, 1, 1)
  have h0100 := hk (0, 1, 0, 0)
  have h0101 := hk (0, 1, 0, 1)
  have h0110 := hk (0, 1, 1, 0)
  have h0111 := hk (0, 1, 1, 1)
  have h1000 := hk (1, 0, 0, 0)
  have h1001 := hk (1, 0, 0, 1)
  have h1010 := hk (1, 0, 1, 0)
  have h1011 := hk (1, 0, 1, 1)
  have h1100 := hk (1, 1, 0, 0)
  have h1101 := hk (1, 1, 0, 1)
  have h1110 := hk (1, 1, 1, 0)
  have h1111 := hk (1, 1, 1, 1)
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, mm, Em, Hm, sg, Fin.isValue, if_true, if_false,
    Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, reduceCtorEq, ite_true, ite_false] at h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111 h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111
  rcases hπ 0 with p0 | p0 <;> rcases hπ 1 with p1 | p1 <;> simp only [p0, p1] at h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111 h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111 <;>
  · -- site constancy
    have s0100 : v (enc16 (0, 1, 0, 1)) = v (enc16 (0, 1, 0, 0)) := by linarith only [h0000, h0001, h0010, h0011]
    have s0110 : v (enc16 (0, 1, 1, 1)) = v (enc16 (0, 1, 1, 0)) := by linarith only [h0000, h0001, h0010, h0011]
    have s0000 : v (enc16 (0, 0, 0, 1)) = v (enc16 (0, 0, 0, 0)) := by linarith only [h0100, h0101, h0110, h0111]
    have s0010 : v (enc16 (0, 0, 1, 1)) = v (enc16 (0, 0, 1, 0)) := by linarith only [h0100, h0101, h0110, h0111]
    have s1100 : v (enc16 (1, 1, 0, 1)) = v (enc16 (1, 1, 0, 0)) := by linarith only [h1000, h1001, h1010, h1011]
    have s1110 : v (enc16 (1, 1, 1, 1)) = v (enc16 (1, 1, 1, 0)) := by linarith only [h1000, h1001, h1010, h1011]
    have s1000 : v (enc16 (1, 0, 0, 1)) = v (enc16 (1, 0, 0, 0)) := by linarith only [h1100, h1101, h1110, h1111]
    have s1010 : v (enc16 (1, 0, 1, 1)) = v (enc16 (1, 0, 1, 0)) := by linarith only [h1100, h1101, h1110, h1111]
    simp only [s0100, s0110, s0000, s0010, s1100, s1110, s1000, s1010] at h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111 h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111
    have c0 : 4 * (X 0 0 * (v (enc16 (1, 0, 0, 0)) - v (enc16 (1, 0, 1, 0))) + X 0 1 * (v (enc16 (1, 1, 0, 0)) - v (enc16 (1, 1, 1, 0)))) = 0 := by
      linear_combination h0000 + h0001
    have c1 : 4 * (X 1 0 * (v (enc16 (1, 0, 0, 0)) - v (enc16 (1, 0, 1, 0))) + X 1 1 * (v (enc16 (1, 1, 0, 0)) - v (enc16 (1, 1, 1, 0)))) = 0 := by
      linear_combination h0100 + h0101
    have d0 : 4 * (X 0 0 * (v (enc16 (0, 0, 0, 0)) - v (enc16 (0, 0, 1, 0))) + X 1 0 * (v (enc16 (0, 1, 0, 0)) - v (enc16 (0, 1, 1, 0)))) = 0 := by
      linear_combination -(h1000 + h1001)
    have d1 : 4 * (X 0 1 * (v (enc16 (0, 0, 0, 0)) - v (enc16 (0, 0, 1, 0))) + X 1 1 * (v (enc16 (0, 1, 0, 0)) - v (enc16 (0, 1, 1, 0)))) = 0 := by
      linear_combination -(h1100 + h1101)
    clear h0000 h0001 h0010 h0011 h0100 h0101 h0110 h0111 h1000 h1001 h1010 h1011 h1100 h1101 h1110 h1111
    have z0 : (X 0 0 * X 1 1 - X 0 1 * X 1 0) * (4 * (v (enc16 (1, 0, 0, 0)) - v (enc16 (1, 0, 1, 0)))) = 0 := by
      linear_combination X 1 1 * c0 - X 0 1 * c1
    have z1 : (X 0 0 * X 1 1 - X 0 1 * X 1 0) * (4 * (v (enc16 (1, 1, 0, 0)) - v (enc16 (1, 1, 1, 0)))) = 0 := by
      linear_combination X 0 0 * c1 - X 1 0 * c0
    have z2 : (X 0 0 * X 1 1 - X 0 1 * X 1 0) * (4 * (v (enc16 (0, 0, 0, 0)) - v (enc16 (0, 0, 1, 0)))) = 0 := by
      linear_combination X 1 1 * d0 - X 1 0 * d1
    have z3 : (X 0 0 * X 1 1 - X 0 1 * X 1 0) * (4 * (v (enc16 (0, 1, 0, 0)) - v (enc16 (0, 1, 1, 0)))) = 0 := by
      linear_combination X 0 0 * d1 - X 0 1 * d0
    have t0 := (mul_eq_zero.1 z0).resolve_left hdet
    have t1 := (mul_eq_zero.1 z1).resolve_left hdet
    have t2 := (mul_eq_zero.1 z2).resolve_left hdet
    have t3 := (mul_eq_zero.1 z3).resolve_left hdet
    clear z0 z1 z2 z3 c0 c1 d0 d1
    rintro ⟨P, i, s, e⟩
    fin_cases P <;> fin_cases i <;> fin_cases s <;> fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> omega

theorem pos_8 : pos 8 = 8 := rfl
theorem pos_4 : pos 4 = 4 := rfl
theorem pos_n8 : pos (-8) = 0 := rfl
theorem pos_n4 : pos (-4) = 0 := rfl

set_option maxHeartbeats 4000000 in
/-- **Budgets at a checkpoint are constant on blocks** for a block-constant vector. -/
theorem budget_blockConst (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ) (hπ : ∀ Q, π Q = 1 ∨ π Q = -1)
    (v : Fin 16 → ℤ) (vb : Fin 2 → Fin 2 → ℤ) (hv : ∀ P i s e, v (enc16 (P, i, s, e)) = vb P i)
    (P i s e : Fin 2) : budget (ck16 X π) v (enc16 (P, i, s, e)) = budget (ck16 X π) v (enc16 (P, i, 0, 0)) := by
  rw [budget_ck16, budget_ck16]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hv]
  rcases hπ 0 with p0 | p0 <;> rcases hπ 1 with p1 | p1 <;>
  fin_cases P <;> fin_cases i <;> fin_cases s <;> fin_cases e <;>
  simp only [mm, Em, Hm, sg, p0, p1, Fin.isValue, Fin.zero_eta, Fin.mk_one, if_true, if_false, one_ne_zero,
    zero_ne_one, ite_true, ite_false, one_mul, mul_one, neg_mul, mul_neg, neg_neg, pos_8, pos_4, pos_n8,
    pos_n4] <;> ring

/-- `B₀`, the mutable part of `escB`. -/
def B0 : Mat 16 := ck16 X0 (fun _ => 1)

theorem mutPart_escB : mutPart escB = B0 := by
  rw [escB_eq, mutPart_ckM]; rfl

/-- **`(B₀, 𝟏)` is a strict source.** -/
theorem isStrictSource_B0 : KDesc.IsStrictSource B0 (fun _ => 1) := by
  decide +kernel

end SignCoherence
