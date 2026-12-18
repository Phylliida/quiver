import QuiverMutation.Plane.Free.ScalarSeven
/-!
A single product for the full run. At a height below δ assign weight 1;
otherwise assign weight Lx/δ. Choose L large enough to absorb N additions
of a frozen column. This removes stretches and their boundary cases.
-/
namespace QuiverMutation.Plane.Free.Ledger
open Matrix Bit Costed DyadicDescent
variable {n : ℕ} {a δ x y z f c : ℝ}

noncomputable def wt (a δ x : ℝ) := if δ ≤ x then a*x else 1

structure Scale (a δ : ℝ) : Prop where
  pos : 0 < a
  large : 2 ≤ a*δ

namespace Scale
variable (s : Scale a δ)
include s
lemma high (h : δ ≤ x) : 2 ≤ wt a δ x := by
  rw [wt,if_pos h];exact s.large.trans (mul_le_mul_of_nonneg_left h s.pos.le)
lemma one (x : ℝ) : 1 ≤ wt a δ x := by
  by_cases h : δ ≤ x
  · exact (by norm_num : (1:ℝ) ≤ 2).trans (s.high h)
  simp [wt,h]
lemma wp (x : ℝ) : 0 < wt a δ x := lt_of_lt_of_le zero_lt_one (s.one x)
lemma mono {x y : ℝ} (h : x ≤ y) : wt a δ x ≤ wt a δ y := by
  by_cases h1 : δ ≤ x
  · rw [wt,wt,if_pos h1,if_pos (h1.trans h)];exact mul_le_mul_of_nonneg_left h s.pos.le
  rw [wt,if_neg h1];exact s.one _
omit s in
lemma upper (h : δ ≤ y) : wt a δ y = a*y := if_pos h

/-- The affine cost factor is paid by either a halving or the drop at δ. -/
lemma bigdrop (h : δ ≤ y) (l : 2*z ≤ y) (p : wt a δ y ≤ f * wt a δ z) : 2 ≤ f := by
  apply (mul_le_mul_iff_left₀ (s.wp z)).mp
  apply le_trans _ p
  by_cases hz : δ ≤ z
  · rw [upper hz,upper h];nlinarith only [mul_le_mul_of_nonneg_left l s.pos.le]
  rw [wt,if_neg hz,mul_one];exact s.high h

lemma restore (zn : 0 ≤ z) (hy : δ ≤ y) (unit : 1 ≤ f) (b : wt a δ y ≤ f * wt a δ z)
    (hx : δ ≤ x)
    (law : z = y - c*x ∨ (z = c*x-y ∧ 2*z ≤ y)) :
    wt a δ y + c * wt a δ x ≤ f^5 * wt a δ z := by
  have high := s.high hy
  have wz := s.wp z
  rw [upper hy,upper hx]
  have fb : a*y ≤ f*wt a δ z := by rwa [upper hy] at b
  by_cases hf : 2 ≤ f
  · have hy' : c*x ≤ 2*y := by rcases law with e|⟨e,h⟩ <;> linarith [show 0 ≤ y by nlinarith [s.pos,s.large]]
    have q : 3*f ≤ f^5 := by
      rw [show 5 = 4+1 by rfl,pow_succ]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hf _)) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hy' s.pos.le,fb,mul_le_mul_of_nonneg_right q wz.le]
  have hz : δ ≤ z := by
    by_contra hn
    rw [show wt a δ z = 1 from if_neg hn,mul_one] at b;linarith
  have e := law.resolve_right (fun h => hf (s.bigdrop hy h.2 b))
  have w : 2*f-1 ≤ f^5 := by
    have q := pow_le_pow_right₀ unit (by decide : 2 ≤ 5)
    nlinarith [sq_nonneg (f-1)]
  have eq : wt a δ z = a*(y-c*x) := by rw [upper hz,e]
  linarith only [eq,fb,mul_le_mul_of_nonneg_right w wz.le]
end Scale

/-- Divisions: the old weights are comparable, the larger drops at least
by half, and the quotient does not exceed the loss factor. -/
lemma division_est {X Y Z : ℝ} (hz : 0 < Z) (p : 2 ≤ f) (ac : 0 ≤ c) (h : c ≤ f)
    (xx : X ≤ Y) (yy : Y ≤ 2*(f*Z)) : (X + (c+1)*(Y+X)) ≤ f^5*Z := by
  have q : 4*f+6 ≤ f^4 := by
    have e : 8*f ≤ f^4 := by
      rw [show 4 = 3+1 by rfl,pow_succ]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) p 3)) (by linarith)
    linarith
  calc _ ≤ 2*(f*Z)+(f+1)*(2*(f*Z)+2*(f*Z)) := by
         have fp : 0 ≤ f := by linarith
         have i := xx.trans yy
         apply add_le_add i
         exact (mul_le_mul_of_nonneg_left (add_le_add yy i) (by linarith : 0 ≤ c+1)).trans
           (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
       _ = (4*f+6)*(f*Z) := by ring
       _ ≤ f^4*(f*Z) := mul_le_mul_of_nonneg_right q (mul_nonneg (by linarith) hz.le)
       _ = _ := by ring

variable {φ : Fin n → ℝ} {b d : Basis n}
noncomputable def mass (a δ : ℝ) (φ : Fin n → ℝ) (b : Basis n) := ∏ i, wt a δ (heights φ b i)
lemma mass_one (s : Scale a δ) (φ : Fin n → ℝ) (b : Basis n) : 1 ≤ mass a δ φ b :=
  Finset.one_le_prod (fun _ _ => s.one _)

/-- Only the quotient of products is needed, not an expansion of the two changed factors. -/
lemma loss (s : Scale a δ) (le : Decreases φ b d) :
    ∃ f : ℝ, 1 ≤ f ∧ mass a δ φ b = f * mass a δ φ d ∧
      ∀ i, wt a δ (heights φ b i) ≤ f * wt a δ (heights φ d i) := by
  have pos := lt_of_lt_of_le zero_lt_one (mass_one s φ d)
  refine ⟨mass a δ φ b / mass a δ φ d, (one_le_div pos).mpr ?_, (div_mul_cancel₀ _ pos.ne').symm, ?_⟩
  · exact Finset.prod_le_prod (fun i _ => (s.wp _).le) (fun i _ => s.mono (le.le i))
  intro i
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  unfold mass
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),←Finset.mul_prod_erase Finset.univ
    (fun j => wt a δ (heights φ b j)) (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, wt a δ (heights φ d j)) ≤ ∏ j ∈ Finset.univ.erase i, wt a δ (heights φ b j) :=
    Finset.prod_le_prod (fun j _ => (s.wp _).le) (fun j _ => s.mono (le.le j))
  rw [mul_assoc, mul_comm (∏ j ∈ _, _) (wt _ _ _)]
  gcongr <;> exact (s.wp _).le
end QuiverMutation.Plane.Free.Ledger
