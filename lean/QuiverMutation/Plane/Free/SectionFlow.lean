import QuiverMutation.Plane.Free.Gradient
namespace QuiverMutation.Plane.Free
open Matrix ST Finset
variable {n : ℕ} {r : ℝ} {B Q : Mat n} {Y : Fin n → ℝ}
noncomputable def out (B : Mat n) (Y : Fin n → ℝ) (i : Fin n) := ∑ j, ppR (B i j) * Y j
noncomputable def rate (B : Mat n) (Y : Fin n → ℝ) (r : ℝ) (i j : Fin n) :=
  (ppR (B i j) + r * ppR (B j i)) * Y j / Y i

lemma current_of (sk : IsSkew B) (hr : 1 < r) (hy : ∀ i, 0 < Y i)
    (eq : ∀ i, (1+r)*Y i = out B Y i + r * out Bᵀ Y i) : Current r (rate B Y r) := by
  have rp : 0 < r := by linarith
  refine ⟨hr,fun i j => div_nonneg (mul_nonneg (add_nonneg (ppR_nonneg _) (mul_nonneg rp.le
    (ppR_nonneg _))) (hy j).le) (hy i).le,?_,?_⟩
  · intro i
    simp only [rate,←sum_div,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
    rw [div_eq_iff (hy i).ne'];exact (eq i).symm
  · intro i j p
    have nz : B i j ≠ 0 := by
      intro h; rw [rate,sk i j,h] at p;simp [ppR] at p
    have e : rate B Y r i j * rate B Y r j i = r*(B i j:ℝ)^2 := by
      rw [rate,rate,sk i j]
      rcases lt_or_gt_of_ne nz with a|a
      · rw [ppR_of_nonpos a.le,ppR_of_nonneg (by omega)];push_cast;field_simp [(hy i).ne',(hy j).ne'];ring
      · rw [ppR_of_nonneg a.le,ppR_of_nonpos (by omega)];field_simp [(hy i).ne',(hy j).ne'];ring
    rw [e]
    by_cases l : |B i j| = 1
    · left;rw [←sq_abs,←Int.cast_abs,l];simp
    · right;have a : (2:ℝ) ≤ |(B i j:ℝ)| := by exact_mod_cast (show (2:ℤ) ≤ |B i j| by have := abs_pos.mpr nz;omega)
      rw [←sq_abs,mul_comm 4];exact mul_le_mul_of_nonneg_left (by nlinarith) rp.le

lemma gap_of (sk : IsSkew B) (hr : 1 < r) (hy : ∀ i, 0 < Y i)
    (eq : ∀ i, (1+r)*Y i = out B Y i + r * out Bᵀ Y i) (i : Fin n) (pos : 0 < out B Y i - Y i) :
    eps r * Y i ≤ r^n * (out B Y i - Y i) := by
  let T := univ.filter fun j => 0 < B i j
  have et : ∑ j ∈ T, rate B Y r i j = out B Y i / Y i := by
    unfold T;rw [out,Finset.sum_div,sum_filter];apply sum_congr rfl;intro j _
    rw [rate,sk i j];split
    · rename_i h;rw [ppR_of_nonpos (neg_nonpos.mpr h.le)];ring
    · rename_i h;rw [ppR_of_nonpos (not_lt.mp h)];ring
  have h := (current_of sk hr hy eq).gradient (i:=i) T (by rw [et,one_lt_div (hy i)];linarith)
  rw [et,div_sub_one (hy i).ne',←mul_div_assoc,le_div_iff₀ (hy i)] at h;exact h

variable {k : Fin n → ℤ} {w : Mat n} {sd : SpectralData Q}
noncomputable def tip (f : Fin n → ℝ) (Q : Mat n) (k : Fin n → ℤ) (i : Fin n) :=
  ev f (tclass Q (k i) i)

lemma secSum (sk : IsSkew Q) (Y : Fin n → ℝ) (i : Fin n) :
    ∑ j, (secE Q k i j : ℝ) * Y j = Y i - out (secQ Q k) Y i ∧
    ∑ j, (secE Q k j i : ℝ) * Y j = Y i - out (secQ Q k)ᵀ Y i := by
  have ce (a b) : (secE Q k a b : ℝ) = (if a = b then 1 else 0) - ppR (secQ Q k a b) := by
    by_cases e : a = b
    · subst b;have z : secQ Q k a a = 0 := by have := secQ_skew sk k a a;omega
      simp [secE,z,ppR]
    · simp [secE,e,ppR,QuiverMutation.pos]
  simp only [ce,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,
    if_true,out,transpose_apply,and_self]

lemma secEval (hq : Base Q) (fr : SecFrame Q k w) (f : Fin n → ℝ) (z : ℝ)
    (shift : ∀ i, ev f (tclass Q (k i + 1) i) = z * tip f Q k i) (i : Fin n) :
    let Y := tip f Q k
    let B := secQ Q k
    ev f (w *ᵥ simple i) = Y i - out B Y i ∧
    ev f (w *ᵥ simple i) = z * (out Bᵀ Y i - Y i) := by
  intro Y B
  obtain ⟨a,b⟩ := secSum (k:=k) hq.sk Y i
  constructor
  · rw [fr.gamma_eq hq.sk,ev_sum_smul];exact a
  · rw [fr.gamma_eq' hq.sk hq.up,ev_neg,ev_sum_smul]
    simp only [← tclass_succ hq.sk hq.up,shift,mul_left_comm _ z,← Finset.mul_sum]
    rw [b];unfold B;ring

lemma gradients (hq : Base Q) (sd : SpectralData Q) (fr : SecFrame Q k w) (i : Fin n)
    (neg : ev (pF sd) (w *ᵥ simple i) < 0) (pos : 0 < ev (qF sd) (w *ᵥ simple i)) :
    eps sd.ρ * tip (pF sd) Q k i ≤ sd.ρ^n * (-ev (pF sd) (w *ᵥ simple i)) ∧
    eps sd.ρ * tip (qF sd) Q k i ≤ sd.ρ^(n+1) * ev (qF sd) (w *ᵥ simple i) := by
  have hr := sd.one_lt
  have rp : 0 < sd.ρ := by linarith
  have a := secEval hq fr (pF sd) sd.ρ (fun j => by
    simp only [tip,pF_tclass hq.sk hq.up,zpow_add₀ rp.ne',zpow_one];ring)
  have b := secEval hq fr (qF sd) sd.ρ⁻¹ (fun j => by
    simp only [tip,qF_tclass hq.sk hq.up,neg_add,zpow_add₀ rp.ne',_root_.zpow_neg,zpow_one];field_simp)
  have p (j) : 0 < tip (pF sd) Q k j := pF_tclass_pos hq.sk hq.up sd _ _
  have q (j) : 0 < tip (qF sd) Q k j := qF_tclass_pos hq.sk hq.up sd _ _
  have b' (j) : sd.ρ * ev (qF sd) (w *ᵥ simple j) = out (secQ Q k)ᵀ (tip (qF sd) Q k) j - tip (qF sd) Q k j := by rw [(b j).2,←mul_assoc,mul_inv_cancel₀ rp.ne',one_mul]
  constructor
  · rw [(a i).1,neg_sub]
    apply gap_of (secQ_skew hq.sk k) hr p
    · intro j;linarith only [(a j).1,(a j).2]
    · linarith only [neg,(a i).1]
  · have sk : IsSkew (secQ Q k)ᵀ := fun x y => secQ_skew hq.sk k y x
    rw [pow_succ,mul_assoc,b' i]
    apply gap_of sk hr q
    · intro j;rw [transpose_transpose];linear_combination b' j - sd.ρ * (b j).1
    · rw [←b' i]; exact mul_pos rp pos
end QuiverMutation.Plane.Free
