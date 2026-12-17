import QuiverMutation.Plane.Slice

/-! From one small strict-cut section to every on-wall completion. -/
namespace QuiverMutation.Plane
open Matrix ST
variable {n : ℕ} {Q U B : Mat n} {σ : Equiv.Perm (Fin n)} {φ : Fin n → ℝ} {sd : SpectralData Q}
    {k : Fin n → ℤ} {W : ℤ × Fin n → Prop} {w : Mat n}

def D0 (n β : ℕ) := (2*n*(1+β))^(2*n)
def H0 (n β : ℕ) := D0 n β ^ (5*n)
def M0 (n β : ℕ) := 4^n * H0 n β ^ (3*n)
def M1 (n β : ℕ) := (1+n*D0 n β)*M0 n β

lemma companion_max {D : ℤ} (one : 1 ≤ D) (bound : ∀ i j, |Q i j| ≤ D) (i j : Fin n) :
    |companion Q i j| ≤ D := by
  unfold companion; split_ifs
  · rwa [abs_one]
  · rw [abs_neg];exact bound i j
  · rw [abs_zero];omega

lemma chart_small (C : Chart (companionAt B σ) φ) (d : 1 ≤ (D0 n (maxAbs B):ℤ))
    (bound : ∀ i j, |C.Q i j| ≤ (D0 n (maxAbs B):ℤ))
    (s : ∀ j, ∑ i, |C.L i j| ≤ (M1 n (maxAbs B):ℤ)) : C.Small (box n (maxAbs B)) := by
  let β := maxAbs B
  let D : ℤ := D0 n β
  let M : ℤ := M1 n β
  let N := companionInv (relabel σ B)
  have hD : 0 ≤ D := by unfold D; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have left : N * (C.Lᵀ * companion C.Q) = C.L⁻¹ := by
    symm;apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_assoc,C.gram];exact companionInv_mul _
  have hb (i j) : |relabel σ B i j| ≤ (β:ℤ) := abs_le_maxAbs B _ _
  refine ⟨M,(1+(β:ℤ))^(n-1)*(M*D),by positivity,?_,?_,s⟩
  · unfold M D
    change _ ≤ ((D0 n β * (1+β)^(n-1) * M1 n β ^ 2 : ℕ) : ℤ)
    push_cast;exact le_of_eq (by ring)
  have h (i j) : |(C.Lᵀ * companion C.Q) i j| ≤ M*D := by
    rw [mul_apply];apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (s i) hD)
    rw [Finset.sum_mul];apply Finset.sum_le_sum; intro l _
    rw [abs_mul,transpose_apply]
    exact mul_le_mul_of_nonneg_left (companion_max d bound l j) (abs_nonneg _)
  intro i j;rw [←left,mul_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (companionInv_rowsum_le hb i) (mul_nonneg hM hD))
  rw [Finset.sum_mul];apply Finset.sum_le_sum;intro l _
  rw [abs_mul];exact mul_le_mul_of_nonneg_left (h l j) (abs_nonneg _)

lemma atlas_from_one (hq : Base Q) (A : Axis (companionAt B σ) φ Q sd)
    (base : Cut sd A.u (fun _ => False) k) (d : 1 ≤ (D0 n (maxAbs B):ℤ))
    (bound : ∀ i j, |Q i j| ≤ (D0 n (maxAbs B):ℤ))
    (s : ∀ j, ∑ i, |Row Q k (A.L *ᵥ simple j) i| ≤ (M0 n (maxAbs B):ℤ)) :
    Atlas (companionAt B σ) φ (box n (maxAbs B)) := by
  intro Z free hz
  obtain ⟨l,cut⟩ := cut_exists hq base (wants A Z)
  obtain ⟨w,hw⟩ := secFrame_exists hq.sk hq.up (cut_section hq cut)
  obtain ⟨S⟩ := make_slice hq A cut hw
  refine ⟨S.chart,chart_small S.chart d ?_ ?_,fun v h hr =>
    S.pos v (cut_orients hq A free cut hw h (hz v h) (S.root v hr))⟩
  · intro i j;rw [S.rel,relabel_apply];unfold secQ;split_ifs <;> simpa using bound (S.τ i) (S.τ j)
  · intro j; simp only [S.coord]
    rw [Equiv.sum_comp S.τ (fun a => |Row Q l (A.L *ᵥ simple j) a|)]
    refine (row_compare hq base cut (by omega) bound _).trans ?_
    rw [M1,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (s j) (by positivity)

end QuiverMutation.Plane
