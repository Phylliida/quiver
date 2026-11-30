import QuiverMutation.UserImpl.Cap.CapFrame
import QuiverMutation.UserImpl.Cap.CapKron

/-!
# The ratio `H₀/h_min` (CAP-LEAN-BLUEPRINT M8.2, CAP Step 5)

With `a = adj(ρI − c)_{r,·}`, `b = adj(ρI − c⁻¹)_{r',·}`, `a₀ = a_{k₀}`, `b₀ = b_{k₁}` and `t = s² = 2^{1/(n+1)}`:
`ζ(x) := s a₀ b₀ ψ(x) = t·a(x) b₀ + ε·b(x) a₀ = t F(ρ) + G(ρ)` with integer polynomials `F`, `G` built from
`adjPoly`. Every conjugate `ω F(l) + G(l)` (`l` an eigenvalue of `c`, `ω^{n+1} = 2`) is at most
`3nG·capX1²` when `|x|_∞ ≤ G`, so `kron_liouville` (M8.1 with `m = n`) gives `|ζ(g)| ≥ (3nG·capX1²)^{1−n(n+1)}`;
the numerator `|ζ(e_j)| ≤ 3 capX1²`.

`ratio_le`: `|ψ_j| ≤ 3 capX1² (3nG capX1²)^{n(n+1)−1} ψ(g)` for every integer `g` with `ψ(g) > 0`, `|g|_∞ ≤ G`.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

/-- The weights of the row `r` with coefficients `x`. -/
def rowW (r : Fin n) (x : Vec n) : Mat n := fun i j => if i = r then x j else 0

lemma sum_rowW (M : Mat n) (ρ : ℝ) (r : Fin n) (x : Vec n) :
    ∑ i, ∑ j, ((rowW r x i j : ℤ) : ℝ) * adjR M ρ i j = ∑ j, (x j : ℝ) * adjR M ρ r j := by
  simp [rowW, apply_ite (fun z : ℤ => (z : ℝ)), ite_mul]

lemma sum_abs_rowW (r : Fin n) (x : Vec n) :
    ∑ i, ∑ j, |((rowW r x i j : ℤ) : ℝ)| = ∑ j, |(x j : ℝ)| := by
  simp [rowW, apply_ite (fun z : ℤ => (z : ℝ)), apply_ite (abs : ℝ → ℝ)]

lemma sum_single_adjR (M : Mat n) (ρ : ℝ) (r a : Fin n) :
    ∑ i, ∑ j, ((Matrix.single r a (1 : ℤ) i j : ℤ) : ℝ) * adjR M ρ i j = adjR M ρ r a := by
  simp [Matrix.single_apply, ite_and]

lemma eval_adjPoly_real (M W : Mat n) (ρ : ℝ) :
    eval ρ ((adjPoly M W).map (algebraMap ℤ ℝ)) = ∑ i, ∑ j, (W i j : ℝ) * adjR M ρ i j := by
  apply Complex.ofReal_injective
  rw [← adjVal_eq_sum_adjR, ← eval_adjPoly]
  have hmap : (adjPoly M W).map (algebraMap ℤ ℂ) =
      ((adjPoly M W).map (algebraMap ℤ ℝ)).map Complex.ofRealHom := by
    rw [Polynomial.map_map]; congr 1
  have key : ∀ q : ℝ[X], eval (ρ : ℂ) (q.map Complex.ofRealHom) = ((eval ρ q : ℝ) : ℂ) := fun q => by
    rw [Polynomial.eval_map]; exact Polynomial.eval₂_hom _ _
  rw [hmap, key]

namespace CapSetup

variable {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : CapSetup B σ ψ) {β : ℕ}

omit S in
lemma c_entry_le (hβ : maxAbs B ≤ β) (i j : Fin n) : (|cU B σ i j| : ℝ) ≤ capTheta n β := by
  have h1 := cox_abs_le (relabel_le (σ := σ) hβ) i j
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact (Fin.elim0 (hn ▸ i))
  have h2 : ((1 + β) ^ n : ℤ) ≤ n * (1 + β) ^ n :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)
  unfold capTheta
  exact_mod_cast h1.trans h2

omit S in
lemma ci_entry_le (hβ : maxAbs B ≤ β) (i j : Fin n) : (|cUi B σ i j| : ℝ) ≤ capTheta n β := by
  have := coxInv_abs_le (relabel_le (σ := σ) hβ) i j
  unfold capTheta
  exact_mod_cast this

omit S in
lemma adjVal_norm_le (hβ : maxAbs B ≤ β) {M : Mat n} (hM : ∀ i j, (|M i j| : ℝ) ≤ capTheta n β)
    (W : Mat n) {l : ℂ} (hl : ‖l‖ ≤ capTheta n β) :
    ‖adjVal M W l‖ ≤ (∑ i, ∑ j, (|W i j| : ℝ)) * capX1 n β := by
  have := norm_adjVal_le M W (z := l) (c := capCB n β) (one_le_capCB n β) hM
    (by unfold capCB; unfold capTheta at hl ⊢; linarith)
  unfold capX1; exact this

/-- `s a₀ b₀ ψ(x) = t·a(x) b₀ + ε·b(x) a₀`. -/
lemma zeta_eq (x : Vec n) :
    sageS n * adjR (cU B σ) S.sd.ρ S.r S.k0 * adjR (cUi B σ) S.sd.ρ S.r' S.k1 * ev ψ x =
      sageS n ^ 2 * ((∑ j, (x j : ℝ) * adjR (cU B σ) S.sd.ρ S.r j) * adjR (cUi B σ) S.sd.ρ S.r' S.k1) +
        S.ε * ((∑ j, (x j : ℝ) * adjR (cUi B σ) S.sd.ρ S.r' j) * adjR (cU B σ) S.sd.ρ S.r S.k0) := by
  have hψi : ∀ i, ψ i = sageS n * S.vp i + (sageS n)⁻¹ * S.vm i := fun i => by
    have := congrFun S.hψ i; simpa using this
  have hs := (sageS_pos n).ne'
  have ha := S.hadj0
  have hb := S.hadj1
  simp only [ev, hψi, S.hvp_adj, S.hvm_adj]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

include S in
/-- **The ratio bound** (M8.2, CAP Lemma 5). -/
theorem ratio_le (hβ : maxAbs B ≤ β) {G : ℝ} (hG1 : 1 ≤ G) {g : Vec n}
    (hg : ∀ i, (|g i| : ℝ) ≤ G) (hpos : 0 < ev ψ g) (j : Fin n) :
    |ψ j| ≤ 3 * capX1 n β ^ 2 * (3 * n * G * capX1 n β ^ 2) ^ (n * (n + 1) - 1) * ev ψ g := by
  set c := cU B σ
  set ci := cUi B σ
  set ρ := S.sd.ρ
  set s := sageS n
  set X1 := capX1 n β
  set a0 := adjR c ρ S.r S.k0
  set b0 := adjR ci ρ S.r' S.k1
  have hX1 : 1 ≤ X1 := one_le_capX1 n β
  have hs := sageS_pos n
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.npos
  have hρ : |ρ| ≤ capTheta n β := by
    rw [abs_of_pos (by linarith [S.sd.one_lt])]; exact S.rho_le hβ
  obtain ⟨ε', hε', hε'1⟩ : ∃ ε' : ℤ, (ε' : ℝ) = S.ε ∧ |(ε' : ℝ)| = 1 := by
    rcases S.hε with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨-1, by simp [h], by simp⟩
  -- `t = s²`, `t^{n+1} = 2`, `t ≤ 2`
  have ht : (s ^ 2) ^ (n + 1) = 2 := by rw [sageS_sq]; exact two_rpow_pow n
  have ht1 : 1 ≤ s ^ 2 := one_le_pow₀ (one_le_sageS n)
  have ht2 : s ^ 2 ≤ 2 := by
    calc s ^ 2 ≤ (s ^ 2) ^ (n + 1) := le_self_pow₀ ht1 (by omega)
      _ = 2 := ht
  -- the polynomials
  set F : ℤ[X] := adjPoly c (rowW S.r g) * adjPoly ci (Matrix.single S.r' S.k1 1)
  set Gp : ℤ[X] := Polynomial.C ε' * (adjPoly ci (rowW S.r' g) * adjPoly c (Matrix.single S.r S.k0 1))
  have hFr : eval ρ (F.map (algebraMap ℤ ℝ)) = (∑ j, (g j : ℝ) * adjR c ρ S.r j) * b0 := by
    simp only [F, Polynomial.map_mul, eval_mul, eval_adjPoly_real, sum_rowW, sum_single_adjR]; rfl
  have hGr : eval ρ (Gp.map (algebraMap ℤ ℝ)) = S.ε * ((∑ j, (g j : ℝ) * adjR ci ρ S.r' j) * a0) := by
    simp only [Gp, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, eval_adjPoly_real, sum_rowW,
      sum_single_adjR]
    rw [← hε']; rfl
  have hzeta : s ^ 2 * eval ρ (F.map (algebraMap ℤ ℝ)) + eval ρ (Gp.map (algebraMap ℤ ℝ)) =
      s * a0 * b0 * ev ψ g := by
    rw [hFr, hGr, S.zeta_eq g]
  have hD : 0 < |s * a0 * b0| := abs_pos.2 (mul_ne_zero (mul_ne_zero hs.ne' S.hadj0) S.hadj1)
  have h0 : s ^ 2 * eval ρ (F.map (algebraMap ℤ ℝ)) + eval ρ (Gp.map (algebraMap ℤ ℝ)) ≠ 0 := by
    rw [hzeta]; exact mul_ne_zero (abs_pos.1 hD) hpos.ne'
  -- the conjugates
  set X := 3 * n * G * X1 ^ 2 with hXdef
  have hXge : 1 ≤ X := by
    have : (1 : ℝ) ≤ X1 ^ 2 := one_le_pow₀ hX1
    have h3 : (1 : ℝ) ≤ 3 * n := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 3 * n * G * X1 ^ 2 := by
          apply mul_le_mul (mul_le_mul h3 hG1 (by norm_num) (by linarith)) this (by norm_num)
          positivity
  have hsumg : (∑ i, ∑ j, (|(rowW S.r g i j : ℤ)| : ℝ)) ≤ n * G := by
    have := sum_abs_rowW S.r g
    push_cast at this ⊢
    rw [this]
    calc ∑ j, |(g j : ℝ)| ≤ ∑ _j : Fin n, G := Finset.sum_le_sum fun j _ => hg j
      _ = n * G := by simp
  have hsumg' : (∑ i, ∑ j, (|(rowW S.r' g i j : ℤ)| : ℝ)) ≤ n * G := by
    have := sum_abs_rowW S.r' g
    push_cast at this ⊢
    rw [this]
    calc ∑ j, |(g j : ℝ)| ≤ ∑ _j : Fin n, G := Finset.sum_le_sum fun j _ => hg j
      _ = n * G := by simp
  have hsum1 : ∀ r a : Fin n, (∑ i, ∑ j, (|(Matrix.single r a (1 : ℤ) i j : ℤ)| : ℝ)) = 1 := by
    intro r a; have := sum_abs_single r a; push_cast at this ⊢; exact this
  have hX : ∀ l ω : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ω ^ (n + 1) = 2 →
      ‖ω * eval l (F.map (algebraMap ℤ ℂ)) + eval l (Gp.map (algebraMap ℤ ℂ))‖ ≤ X := by
    intro l ω hl hω
    have hl' := roots_le hβ l hl
    have hω2 : ‖ω‖ ≤ 2 := by
      have hn' : ‖ω‖ ^ (n + 1) = 2 := by rw [← norm_pow, hω]; simp
      by_contra hc; push_neg at hc
      have : (2 : ℝ) ^ (n + 1) < ‖ω‖ ^ (n + 1) := pow_lt_pow_left₀ hc (by norm_num) (by omega)
      rw [hn'] at this
      have : (2 : ℝ) ≤ 2 ^ (n + 1) := le_self_pow₀ (by norm_num) (by omega)
      linarith
    have hA1 := adjVal_norm_le hβ (c_entry_le (σ := σ) hβ) (rowW S.r g) hl'
    have hA2 := adjVal_norm_le hβ (ci_entry_le (σ := σ) hβ) (Matrix.single S.r' S.k1 1) hl'
    have hA3 := adjVal_norm_le hβ (ci_entry_le (σ := σ) hβ) (rowW S.r' g) hl'
    have hA4 := adjVal_norm_le hβ (c_entry_le (σ := σ) hβ) (Matrix.single S.r S.k0 1) hl'
    rw [hsum1, one_mul] at hA2 hA4
    have hF : ‖eval l (F.map (algebraMap ℤ ℂ))‖ ≤ n * G * X1 * X1 := by
      simp only [F, Polynomial.map_mul, eval_mul, eval_adjPoly, norm_mul]
      exact mul_le_mul (hA1.trans (mul_le_mul_of_nonneg_right hsumg (by linarith))) hA2
        (norm_nonneg _) (by positivity)
    have hG : ‖eval l (Gp.map (algebraMap ℤ ℂ))‖ ≤ n * G * X1 * X1 := by
      simp only [Gp, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, eval_adjPoly, norm_mul]
      have hε'n : ‖(algebraMap ℤ ℂ) ε'‖ = 1 := by
        rw [algebraMap_int_eq, eq_intCast, Complex.norm_intCast]; exact hε'1
      rw [hε'n, one_mul]
      exact mul_le_mul (hA3.trans (mul_le_mul_of_nonneg_right hsumg' (by linarith))) hA4
        (norm_nonneg _) (by positivity)
    calc ‖ω * eval l (F.map (algebraMap ℤ ℂ)) + eval l (Gp.map (algebraMap ℤ ℂ))‖
        ≤ ‖ω‖ * ‖eval l (F.map (algebraMap ℤ ℂ))‖ + ‖eval l (Gp.map (algebraMap ℤ ℂ))‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * (n * G * X1 * X1) + n * G * X1 * X1 :=
          add_le_add (mul_le_mul hω2 hF (norm_nonneg _) (by norm_num)) hG
      _ = X := by rw [hXdef]; ring
  have hkron := kron_liouville c F Gp n S.rho_root_R ht h0 hXge hX
  rw [hzeta, abs_mul, abs_of_pos hpos] at hkron
  -- the numerator
  have hnum : |ψ j| * |s * a0 * b0| ≤ 3 * X1 ^ 2 := by
    have hz := S.zeta_eq (simple j)
    have hev : ev ψ (simple j) = ψ j := ev_simple ψ j
    have hsimp : ∀ (M : Mat n) (r : Fin n), ∑ i, ((simple j i : ℤ) : ℝ) * adjR M ρ r i = adjR M ρ r j := by
      intro M r; simp [simple, Pi.single_apply]
    rw [hev, hsimp, hsimp] at hz
    rw [← abs_mul, mul_comm, hz]
    have e1 := adjR_abs_le c hρ (c_entry_le (σ := σ) hβ) S.r j
    have e2 := adjR_abs_le ci hρ (ci_entry_le (σ := σ) hβ) S.r' S.k1
    have e3 := adjR_abs_le ci hρ (ci_entry_le (σ := σ) hβ) S.r' j
    have e4 := adjR_abs_le c hρ (c_entry_le (σ := σ) hβ) S.r S.k0
    have hX1eq : (n.factorial : ℝ) * (2 * capTheta n β + 1) ^ n = X1 := by
      simp only [X1, capX1, capCB, capTheta]; ring
    rw [hX1eq] at e1 e2 e3 e4
    have hε1 : |S.ε| = 1 := by rcases S.hε with h | h <;> simp [h]
    calc |s ^ 2 * (adjR c ρ S.r j * b0) + S.ε * (adjR ci ρ S.r' j * a0)|
        ≤ s ^ 2 * (|adjR c ρ S.r j| * |b0|) + 1 * (|adjR ci ρ S.r' j| * |a0|) := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, hε1, abs_of_pos (by positivity)]
      _ ≤ 2 * (X1 * X1) + 1 * (X1 * X1) := by
          apply add_le_add
          · exact mul_le_mul ht2 (mul_le_mul e1 e2 (abs_nonneg _) (by linarith)) (by positivity)
              (by norm_num)
          · exact mul_le_mul_of_nonneg_left (mul_le_mul e3 e4 (abs_nonneg _) (by linarith))
              (by norm_num)
      _ = 3 * X1 ^ 2 := by ring
  -- conclusion
  have hXp : 0 ≤ X ^ (n * (n + 1) - 1) := by positivity
  calc |ψ j| = |ψ j| * 1 := (mul_one _).symm
    _ ≤ |ψ j| * (|s * a0 * b0| * ev ψ g * X ^ (n * (n + 1) - 1)) :=
        mul_le_mul_of_nonneg_left hkron (abs_nonneg _)
    _ = (|ψ j| * |s * a0 * b0|) * (X ^ (n * (n + 1) - 1) * ev ψ g) := by ring
    _ ≤ 3 * X1 ^ 2 * (X ^ (n * (n + 1) - 1) * ev ψ g) :=
        mul_le_mul_of_nonneg_right hnum (mul_nonneg hXp hpos.le)
    _ = _ := by ring

end CapSetup

end QuiverMutation.UserImpl
