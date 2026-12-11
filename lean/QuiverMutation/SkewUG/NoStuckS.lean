import QuiverMutation.SkewUG.AccDescS

/-!
# Lemma `nostuck` for skew-symmetrizable `B` (SKEWAFF3)

For roots `u, v ∈ P_φ` with `(u, v) > 0` (and `u, v` linearly independent), one of the two descent moves
`u ↦ ±s_v(u)`, `v ↦ ±s_u(v)` lowers a height (`nostuckS`).

Proof. Otherwise `⟨v^∨,u⟩ h(v) ≥ 2h(u)` and `⟨u^∨,v⟩ h(u) ≥ 2h(v)`, so `ab ≥ 4` (`a = ⟨u^∨,v⟩`, `b = ⟨v^∨,u⟩`).
The chain `c₀ = u`, `c₁ = v`, `c_{k+2} = -s_{c_{k+1}}(c_k) = b_k c_{k+1} - c_k` (`chS`) has constant symmetric
pairing `(c_k, c_{k+1}) = (u, v)`, alternating lengths, and coefficients `b_k = (u,v)/ℓ(c_{k+1})` alternating
between `b` and `a`. The invariant `b_k h_{k+1} ≥ 2h_k` propagates (`seq_inv`, uses `ab ≥ 4`), so the chains
through `(u, v)` and `(v, u)` stay in `P_φ`. Since `s_u` maps the `(j+1)`-st element of the second chain to minus
the `j`-th element of the first (`refl_chS`), and the even subsequence of a chain satisfies
`E_{m+2} = (ab-2) E_{m+1} - E_m` with `(E_m, E_m) = 2ℓ`, `(E_m, E_{m+1}) = (ab-2)ℓ` (hence is injective,
`inj_of_rec`), `s_u` would invert infinitely many roots of `P_φ`, contradicting `posSys_inv_finiteS`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### An injectivity criterion for two-term recursions -/

/-- `u 0 = 0`, `u 1 = 1`, `u (m+2) = T u (m+1) - u m`. -/
def useqS (T : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (m + 2) => T * useqS T (m + 1) - useqS T m

/-- A sequence with `E_{m+2} = T E_{m+1} - E_m` (`T ≥ 2`), `(E_m, E_m) = 2ℓ`, `(E_m, E_{m+1}) = Tℓ` (`ℓ > 0`) and
`E₁ ≠ E₀` is injective. -/
lemma inj_of_rec {S : Mat n} {E : ℕ → Vec n} {T ℓ : ℤ} (hT : 2 ≤ T) (hℓ : 0 < ℓ)
    (hrec : ∀ m, E (m + 2) = T • E (m + 1) - E m) (hself : ∀ m, bil S (E m) (E m) = 2 * ℓ)
    (hnext : ∀ m, bil S (E m) (E (m + 1)) = T * ℓ) (h01 : E 1 ≠ E 0) : Function.Injective E := by
  rcases eq_or_lt_of_le hT with h2 | h3
  · -- `T = 2`: an arithmetic progression
    have hd : ∀ k, E (k + 1) - E k = E 1 - E 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show k + 1 + 1 = k + 2 by ring, hrec k, ← h2, ← ih]; ext i; simp; ring
    have hf : ∀ k, E k = E 0 + (k : ℤ) • (E 1 - E 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := hd k
        rw [sub_eq_iff_eq_add] at this
        rw [this, ih]; push_cast; ext i; simp; ring
    intro a b hab
    rw [hf a, hf b] at hab
    have h0 : ((a : ℤ) - b) • (E 1 - E 0) = 0 := by
      have := congrArg (fun w => w - E 0) hab
      simp only [add_sub_cancel_left] at this
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) h01
  · -- `T ≥ 3`: the pairings `(E k, E (k + m)) = c m · ℓ` grow
    set c : ℕ → ℤ := fun m => 2 * useqS T (m + 1) - T * useqS T m with hc
    have hc0 : c 0 = 2 := by simp [hc, useqS]
    have hc1 : c 1 = T := by simp [hc, useqS]; ring
    have hcrec : ∀ m, c (m + 2) = T * c (m + 1) - c m := fun m => by
      simp only [hc, useqS]; ring
    have hpair : ∀ m k, bil S (E k) (E (k + m)) = c m * ℓ ∧ bil S (E k) (E (k + m + 1)) = c (m + 1) * ℓ := by
      intro m
      induction m with
      | zero =>
        intro k
        exact ⟨by rw [hc0]; exact hself k, by rw [hc1]; exact hnext k⟩
      | succ m ih =>
        intro k
        refine ⟨(ih k).2, ?_⟩
        have e : E (k + (m + 1) + 1) = T • E (k + m + 1) - E (k + m) := by
          rw [show k + (m + 1) + 1 = k + m + 2 by ring]; exact hrec _
        rw [e, hcrec]
        have h1 := (ih k).1; have h2 := (ih k).2
        simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
          smul_eq_mul] at h1 h2 ⊢
        rw [h1, h2]; ring
    have hcinc : ∀ m, 2 ≤ c m ∧ c m < c (m + 1) := by
      intro m
      induction m with
      | zero => rw [hc0, hc1]; omega
      | succ m ih =>
        obtain ⟨h1, h2⟩ := ih
        refine ⟨by omega, ?_⟩
        rw [hcrec]; nlinarith
    have hgt : ∀ m, 2 < c (m + 1) := fun m => by
      induction m with
      | zero => rw [hc1]; omega
      | succ m ih => have := hcinc (m + 1); omega
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h1 := (hpair (m + 1) a).1
      rw [show a + (m + 1) = a + m + 1 by ring, ← hab, hself a] at h1
      have := hgt m; nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h1 := (hpair (m + 1) b).1
      rw [show b + (m + 1) = b + m + 1 by ring, hab, hself b] at h1
      have := hgt m; nlinarith

/-! ### Positivity along a two-term recursion with alternating coefficients -/

/-- If `a_k b_k ≥ 4`, `a_{k+1} = b_k`, `b_{k+1} = a_k`, `h_{k+2} = b_k h_{k+1} - h_k`, `h₀ > 0` and
`b₀ h₁ ≥ 2 h₀`, then `h_k > 0` and `b_k h_{k+1} ≥ 2 h_k` for all `k`. -/
lemma seq_inv {H a b : ℕ → ℝ} (hab : ∀ k, 4 ≤ a k * b k) (ha : ∀ k, 0 < a k) (hb : ∀ k, 0 < b k)
    (hsw : ∀ k, a (k + 1) = b k ∧ b (k + 1) = a k) (hrec : ∀ k, H (k + 2) = b k * H (k + 1) - H k)
    (h0 : 0 < H 0) (hI : 2 * H 0 ≤ b 0 * H 1) : ∀ k, 0 < H k ∧ 2 * H k ≤ b k * H (k + 1) := by
  intro k
  induction k with
  | zero => exact ⟨h0, hI⟩
  | succ k ih =>
    obtain ⟨hk, hIk⟩ := ih
    have hb0 := hb k; have ha0 := ha k
    have hk1 : 0 < H (k + 1) := by
      by_contra hc; push Not at hc; nlinarith
    refine ⟨hk1, ?_⟩
    rw [(hsw k).2, show k + 1 + 1 = k + 2 by ring, hrec k]
    have h4 := hab k
    have : a k * H k ≤ a k * b k * H (k + 1) / 2 := by nlinarith
    nlinarith

/-! ### The chain through a pair of roots -/

/-- The chain `c₀ = u`, `c₁ = v`, `c_{k+2} = -s_{c_{k+1}}(c_k)`. -/
noncomputable def chS (d : Fin n → ℤ) (B : Mat n) (u v : Vec n) : ℕ → Vec n
  | 0 => u
  | 1 => v
  | (k + 2) => -(reflMatS d B (chS d B u v (k + 1)) *ᵥ chS d B u v k)

lemma chS_ss (u v : Vec n) (k : ℕ) :
    chS d B u v (k + 2) = -(reflMatS d B (chS d B u v (k + 1)) *ᵥ chS d B u v k) := rfl

/-- `(w, -s_w x) = (w, x)` for a real root `w`. -/
lemma bil_neg_refl (h : IsSymz d B) {w : Vec n} (hw : IsRealRoot (cartan B) w) (x : Vec n) :
    bil (symz d B) w (-(reflMatS d B w *ᵥ x)) = bil (symz d B) w x := by
  have e : bil (symz d B) w (cpS d B w x • w - x) =
      cpS d B w x * bil (symz d B) w w - bil (symz d B) w x := by
    simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [refl_eq h hw, neg_sub, e, realRoot_bil_self h hw]
  have := cpS_mul h hw x
  linarith

lemma rootLen_neg_refl (h : IsSymz d B) {w : Vec n} (hw : IsRealRoot (cartan B) w) (x : Vec n) :
    rootLen d B (-(reflMatS d B w *ᵥ x)) = rootLen d B x := by
  rw [SkewP.rootLen_neg]; simp only [rootLen]; rw [bil_symz_reflMatS h hw]

section Chain

variable (h : IsSymz d B) {u v : Vec n} (hu : IsRealRoot (cartan B) u) (hv : IsRealRoot (cartan B) v)
include h hu hv

lemma chS_root : ∀ k, IsRealRoot (cartan B) (chS d B u v k) ∧ IsRealRoot (cartan B) (chS d B u v (k + 1)) := by
  intro k
  induction k with
  | zero => exact ⟨hu, hv⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show k + 1 + 1 = k + 2 by ring, chS_ss]
    exact Skew.realRoot_neg h (realRoot_reflMatS h ih.2 ih.1)

lemma chS_pair : ∀ k, bil (symz d B) (chS d B u v k) (chS d B u v (k + 1)) = bil (symz d B) u v := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by ring, chS_ss, bil_neg_refl h (chS_root h hu hv k).2, bil_symz_comm h, ih]

lemma chS_len (k : ℕ) : rootLen d B (chS d B u v (k + 2)) = rootLen d B (chS d B u v k) := by
  rw [chS_ss, rootLen_neg_refl h (chS_root h hu hv k).2]

lemma chS_rec (k : ℕ) : chS d B u v (k + 2) =
    cpS d B (chS d B u v (k + 1)) (chS d B u v k) • chS d B u v (k + 1) - chS d B u v k := by
  rw [chS_ss, refl_eq h (chS_root h hu hv k).2, neg_sub]

/-- `ℓ(c_k) · ⟨c_k^∨, c_{k+1}⟩ = (u, v)` and `ℓ(c_{k+1}) · ⟨c_{k+1}^∨, c_k⟩ = (u, v)`. -/
lemma chS_cp (k : ℕ) :
    rootLen d B (chS d B u v k) * cpS d B (chS d B u v k) (chS d B u v (k + 1)) = bil (symz d B) u v ∧
    rootLen d B (chS d B u v (k + 1)) * cpS d B (chS d B u v (k + 1)) (chS d B u v k) =
      bil (symz d B) u v := by
  obtain ⟨r1, r2⟩ := chS_root h hu hv k
  refine ⟨by rw [cpS_mul h r1, chS_pair h hu hv], by rw [cpS_mul h r2, bil_symz_comm h, chS_pair h hu hv]⟩

lemma chS_cp_swap (k : ℕ) :
    cpS d B (chS d B u v (k + 1)) (chS d B u v (k + 2)) = cpS d B (chS d B u v (k + 1)) (chS d B u v k) ∧
    cpS d B (chS d B u v (k + 2)) (chS d B u v (k + 1)) = cpS d B (chS d B u v k) (chS d B u v (k + 1)) := by
  constructor
  · unfold cpS
    rw [chS_pair h hu hv (k + 1), bil_symz_comm h (chS d B u v (k + 1)) (chS d B u v k),
      chS_pair h hu hv k]
  · unfold cpS
    rw [chS_len h hu hv k, bil_symz_comm h (chS d B u v (k + 2)) (chS d B u v (k + 1)),
      chS_pair h hu hv (k + 1), chS_pair h hu hv k]

lemma chS_ev (φ : Fin n → ℝ) (k : ℕ) : ev φ (chS d B u v (k + 2)) =
    cpS d B (chS d B u v (k + 1)) (chS d B u v k) * ev φ (chS d B u v (k + 1)) - ev φ (chS d B u v k) := by
  rw [chS_rec h hu hv k]; simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]

lemma chS_prod : ∀ k, cpS d B (chS d B u v k) (chS d B u v (k + 1)) *
    cpS d B (chS d B u v (k + 1)) (chS d B u v k) = cpS d B u v * cpS d B v u := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨e1, e2⟩ := chS_cp_swap h hu hv k
    rw [show k + 1 + 1 = k + 2 by ring, e1, e2, mul_comm]; exact ih

/-- The two-step recursion `c_{k+4} = (ab - 2) c_{k+2} - c_k`. -/
lemma chS_two (k : ℕ) : chS d B u v (k + 4) =
    (cpS d B u v * cpS d B v u - 2) • chS d B u v (k + 2) - chS d B u v k := by
  have e1 := chS_rec h hu hv (k + 2)
  have e2 := chS_rec h hu hv (k + 1)
  have e3 := chS_rec h hu hv k
  obtain ⟨s1, s2⟩ := chS_cp_swap h hu hv k
  obtain ⟨-, t2⟩ := chS_cp_swap h hu hv (k + 1)
  rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at e2 t2
  rw [show k + 2 + 2 = k + 4 by ring, show k + 2 + 1 = k + 3 by ring] at e1
  rw [← chS_prod h hu hv k]
  rw [t2, s1] at e1
  rw [s2] at e2
  set b := cpS d B (chS d B u v (k + 1)) (chS d B u v k)
  set a := cpS d B (chS d B u v k) (chS d B u v (k + 1))
  rw [e1, e2]
  ext i
  have := congrFun e3 i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [this]; ring

lemma chS_pair2 (k : ℕ) : bil (symz d B) (chS d B u v k) (chS d B u v (k + 2)) =
    (cpS d B u v * cpS d B v u - 2) * rootLen d B (chS d B u v k) := by
  have hr := (chS_root h hu hv k).1
  rw [chS_rec h hu hv k, ← chS_prod h hu hv k]
  have e : bil (symz d B) (chS d B u v k) (cpS d B (chS d B u v (k + 1)) (chS d B u v k) •
      chS d B u v (k + 1) - chS d B u v k) = cpS d B (chS d B u v (k + 1)) (chS d B u v k) *
      bil (symz d B) (chS d B u v k) (chS d B u v (k + 1)) - bil (symz d B) (chS d B u v k) (chS d B u v k) := by
    simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [e, realRoot_bil_self h hr, ← cpS_mul h hr]
  ring

end Chain

/-- `s_u` maps the chain through `(v, u)` to minus the chain through `(u, v)`, shifted by one. -/
lemma refl_chS (h : IsSymz d B) {u v : Vec n} (hu : IsRealRoot (cartan B) u)
    (hv : IsRealRoot (cartan B) v) :
    ∀ j, reflMatS d B u *ᵥ chS d B v u (j + 1) = -chS d B u v j := by
  have key : ∀ j, reflMatS d B u *ᵥ chS d B v u (j + 1) = -chS d B u v j ∧
      reflMatS d B u *ᵥ chS d B v u (j + 2) = -chS d B u v (j + 1) := by
    intro j
    induction j with
    | zero =>
      constructor
      · exact reflMatS_self h hu
      · show reflMatS d B u *ᵥ (-(reflMatS d B u *ᵥ v)) = -v
        rw [mulVec_neg, reflMatS_invol h hu]
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hr := chS_root h hv hu (j + 1)
      have hr' := chS_root h hu hv j
      rw [show j + 1 + 2 = (j + 1) + 2 by ring, chS_ss, mulVec_neg]
      -- `s_u s_g = s_{s_u g} s_u`
      have hconj : reflMatS d B u * reflMatS d B (chS d B v u (j + 2)) =
          reflMatS d B (reflMatS d B u *ᵥ chS d B v u (j + 2)) * reflMatS d B u := by
        rw [SkewP.reflMatS_conj h hu hr.2, Matrix.mul_assoc, Matrix.mul_assoc,
          SkewP.reflMatS_mul_self h hu, Matrix.mul_one]
      rw [show j + 1 + 1 = j + 2 by ring] at hconj ⊢
      rw [mulVec_mulVec, hconj, ← mulVec_mulVec, ih.1, ih.2, Skew.reflMatS_neg h hr'.2, mulVec_neg,
        show j + 1 + 1 = j + 2 by ring, chS_ss, neg_neg]
  exact fun j => (key j).1

/-! ### Lemma `nostuck` -/

/-- **Lemma `nostuck`** (symmetrizable): a positive pair `u, v ∈ P_φ` of linearly independent roots always
admits a descent move. -/
theorem nostuckS (h : IsSymz d B) {φ : Fin n → ℝ} {w0 : Mat n} (hw0 : IsW (cartan B) w0)
    (hP : PosSys B φ = WPos B w0) {u v : Vec n} (hu : u ∈ PosSys B φ) (hv : v ∈ PosSys B φ)
    (hli : ∀ α β : ℤ, α • u + β • v = 0 → β = 0) (hpos : 0 < bil (symz d B) u v) :
    |ev φ u - cpS d B v u * ev φ v| < ev φ u ∨ |ev φ v - cpS d B u v * ev φ u| < ev φ v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  have hpos' : 0 < bil (symz d B) v u := by rw [bil_symz_comm h]; exact hpos
  have hba : 0 < cpS d B v u := (cpS_pos_iff h hv.1 u).2 hpos'
  have hab : 0 < cpS d B u v := (cpS_pos_iff h hu.1 v).2 hpos
  have hu0 := hu.2; have hv0 := hv.2
  have hbaR : (0 : ℝ) < cpS d B v u := by exact_mod_cast hba
  have habR : (0 : ℝ) < cpS d B u v := by exact_mod_cast hab
  -- the stuck inequalities
  have s1 : 2 * ev φ u ≤ cpS d B v u * ev φ v := by
    rcases le_or_gt 0 (ev φ u - cpS d B v u * ev φ v) with h0 | h0
    · rw [abs_of_nonneg h0] at hc1; nlinarith
    · rw [abs_of_neg h0] at hc1; linarith
  have s2 : 2 * ev φ v ≤ cpS d B u v * ev φ u := by
    rcases le_or_gt 0 (ev φ v - cpS d B u v * ev φ u) with h0 | h0
    · rw [abs_of_nonneg h0] at hc2; nlinarith
    · rw [abs_of_neg h0] at hc2; linarith
  have h4 : (4 : ℝ) ≤ cpS d B u v * cpS d B v u := by
    have : 4 * ev φ u * ev φ v ≤ (cpS d B u v * cpS d B v u) * (ev φ u * ev φ v) := by nlinarith
    have hp : 0 < ev φ u * ev φ v := mul_pos hu0 hv0
    nlinarith
  -- a chain through a stuck pair stays in `P`
  have stay : ∀ {x y : Vec n}, IsRealRoot (cartan B) x → IsRealRoot (cartan B) y →
      bil (symz d B) x y = bil (symz d B) u v → (4 : ℝ) ≤ cpS d B x y * cpS d B y x →
      0 < ev φ x → 2 * ev φ x ≤ cpS d B y x * ev φ y → ∀ k, chS d B x y k ∈ PosSys B φ := by
    intro x y hx hy hxy h4' hx0 hI k
    set A : ℕ → ℝ := fun k => cpS d B (chS d B x y k) (chS d B x y (k + 1))
    set Bq : ℕ → ℝ := fun k => cpS d B (chS d B x y (k + 1)) (chS d B x y k)
    have hsw : ∀ k, A (k + 1) = Bq k ∧ Bq (k + 1) = A k := fun k => by
      obtain ⟨e1, e2⟩ := chS_cp_swap h hx hy k
      simp only [A, Bq]; rw [e1, e2]; exact ⟨rfl, rfl⟩
    have hprod : ∀ k, 4 ≤ A k * Bq k := by
      intro k
      induction k with
      | zero => exact h4'
      | succ k ih => rw [(hsw k).1, (hsw k).2, mul_comm]; exact ih
    have hposA : ∀ k, 0 < A k ∧ 0 < Bq k := by
      intro k
      obtain ⟨r1, r2⟩ := chS_root h hx hy k
      have hp : 0 < bil (symz d B) (chS d B x y k) (chS d B x y (k + 1)) := by
        rw [chS_pair h hx hy, hxy]; exact hpos
      have hp' : 0 < bil (symz d B) (chS d B x y (k + 1)) (chS d B x y k) := by
        rw [bil_symz_comm h]; exact hp
      exact ⟨by simp only [A]; exact_mod_cast (cpS_pos_iff h r1 _).2 hp,
        by simp only [Bq]; exact_mod_cast (cpS_pos_iff h r2 _).2 hp'⟩
    have hseq := seq_inv (H := fun k => ev φ (chS d B x y k)) hprod (fun k => (hposA k).1)
      (fun k => (hposA k).2) hsw (fun k => chS_ev h hx hy φ k) hx0 hI
    exact ⟨(chS_root h hx hy k).1, (hseq k).1⟩
  have hF := stay hu.1 hv.1 rfl h4 hu0 s1
  have hG := stay hv.1 hu.1 (bil_symz_comm h v u) (by rw [mul_comm]; exact h4) hv0 s2
  -- the even subsequence of the chain through `(v, u)` is injective
  set G := chS d B v u with hGdef
  set T := cpS d B v u * cpS d B u v - 2 with hT
  have hT2 : 2 ≤ T := by
    have : (4 : ℝ) ≤ ((cpS d B v u * cpS d B u v : ℤ) : ℝ) := by push_cast; linarith
    have : (4 : ℤ) ≤ cpS d B v u * cpS d B u v := by exact_mod_cast this
    omega
  have hlenG : ∀ m, rootLen d B (G (2 * m)) = rootLen d B v := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [show 2 * (m + 1) = 2 * m + 2 by ring, chS_len h hv.1 hu.1, ih]
  have hE : Function.Injective fun m => G (2 * m) := by
    refine inj_of_rec (S := symz d B) hT2 (realRoot_rootLen_pos h hv.1) (fun m => ?_) (fun m => ?_)
      (fun m => ?_) ?_
    · show G (2 * (m + 2)) = T • G (2 * (m + 1)) - G (2 * m)
      rw [show 2 * (m + 2) = 2 * m + 4 by ring, show 2 * (m + 1) = 2 * m + 2 by ring]
      exact chS_two h hv.1 hu.1 (2 * m)
    · show bil (symz d B) (G (2 * m)) (G (2 * m)) = 2 * rootLen d B v
      rw [realRoot_bil_self h (chS_root h hv.1 hu.1 (2 * m)).1, hlenG]
    · show bil (symz d B) (G (2 * m)) (G (2 * (m + 1))) = T * rootLen d B v
      rw [show 2 * (m + 1) = 2 * m + 2 by ring]
      exact (chS_pair2 h hv.1 hu.1 (2 * m)).trans (by rw [hlenG])
    · show G (2 * 1) ≠ G (2 * 0)
      intro he
      have e2 : G 2 = cpS d B u v • u - v := chS_rec h hv.1 hu.1 0
      have : cpS d B u v • u + (-2 : ℤ) • v = 0 := by
        have h' : G 2 = G 0 := he
        rw [e2] at h'
        have h0 : G 0 = v := rfl
        rw [h0] at h'
        rw [show cpS d B u v • u + (-2 : ℤ) • v = (cpS d B u v • u - v) - v by
          ext i; simp; ring, h', sub_self]
      have := hli _ _ this
      omega
  have hinj : Function.Injective fun m => G (2 * m + 2) := by
    intro a b hab
    have : (fun m => G (2 * m)) (a + 1) = (fun m => G (2 * m)) (b + 1) := by
      simp only [show 2 * (a + 1) = 2 * a + 2 by ring, show 2 * (b + 1) = 2 * b + 2 by ring]; exact hab
    have := hE this; omega
  refine Set.infinite_range_of_injective hinj ((posSys_inv_finiteS h hw0 hP
    (isW_reflMatS h hu.1)).subset ?_)
  rintro _ ⟨j, rfl⟩
  refine ⟨hG (2 * j + 2), fun hmem => ?_⟩
  have e := refl_chS h hu.1 hv.1 (2 * j + 1)
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring] at e
  simp only at hmem
  rw [e] at hmem
  have h1 := hmem.2; have h2 := (hF (2 * j + 1)).2
  rw [ev_neg] at h1; linarith

end QuiverMutation.SkewUG.AccS
