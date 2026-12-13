import QuiverMutation.CounterSim.GateBasics

/-!
# Lemmas 3 and 5: one complete gate firing (P6 proof, §§3.2–3.3)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §3.

* `fireX_xrow` (**Lemma 3**): a legal complete firing of gate `i` maps the unscaled averages at the
  sign pattern `N` to those at `tog N i` (control and data rows regardless of legality).
* `fireY_yrow` (**Lemma 5**): it maps the unscaled differences at `(z, u)` to those at the
  updated `(z', u')` of (1), for all integers `z, u`.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ} (M : Machine m s)

/-- Sums of magnitudes from a gate to another gate. -/
lemma sum_abs_E_gate {i j : Gate (Br s)} (hij : i ≠ j) (y : LSite) (F : LSite → ℤ) :
    ∑ x, |Esite M (.inl (i, x)) (.inl (j, y))| * F x =
      H * hl y * ∑ x, hl x * F x + ∑ x, Rl (decide (i.2 = j.2)) (decide (i.1 = j.1)) x y * F x := by
  simp only [Esite, abs_Egg M hij, Lmag, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); ring

/-- Sums of magnitudes from a gate to a readout site. -/
lemma sum_abs_E_ro (i : Gate (Br s)) (a : Coord m s) (F : LSite → ℤ) :
    ∑ x, |Esite M (.inl (i, x)) (.inr a)| * F x = H * ∑ x, hl x * F x := by
  simp only [Esite, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [abs_mul, abs_sgnR, one_mul, abs_of_pos (by have := (hl_pos x).1; unfold H; positivity)]
  ring

lemma ll_neg (a b c d : ℤ) (y : LSite) : ll (-a) (-b) (-c) (-d) y = -ll a b c d y := by
  rw [ll_lin, ll_lin a b c d]; ring

section rows
variable (N : Finset (Gate (Br s))) (i : Gate (Br s)) (x : LSite) (a : Coord m s)
lemma xrow_data_g : xrow (m := m) N (.inl 0) (.inl (i, x)) = eps N * vl x := rfl
lemma xrow_data_r : xrow (m := m) N (.inl 0) (.inr a) = 0 := rfl
lemma xrow_ctrl_g : xrow (m := m) N (.inl 1) (.inl (i, x)) = chi N i * cl x := rfl
lemma xrow_ctrl_r : xrow (m := m) N (.inl 1) (.inr a) = 1 := rfl
lemma xrow_ph_g : xrow (m := m) N (.inl 2) (.inl (i, x)) = ll (chi N i) (tau N i) (rho N i) (eps N) x := rfl
lemma xrow_ph_r : xrow (m := m) N (.inl 2) (.inr a) = 0 := rfl
lemma xrow_mk (c b : Site m s) : xrow N (.inr c) b = 0 := by cases b <;> rfl
end rows

lemma sum_mul_const (c : ℤ) (F G : LSite → ℤ) : ∑ x, F x * (c * G x) = c * ∑ x, F x * G x := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => by ring)

section generic
variable {O : Type*} (X : O → Site m s → ℤ) (o : O) (i : Gate (Br s))

lemma fireX_self (y : LSite) :
    fireX (Esite M) (gateList i).toFinset X o (.inl (i, y)) = -X o (.inl (i, y)) := by
  unfold fireX; rw [if_pos (mem_gateList.2 ⟨y, rfl⟩)]

lemma fireX_other {j : Gate (Br s)} (hji : j ≠ i) (y : LSite) :
    fireX (Esite M) (gateList i).toFinset X o (.inl (j, y)) = X o (.inl (j, y)) +
      (H * hl y * ∑ x, hl x * X o (.inl (i, x)) +
        ∑ x, Rl (decide (i.2 = j.2)) (decide (i.1 = j.1)) x y * X o (.inl (i, x))) := by
  unfold fireX
  rw [if_neg (by rw [mem_gateList]; rintro ⟨x, hx⟩; simp at hx; exact hji hx.1), sum_gate,
    sum_abs_E_gate M (Ne.symm hji)]

lemma fireX_ro (a : Coord m s) :
    fireX (Esite M) (gateList i).toFinset X o (.inr a) = X o (.inr a) +
      H * ∑ x, hl x * X o (.inl (i, x)) := by
  unfold fireX
  rw [if_neg (by rw [mem_gateList]; rintro ⟨x, hx⟩; simp at hx), sum_gate, sum_abs_E_ro]
end generic

variable {N : Finset (Gate (Br s))} {i : Gate (Br s)}

lemma fireX_data (b : Site m s) :
    fireX (Esite M) (gateList i).toFinset (xrow N) (.inl 0) b = xrow (tog N i) (.inl 0) b := by
  rcases b with ⟨j, y⟩ | a
  · by_cases hji : j = i
    · subst hji; rw [fireX_self]; simp only [xrow_data_g]; rw [eps_tog]; ring
    · rw [fireX_other M _ _ _ hji]; simp only [xrow_data_g]
      rw [sum_mul_const, sum_mul_const, hv_zero, R_v, eps_tog]; ring
  · rw [fireX_ro]; simp only [xrow_data_g, xrow_data_r]; rw [sum_mul_const, hv_zero]; ring

lemma fireX_ctrl (b : Site m s) :
    fireX (Esite M) (gateList i).toFinset (xrow N) (.inl 1) b = xrow (tog N i) (.inl 1) b := by
  rcases b with ⟨j, y⟩ | a
  · by_cases hji : j = i
    · subst hji; rw [fireX_self]; simp only [xrow_ctrl_g]; rw [chi_tog_self]; ring
    · rw [fireX_other M _ _ _ hji]; simp only [xrow_ctrl_g]
      rw [sum_mul_const, sum_mul_const, hc_zero, R_c, chi_tog_ne N hji]; ring
  · rw [fireX_ro]; simp only [xrow_ctrl_g, xrow_ctrl_r]; rw [sum_mul_const, hc_zero]; ring

lemma fireX_phase (hL : Legal N i) (b : Site m s) :
    fireX (Esite M) (gateList i).toFinset (xrow N) (.inl 2) b = xrow (tog N i) (.inl 2) b := by
  have hh := legal_h N hL
  rcases b with ⟨j, y⟩ | a
  · by_cases hji : j = i
    · subst hji; rw [fireX_self]; simp only [xrow_ph_g]
      rw [chi_tog_self, tau_tog, rho_tog, eps_tog, if_pos rfl, if_pos rfl, ll_neg]
    · rw [fireX_other M _ _ _ hji]; simp only [xrow_ph_g]
      rw [hl_eq, R_l, hh, mul_zero, zero_add, chi_tog_ne N hji, tau_tog, rho_tog, eps_tog]
      rcases y with _ | k
      · simp [ll]
      · have key : ∀ (hs : Prop) (hp : Prop) [Decidable hs] [Decidable hp],
            (hs → tau N i = tau N j) → (hp → rho N i = rho N j) →
            ll (chi N j) (tau N j) (rho N j) (eps N) (.inr k) +
              Dl (decide hs) (decide hp) (.inr k) (.inr k) *
                ll (chi N i) (tau N i) (rho N i) (eps N) (.inr k) =
            ll (chi N j) (if hs then -tau N j else tau N j) (if hp then -rho N j else rho N j)
              (-eps N) (.inr k) := by
          intro hs hp _ _ ht hr
          by_cases h1 : hs
          · have e1 := ht h1
            by_cases h2 : hp
            · have e2 := hr h2; fin_cases k <;> simp [Dl, ll, phD, h1, h2, e1, e2] <;> ring
            · fin_cases k <;> simp [Dl, ll, phD, h1, h2, e1] <;> ring
          · by_cases h2 : hp
            · have e2 := hr h2; fin_cases k <;> simp [Dl, ll, phD, h1, h2, e2] <;> ring
            · fin_cases k <;> simp [Dl, ll, phD, h1, h2] <;> ring
        exact key _ _ (tau_congr N) (rho_congr N)
  · rw [fireX_ro]; simp only [xrow_ph_g, xrow_ph_r]; rw [hl_eq, hh]; ring

/-- **Lemma 3** (unscaled averages): a legal complete firing of gate `i` maps the averages at the
sign pattern `N` to those at `tog N i`. -/
theorem fireX_xrow (hL : Legal N i) (o : Row m s) (b : Site m s) :
    fireX (Esite M) (gateList i).toFinset (xrow N) o b = xrow (tog N i) o b := by
  rcases o with o | c
  · rcases o with ⟨_ | _ | _ | n, h⟩
    · exact fireX_data M b
    · exact fireX_ctrl M b
    · exact fireX_phase M hL b
    · omega
  · unfold fireX
    simp only [xrow_mk, mul_zero, Finset.sum_const_zero, add_zero, neg_zero, ite_self]

/-! ### Lemma 5: the differences -/

/-- The contribution of signal group `g` of gate `i` to the site `b`: `Σ_p E_{(i,(g,p)), b} f_p`. -/
def grp (i : Gate (Br s)) (g : Fin 3) (b : Site m s) : ℤ :=
  ∑ p : Fin 4, Esite M (.inl (i, .inl (g, p))) b * fv p

lemma Lmag_sig (i j : Gate (Br s)) (a b : Fin 3 × Fin 4) : Lmag i j (.inl a) (.inl b) = H := by
  simp [Lmag, Rl, Dl, hl]

lemma sum_mul_H (F : Fin 4 → ℤ) : ∑ p, F p * H * fv p = H * ∑ p, F p * fv p := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)

lemma grp_AB (r t : Br s) (g g' : Fin 3) (q : Fin 4) :
    grp M (r, false) g (.inl ((t, true), .inl (g', q))) = if g' = 2 then 0 else 2 * H * M.lam r g := by
  unfold grp
  have hne : ((r, false) : Gate (Br s)) ≠ (t, true) := by simp
  have hc : canon ((r, false) : Gate (Br s)) (t, true) := Or.inl ⟨rfl, rfl⟩
  simp only [Esite, Egg, Lmag_sig, sgnC, hne, hc, if_false, if_true, Bool.false_eq_true]
  rw [sum_mul_H]
  by_cases h0 : g' = 0
  · subst h0; simp only [if_true, Fin.isValue, Fin.reduceEq, if_false]
    rw [Umat_col _ _ (lam_cases M r g) (sign_cases _)]; ring
  · by_cases h1 : g' = 1
    · subst h1; simp only [if_true, Fin.isValue, Fin.reduceEq, if_false]
      rw [Umat_col _ _ (lam_cases M r g) (sub_sign_cases (abs_bco_le M _ _ _))]; ring
    · have h2 : g' = 2 := by omega
      subst h2; simp [sum_fv]

lemma grp_BA (r t : Br s) (g g' : Fin 3) (q : Fin 4) :
    grp M (t, true) g (.inl ((r, false), .inl (g', q))) =
      if g = 0 then -(2 * H * (bco M r g' t).sign)
      else if g = 1 then -(2 * H * (bco M r g' t - (bco M r g' t).sign)) else 0 := by
  unfold grp
  have hne : ((t, true) : Gate (Br s)) ≠ (r, false) := by simp
  have hc : ¬ canon ((t, true) : Gate (Br s)) (r, false) := by simp [canon]
  simp only [Esite, Egg, Lmag_sig, sgnC, hne, hc, if_false, Bool.true_eq_false]
  have hneg : ∀ F : Fin 4 → ℤ, ∑ p, -(F p * H) * fv p = -(H * ∑ p, F p * fv p) := by
    intro F; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [hneg]
  by_cases h0 : g = 0
  · subst h0; simp only [if_true, Bool.false_eq_true, if_false]
    rw [Umat_row _ _ (lam_cases M r g') (sign_cases _)]; ring
  · by_cases h1 : g = 1
    · subst h1; simp only [if_true, Fin.isValue, Fin.reduceEq, if_false, Bool.false_eq_true]
      rw [Umat_row _ _ (lam_cases M r g') (sub_sign_cases (abs_bco_le M _ _ _))]; ring
    · simp [h0, h1, sum_fv]

lemma grp_same {i j : Gate (Br s)} (hij : i ≠ j) (hs : i.2 = j.2) (g g' : Fin 3) (q : Fin 4) :
    grp M i g (.inl (j, .inl (g', q))) = 0 := by
  unfold grp
  simp only [Esite, Egg, Lmag_sig, sgnC, if_neg hij, hs, if_true]
  split_ifs
  · rw [sum_mul_H]; simp only [one_mul, sum_fv, mul_zero]
  · have : ∀ p : Fin 4, -(1 * H) * fv p = -(H * fv p) := fun p => by ring
    simp only [this, Finset.sum_neg_distrib, ← Finset.mul_sum, sum_fv, mul_zero, neg_zero]

lemma grp_nonsig {i j : Gate (Br s)} (hij : i ≠ j) (g : Fin 3) (k : Fin 11) :
    grp M i g (.inl (j, .inr k)) = 0 := by
  unfold grp
  have hz := alt_group_zero (decide (i.2 = j.2)) (decide (i.1 = j.1)) g k
  simp only [Esite, Egg, if_neg hij, sgnC]
  split_ifs
  · rw [← hz]; exact Finset.sum_congr rfl (fun p _ => by rw [Lmag]; try ring)
  · rw [show (0 : ℤ) = -0 by simp, ← hz, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p _ => by rw [Lmag_symm, Lmag]; try ring)

lemma grp_ro (i : Gate (Br s)) (g : Fin 3) (a : Coord m s) :
    grp M i g (.inr a) = if i.2 = true ∧ g = 0 then -(2 * H * M.dsp i.1 a) else 0 := by
  unfold grp
  simp only [Esite, sgnR, hl, mul_one]
  by_cases hc : i.2 = true ∧ g = 0
  · rw [if_pos hc]
    by_cases hd : M.dsp i.1 a = 0
    · simp only [hd, ne_eq, not_true_eq_false, and_false, if_false, one_mul]
      rw [← Finset.mul_sum, sum_fv]; ring
    · simp only [hc, hd, ne_eq, not_false_eq_true, and_self, if_true]
      have : ∀ p : Fin 4, -M.dsp i.1 a * wv p * H * fv p = (-(M.dsp i.1 a) * H) * (wv p * fv p) :=
        fun p => by ring
      simp only [this, ← Finset.mul_sum, sum_wv_fv]; ring
  · rw [if_neg hc]
    have : ∀ p : Fin 4, (if i.2 = true ∧ g = 0 ∧ M.dsp i.1 a ≠ 0 then -M.dsp i.1 a * wv p else 1) * H *
        fv p = H * fv p := by
      intro p; rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩)]; ring
    simp only [this, ← Finset.mul_sum, sum_fv, mul_zero]

/-- The value stored (divided by `2H`) on signal group `g` of gate `i`. -/
def qv (z : Coord m s → ℤ) (u : ℤ) (i : Gate (Br s)) (g : Fin 3) : ℤ :=
  if i.2 then (if g = 2 then 0 else u) else M.ell i.1 g z

section yrows
variable (z : Coord m s → ℤ) (u : ℤ) (i : Gate (Br s))
lemma yrow_data_sig (g : Fin 3) (p : Fin 4) :
    yrow M z u (.inl 0) (.inl (i, .inl (g, p))) = 2 * H * qv M z u i g := rfl
lemma yrow_data_oth (k : Fin 11) : yrow M z u (.inl 0) (.inl (i, .inr k)) = 0 := rfl
lemma yrow_data_ro (a : Coord m s) : yrow M z u (.inl 0) (.inr a) = 2 * H * z a := rfl
lemma yrow_ctrl (b : Site m s) : yrow M z u (.inl 1) b = 0 := by
  rcases b with ⟨j, ⟨g, p⟩ | k⟩ | a <;> rfl
lemma yrow_ph (b : Site m s) : yrow M z u (.inl 2) b = 0 := by
  rcases b with ⟨j, ⟨g, p⟩ | k⟩ | a <;> rfl
lemma yrow_mk (c b : Site m s) : yrow M z u (.inr c) b = if b = c then 1 else 0 := by
  rcases b with ⟨j, ⟨g, p⟩ | k⟩ | a <;> rfl
end yrows

lemma sum_phi_data (N : Finset (Gate (Br s))) (z : Coord m s → ℤ) (u : ℤ) (i : Gate (Br s))
    (b : Site m s) :
    ∑ x, Esite M (.inl (i, x)) b *
        Phi (xrow (m := m) N (.inl 0) (.inl (i, x))) (yrow M z u (.inl 0) (.inl (i, x))) =
      eps N * ∑ g, (qv M z u i g).sign * grp M i g b := by
  rw [sum_LSite]
  have h2 : ∑ k : Fin 11, Esite M (.inl (i, .inr k)) b *
      Phi (xrow (m := m) N (.inl 0) (.inl (i, .inr k))) (yrow M z u (.inl 0) (.inl (i, .inr k))) = 0 := by
    simp [yrow_data_oth]
  rw [h2, add_zero]
  unfold grp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [xrow_data_g, yrow_data_sig]
  have hu : eps N * vl (.inl (g, p)) = 0 ∨ eps N * vl (.inl (g, p)) = 1 ∨
      eps N * vl (.inl (g, p)) = -1 := by
    rcases eps_cases N with h | h <;> simp only [h, vl, fv] <;> split_ifs <;> simp
  rw [Phi_of_unit hu, Int.sign_mul, Int.sign_mul, show (2 : ℤ).sign = 1 from rfl,
    show H.sign = 1 from rfl]
  simp only [vl]; ring

/-- Unfolding `fireY` at a site outside the fired gate. -/
lemma fireY_out {O : Type*} (X Y : O → Site m s → ℤ) (o : O) (i : Gate (Br s)) (b : Site m s)
    (hb : ∀ x, b ≠ .inl (i, x)) :
    fireY (Esite M) (gateList i).toFinset X Y o b =
      Y o b + ∑ x, Esite M (.inl (i, x)) b * Phi (X o (.inl (i, x))) (Y o (.inl (i, x))) := by
  unfold fireY
  rw [if_neg (by rw [mem_gateList]; rintro ⟨x, hx⟩; exact hb x hx), sum_gate]

lemma fireY_in {O : Type*} (X Y : O → Site m s → ℤ) (o : O) (i : Gate (Br s)) (y : LSite) :
    fireY (Esite M) (gateList i).toFinset X Y o (.inl (i, y)) = Y o (.inl (i, y)) := by
  unfold fireY; rw [if_pos (mem_gateList.2 ⟨y, rfl⟩)]

variable (N : Finset (Gate (Br s))) (z : Coord m s → ℤ) (u : ℤ)

lemma ell_sub_smul (r : Br s) (g : Fin 3) (w : Coord m s → ℤ) (c : ℤ) :
    M.ell r g (z - c • w) = M.ell r g z - c * M.ell r g w := by
  rw [sub_eq_add_neg, ← neg_smul, M.ell_add_smul]; ring

/-- **Lemma 5** for the data row, firing `A_r`: `u ← u + ε t_r(z)`. -/
theorem fireY_data_A (r : Br s) (b : Site m s) :
    fireY (Esite M) (gateList (r, false)).toFinset (xrow N) (yrow M z u) (.inl 0) b =
      yrow M z (u + eps N * M.tv r z) (.inl 0) b := by
  rcases b with ⟨j, y⟩ | a
  · by_cases hji : j = (r, false)
    · subst hji; rw [fireY_in]; rcases y with ⟨g, p⟩ | k <;> rfl
    · rw [fireY_out M _ _ _ _ _ (fun x h => hji (by simp at h; exact h.1)), sum_phi_data]
      rcases y with ⟨g', q⟩ | k
      · obtain ⟨t, b⟩ := j
        cases b
        · simp only [grp_same M (Ne.symm hji) rfl, mul_zero, Finset.sum_const_zero, add_zero]; rfl
        · simp only [grp_AB, yrow_data_sig, qv, Bool.false_eq_true, if_false, if_true]
          split_ifs
          · simp
          · rw [M.tv_eq_sum]
            have key : eps N * ∑ g, (M.ell r g z).sign * (2 * H * M.lam r g) =
                2 * H * (eps N * ∑ g, M.lam r g * (M.ell r g z).sign) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun g _ => by ring)
            rw [key]; ring
      · simp only [grp_nonsig M (Ne.symm hji), mul_zero, Finset.sum_const_zero, add_zero]; rfl
  · rw [fireY_out M _ _ _ _ _ (fun x h => by simp at h), sum_phi_data]
    simp only [grp_ro, Bool.false_eq_true, false_and, if_false, mul_zero, Finset.sum_const_zero,
      add_zero]
    rfl

/-- **Lemma 5** for the data row, firing `B_r`: `z ← z − ε sgn(u) d_r`. -/
theorem fireY_data_B (r : Br s) (b : Site m s) :
    fireY (Esite M) (gateList (r, true)).toFinset (xrow N) (yrow M z u) (.inl 0) b =
      yrow M (z - (eps N * u.sign) • M.dsp r) u (.inl 0) b := by
  rcases b with ⟨j, y⟩ | a
  · by_cases hji : j = (r, true)
    · subst hji; rw [fireY_in]; rcases y with ⟨g, p⟩ | k <;> rfl
    · rw [fireY_out M _ _ _ _ _ (fun x h => hji (by simp at h; exact h.1)), sum_phi_data]
      rcases y with ⟨g', q⟩ | k
      · obtain ⟨t, c⟩ := j
        cases c
        · rw [Fin.sum_univ_three]
          simp only [grp_BA, qv, yrow_data_sig, if_true, if_false, Fin.reduceEq, Bool.false_eq_true,
            ↓reduceIte, Int.sign_zero, zero_mul, add_zero]
          rw [ell_sub_smul]; unfold bco; ring
        · simp only [grp_same M (Ne.symm hji) rfl, mul_zero, Finset.sum_const_zero, add_zero]; rfl
      · simp only [grp_nonsig M (Ne.symm hji), mul_zero, Finset.sum_const_zero, add_zero]; rfl
  · rw [fireY_out M _ _ _ _ _ (fun x h => by simp at h), sum_phi_data, Fin.sum_univ_three]
    simp only [grp_ro, qv, yrow_data_ro, if_true, if_false, Fin.reduceEq, ↓reduceIte, true_and,
      Int.sign_zero, zero_mul, add_zero, mul_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Lemma 5**: a complete firing of gate `i` maps the differences at `(z, u)` to those at the
state given by (1), for every integer `z, u` (control and phase differences stay zero, markers fixed). -/
theorem fireY_yrow (i : Gate (Br s)) (o : Row m s) (b : Site m s) :
    fireY (Esite M) (gateList i).toFinset (xrow N) (yrow M z u) o b =
      yrow M (gstep M.tv M.dsp ⟨z, u, N⟩ i).z (gstep M.tv M.dsp ⟨z, u, N⟩ i).u o b := by
  rcases o with o | c
  · rcases o with ⟨_ | _ | _ | n, h⟩
    · obtain ⟨r, c⟩ := i
      cases c
      · exact fireY_data_A M N z u r b
      · exact fireY_data_B M N z u r b
    · unfold fireY
      simp only [show ((⟨1, h⟩ : Fin 3)) = 1 from rfl, yrow_ctrl, Phi_zero_right, mul_zero,
        Finset.sum_const_zero, add_zero, ite_self]
    · unfold fireY
      simp only [show ((⟨2, h⟩ : Fin 3)) = 2 from rfl, yrow_ph, Phi_zero_right, mul_zero,
        Finset.sum_const_zero, add_zero, ite_self]
    · omega
  · unfold fireY
    simp only [xrow_mk, Phi_zero_left, mul_zero, Finset.sum_const_zero, add_zero, ite_self, yrow_mk]

end CounterSim
