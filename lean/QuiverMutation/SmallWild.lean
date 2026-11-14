import QuiverMutation.StdChamber
import QuiverMutation.KBound
import QuiverMutation.TheoremBp

/-!
# Small certificates in the wild case

Let `B'` be mutation equivalent to a connected wild acyclic quiver. We produce a valid certificate
for `B'` whose entries are bounded in terms of `n` and `β = max |b'_ij|` only.

The certificate is found in the frame of a slice quiver `Q₁` (as in Theorem B′): with `t` the seed
of `Q₁` with exchange matrix `B'` and `x_a` its `c`-vectors, the certificate has quiver `Q₁` and
rows `Φ^{m-k} x_a`, for a shift `k` chosen so that the axis point `u` of the standard chamber
(which is wide, `StdChamber.lean`) sits at the scale of the `c`-vectors, and `|m| ≤ M` (window).
The coordinate bound comes from the heights at `u` and the scale bound `K_le`; the window from the
Liouville bound `K_ge`. Neither the descent nor the walk is needed for the bound.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-! ### Helpers -/

lemma coxPow_one_val {U : Mat n} (hU : IsUnitri U) : coxPow hU 1 = (coxUnit hU).val := by
  simp [coxPow]

/-- Conjugation of all powers. -/
lemma coxPow_conj {U V L : Mat n} (hU : IsUnitri U) (hV : IsUnitri V)
    (h : L * coxPow hU 1 = coxPow hV 1 * L) (m : ℤ) : L * coxPow hU m = coxPow hV m * L := by
  set a := coxUnit hU
  set b := coxUnit hV
  rw [coxPow_one_val, coxPow_one_val] at h
  have hinv : L * (a⁻¹ : (Mat n)ˣ).val = (b⁻¹ : (Mat n)ˣ).val * L := by
    calc L * (a⁻¹ : (Mat n)ˣ).val = (b⁻¹ : (Mat n)ˣ).val * (b.val * L) * (a⁻¹ : (Mat n)ˣ).val := by
          rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = (b⁻¹ : (Mat n)ˣ).val * (L * a.val) * (a⁻¹ : (Mat n)ˣ).val := by rw [h]
      _ = (b⁻¹ : (Mat n)ˣ).val * L := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
  unfold coxPow
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, _root_.zpow_add_one, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  | pred k ih =>
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc, hinv, ← Matrix.mul_assoc]

lemma coxPow_add {U : Mat n} (hU : IsUnitri U) (a b : ℤ) :
    coxPow hU (a + b) = coxPow hU a * coxPow hU b := by
  simp only [coxPow, _root_.zpow_add, Units.val_mul]

/-- Coordinates of a sign-coherent vector are bounded by its height over the minimal height of a
simple root. -/
lemma abs_coord_le {φ : Fin n → ℝ} {h : ℝ} (hh : 0 < h) (hφ : ∀ v, h ≤ φ v) {z : Vec n}
    (hz : Nonneg z ∨ Nonpos z) (v : Fin n) : (|z v| : ℝ) ≤ |ev φ z| / h := by
  rw [le_div_iff₀ hh]
  rcases hz with hz | hz
  · have hterm : ∀ i ∈ Finset.univ, 0 ≤ φ i * (z i : ℝ) := fun i _ =>
      mul_nonneg (hh.le.trans (hφ i)) (by exact_mod_cast hz i)
    have h1 : φ v * (z v : ℝ) ≤ ev φ z := Finset.single_le_sum hterm (Finset.mem_univ v)
    have hzv : (0 : ℝ) ≤ z v := by exact_mod_cast hz v
    have hs : 0 ≤ ev φ z := Finset.sum_nonneg hterm
    rw [abs_of_nonneg hzv, abs_of_nonneg hs]
    nlinarith [hφ v]
  · have hterm : ∀ i ∈ Finset.univ, 0 ≤ φ i * (-(z i : ℝ)) := by
      intro i _
      have h1 : (z i : ℝ) ≤ 0 := by exact_mod_cast hz i
      exact mul_nonneg (hh.le.trans (hφ i)) (by linarith)
    have h1 : φ v * (-(z v : ℝ)) ≤ -ev φ z := by
      have := Finset.single_le_sum hterm (Finset.mem_univ v)
      simp only [ev] at this ⊢
      rw [← Finset.sum_neg_distrib]
      simpa [mul_neg] using this
    have hzv : (z v : ℝ) ≤ 0 := by exact_mod_cast hz v
    have hs : ev φ z ≤ 0 := by
      have := Finset.sum_nonneg hterm
      simp only [ev] at this ⊢
      simp only [mul_neg, Finset.sum_neg_distrib] at this
      linarith
    rw [abs_of_nonpos hzv, abs_of_nonpos hs]
    nlinarith [hφ v]

lemma abs_mulVec_le (M : Mat n) {Λ Y : ℝ} (hM : ∀ i, ∑ j, (|M i j| : ℝ) ≤ Λ) (hY : 0 ≤ Y)
    {y : Vec n} (hy : ∀ j, (|y j| : ℝ) ≤ Y) (i : Fin n) : (|(M *ᵥ y) i| : ℝ) ≤ Λ * Y := by
  simp only [mulVec, dotProduct]
  push_cast
  calc |∑ j, (M i j : ℝ) * y j| ≤ ∑ j, |(M i j : ℝ) * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (|M i j| : ℝ) * Y := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]; push_cast; exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
    _ = (∑ j, (|M i j| : ℝ)) * Y := by rw [Finset.sum_mul]
    _ ≤ Λ * Y := mul_le_mul_of_nonneg_right (by push_cast at hM ⊢; exact hM i) hY

/-- Entries of `c^m y` grow at most like `Λ^|m|`. -/
lemma coxPow_mulVec_le {U : Mat n} (hU : IsUnitri U) {Λ Y : ℝ} (hΛ : 0 ≤ Λ)
    (h1 : ∀ i, ∑ j, (|coxPow hU 1 i j| : ℝ) ≤ Λ) (h2 : ∀ i, ∑ j, (|coxPow hU (-1) i j| : ℝ) ≤ Λ)
    (hY : 0 ≤ Y) {y : Vec n} (hy : ∀ j, (|y j| : ℝ) ≤ Y) (m : ℤ) (i : Fin n) :
    (|(coxPow hU m *ᵥ y) i| : ℝ) ≤ Λ ^ m.natAbs * Y := by
  have key : ∀ (e : ℤ), (e = 1 ∨ e = -1) → ∀ k : ℕ, ∀ i,
      (|(coxPow hU (e * k) *ᵥ y) i| : ℝ) ≤ Λ ^ k * Y := by
    intro e he k
    induction k with
    | zero => intro i; simp [coxPow, hy i]
    | succ k ih =>
      intro i
      have hsplit : coxPow hU (e * ((k + 1 : ℕ) : ℤ)) = coxPow hU e * coxPow hU (e * k) := by
        rw [← coxPow_add]; congr 1; push_cast; ring
      rw [hsplit, ← mulVec_mulVec, pow_succ, mul_comm (Λ ^ k) Λ, mul_assoc]
      refine abs_mulVec_le _ ?_ (by positivity) ih i
      rcases he with rfl | rfl
      · exact h1
      · exact h2
  rcases Int.natAbs_eq m with hm | hm
  · have := key 1 (Or.inl rfl) m.natAbs i; rw [one_mul, ← hm] at this; exact this
  · have := key (-1) (Or.inr rfl) m.natAbs i
    rw [neg_one_mul, ← hm] at this; exact this

lemma quiverOfGram_companion {Q : Mat n} (hskew : IsSkew Q) : quiverOfGram (companion Q) = Q := by
  ext a b
  unfold quiverOfGram companion
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, ne_of_lt h]
  · simp; have := hskew a a; omega
  · simp [h, not_lt_of_gt h, ne_of_gt h, (ne_of_lt h).symm]; have := hskew a b; omega

/-- Weights from the trace bound. -/
lemma weights_le {Q : Mat n} (hskew : IsSkew Q) {T : ℕ}
    (hsum : ∑ i, ∑ j, (if i < j then Q i j ^ 2 else 0) ≤ (T : ℤ)) (i j : Fin n) :
    |Q i j| ≤ T := by
  have hnn : ∀ i j : Fin n, 0 ≤ (if i < j then Q i j ^ 2 else 0) := by
    intro i j; split_ifs <;> positivity
  have hone : ∀ i j : Fin n, i < j → Q i j ^ 2 ≤ T := by
    intro i j hij
    have h1 : (if i < j then Q i j ^ 2 else 0) ≤ ∑ j', (if i < j' then Q i j' ^ 2 else 0) :=
      Finset.single_le_sum (fun j' _ => hnn i j') (Finset.mem_univ j)
    have h2 : (∑ j', (if i < j' then Q i j' ^ 2 else 0)) ≤
        ∑ i', ∑ j', (if i' < j' then Q i' j' ^ 2 else 0) :=
      Finset.single_le_sum (f := fun i' => ∑ j', (if i' < j' then Q i' j' ^ 2 else 0))
        (fun i' _ => Finset.sum_nonneg fun j' _ => hnn i' j') (Finset.mem_univ i)
    rw [if_pos hij] at h1
    linarith
  have habs : ∀ x : ℤ, |x| ≤ x ^ 2 := by
    intro x; rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> nlinarith [abs_nonneg x]
  rcases lt_trichotomy i j with h | rfl | h
  · exact (habs _).trans (hone i j h)
  · have := hskew i i; have : Q i i = 0 := by omega
    rw [this]; simp
  · have hs := hskew i j
    rw [show Q i j = -Q j i by omega, abs_neg]
    exact (habs _).trans (hone j i h)

/-- **The window, in real numbers.** If `ρ^{2M} κ > ρ²`, then `ρ^{2m} p - A q` has the sign of
`p` for `m ≥ M` and the sign of `-q` for `m ≤ -M`. -/
lemma window_real {ρ κ p q Mp Mm A : ℝ} (hρ : 1 < ρ) (hκ : 0 < κ) (hMp : 0 < Mp) (hMm : 0 < Mm)
    (hp1 : |p| ≤ Mp) (hp2 : κ * Mp ≤ |p|) (hq1 : |q| ≤ Mm) (hq2 : κ * Mm ≤ |q|)
    (hA1 : Mp / Mm ≤ A) (hA2 : A < ρ ^ 2 * (Mp / Mm)) {M : ℕ} (hM : ρ ^ 2 < κ * ρ ^ (2 * M)) :
    (∀ m : ℤ, (M : ℤ) ≤ m → (0 < ρ ^ (2 * m) * p - A * q ↔ 0 < p)) ∧
    (∀ m : ℤ, m ≤ -(M : ℤ) → (0 < ρ ^ (2 * m) * p - A * q ↔ q < 0)) := by
  have hρ0 : 0 < ρ := by linarith
  have hA0 : 0 < A := lt_of_lt_of_le (div_pos hMp hMm) hA1
  have hAq : A * |q| < ρ ^ 2 * Mp := by
    calc A * |q| ≤ A * Mm := mul_le_mul_of_nonneg_left hq1 hA0.le
      _ < ρ ^ 2 * (Mp / Mm) * Mm := mul_lt_mul_of_pos_right hA2 hMm
      _ = ρ ^ 2 * Mp := by field_simp
  have hAq' : κ * Mp ≤ A * |q| := by
    calc κ * Mp = Mp / Mm * (κ * Mm) := by field_simp
      _ ≤ A * |q| := mul_le_mul hA1 hq2 (by positivity) hA0.le
  have hpow : ∀ m : ℤ, (M : ℤ) ≤ m → ρ ^ (2 * (M : ℤ)) ≤ ρ ^ (2 * m) := fun m hm =>
    zpow_le_zpow_right₀ hρ.le (by omega)
  have hM' : ρ ^ 2 < κ * ρ ^ (2 * (M : ℤ)) := by
    rw [show (2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by push_cast; ring, zpow_natCast]; exact hM
  constructor
  · intro m hm
    have hbig : A * |q| < ρ ^ (2 * m) * |p| := by
      calc A * |q| < ρ ^ 2 * Mp := hAq
        _ < κ * ρ ^ (2 * (M : ℤ)) * Mp := mul_lt_mul_of_pos_right hM' hMp
        _ = ρ ^ (2 * (M : ℤ)) * (κ * Mp) := by ring
        _ ≤ ρ ^ (2 * m) * |p| :=
            mul_le_mul (hpow m hm) hp2 (by positivity) (zpow_pos hρ0 _).le
    have hp0 : p ≠ 0 := by
      intro h; rw [h, abs_zero] at hp2; nlinarith
    have hz := zpow_pos hρ0 (2 * m)
    constructor
    · intro h
      by_contra hp; push Not at hp
      have : p < 0 := lt_of_le_of_ne hp hp0
      rw [abs_of_neg this] at hbig
      have : -(A * q) ≤ A * |q| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs q) hA0.le
      nlinarith
    · intro hp
      rw [abs_of_pos hp] at hbig
      have : A * q ≤ A * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) hA0.le
      linarith
  · intro m hm
    have hsmall : ρ ^ (2 * m) * |p| < A * |q| := by
      have h1 : ρ ^ (2 * m) ≤ ρ ^ (-(2 * (M : ℤ))) := zpow_le_zpow_right₀ hρ.le (by omega)
      have h2 : ρ ^ (-(2 * (M : ℤ))) * Mp < κ * Mp := by
        rw [_root_.zpow_neg]
        have hpos : 0 < ρ ^ (2 * (M : ℤ)) := zpow_pos hρ0 _
        have h3 : 1 < κ * ρ ^ (2 * (M : ℤ)) := by nlinarith
        rw [inv_mul_lt_iff₀ hpos]; nlinarith
      calc ρ ^ (2 * m) * |p| ≤ ρ ^ (-(2 * (M : ℤ))) * Mp :=
            mul_le_mul h1 hp1 (abs_nonneg _) (zpow_pos hρ0 _).le
        _ < κ * Mp := h2
        _ ≤ A * |q| := hAq'
    have hq0 : q ≠ 0 := by
      intro h; rw [h, abs_zero] at hq2; nlinarith
    have hz := zpow_pos hρ0 (2 * m)
    constructor
    · intro h
      by_contra hq; push Not at hq
      have : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      rw [abs_of_pos this] at hsmall
      have : ρ ^ (2 * m) * p ≤ ρ ^ (2 * m) * |p| := mul_le_mul_of_nonneg_left (le_abs_self p) hz.le
      linarith
    · intro hq
      rw [abs_of_neg hq] at hsmall
      have : ρ ^ (2 * m) * (-|p|) ≤ ρ ^ (2 * m) * p := mul_le_mul_of_nonneg_left (neg_abs_le p) hz.le
      linarith

/-- **The least window**: if some `M` has `ρ^{2M} κ > ρ²`, the least one has
`ρ^M ≤ ρ² √(1/κ)`. -/
lemma least_window {ρ κ : ℝ} (hρ1 : 1 < ρ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hex : ∃ M : ℕ, ρ ^ 2 < κ * ρ ^ (2 * M)) :
    ∃ M : ℕ, ρ ^ 2 < κ * ρ ^ (2 * M) ∧ ρ ^ M ≤ ρ ^ 2 * Real.sqrt (1 / κ) := by
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  set M := Nat.find hex with hMdef
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  have hMsq : (ρ ^ M) ^ 2 ≤ ρ ^ 4 / κ := by
    rw [le_div_iff₀ hκ0]
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · rw [h0, pow_zero, one_pow, one_mul]; exact hκ1.trans (one_le_pow₀ hρ1.le)
    · have hmin : ¬ ρ ^ 2 < κ * ρ ^ (2 * (M - 1)) := Nat.find_min hex (show M - 1 < M by omega)
      push Not at hmin
      have e : (ρ ^ M) ^ 2 = ρ ^ (2 * (M - 1)) * ρ ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [e, show ρ ^ 4 = ρ ^ 2 * ρ ^ 2 by ring]
      calc ρ ^ (2 * (M - 1)) * ρ ^ 2 * κ = (κ * ρ ^ (2 * (M - 1))) * ρ ^ 2 := by ring
        _ ≤ ρ ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_right hmin hρ2.le
  have hsq : ρ ^ M ≤ Real.sqrt (ρ ^ 4 / κ) := (le_abs_self _).trans (Real.abs_le_sqrt hMsq)
  rwa [show ρ ^ 4 / κ = (ρ ^ 2) ^ 2 * (1 / κ) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hρ2.le] at hsq

lemma nuLow_pos (n β : ℕ) (hn : 0 < n) : 0 < nuLow n β := by
  unfold nuLow
  have := one_le_cBound n β
  have h1 : (0 : ℝ) < max 1 (n * (1 + β) * (n.factorial * cBound n β ^ n)) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma etaW_delta_pos (n β : ℕ) (hn : 0 < n) : 0 < etaW n β / (2 * (1 + etaW n β)) := by
  have := etaW_pos n β hn; positivity

lemma etaW_delta_le (n β : ℕ) (hn : 0 < n) : etaW n β / (2 * (1 + etaW n β)) ≤ 2 := by
  have := etaW_pos n β hn
  rw [div_le_iff₀ (by positivity)]; nlinarith


lemma colMat_cols (P : Mat n) : colMat (fun a => P *ᵥ simple a) = P := by
  ext i a; simp [colMat, mulVec, dotProduct, simple, Pi.single_apply]

/-- An eigenvalue is bounded by the maximal absolute row sum. -/
lemma abs_eig_le {M : Mat n} {Λ : ℝ} (hM : ∀ i, ∑ j, (|M i j| : ℝ) ≤ Λ) {ρ : ℝ}
    {y : Fin n → ℝ} (hy : toReal M *ᵥ y = ρ • y) (hy0 : y ≠ 0) : |ρ| ≤ Λ := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd (_root_.funext fun i : Fin 0 => i.elim0) hy0
    · exact h
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hyi : 0 < |y i| := by
    by_contra h; push Not at h
    apply hy0; funext j
    have := hi j (Finset.mem_univ _)
    have : |y j| = 0 := le_antisymm (this.trans h) (abs_nonneg _)
    simpa using this
  have h1 : |ρ| * |y i| ≤ Λ * |y i| := by
    have e := congrFun hy i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, toReal, Matrix.map_apply] at e
    rw [← abs_mul, ← e]
    calc |∑ j, ((Int.castRingHom ℝ) (M i j)) * y j| ≤ ∑ j, |((Int.castRingHom ℝ) (M i j)) * y j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (|M i j| : ℝ) * |y i| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]; simp only [eq_intCast]
          exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (abs_nonneg _)
      _ = (∑ j, (|M i j| : ℝ)) * |y i| := by rw [Finset.sum_mul]
      _ ≤ Λ * |y i| := mul_le_mul_of_nonneg_right (hM i) hyi.le
  exact le_of_mul_le_mul_right h1 hyi

/-- Weight bound for the slice quiver. -/
def wT (n β : ℕ) : ℕ := n + n * (1 + β) ^ n

/-- Coordinate bound for the shifted `c`-vectors. -/
noncomputable def wR1 (n β : ℕ) : ℝ :=
  (n * (1 + β) ^ n + 1) / (etaW n (wT n β) / (2 * (1 + etaW n (wT n β)))) *
    Real.sqrt (Kc n β / nuLow n (wT n β))

/-- The window. -/
noncomputable def wM (n β : ℕ) : ℕ :=
  ⌈Kc n β / Kg n β * ((n * (1 + β) ^ n : ℝ) + 1) ^ (n - 1)⌉₊ + 1

/-- Bound for the rows of the certificate: `Λ² √(K_c/K_g) R₁` with `Λ = n(1+β)ⁿ ≥ ρ`. -/
noncomputable def wR (n β : ℕ) : ℝ :=
  ((n : ℝ) * (1 + β) ^ n) ^ 2 * Real.sqrt (Kc n β / Kg n β) * wR1 n β

lemma wR1_nonneg (n β : ℕ) (hn : 0 < n) : 0 ≤ wR1 n β := by
  unfold wR1
  have hd := etaW_delta_pos n (wT n β) hn
  positivity

lemma wLam1_ge_one (n β : ℕ) (hn : 0 < n) : 1 ≤ (n : ℝ) ^ 2 * (1 + wT n β) ^ n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h2 : (1 : ℝ) ≤ (1 + wT n β) ^ n := one_le_pow₀ (by
    have : (0 : ℝ) ≤ wT n β := by positivity
    linarith)
  nlinarith

lemma rowsum_coxPow_one_le {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) {T : ℕ}
    (hT : ∀ i j, |Q i j| ≤ T) (i : Fin n) :
    ∑ j, (|coxPow (companion_isUnitri Q) 1 i j| : ℝ) ≤ (n : ℝ) ^ 2 * (1 + T) ^ n := by
  have hn : 1 ≤ n := Fin.pos i
  rw [coxPow_one']
  have := cox_rowsum_le hT i
  calc (∑ j, (|reflProd (companion Q + (companion Q)ᵀ) simple i j| : ℝ)) ≤ n * (1 + T) ^ n := by
        exact_mod_cast this
    _ ≤ (n : ℝ) ^ 2 * (1 + T) ^ n := by
        have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)

lemma rowsum_coxPow_neg_one_le {Q : Mat n} {T : ℕ} (hT : ∀ i j, |Q i j| ≤ T) (i : Fin n) :
    ∑ j, (|coxPow (companion_isUnitri Q) (-1) i j| : ℝ) ≤ (n : ℝ) ^ 2 * (1 + T) ^ n := by
  calc (∑ j, (|coxPow (companion_isUnitri Q) (-1) i j| : ℝ)) ≤
        ∑ _j : Fin n, ((n : ℝ) * (1 + T) ^ n) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := coxInv_abs_le hT i j; exact_mod_cast this
    _ = (n : ℝ) ^ 2 * (1 + T) ^ n := by simp; ring

variable {B : Mat n}

/-- **The shifted standard chamber at the scale of the `c`-vectors.** In the frame of `B` (a slice
quiver, weights `≤ T`) whose standard chamber is an axis chamber, let `x_a` be real roots with
`|ℓ⁺(x_a)| ≤ M₊`, `|ℓ⁻(x_a)| ≤ M₋` and `M₊ M₋ / |ℓ⁺·y⁺| ≤ K`. Then for a suitable shift `k` the
coordinates of `Φ^{m-k} x_a` are bounded by `ρ^{|m|}` times a bound in `n`, `T`, `K`, and the sign of `Φ^{m-k} x_a` is that of
`ρ^{2m} ℓ⁺(x_a) - A ℓ⁻(x_a)` with `M₊/M₋ ≤ A < ρ² M₊/M₋`. -/
theorem wild_coords (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {T : ℕ} (hT : ∀ i j, |B i j| ≤ T)
    {u1 : ℝ} (hstd : ∀ x, tu sd x < u1 ↔ x.1 ≤ 0)
    (x : Fin n → Vec n) (hx : ∀ a, IsRealRoot (cartan B) (x a)) {Mp Mm K : ℝ}
    (hMp : 0 < Mp) (hMm : 0 < Mm) (hp : ∀ a, |ev (ellP sd) (x a)| ≤ Mp)
    (hm : ∀ a, |ev (ellM sd) (x a)| ≤ Mm) (hK : Mp * Mm / |ellP sd ⬝ᵥ sd.yp| ≤ K) :
    ∃ (k : ℤ) (A : ℝ), Mp / Mm ≤ A ∧ A < sd.ρ ^ 2 * (Mp / Mm) ∧
      (∀ a (m : ℤ) v, (|(coxPow (companion_isUnitri B) (m - k) *ᵥ x a) v| : ℝ) ≤
        sd.ρ ^ m.natAbs *
          ((sd.ρ + 1) / (etaW n T / (2 * (1 + etaW n T))) * Real.sqrt (K / nuLow n T))) ∧
      (∀ a (m : ℤ), Nonneg (coxPow (companion_isUnitri B) (m - k) *ᵥ x a) ↔
        0 < sd.ρ ^ (2 * m) * ev (ellP sd) (x a) - A * ev (ellM sd) (x a)) := by
  have hn := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  obtain ⟨u, δ, hu, hδ, hgood, hlev⟩ := std_chamber hskew hup hconn hwild sd hT hstd
  set δl := etaW n T / (2 * (1 + etaW n T))
  have hδl0 : 0 < δl := etaW_delta_pos n T hn
  have hδl2 : δl ≤ 2 := etaW_delta_le n T hn
  have hδ0 : 0 < δ := lt_of_lt_of_le hδl0 hδ
  have hgen : ∀ x, tu sd x ≠ u := by
    intro x h
    have := hgood x
    rw [h, sub_self, abs_zero] at this; linarith
  have hmin : δl ≤ min δ 2 := le_min hδ hδl2
  set E := |ellP sd ⬝ᵥ sd.yp|
  have hE : 0 < E := abs_pos.2 (ellP_yp_ne_zero hskew hup hconn hwild sd)
  have hnu0 := nuLow_pos n T hn
  set φ := phiU sd u
  set su := Real.sqrt u
  set sp := Real.sqrt Mp
  set sm := Real.sqrt Mm
  have hsu : 0 < su := Real.sqrt_pos.2 hu
  have hsp : 0 < sp := Real.sqrt_pos.2 hMp
  have hsm : 0 < sm := Real.sqrt_pos.2 hMm
  have hsu2 : su ^ 2 = u := Real.sq_sqrt hu.le
  have hsp2 : sp ^ 2 = Mp := Real.sq_sqrt hMp.le
  have hsm2 : sm ^ 2 = Mm := Real.sq_sqrt hMm.le
  set h := su * δl * Real.sqrt (nuLow n T * E)
  have hS : 0 < Real.sqrt (nuLow n T * E) := Real.sqrt_pos.2 (mul_pos hnu0 hE)
  have hh : 0 < h := by positivity
  have hφe : ∀ v, h ≤ φ v := by
    intro v
    have h1 := std_height hskew hup hconn hwild sd hT hu hδ0 hgood hlev v
    rw [ev_simple, le_div_iff₀ hsu] at h1
    calc h = su * (δl * Real.sqrt (nuLow n T * E)) := by ring
      _ ≤ su * (min δ 2 * Real.sqrt (nuLow n T * E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin hS.le) hsu.le
      _ = min δ 2 * Real.sqrt (nuLow n T * E) * su := by ring
      _ ≤ φ v := h1
  -- the shift
  set s0 := su * sm / sp
  have hs0 : 0 < s0 := by positivity
  obtain ⟨N, hN1, hN2⟩ := exists_mem_Ico_zpow hs0 hρ1
  set k : ℤ := -N
  set t := sd.ρ ^ k * s0
  have hρk : 0 < sd.ρ ^ k := zpow_pos hρ0 k
  have ht1 : 1 ≤ t := by
    have : sd.ρ ^ k * sd.ρ ^ N = 1 := by
      rw [← zpow_add₀ hρ0.ne']; simp [k]
    calc (1 : ℝ) = sd.ρ ^ k * sd.ρ ^ N := this.symm
      _ ≤ t := mul_le_mul_of_nonneg_left hN1 hρk.le
  have htρ : t < sd.ρ := by
    have : sd.ρ ^ k * sd.ρ ^ (N + 1) = sd.ρ := by
      rw [← zpow_add₀ hρ0.ne']; simp [k]
    calc t < sd.ρ ^ k * sd.ρ ^ (N + 1) := mul_lt_mul_of_pos_left hN2 hρk
      _ = sd.ρ := this
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  set A := u * sd.ρ ^ (2 * k)
  have hρ2k : sd.ρ ^ (2 * k) = (sd.ρ ^ k) ^ 2 := by
    rw [mul_comm, _root_.zpow_mul]; norm_cast
  have hA : A = t ^ 2 * (Mp / Mm) := by
    simp only [A, t, s0]; rw [hρ2k]
    field_simp
    rw [← hsu2, ← hsp2, ← hsm2]; ring
  have hevg : ∀ a (m : ℤ), ev φ (coxPow (companion_isUnitri B) (m - k) *ᵥ x a) =
      sd.ρ ^ (-m - k) * (sd.ρ ^ (2 * m) * ev (ellP sd) (x a) - A * ev (ellM sd) (x a)) := by
    intro a m
    rw [ev_phiU, ev_qF_coxPow hskew hup, ev_pF_coxPow hskew hup, qF, pF, ev_neg_fun, ev_neg_fun]
    have e1 : sd.ρ ^ (m - k) = sd.ρ ^ (-m - k) * sd.ρ ^ (2 * m) := by
      rw [← zpow_add₀ hρ0.ne']; ring_nf
    have e2 : sd.ρ ^ (-(m - k)) = sd.ρ ^ (-m - k) * sd.ρ ^ (2 * k) := by
      rw [← zpow_add₀ hρ0.ne']; ring_nf
    rw [e1, e2]; simp only [A]; ring
  refine ⟨k, A, ?_, ?_, ?_, ?_⟩
  · rw [hA]; exact le_mul_of_one_le_left (div_pos hMp hMm).le (by nlinarith)
  · rw [hA]; exact mul_lt_mul_of_pos_right (by nlinarith) (div_pos hMp hMm)
  · intro a m v
    set z := coxPow (companion_isUnitri B) (m - k) *ᵥ x a
    have hcart : cartan B = companion B + (companion B)ᵀ := cartan_eq_companion_add hskew hup
    have hz : IsRealRoot (cartan B) z := by
      have := isW_coxPow (companion_isUnitri B) (m - k)
      rw [← hcart] at this
      exact this.isRealRoot (hx a)
    have hc := abs_coord_le hh hφe (realRoot_nonneg_or_nonpos _ hskew hz) v
    have hρnk : sd.ρ ^ (-k) = (sd.ρ ^ k)⁻¹ := _root_.zpow_neg _ _
    have hi : 0 < (sd.ρ ^ k)⁻¹ := inv_pos.2 hρk
    have e3 : sd.ρ ^ (-m - k) * sd.ρ ^ (2 * m) = sd.ρ ^ m * (sd.ρ ^ k)⁻¹ := by
      rw [← hρnk, ← zpow_add₀ hρ0.ne', ← zpow_add₀ hρ0.ne']; congr 1; ring
    have e4 : sd.ρ ^ (-m - k) * A = sd.ρ ^ (-m) * (u * sd.ρ ^ k) := by
      have : sd.ρ ^ (-m - k) * sd.ρ ^ (2 * k) = sd.ρ ^ (-m) * sd.ρ ^ k := by
        rw [← zpow_add₀ hρ0.ne', ← zpow_add₀ hρ0.ne']; congr 1; ring
      simp only [A]; linear_combination u * this
    have hev : ev φ z = sd.ρ ^ m * (sd.ρ ^ k)⁻¹ * ev (ellP sd) (x a) -
        sd.ρ ^ (-m) * (u * sd.ρ ^ k) * ev (ellM sd) (x a) := by
      rw [hevg a m, mul_sub, ← mul_assoc, ← mul_assoc, e3, e4]
    have hm1 : sd.ρ ^ m ≤ sd.ρ ^ m.natAbs := by
      rw [← zpow_natCast, Int.natCast_natAbs]; exact zpow_le_zpow_right₀ hρ1.le (le_abs_self m)
    have hm2 : sd.ρ ^ (-m) ≤ sd.ρ ^ m.natAbs := by
      rw [← zpow_natCast, Int.natCast_natAbs]; exact zpow_le_zpow_right₀ hρ1.le (neg_le_abs m)
    have hpm := zpow_pos hρ0 m
    have hpm' := zpow_pos hρ0 (-m)
    have hR0 : 0 ≤ sd.ρ ^ m.natAbs := pow_nonneg hρ0.le _
    set P := su * sp * sm
    have he1 : u * sd.ρ ^ k * Mm = t * P := by
      simp only [t, s0, P]; rw [← hsu2, ← hsm2]; field_simp
    have he2 : (sd.ρ ^ k)⁻¹ * Mp = P / t := by
      simp only [t, s0, P]; rw [← hsp2]; field_simp
    have hevle : |ev φ z| ≤ sd.ρ ^ m.natAbs * (P / t + t * P) := by
      rw [hev]
      have h1 : sd.ρ ^ m * (sd.ρ ^ k)⁻¹ * |ev (ellP sd) (x a)| ≤
          sd.ρ ^ m.natAbs * ((sd.ρ ^ k)⁻¹ * Mp) := by
        rw [mul_assoc]
        exact mul_le_mul hm1 (mul_le_mul_of_nonneg_left (hp a) hi.le)
          (mul_nonneg hi.le (abs_nonneg _)) hR0
      have h2 : sd.ρ ^ (-m) * (u * sd.ρ ^ k) * |ev (ellM sd) (x a)| ≤
          sd.ρ ^ m.natAbs * (u * sd.ρ ^ k * Mm) := by
        rw [mul_assoc]
        exact mul_le_mul hm2 (mul_le_mul_of_nonneg_left (hm a) (mul_pos hu hρk).le)
          (mul_nonneg (mul_pos hu hρk).le (abs_nonneg _)) hR0
      calc |sd.ρ ^ m * (sd.ρ ^ k)⁻¹ * ev (ellP sd) (x a) -
            sd.ρ ^ (-m) * (u * sd.ρ ^ k) * ev (ellM sd) (x a)|
          ≤ |sd.ρ ^ m * (sd.ρ ^ k)⁻¹ * ev (ellP sd) (x a)| +
            |sd.ρ ^ (-m) * (u * sd.ρ ^ k) * ev (ellM sd) (x a)| := abs_sub _ _
        _ = sd.ρ ^ m * (sd.ρ ^ k)⁻¹ * |ev (ellP sd) (x a)| +
            sd.ρ ^ (-m) * (u * sd.ρ ^ k) * |ev (ellM sd) (x a)| := by
            rw [abs_mul (sd.ρ ^ m * (sd.ρ ^ k)⁻¹), abs_mul (sd.ρ ^ (-m) * (u * sd.ρ ^ k)),
              abs_of_pos (mul_pos hpm hi), abs_of_pos (mul_pos hpm' (mul_pos hu hρk))]
        _ ≤ sd.ρ ^ m.natAbs * ((sd.ρ ^ k)⁻¹ * Mp) + sd.ρ ^ m.natAbs * (u * sd.ρ ^ k * Mm) :=
            add_le_add h1 h2
        _ = sd.ρ ^ m.natAbs * (P / t + t * P) := by rw [he1, he2]; ring
    have htt : t + 1 / t ≤ sd.ρ + 1 := by
      have : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht1
      linarith
    have hP0 : 0 ≤ P := by positivity
    have hmid : sd.ρ ^ m.natAbs * (P / t + t * P) ≤ sd.ρ ^ m.natAbs * ((sd.ρ + 1) * P) := by
      refine mul_le_mul_of_nonneg_left ?_ hR0
      calc P / t + t * P = (t + 1 / t) * P := by field_simp; ring
        _ ≤ (sd.ρ + 1) * P := mul_le_mul_of_nonneg_right htt hP0
    have hP : (sd.ρ + 1) * P / h = (sd.ρ + 1) / δl * (sp * sm / Real.sqrt (nuLow n T * E)) := by
      simp only [P, h]; field_simp
    have hsq : sp * sm / Real.sqrt (nuLow n T * E) ≤ Real.sqrt (K / nuLow n T) := by
      rw [← Real.sqrt_mul hMp.le, ← Real.sqrt_div' _ (mul_pos hnu0 hE).le]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ (mul_pos hnu0 hE) hnu0]
      have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hE).1 hK) hnu0.le
      linarith
    calc (|z v| : ℝ) ≤ |ev φ z| / h := hc
      _ ≤ sd.ρ ^ m.natAbs * ((sd.ρ + 1) * P) / h :=
          div_le_div_of_nonneg_right (hevle.trans hmid) hh.le
      _ = sd.ρ ^ m.natAbs * ((sd.ρ + 1) * P / h) := by ring
      _ = sd.ρ ^ m.natAbs * ((sd.ρ + 1) / δl * (sp * sm / Real.sqrt (nuLow n T * E))) := by rw [hP]
      _ ≤ sd.ρ ^ m.natAbs * ((sd.ρ + 1) / δl * Real.sqrt (K / nuLow n T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) hR0
  · intro a m
    set r := coxPow (companion_isUnitri B) (m - k) *ᵥ x a
    have hcart : cartan B = companion B + (companion B)ᵀ := cartan_eq_companion_add hskew hup
    have hr : IsRealRoot (cartan B) r := by
      have := isW_coxPow (companion_isUnitri B) (m - k)
      rw [← hcart] at this
      exact this.isRealRoot (hx a)
    rw [← (std_sign hskew hup hconn hwild sd hgen hlev hr).2.1]
    rw [hevg a m]
    exact mul_pos_iff_of_pos_left (zpow_pos hρ0 _)

end QuiverMutation
