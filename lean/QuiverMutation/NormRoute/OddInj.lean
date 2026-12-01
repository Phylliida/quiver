import QuiverMutation.Tang.InstanceSC2E

/-!
# Injectivity of a signed pairing matrix for odd `m`, for all normals (norm route, N3)

`Tang/InstanceSC2E.lean` needs a skew `E` with `|E| = |EmatQ v|` that is injective. For odd `m` this cannot come
from a mod-2 argument alone: modulo 2, `E/2` is `Ā ⊗ I₂ + K ⊗ J₂` with `Ā = J_m − I_m`, so it has corank exactly 2
whatever the signs. We show that one explicit sign pattern makes the next 2-adic digit nondegenerate, **for every
`v`** satisfying `FrameHyp`, so no certificate (and no knowledge of the long normals) is needed.

* **`inj_of_corank2`**: a skew integer matrix `E` whose reduction mod 2 has kernel `⟨𝟙, k⟩`, with `𝟙` and `k` in the
  mod-2 kernel and `𝟙ᵀ E k ≡ 2 (mod 4)`, is injective (2-adic descent);
* `σtri`: the sign `(−1)^b` (`b` the Boolean of the smaller block index) on the three blocks of the triangle
  `{0, 1, 2}`, `+1` elsewhere;
* **`EmatS_tri_inj`**: for odd `m ≥ 3` and `A₀₁, A₀₂, A₁₂ > 0`, `EmatS v σtri` is injective;
  `admE_tri`: it is admissible.

The parity bookkeeping: modulo 2, `E/2` at `(i, b), (j, c)` (`i ≠ j`) is `[b = c] + K_ij`, `K_ij = κ_ij + [A_ij > 0]`;
the kernel is spanned by `𝟙` and `k(i, b) = d_i + b` (`d_i = Σ_j K_ij`); the pairing `𝟙ᵀ E k / 2` is twice the sum of
`K` over the triangle, which is odd because `κ₀₁ + κ₀₂ + κ₁₂ = m + 5` is even and the three `A`'s are positive.
-/

namespace NormRoute

open Tang QuiverMutation Matrix

/-! ### The 2-adic corank-2 criterion -/

section Corank2

variable {ι : Type*} [Fintype ι]

theorem quad_skew_zero {E : ι → ι → ℤ} (hskew : ∀ s t, E t s = -E s t) (f : ι → ℤ) :
    ∑ s, ∑ t, f s * E s t * f t = 0 := by
  have h : ∑ s, ∑ t, f s * E s t * f t = -∑ s, ∑ t, f s * E s t * f t := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hskew]; ring
  linarith

/-- `Σ_s Σ_t E s t z t = Σ_t (Σ_s E s t) z t`. -/
theorem sum_sum_col (E : ι → ι → ℤ) (g z : ι → ℤ) :
    ∑ s, ∑ t, g s * E s t * z t = ∑ t, (∑ s, g s * E s t) * z t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul]

theorem even_of_corank2 (E : ι → ι → ℤ) (k : ι → ℤ) (F : ℤ)
    (hskew : ∀ s t, E t s = -E s t) (ha : ∀ s, 2 ∣ ∑ t, E s t) (hb : ∀ s, 2 ∣ ∑ t, E s t * k t)
    (hc : ∀ z : ι → ℤ, (∀ s, 2 ∣ ∑ t, E s t * z t) → ∃ Z P : ℤ, ∀ t, 2 ∣ z t - Z - P * k t)
    (hd : ∑ s, ∑ t, E s t * k t = 2 * F) (hF : ¬ 2 ∣ F) (z : ι → ℤ) (hz : ∀ s, ∑ t, E s t * z t = 0) :
    ∀ t, 2 ∣ z t := by
  obtain ⟨Z, P, hZP⟩ := hc z (fun s => by rw [hz s]; exact dvd_zero 2)
  choose w hw using hZP
  have hzt : ∀ t, z t = Z + P * k t + 2 * w t := fun t => by linarith [hw t]
  -- the column sums of `E` and of `k ∘ E` are even
  have hcol : ∀ t, 2 ∣ ∑ s, 1 * E s t := fun t => by
    have : ∑ s, 1 * E s t = -∑ s, E t s := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [hskew]; ring
    rw [this]; exact (ha t).neg_right
  have hcolk : ∀ t, 2 ∣ ∑ s, k s * E s t := fun t => by
    have : ∑ s, k s * E s t = -∑ s, E t s * k s := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [hskew]; ring
    rw [this]; exact (hb t).neg_right
  have hE0 : ∑ s, ∑ t, 1 * E s t * 1 = 0 := quad_skew_zero hskew _
  have hkk : ∑ s, ∑ t, k s * E s t * k t = 0 := quad_skew_zero hskew k
  have hkE : ∑ s, ∑ t, k s * E s t * 1 = -(2 * F) := by
    rw [← hd, sum_sum_col, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_one, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [hskew]; ring
  have hs1 : 2 ∣ ∑ t, (∑ s, 1 * E s t) * w t := Finset.dvd_sum fun t _ => (hcol t).mul_right _
  have hs2 : 2 ∣ ∑ t, (∑ s, k s * E s t) * w t := Finset.dvd_sum fun t _ => (hcolk t).mul_right _
  -- identity 1: `𝟙ᵀ E z = 0`
  have e1 : ∑ s, ∑ t, 1 * E s t * z t =
      Z * ∑ s, ∑ t, 1 * E s t * 1 + P * ∑ s, ∑ t, E s t * k t + 2 * ∑ s, ∑ t, 1 * E s t * w t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hzt]; ring
  have h1 : ∑ s, ∑ t, 1 * E s t * z t = 0 :=
    Finset.sum_eq_zero fun s _ => by simp only [one_mul]; exact hz s
  rw [hE0, hd, h1, sum_sum_col] at e1
  obtain ⟨M1, hM1⟩ := hs1
  rw [hM1] at e1
  have hPF : 2 ∣ P * F := ⟨-M1, by
    have : 2 * (P * F) = 2 * (2 * -M1) := by linarith
    exact mul_left_cancel₀ two_ne_zero this⟩
  have hP : 2 ∣ P := (Int.prime_two.dvd_mul.1 hPF).resolve_right hF
  -- identity 2: `kᵀ E z = 0`
  have e2 : ∑ s, ∑ t, k s * E s t * z t =
      Z * ∑ s, ∑ t, k s * E s t * 1 + P * ∑ s, ∑ t, k s * E s t * k t + 2 * ∑ s, ∑ t, k s * E s t * w t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hzt]; ring
  have h2 : ∑ s, ∑ t, k s * E s t * z t = 0 :=
    Finset.sum_eq_zero fun s _ => by
      simp only [mul_assoc, ← Finset.mul_sum]; rw [hz s, mul_zero]
  rw [hkE, hkk, h2, sum_sum_col] at e2
  obtain ⟨M2, hM2⟩ := hs2
  rw [hM2] at e2
  have hZF : 2 ∣ Z * F := ⟨M2, by
    have : 2 * (Z * F) = 2 * (2 * M2) := by linarith
    exact mul_left_cancel₀ two_ne_zero this⟩
  have hZ : 2 ∣ Z := (Int.prime_two.dvd_mul.1 hZF).resolve_right hF
  intro t
  rw [hzt t]
  exact dvd_add (dvd_add hZ (hP.mul_right _)) (dvd_mul_right 2 _)

theorem inj_of_corank2 (E : ι → ι → ℤ) (k : ι → ℤ) (F : ℤ)
    (hskew : ∀ s t, E t s = -E s t) (ha : ∀ s, 2 ∣ ∑ t, E s t) (hb : ∀ s, 2 ∣ ∑ t, E s t * k t)
    (hc : ∀ z : ι → ℤ, (∀ s, 2 ∣ ∑ t, E s t * z t) → ∃ Z P : ℤ, ∀ t, 2 ∣ z t - Z - P * k t)
    (hd : ∑ s, ∑ t, E s t * k t = 2 * F) (hF : ¬ 2 ∣ F) (z : ι → ℤ) (hz : ∀ s, ∑ t, E s t * z t = 0) :
    z = 0 := by
  have hpow : ∀ n : ℕ, ∀ z : ι → ℤ, (∀ s, ∑ t, E s t * z t = 0) → ∀ t, (2 : ℤ) ^ n ∣ z t := by
    intro n
    induction n with
    | zero => intro z _ t; exact one_dvd _
    | succ n ih =>
      intro z hz t
      choose w hw using even_of_corank2 E k F hskew ha hb hc hd hF z hz
      have hw0 : ∀ s, ∑ t, E s t * w t = 0 := fun s => by
        have := hz s
        simp only [hw, mul_left_comm _ (2 : ℤ), ← Finset.mul_sum] at this
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      rw [hw t, pow_succ']
      exact mul_dvd_mul_left 2 (ih w hw0 t)
  funext t
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hpow (z t).natAbs z hz t) ?_
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

end Corank2

/-! ### The triangle sign pattern -/

section Tri

variable {m : ℕ}

/-- `(−1)^b` (`b` the Boolean of the smaller block index) on the blocks of the triangle `{0, 1, 2}`, else `+1`. -/
def σtri (s t : Fin m × Bool) : ℤ :=
  if s.1 ≠ t.1 ∧ s.1.val < 3 ∧ t.1.val < 3 then (if (if s.1 < t.1 then s.2 else t.2) then -1 else 1) else 1

theorem σtri_symm (s t : Fin m × Bool) : σtri t s = σtri s t := by
  unfold σtri
  by_cases h : s.1 ≠ t.1 ∧ s.1.val < 3 ∧ t.1.val < 3
  · have h' : t.1 ≠ s.1 ∧ t.1.val < 3 ∧ s.1.val < 3 := ⟨Ne.symm h.1, h.2.2, h.2.1⟩
    rw [if_pos h, if_pos h']
    rcases lt_or_gt_of_ne h.1 with hl | hl
    · rw [if_neg (not_lt_of_gt hl), if_pos hl]
    · rw [if_pos hl, if_neg (not_lt_of_gt hl)]
  · have h' : ¬ (t.1 ≠ s.1 ∧ t.1.val < 3 ∧ s.1.val < 3) := fun h' => h ⟨Ne.symm h'.1, h'.2.2, h'.2.1⟩
    rw [if_neg h, if_neg h']

theorem σtri_pm (s t : Fin m × Bool) : σtri s t = 1 ∨ σtri s t = -1 := by
  unfold σtri; split_ifs <;> simp

theorem σtri_cast (s t : Fin m × Bool) : ((σtri s t : ℤ) : ZMod 2) = 1 := by
  rcases σtri_pm s t with h | h <;> rw [h] <;> decide

theorem σtri_flip {i j : Fin m} (hij : i ≠ j) (b c : Bool) :
    σtri (i, !b) (j, !c) = (if i.val < 3 ∧ j.val < 3 then -1 else 1) * σtri (i, b) (j, c) := by
  unfold σtri
  simp only [ne_eq, hij, not_false_eq_true, true_and]
  split_ifs <;> cases b <;> cases c <;> simp_all

variable (v : Fin m → V4 → ℤ)

/-- `E / 2` for `E = EmatS v σtri`. -/
def E2 (s t : Fin m × Bool) : ℤ := σtri s t * (EmatQ v s t / 2)

/-- The mod-2 block type `K_ij = κ_ij + [A_ij > 0]`. -/
def Kb (i j : Fin m) : ZMod 2 := (κq i j : ZMod 2) + if 0 < Amat v i j then 1 else 0

/-- `d_i = Σ_{j ≠ i} K_ij`. -/
def db (i : Fin m) : ZMod 2 := ∑ j, if i = j then 0 else Kb v i j

/-- The second mod-2 kernel vector `k(i, b) = d_i + b`. -/
def kb (t : Fin m × Bool) : ZMod 2 := if t.2 then 1 + db v t.1 else db v t.1

/-- Its `{0, 1}` lift. -/
def ki (t : Fin m × Bool) : ℤ := ((kb v t).val : ℤ)

theorem Kb_symm (i j : Fin m) : Kb v i j = Kb v j i := by
  simp only [Kb, κq_comm i j, Amat_comm i j]

theorem ki_cast (t : Fin m × Bool) : ((ki v t : ℤ) : ZMod 2) = kb v t := by
  simp [ki]

theorem ki_add (i : Fin m) : ki v (i, false) + ki v (i, true) = 1 := by
  simp only [ki, kb]
  generalize db v i = x
  revert x; decide

theorem ki_not (i : Fin m) (b : Bool) : 1 - ki v (i, b) = ki v (i, !b) := by
  have := ki_add v i
  cases b <;> simp <;> linarith

variable {v}

theorem EmatQ_half_mod (hv : FrameHyp m v) {i j : Fin m} (hij : i ≠ j) (b c : Bool) :
    2 ∣ EmatQ v (i, b) (j, c) / 2 -
      ((if b = c then 1 else 0) + κq i j + (if 0 < Amat v i j then 1 else 0)) := by
  have hA : Amat v i j % 4 = 2 := hv.mod4 i j
  have hA0 : Amat v i j ≠ 0 := by omega
  have hD : DmatQ v (i, b) (j, c) = if b = c then -Lq v i j + Amat v i j / 2 else -Lq v i j - Amat v i j / 2 := by
    simp [DmatQ, hij]
  have hE : EmatQ v (i, b) (j, c) = if i < j then -DmatQ v (i, b) (j, c) else DmatQ v (i, b) (j, c) := by
    rcases lt_or_gt_of_ne hij with h | h
    · simp [EmatQ, h]
    · simp [EmatQ, h, not_lt_of_gt h]
  rw [hE, hD]
  simp only [Lq]
  rcases lt_or_gt_of_ne hA0 with hn | hp
  · rw [abs_of_neg hn]; split_ifs <;> omega
  · rw [abs_of_pos hp]; split_ifs <;> omega

theorem E2_blk (i : Fin m) (b c : Bool) : E2 v (i, b) (i, c) = 0 := by
  simp [E2, EmatQ_blk]

theorem E2_cast (hv : FrameHyp m v) (i j : Fin m) (b c : Bool) :
    ((E2 v (i, b) (j, c) : ℤ) : ZMod 2) = if i = j then 0 else (if b = c then 1 else 0) + Kb v i j := by
  by_cases hij : i = j
  · subst hij; simp [E2_blk]
  · rw [if_neg hij, E2, Int.cast_mul, σtri_cast, one_mul]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (EmatQ_half_mod hv hij b c)
    rw [Int.cast_sub, sub_eq_zero] at h
    rw [h, Kb]
    push_cast
    split_ifs <;> simp [add_assoc]

theorem E2_skew (hv : FrameHyp m v) (s t : Fin m × Bool) : E2 v t s = -E2 v s t := by
  have h1 := (ehyp_EmatQ v hv).skew s t
  have h2 : (2 : ℤ) ∣ EmatQ v s t := even_iff_two_dvd.1 ((ehyp_EmatQ v hv).even s t)
  rw [E2, E2, h1, Int.neg_ediv_of_dvd h2, σtri_symm]
  ring

theorem EmatS_eq (hv : FrameHyp m v) (s t : Fin m × Bool) : EmatS v σtri s t = 2 * E2 v s t := by
  have h2 : (2 : ℤ) ∣ EmatQ v s t := even_iff_two_dvd.1 ((ehyp_EmatQ v hv).even s t)
  show σtri s t * EmatQ v s t = 2 * (σtri s t * (EmatQ v s t / 2))
  conv_lhs => rw [← Int.mul_ediv_cancel' h2]
  ring

theorem E2_flip {i j : Fin m} (hij : i ≠ j) (b c : Bool) :
    E2 v (i, !b) (j, !c) = (if i.val < 3 ∧ j.val < 3 then -1 else 1) * E2 v (i, b) (j, c) := by
  have hQ : EmatQ v (i, !b) (j, !c) = EmatQ v (i, b) (j, c) := by
    cases b <;> cases c <;> simp [EmatQ, DmatQ]
  rw [E2, E2, hQ, σtri_flip hij]
  ring

/-! ### Mod-2 linear algebra -/

theorem sum_ite_ne {M : Type*} [AddCommGroup M] (g : Fin m → M) (i : Fin m) :
    ∑ j, (if i = j then 0 else g j) = ∑ j, g j - g i := by
  have : ∀ j, (if i = j then 0 else g j) = g j - (if i = j then g j else 0) := fun j => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp

theorem sum_offdiag_symm (g : Fin m → Fin m → ZMod 2) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, (if i = j then 0 else g i j) = 0 := by
  have h1 : ∀ i j, (if i = j then 0 else g i j) = (if i < j then g i j else 0) + (if j < i then g i j else 0) :=
    fun i j => by
      rcases lt_trichotomy i j with h | h | h
      · simp [h, ne_of_lt h, not_lt_of_gt h]
      · simp [h]
      · simp [h, ne_of_gt h, not_lt_of_gt h]
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hg]
  rw [h2, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

theorem natCast_odd (hm : Odd m) : (m : ZMod 2) = 1 := by
  obtain ⟨t, rfl⟩ := hm
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

theorem row2 (hv : FrameHyp m v) (f : Fin m × Bool → ZMod 2) (i : Fin m) (b : Bool) :
    ∑ t, ((E2 v (i, b) t : ℤ) : ZMod 2) * f t =
      ∑ j, (if i = j then 0 else f (j, b) + Kb v i j * (f (j, false) + f (j, true))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, E2_cast hv, E2_cast hv]
  by_cases hij : i = j
  · simp [hij]
  · cases b <;> simp [hij] <;> ring

theorem sum_db (hv : FrameHyp m v) : ∑ i, db v i = 0 :=
  sum_offdiag_symm _ (Kb_symm v)

theorem two_dvd_of_cast {x : ℤ} (h : (x : ZMod 2) = 0) : 2 ∣ x := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 h
  simpa using this

theorem rowsum_two (hv : FrameHyp m v) (hm : Odd m) (s : Fin m × Bool) : 2 ∣ ∑ t, E2 v s t := by
  refine two_dvd_of_cast ?_
  obtain ⟨i, b⟩ := s
  have h := row2 hv (fun _ => 1) i b
  simp only [mul_one] at h
  push_cast
  rw [h]
  have e : ∀ j, (if i = j then 0 else (1 : ZMod 2) + Kb v i j * (1 + 1)) = if i = j then 0 else 1 := fun j => by
    rw [show (1 + 1 : ZMod 2) = 0 from rfl, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun j _ => e j, sum_ite_ne]
  simp [natCast_odd hm]

theorem rowk_two (hv : FrameHyp m v) (hm : Odd m) (s : Fin m × Bool) : 2 ∣ ∑ t, E2 v s t * ki v t := by
  refine two_dvd_of_cast ?_
  obtain ⟨i, b⟩ := s
  push_cast
  simp only [ki_cast]
  rw [row2 hv]
  have e : ∀ j, (if i = j then 0 else kb v (j, b) + Kb v i j * (kb v (j, false) + kb v (j, true))) =
      if i = j then 0 else kb v (j, b) + Kb v i j := fun j => by
    have : kb v (j, false) + kb v (j, true) = 1 := by
      simp only [kb]; generalize db v j = x; revert x; decide
    rw [this, mul_one]
  rw [Finset.sum_congr rfl fun j _ => e j, sum_ite_ne, Finset.sum_add_distrib]
  have hd : db v i = ∑ j, Kb v i j - Kb v i i := sum_ite_ne _ _
  have hs := sum_db hv
  cases b
  · simp only [kb, Bool.false_eq_true, if_false]
    rw [hd] at *
    linear_combination hs
  · simp only [kb, if_true]
    rw [Finset.sum_add_distrib] 
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, natCast_odd hm]
    linear_combination hs - hd

/-- **The mod-2 kernel is `⟨𝟙, k⟩`.** -/
theorem ker2 (hv : FrameHyp m v) (i0 : Fin m) (z : Fin m × Bool → ℤ) (hz : ∀ s, 2 ∣ ∑ t, E2 v s t * z t) :
    ∃ Z P : ℤ, ∀ t, 2 ∣ z t - Z - P * ki v t := by
  set f : Fin m × Bool → ZMod 2 := fun t => (z t : ZMod 2) with hf
  have two : (2 : ZMod 2) = 0 := rfl
  have hrow : ∀ i b, ∑ j, (if i = j then 0 else f (j, b) + Kb v i j * (f (j, false) + f (j, true))) = 0 := by
    intro i b
    rw [← row2 hv f i b]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ t, E2 v (i, b) t * z t) 2).2 (by simpa using hz (i, b))
    push_cast at h
    exact h
  set p : Fin m → ZMod 2 := fun j => f (j, false) + f (j, true) with hpdef
  set P := ∑ j, p j with hPdef
  have hp : ∀ i, p i = P := by
    intro i
    have h := congrArg₂ (· + ·) (hrow i false) (hrow i true)
    simp only [← Finset.sum_add_distrib, add_zero] at h
    have e : ∀ j, ((if i = j then 0 else f (j, false) + Kb v i j * p j) +
        (if i = j then 0 else f (j, true) + Kb v i j * p j)) = if i = j then 0 else p j := fun j => by
      split_ifs
      · simp
      · simp only [hpdef]; linear_combination (Kb v i j * (f (j, false) + f (j, true))) * two
    rw [Finset.sum_congr rfl fun j _ => e j, sum_ite_ne] at h
    linear_combination -h
  have hz' : ∀ i b, f (i, b) = (∑ j, f (j, b)) + P * db v i := by
    intro i b
    have h := hrow i b
    have e : ∀ j, (if i = j then 0 else f (j, b) + Kb v i j * (f (j, false) + f (j, true))) =
        (if i = j then 0 else f (j, b)) + P * (if i = j then 0 else Kb v i j) := fun j => by
      split_ifs
      · simp
      · have := hp j
        simp only [hpdef] at this
        rw [this]; ring
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ite_ne] at h
    rw [db]
    linear_combination -h
  set Z0 := ∑ j, f (j, false) with hZ0
  have hZ1 : ∑ j, f (j, true) = Z0 + P := by
    have e := hp i0
    have ha := hz' i0 false
    have hb := hz' i0 true
    simp only [hpdef] at e
    linear_combination e - ha - hb - (Z0 + P * db v i0) * two
  refine ⟨(Z0.val : ℤ), (P.val : ℤ), fun t => two_dvd_of_cast ?_⟩
  obtain ⟨j, c⟩ := t
  push_cast
  simp only [ki_cast, ZMod.natCast_val, ZMod.cast_id', id]
  have hfj : (z (j, c) : ZMod 2) = f (j, c) := rfl
  rw [hfj, hz' j c]
  cases c
  · simp only [kb, Bool.false_eq_true, if_false]; ring
  · simp only [kb, if_true]; rw [hZ1]; ring

/-! ### The pairing `𝟙ᵀ E k / 2` -/

/-- The `(i, j)` block of `Σ_{s ∉ S, t ∈ S}`. -/
def Qp (v : Fin m → V4 → ℤ) (i j : Fin m) : ℤ := ∑ b, ∑ c, E2 v (i, b) (j, c) * ki v (i, !b) * ki v (j, c)

theorem q_eq (hv : FrameHyp m v) : ∑ s, ∑ t, E2 v s t * ki v t = ∑ i, ∑ j, Qp v i j := by
  have h0 := quad_skew_zero (E2_skew hv) (ki v)
  have h1 : ∑ s, ∑ t, E2 v s t * ki v t = ∑ s, ∑ t, E2 v s t * (1 - ki v s) * ki v t := by
    have : ∑ s, ∑ t, E2 v s t * (1 - ki v s) * ki v t =
        ∑ s, ∑ t, E2 v s t * ki v t - ∑ s, ∑ t, ki v s * E2 v s t * ki v t := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [this, h0, sub_zero]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Qp
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [ki_not]

theorem Qp_diag (i : Fin m) : Qp v i i = 0 := by
  simp [Qp, E2_blk]

theorem Qp_swap (hv : FrameHyp m v) {i j : Fin m} (hij : i ≠ j) :
    Qp v j i = -(if i.val < 3 ∧ j.val < 3 then -1 else 1) * Qp v i j := by
  have ftt := E2_flip (v := v) hij true true
  have fff := E2_flip (v := v) hij false false
  have ftf := E2_flip (v := v) hij true false
  have fft := E2_flip (v := v) hij false true
  simp only [Bool.not_true, Bool.not_false] at ftt fff ftf fft
  simp only [Qp, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  rw [E2_skew hv (i, true) (j, true), E2_skew hv (i, false) (j, true), E2_skew hv (i, true) (j, false),
    E2_skew hv (i, false) (j, false)]
  linear_combination (-(ki v (i, false) * ki v (j, true))) * ftt + (-(ki v (i, false) * ki v (j, false))) * ftf +
    (-(ki v (i, true) * ki v (j, true))) * fft + (-(ki v (i, true) * ki v (j, false))) * fff

theorem Qp_pair (hv : FrameHyp m v) (i j : Fin m) :
    Qp v i j + Qp v j i = if i ≠ j ∧ i.val < 3 ∧ j.val < 3 then 2 * Qp v i j else 0 := by
  by_cases hij : i = j
  · subst hij; simp [Qp_diag]
  · rw [Qp_swap hv hij]
    by_cases h : i.val < 3 ∧ j.val < 3
    · rw [if_pos h, if_pos ⟨hij, h⟩]; ring
    · rw [if_neg h, if_neg (fun h' => h h'.2)]; ring

theorem q_tri (hv : FrameHyp m v) :
    ∑ i, ∑ j, Qp v i j = ∑ i, ∑ j, (if i ≠ j ∧ i.val < 3 ∧ j.val < 3 then Qp v i j else 0) := by
  have hS : ∑ i, ∑ j, Qp v j i = ∑ i, ∑ j, Qp v i j := Finset.sum_comm
  have h : 2 * ∑ i, ∑ j, Qp v i j = 2 * ∑ i, ∑ j, (if i ≠ j ∧ i.val < 3 ∧ j.val < 3 then Qp v i j else 0) := by
    calc 2 * ∑ i, ∑ j, Qp v i j = ∑ i, ∑ j, Qp v i j + ∑ i, ∑ j, Qp v j i := by rw [hS]; ring
      _ = ∑ i, ∑ j, (Qp v i j + Qp v j i) := by simp only [Finset.sum_add_distrib]
      _ = ∑ i, ∑ j, (if i ≠ j ∧ i.val < 3 ∧ j.val < 3 then 2 * Qp v i j else 0) := by simp only [Qp_pair hv]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
  exact mul_left_cancel₀ two_ne_zero h

theorem sum_fin3 (h3 : 3 ≤ m) (g : Fin m → ℤ) (hg : ∀ i : Fin m, 3 ≤ i.val → g i = 0) :
    ∑ i, g i = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ := by
  rw [← Finset.sum_subset (Finset.subset_univ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩})]
  · rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_pair (by simp [Fin.ext_iff])]
    ring
  · intro i _ hi
    apply hg
    by_contra h
    apply hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

theorem q_val (hv : FrameHyp m v) (h3 : 3 ≤ m) :
    ∑ i, ∑ j, Qp v i j = 2 * (Qp v ⟨0, by omega⟩ ⟨1, by omega⟩ + Qp v ⟨0, by omega⟩ ⟨2, by omega⟩ +
      Qp v ⟨1, by omega⟩ ⟨2, by omega⟩) := by
  rw [q_tri hv, sum_fin3 h3]
  · rw [sum_fin3 h3, sum_fin3 h3, sum_fin3 h3]
    · have e10 := Qp_swap hv (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
      have e20 := Qp_swap hv (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
      have e21 := Qp_swap hv (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
      simp only [Fin.ext_iff, ne_eq] at e10 e20 e21 ⊢
      norm_num at e10 e20 e21 ⊢
      rw [e10, e20, e21]
      ring
    all_goals intro j hj; rw [if_neg (by omega)]
  · intro i hi
    exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem Qp_cast (hv : FrameHyp m v) {i j : Fin m} (hij : i ≠ j) :
    ((Qp v i j : ℤ) : ZMod 2) = db v i + db v j + Kb v i j := by
  simp only [Qp, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  push_cast
  simp only [ki_cast, E2_cast hv, if_neg hij, kb, Bool.true_eq_false, Bool.false_eq_true, if_true, if_false]
  generalize db v i = x
  generalize db v j = y
  generalize Kb v i j = K
  revert x y K
  decide

theorem F_cast (hv : FrameHyp m v) (hm : Odd m) (h3 : 3 ≤ m)
    (h01 : 0 < Amat v ⟨0, by omega⟩ ⟨1, by omega⟩) (h02 : 0 < Amat v ⟨0, by omega⟩ ⟨2, by omega⟩)
    (h12 : 0 < Amat v ⟨1, by omega⟩ ⟨2, by omega⟩) :
    ((Qp v ⟨0, by omega⟩ ⟨1, by omega⟩ + Qp v ⟨0, by omega⟩ ⟨2, by omega⟩ + Qp v ⟨1, by omega⟩ ⟨2, by omega⟩ :
      ℤ) : ZMod 2) = 1 := by
  push_cast
  rw [Qp_cast hv (by simp [Fin.ext_iff]), Qp_cast hv (by simp [Fin.ext_iff]), Qp_cast hv (by simp [Fin.ext_iff])]
  simp only [Kb, if_pos h01, if_pos h02, if_pos h12, κq, κn]
  push_cast
  simp only [Nat.cast_ofNat, natCast_odd hm]
  norm_num
  generalize db v ⟨0, by omega⟩ = x
  generalize db v ⟨1, by omega⟩ = y
  generalize db v ⟨2, by omega⟩ = w
  revert x y w
  decide

/-- **`EmatS v σtri` is injective** for odd `m ≥ 3` when `A₀₁, A₀₂, A₁₂ > 0`. -/
theorem EmatS_tri_inj (hv : FrameHyp m v) (hm : Odd m) (h3 : 3 ≤ m)
    (h01 : 0 < Amat v ⟨0, by omega⟩ ⟨1, by omega⟩) (h02 : 0 < Amat v ⟨0, by omega⟩ ⟨2, by omega⟩)
    (h12 : 0 < Amat v ⟨1, by omega⟩ ⟨2, by omega⟩) :
    ∀ z, EmatS v σtri *ᵥ z = 0 → z = 0 := by
  intro z hz
  have hrow : ∀ s, ∑ t, E2 v s t * z t = 0 := fun s => by
    have h := congrFun hz s
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, EmatS_eq hv, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  refine inj_of_corank2 (E2 v) (ki v) _ (E2_skew hv) (rowsum_two hv hm) (rowk_two hv hm)
    (ker2 hv ⟨0, by omega⟩) ((q_eq hv).trans (q_val hv h3)) ?_ z hrow
  intro h
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (by simpa using h)
  rw [F_cast hv hm h3 h01 h02 h12] at h'
  exact absurd h' (by decide)

/-- `EmatS v σtri` is admissible. -/
theorem admE_tri (hv : FrameHyp m v) : AdmE v (EmatS v σtri) :=
  admE_EmatS hv σtri_symm σtri_pm

end Tri

end NormRoute
