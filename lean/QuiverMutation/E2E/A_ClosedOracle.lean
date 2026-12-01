import QuiverMutation.E2E.A_CacheCost

/-!
# E2E (A6): the cheap cached oracle — one evaluation per run, `O(n)` products per query

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A6). The cached oracle of (A5) answers a hit `G` by evaluating `G` at the
cached point `a₀` (`(ℓ+1)²` products of `ℓ·bitsB ≈ Z¹¹`-bit numbers, `≈ Z²⁶`). But the query polynomials are linear in
the query vector: `G_v(a) = Σ_b v_b · G_{e_b}(a)` (`eval_Gv_lin`), and the quadratic ones are products of linear ones
(`eval_Gquad_q`). So per run the `n` values `G_{e_b}(a₁)` are computed once and **rounded** to `P` fractional bits
(`bvec`, `rnd`), and every query is answered from them:

* linear: `ỹ = Σ_b v_b c̃_b` (`yL`), quadratic: `ỹ_x ỹ_y − 2 ỹ_a ỹ_b`, then the decision of `signOf` with the dead zone
  (`signY`, the value-parametric form of `A_Cache.signAt`);
* exactness (`signY_spec`): if `a₁` is one bisection step finer than `signOf` needs (`|a₁ − t| ≤ (hi − lo)/2^{k+1}`, so
  the evaluation error at `a₁` is `< L/8`) and the rounding error is `≤ L/8`, the decision is the sign of `G(t)`.
  The rounding error is `≤ n V₀ 2^{−P}` for linear queries on `Small V₀` (`yL_err`) and `≤ 3ε(2X₀ + 1)` for quadratic
  ones (`|G_v(a)| ≤ ‖G_v‖₁ S^ℓ ≤ X₀ = λ₀ S^{ℓ₀}`, `abs_eval_le`); both are `≤ L/8` when
  `24 n V₀ (2X₀ + 1) X₀^m ≤ 2^P`.

The oracle `apxRaw` (counterpart of `Exact.rawOracle`, hit = `Small V₀` vectors with cache-hit polynomials, charge `cq`
per hit, fallback `signOf`) and `rawOA` (counterpart of `DecideW.rawO`, sign `sg`). **`apxRaw_lin_val`,
`apxRaw_quad_val`, `rawOA_lin_val`, `rawOA_quad_val`**: equal answers to the exact oracle on every query, under the
hypotheses of `Exact.mkOracle`, for the point `rootA` (bisection depth `precKB + 1`). At a seed: `rawOA_seed_val`,
`oracle_data_apx`.
-/

namespace QuiverMutation.E2E.A

open Matrix Polynomial Exact DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Rounding -/

/-- Rounding down to `P` fractional bits. -/
def rnd (P : ℕ) (x : ℚ) : ℚ := (⌊x * 2 ^ P⌋ : ℚ) / 2 ^ P

lemma rnd_err (P : ℕ) (x : ℚ) : |rnd P x - x| ≤ 1 / 2 ^ P := by
  unfold rnd
  have h2 : (0 : ℚ) < 2 ^ P := by positivity
  have h1 := Int.floor_le (x * 2 ^ P)
  have h3 := Int.lt_floor_add_one (x * 2 ^ P)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ h2]
    have : (1 / 2 ^ P : ℚ) * 2 ^ P = 1 := by field_simp
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h2]
    have : (1 / 2 ^ P : ℚ) * 2 ^ P = 1 := by field_simp
    nlinarith

/-! ### The decision on a given value -/

/-- **The decision of `signOf` on a value `y`** (`A_Cache.signAt` with `y` in place of `G(a)`). -/
def signY (S : ℚ) (m : ℕ) (y : ℚ) (G : List ℤ) : SignType :=
  if G.all (· == 0) then 0
  else
    let L : ℚ := 1 / ((lnorm G : ℚ) * S ^ G.length) ^ m
    if |y| < L / 2 then 0 else if 0 < y then 1 else -1

lemma signAt_eq_signY (S : ℚ) (m : ℕ) (a : ℚ) (G : List ℤ) : signAt S m a G = signY S m (LP.eval a G) G := rfl

/-- **`signY` is exact** on every value `y` within `1/(8 X₀^m)` of `G(a)`, where `a` is one bisection step finer than
`signOf` needs and `X₀` bounds `‖G‖₁ S^{len G}`. -/
theorem signY_spec {q : ℕ} (hq : 0 < q) {ρ t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) {S lo hi : ℚ} (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (htS : t ≤ S) (G : List ℤ) {a : ℚ} (haS : |(a : ℝ)| ≤ S)
    (hat : |(a : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ (precK S lo hi (q * n - 1) G + 1))
    {y X0 : ℚ} (hXG : (lnorm G : ℚ) * S ^ G.length ≤ X0)
    (herr : ¬ G.all (· == 0) = true →
      |(y : ℝ) - LP.eval (a : ℝ) G| ≤ 1 / (8 * (X0 : ℝ) ^ (q * n - 1)))
    {M : ℕ} {V : ℝ} (hGt : LP.eval t G = t ^ M * V) :
    signY S (q * n - 1) y G = SignType.sign V := by
  unfold signY
  have htN : 0 < t ^ M := pow_pos ht _
  by_cases hall : G.all (· == 0) = true
  · rw [if_pos hall]
    have h0 := eval_eq_zero_of_all t G hall
    rw [h0] at hGt
    have : V = 0 := by
      rcases mul_eq_zero.1 hGt.symm with h | h
      · exact absurd h htN.ne'
      · exact h
    rw [this, sign_zero]
  rw [if_neg hall]
  have herr' := herr hall
  have hGne := toPoly_ne_zero_of_not_all G (by simpa using hall)
  have hk' : precK S lo hi (q * n - 1) G = Nat.size ((⌈(hi - lo) * 4 * G.length *
      ((lnorm G : ℚ) * S ^ G.length) / (1 / ((lnorm G : ℚ) * S ^ G.length) ^ (q * n - 1))⌉).toNat) + 1 := rfl
  set X : ℚ := (lnorm G : ℚ) * S ^ G.length with hX
  set L : ℚ := 1 / X ^ (q * n - 1) with hL
  set k := precK S lo hi (q * n - 1) G with hk
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hXR : norm1 (LP.toPoly G) * (S : ℝ) ^ (LP.toPoly G).natDegree ≤ (X : ℝ) := by
    rw [hX]; push_cast
    exact mul_le_mul (norm1_toPoly_le G) (pow_le_pow_right₀ hSR (natDegree_toPoly_le G))
      (by positivity) (by have : (0 : ℤ) ≤ lnorm G := List.sum_nonneg (by simp); exact_mod_cast this)
  have hX1 : (1 : ℝ) ≤ X := by
    have := one_le_mul_of_one_le_of_one_le (norm1_ge_one hGne) (one_le_pow₀ hSR (n := (LP.toPoly G).natDegree))
    linarith
  have hXq : (0 : ℚ) < X := by exact_mod_cast (lt_of_lt_of_le one_pos hX1)
  have hLq : (0 : ℚ) < L := by rw [hL]; positivity
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLq
  have hL' : ((L : ℚ) : ℝ) = 1 / (X : ℝ) ^ (q * n - 1) := by rw [hL]; push_cast; ring
  -- the bisection precision: `len · X · |a − t| < L/8`
  have hprec : (G.length : ℝ) * X * |(a : ℝ) - t| < (1 / (X : ℝ) ^ (q * n - 1)) / 8 := by
    have hpow : ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat : ℝ) < 2 ^ k := by
      have := Nat.lt_size_self ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat)
      have h2k : 2 ^ Nat.size ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat) < 2 ^ k := by
        rw [hk']
        exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      exact_mod_cast this.trans h2k
    have hceil : ((hi - lo) * 4 * G.length * X / L : ℚ) ≤ (⌈(hi - lo) * 4 * G.length * X / L⌉).toNat := by
      have := Int.le_ceil ((hi - lo) * 4 * G.length * X / L)
      exact_mod_cast (this.trans (by exact_mod_cast (Int.self_le_toNat _)))
    have hq' : ((hi - lo) * 4 * G.length * X / L : ℝ) < 2 ^ k := by
      have := (show (((hi - lo) * 4 * G.length * X / L : ℚ) : ℝ) ≤
        ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat : ℝ) by exact_mod_cast hceil).trans_lt hpow
      push_cast at this ⊢; exact this
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hlen : (0 : ℝ) ≤ G.length := Nat.cast_nonneg _
    have hXR0 : (0 : ℝ) ≤ X := by linarith
    rw [div_lt_iff₀ hLR] at hq'
    calc (G.length : ℝ) * X * |(a : ℝ) - t| ≤ G.length * X * ((hi - lo) / 2 ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hat (by positivity)
      _ = ((hi - lo) * 4 * G.length * X) / (8 * 2 ^ k) := by rw [pow_succ]; field_simp; ring
      _ < (2 ^ k * L) / (8 * 2 ^ k) := by
          apply div_lt_div_of_pos_right hq' (by positivity)
      _ = L / 8 := by field_simp
      _ = (1 / (X : ℝ) ^ (q * n - 1)) / 8 := by rw [hL']
  have htS' : |t| ≤ S := by rw [abs_of_pos ht]; exact htS
  -- the evaluation error at `a`
  have hev : |aeval (a : ℝ) (LP.toPoly G) - aeval t (LP.toPoly G)| < (1 / (X : ℝ) ^ (q * n - 1)) / 8 := by
    refine (eval_sub_le (LP.toPoly G) hSR haS htS').trans_lt (lt_of_le_of_lt ?_ hprec)
    have hn1 : 0 ≤ norm1 (LP.toPoly G) := by unfold norm1; positivity
    have hD0 : (0 : ℝ) ≤ (LP.toPoly G).natDegree := Nat.cast_nonneg _
    have hD : ((LP.toPoly G).natDegree : ℝ) ≤ G.length := by exact_mod_cast natDegree_toPoly_le G
    have hat0 : 0 ≤ |(a : ℝ) - t| := abs_nonneg _
    have : ((LP.toPoly G).natDegree : ℝ) * (norm1 (LP.toPoly G) * (S : ℝ) ^ (LP.toPoly G).natDegree) ≤
        G.length * X := mul_le_mul hD hXR (by positivity) (hD0.trans hD)
    nlinarith
  -- the rounding error and the total error
  have hX0 : (X : ℝ) ≤ X0 := by exact_mod_cast hXG
  have hXm : (0 : ℝ) < (X : ℝ) ^ (q * n - 1) := by positivity
  have hL0 : 1 / (8 * (X0 : ℝ) ^ (q * n - 1)) ≤ (1 / (X : ℝ) ^ (q * n - 1)) / 8 := by
    have hp : (X : ℝ) ^ (q * n - 1) ≤ (X0 : ℝ) ^ (q * n - 1) := pow_le_pow_left₀ (by linarith) hX0 _
    rw [div_div, mul_comm ((X : ℝ) ^ (q * n - 1)) 8]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hya : LP.eval (a : ℝ) G = aeval (a : ℝ) (LP.toPoly G) := LP.eval_eq _ _
  have hyt : aeval t (LP.toPoly G) = t ^ M * V := by rw [← LP.eval_eq]; exact hGt
  have herr4 : |(y : ℝ) - aeval t (LP.toPoly G)| < (1 / (X : ℝ) ^ (q * n - 1)) / 4 := by
    rw [hya] at herr'
    calc |(y : ℝ) - aeval t (LP.toPoly G)| ≤
        |(y : ℝ) - aeval (a : ℝ) (LP.toPoly G)| + |aeval (a : ℝ) (LP.toPoly G) - aeval t (LP.toPoly G)| := by
          have := abs_sub_le (y : ℝ) (aeval (a : ℝ) (LP.toPoly G)) (aeval t (LP.toPoly G)); exact this
      _ < (1 / (X : ℝ) ^ (q * n - 1)) / 8 + (1 / (X : ℝ) ^ (q * n - 1)) / 8 := by
          have := herr'.trans hL0; linarith
      _ = (1 / (X : ℝ) ^ (q * n - 1)) / 4 := by ring
  -- Liouville
  have hlow : aeval t (LP.toPoly G) ≠ 0 → 1 / (X : ℝ) ^ (q * n - 1) ≤ |aeval t (LP.toPoly G)| := by
    intro h0
    have h1 := liouville_t q hq c htq hw0 hw hSR hc (LP.toPoly G) h0
    have hX1' : 1 ≤ norm1 (LP.toPoly G) * (S : ℝ) ^ (LP.toPoly G).natDegree :=
      one_le_mul_of_one_le_of_one_le (norm1_ge_one hGne) (one_le_pow₀ hSR)
    have h2 : (norm1 (LP.toPoly G) * (S : ℝ) ^ (LP.toPoly G).natDegree) ^ (q * n - 1) ≤ (X : ℝ) ^ (q * n - 1) :=
      pow_le_pow_left₀ (by linarith) hXR _
    rw [one_div, inv_le_iff_one_le_mul₀ hXm]
    nlinarith [abs_nonneg (aeval t (LP.toPoly G))]
  obtain ⟨hz, hs⟩ := sign_decide (by positivity) hlow herr4
  have hLR' : (((L / 2 : ℚ)) : ℝ) = (1 / (X : ℝ) ^ (q * n - 1)) / 2 := by rw [hL]; push_cast; ring
  by_cases hsmall : |y| < L / 2
  · rw [if_pos hsmall]
    have hsR : |(y : ℝ)| < (1 / (X : ℝ) ^ (q * n - 1)) / 2 := by
      rw [← hLR']; exact_mod_cast hsmall
    have h0 := hz.2 hsR
    rw [hyt] at h0
    have : V = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h htN.ne'
      · exact h
    rw [this, sign_zero]
  · rw [if_neg hsmall]
    have hnz : aeval t (LP.toPoly G) ≠ 0 := by
      intro h0
      apply hsmall
      have := hz.1 h0
      rw [← hLR'] at this
      exact_mod_cast this
    have hsgn := hs hnz
    rw [hyt] at hnz hsgn
    have hpsi0 : V ≠ 0 := fun h => hnz (by rw [h, mul_zero])
    have hpos_iff : 0 < V ↔ 0 < t ^ M * V :=
      ⟨fun h => mul_pos htN h, fun h => pos_of_mul_pos_right h htN.le⟩
    by_cases hy : 0 < y
    · rw [if_pos hy]
      have hyR : (0 : ℝ) < y := by exact_mod_cast hy
      have : 0 < V := hpos_iff.2 (hsgn.1 hyR)
      rw [sign_pos this]
    · rw [if_neg hy]
      have hyR : ¬ (0 : ℝ) < y := by exact_mod_cast hy
      have : ¬ 0 < V := fun h => hyR (hsgn.2 (hpos_iff.1 h))
      have hneg : V < 0 := lt_of_le_of_ne (not_lt.1 this) hpsi0
      rw [sign_neg hneg]

/-! ### Evaluations of the query polynomials at a rational point -/

lemma eval_Gv_eq (a : ℚ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (v : Fin n → ℤ) :
    LP.eval a (Gv Bs rp rm ε q j v) = ∑ k ∈ Finset.range Bs.length,
      ((wt Bs rp v k : ℚ) * a ^ (Nsh Bs.length q j + (q * k + j)) +
        (ε : ℚ) * (wt Bs rm v k : ℚ) * a ^ (Nsh Bs.length q j - (q * k + j))) := by
  unfold Gv
  rw [eval_sumL]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Exact.eval_add, eval_mono, eval_mono]
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast
  ring

lemma wt_simple (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (r b : Fin n) (k : ℕ) :
    wt Bs r (simple b) k = (Bs.getD k 0) r b := by
  unfold wt simple
  simp [Pi.single_apply]

/-- **Evaluations are linear in the query vector.** -/
lemma eval_Gv_lin (a : ℚ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (v : Fin n → ℤ) :
    LP.eval a (Gv Bs rp rm ε q j v) = ∑ b, (v b : ℚ) * LP.eval a (Gv Bs rp rm ε q j (simple b)) := by
  simp only [eval_Gv_eq, wt_simple, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold wt
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The quadratic query polynomial at a rational point. -/
lemma eval_Gquad_q (a : ℚ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (x y a' b' : Fin n → ℤ) :
    LP.eval a (Gquad Bs rp rm ε q j x y a' b') = LP.eval a (Gv Bs rp rm ε q j x) * LP.eval a (Gv Bs rp rm ε q j y) -
      2 * (LP.eval a (Gv Bs rp rm ε q j a') * LP.eval a (Gv Bs rp rm ε q j b')) := by
  have hm : ∀ l m : List ℤ, LP.eval a (LP.mul l m) = LP.eval a l * LP.eval a m := fun l m => by
    rw [LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_mul, map_mul]
  have hs : ∀ (c : ℤ) (l : List ℤ), LP.eval a (LP.scale c l) = c * LP.eval a l := fun c l => by
    rw [LP.eval_eq, LP.eval_eq, LP.toPoly_scale, map_mul, aeval_C]; simp
  unfold Gquad
  rw [Exact.eval_add, hm, hs, hm]
  push_cast; ring

/-- `|G(a)| ≤ ‖G‖₁ S^{len G}` for `|a| ≤ S`, `S ≥ 1`. -/
lemma abs_eval_le {a S : ℚ} (hS : 1 ≤ S) (ha : |a| ≤ S) :
    ∀ G : List ℤ, |LP.eval a G| ≤ (lnorm G : ℚ) * S ^ G.length
  | [] => by simp [LP.eval, lnorm]
  | g :: G => by
    have ih := abs_eval_le hS ha G
    simp only [LP.eval, List.length_cons, lnorm_cons]
    push_cast
    have h0 : (0 : ℚ) ≤ lnorm G := by exact_mod_cast lnorm_nonneg G
    have hS0 : (0 : ℚ) ≤ S := by linarith
    have hp1 : (1 : ℚ) ≤ S ^ (G.length + 1) := one_le_pow₀ hS
    have hg : (0 : ℚ) ≤ |(g : ℚ)| := abs_nonneg _
    calc |(algebraMap ℤ ℚ) g + a * LP.eval a G| ≤ |(g : ℚ)| + |a| * |LP.eval a G| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul]; simp
      _ ≤ |(g : ℚ)| * S ^ (G.length + 1) + S * ((lnorm G : ℚ) * S ^ G.length) := by
          gcongr
          · nlinarith
      _ = (|(g : ℚ)| + lnorm G) * S ^ (G.length + 1) := by ring

/-! ### The approximate values -/

/-- The approximate value of a linear query from the basis values `cv`. -/
def yL (cv : Fin n → ℚ) (v : Fin n → ℤ) : ℚ := ∑ b, (v b : ℚ) * cv b

/-- **The rounded basis values** at the point `a`, with `P` fractional bits. -/
def bvec (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (a : ℚ) (P : ℕ) : Fin n → ℚ :=
  fun b => rnd P (LP.eval a (Gv Bs rp rm ε q j (simple b)))

/-- The rounding error of a linear query on `Small V₀`: `≤ n V₀ 2^{−P}`. -/
lemma yL_err (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (a : ℚ) (P : ℕ) {V0 : ℕ}
    {v : Fin n → ℤ} (hv : Accel.Small V0 v) :
    |yL (bvec Bs rp rm ε q j a P) v - LP.eval a (Gv Bs rp rm ε q j v)| ≤ n * V0 / 2 ^ P := by
  rw [eval_Gv_lin, yL, ← Finset.sum_sub_distrib]
  calc |∑ b, ((v b : ℚ) * bvec Bs rp rm ε q j a P b - (v b : ℚ) * LP.eval a (Gv Bs rp rm ε q j (simple b)))|
      ≤ ∑ b, |((v b : ℚ) * bvec Bs rp rm ε q j a P b - (v b : ℚ) * LP.eval a (Gv Bs rp rm ε q j (simple b)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n, (V0 : ℚ) * (1 / 2 ^ P) := Finset.sum_le_sum fun b _ => by
        rw [← mul_sub, abs_mul]
        have h1 : |(v b : ℚ)| ≤ V0 := by exact_mod_cast hv b
        exact mul_le_mul h1 (rnd_err P _) (abs_nonneg _) (by positivity)
    _ = n * V0 / 2 ^ P := by simp [Finset.sum_const, Finset.card_univ]; ring

/-! ### The cheap cached oracle -/

instance (V : ℕ) (v : Fin n → ℤ) : Decidable (Accel.Small V v) := by unfold Accel.Small; infer_instance

/-- A linear hit: the vector is `Small V₀` and the polynomial a cache hit. -/
def hitL (ℓ0 lam0 V0 : ℕ) (v : Fin n → ℤ) (G : List ℤ) : Prop := Accel.Small V0 v ∧ cacheHit ℓ0 lam0 G

instance (ℓ0 lam0 V0 : ℕ) (v : Fin n → ℤ) (G : List ℤ) : Decidable (hitL ℓ0 lam0 V0 v G) := by
  unfold hitL; infer_instance

/-- A quadratic hit: the four vectors are linear hits and the product polynomial a cache hit. -/
def hitQ (ℓ0 lam0 V0 : ℕ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (x y a b : Fin n → ℤ) : Prop :=
  hitL ℓ0 lam0 V0 x (Gv Bs rp rm ε q j x) ∧ hitL ℓ0 lam0 V0 y (Gv Bs rp rm ε q j y) ∧
    hitL ℓ0 lam0 V0 a (Gv Bs rp rm ε q j a) ∧ hitL ℓ0 lam0 V0 b (Gv Bs rp rm ε q j b) ∧
    cacheHit ℓ0 lam0 (Gquad Bs rp rm ε q j x y a b)

instance (ℓ0 lam0 V0 : ℕ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (x y a b : Fin n → ℤ) : Decidable (hitQ ℓ0 lam0 V0 Bs rp rm ε q j x y a b) := by
  unfold hitQ; infer_instance

variable (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (ℓ0 lam0 V0 cq : ℕ) (cv : Fin n → ℚ)
  (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (j : ℕ)

/-- **The cheap cached oracle**: on a hit the decision `signY` on the value computed from the basis values `cv`, charged
`cq`; otherwise `signOf`, charged as `Exact.rawOracle`. -/
def apxRaw : Accel.RawO n where
  lin v :=
    if hitL ℓ0 lam0 V0 v (Gv Bs rp rm ε q j v) then
      ⟨signY S (q * n - 1) (yL cv v) (Gv Bs rp rm ε q j v), cq⟩
    else ⟨signOf fch d q S lo hi (q * n - 1) (Gv Bs rp rm ε q j v),
      signCost d q S lo hi (q * n - 1) (Gv Bs rp rm ε q j v)⟩
  quad x y a b :=
    if hitQ ℓ0 lam0 V0 Bs rp rm ε q j x y a b then
      ⟨signY S (q * n - 1) (yL cv x * yL cv y - 2 * (yL cv a * yL cv b)) (Gquad Bs rp rm ε q j x y a b), cq⟩
    else ⟨signOf fch d q S lo hi (q * n - 1) (Gquad Bs rp rm ε q j x y a b),
      signCost d q S lo hi (q * n - 1) (Gquad Bs rp rm ε q j x y a b)⟩

variable {fch d q S lo hi ℓ0 lam0 V0 cq Bs rp rm ε j}

/-- The error budget: `N / 2^P ≤ 1/(8 X₀^m)` from `8 N X₀^m ≤ 2^P`. -/
lemma err_budget {N X0 : ℚ} {m P : ℕ} (hX0 : 0 < X0) (h : 8 * N * X0 ^ m ≤ 2 ^ P) :
    N / 2 ^ P ≤ 1 / (8 * X0 ^ m) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma one_le_lnorm {G : List ℤ} (h : ¬ G.all (· == 0) = true) : (1 : ℚ) ≤ lnorm G := by
  have h1 := norm1_ge_one (toPoly_ne_zero_of_not_all G (by simpa using h))
  have h2 := norm1_toPoly_le G
  have : (1 : ℝ) ≤ (lnorm G : ℝ) := h1.trans h2
  exact_mod_cast this

/-- The hit bound `‖G‖₁ S^{len G} ≤ X₀ = λ₀ S^{ℓ₀}`. -/
lemma hit_X0 {G : List ℤ} (hS : 1 ≤ S) (h : cacheHit ℓ0 lam0 G) :
    (lnorm G : ℚ) * S ^ G.length ≤ (lam0 : ℚ) * S ^ ℓ0 := by
  have h1 : (lnorm G : ℚ) ≤ lam0 := by exact_mod_cast h.2
  have h2 : S ^ G.length ≤ S ^ ℓ0 := pow_le_pow_right₀ hS h.1
  have h3 : (0 : ℚ) ≤ lnorm G := by exact_mod_cast lnorm_nonneg G
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **The cheap oracle answers every linear query as `Exact.rawOracle`**, at a point `a` one bisection step finer
than `rootCache` and with `P` bits of rounding, `24 n V₀ (2X₀ + 1) X₀^m ≤ 2^P`. -/
theorem apxRaw_lin_val (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    {a : ℚ} (haS : |(a : ℝ)| ≤ S)
    (hat : |(a : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ (precKB S lo hi (q * n - 1) ℓ0 lam0 + 1)) {P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * S ^ ℓ0) + 1) * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1) ≤ 2 ^ P)
    (v : Fin n → ℤ) :
    ((apxRaw fch d q S lo hi ℓ0 lam0 V0 cq (bvec Bs rp rm ε q j a P) Bs rp rm ε j).lin v).val =
      ((rawOracle fch d q S lo hi Bs rp rm ε j).lin v).val := by
  show (if hitL ℓ0 lam0 V0 v (Gv Bs rp rm ε q j v) then
      (⟨signY S (q * n - 1) (yL (bvec Bs rp rm ε q j a P) v) (Gv Bs rp rm ε q j v), cq⟩ : Costed SignType)
    else ⟨signOf fch d q S lo hi (q * n - 1) (Gv Bs rp rm ε q j v),
      signCost d q S lo hi (q * n - 1) (Gv Bs rp rm ε q j v)⟩).val = signOf fch d q S lo hi (q * n - 1) _
  split_ifs with hh
  · set G := Gv Bs rp rm ε q j v with hG
    have hGt : LP.eval t G = t ^ 0 * LP.eval t G := by simp
    show signY S (q * n - 1) (yL (bvec Bs rp rm ε q j a P) v) G = signOf fch d q S lo hi (q * n - 1) G
    rw [signOf_spec hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS G hGt]
    have hlh : lo ≤ hi := by
      have : (lo : ℝ) ≤ hi := hlo.trans hhi.le
      exact_mod_cast this
    have hk := precK_le_precKB (q * n - 1) hS hlh hh.2.1 hh.2.2
    have hhl : (0 : ℝ) ≤ (hi : ℝ) - lo := by linarith
    have hat' : |(a : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ (precK S lo hi (q * n - 1) G + 1) :=
      hat.trans (div_le_div_of_nonneg_left hhl (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
    have htS : t ≤ S := by
      have : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
      linarith
    refine signY_spec hq ht htq c hw0 hw hS hc htS G haS hat' (hit_X0 hS hh.2) (fun hall => ?_) hGt
    have hX1 : (1 : ℚ) ≤ (lam0 : ℚ) * S ^ ℓ0 :=
      (one_le_mul_of_one_le_of_one_le (one_le_lnorm hall) (one_le_pow₀ hS)).trans (hit_X0 hS hh.2)
    have h1 := yL_err Bs rp rm ε q j a P hh.1
    have h2 : (n : ℚ) * V0 / 2 ^ P ≤ 1 / (8 * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1)) := by
      refine err_budget (by linarith) ?_
      have hp : (0 : ℚ) ≤ (n : ℚ) * V0 * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1) := by positivity
      nlinarith
    have h3 : |yL (bvec Bs rp rm ε q j a P) v - LP.eval a G| ≤ 1 / (8 * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1)) :=
      h1.trans h2
    have h4 : ((|yL (bvec Bs rp rm ε q j a P) v - LP.eval a G| : ℚ) : ℝ) ≤
        ((1 / (8 * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1)) : ℚ) : ℝ) := by exact_mod_cast h3
    rw [← eval_cast]
    push_cast at h4 ⊢
    exact h4
  · rfl

/-- **The cheap oracle answers every quadratic query as `Exact.rawOracle`.** -/
theorem apxRaw_quad_val (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    {a : ℚ} (haS : |(a : ℝ)| ≤ S)
    (hat : |(a : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ (precKB S lo hi (q * n - 1) ℓ0 lam0 + 1)) {P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * S ^ ℓ0) + 1) * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1) ≤ 2 ^ P)
    (x y a' b' : Fin n → ℤ) :
    ((apxRaw fch d q S lo hi ℓ0 lam0 V0 cq (bvec Bs rp rm ε q j a P) Bs rp rm ε j).quad x y a' b').val =
      ((rawOracle fch d q S lo hi Bs rp rm ε j).quad x y a' b').val := by
  show (if hitQ ℓ0 lam0 V0 Bs rp rm ε q j x y a' b' then
      (⟨signY S (q * n - 1) (yL (bvec Bs rp rm ε q j a P) x * yL (bvec Bs rp rm ε q j a P) y -
        2 * (yL (bvec Bs rp rm ε q j a P) a' * yL (bvec Bs rp rm ε q j a P) b'))
        (Gquad Bs rp rm ε q j x y a' b'), cq⟩ : Costed SignType)
    else ⟨signOf fch d q S lo hi (q * n - 1) (Gquad Bs rp rm ε q j x y a' b'),
      signCost d q S lo hi (q * n - 1) (Gquad Bs rp rm ε q j x y a' b')⟩).val =
    signOf fch d q S lo hi (q * n - 1) _
  split_ifs with hh
  · obtain ⟨hx, hy, ha, hb, hG⟩ := hh
    set G := Gquad Bs rp rm ε q j x y a' b' with hGdef
    have hGt : LP.eval t G = t ^ 0 * LP.eval t G := by simp
    show signY S (q * n - 1) _ G = signOf fch d q S lo hi (q * n - 1) G
    rw [signOf_spec hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS G hGt]
    have hlh : lo ≤ hi := by
      have : (lo : ℝ) ≤ hi := hlo.trans hhi.le
      exact_mod_cast this
    have hk := precK_le_precKB (q * n - 1) hS hlh hG.1 hG.2
    have hhl : (0 : ℝ) ≤ (hi : ℝ) - lo := by linarith
    have hat' : |(a : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ (precK S lo hi (q * n - 1) G + 1) :=
      hat.trans (div_le_div_of_nonneg_left hhl (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
    have htS : t ≤ S := by
      have : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
      linarith
    refine signY_spec hq ht htq c hw0 hw hS hc htS G haS hat' (hit_X0 hS hG) (fun hall => ?_) hGt
    set X0 : ℚ := (lam0 : ℚ) * S ^ ℓ0 with hX0def
    have hX1 : (1 : ℚ) ≤ X0 :=
      (one_le_mul_of_one_le_of_one_le (one_le_lnorm hall) (one_le_pow₀ hS)).trans (hit_X0 hS hG)
    set e : ℚ := (n : ℚ) * V0 / 2 ^ P with hedef
    have he0 : 0 ≤ e := by positivity
    have he : (24 : ℚ) * e * (2 * X0 + 1) * X0 ^ (q * n - 1) ≤ 1 := by
      have h2P : (0 : ℚ) < 2 ^ P := by positivity
      rw [hedef]
      have : (24 : ℚ) * ((n : ℚ) * V0 / 2 ^ P) * (2 * X0 + 1) * X0 ^ (q * n - 1) =
          (24 * (n : ℚ) * V0 * (2 * X0 + 1) * X0 ^ (q * n - 1)) / 2 ^ P := by ring
      rw [this, div_le_one h2P]; exact hP
    have hXm1 : (1 : ℚ) ≤ X0 ^ (q * n - 1) := one_le_pow₀ hX1
    have hA : (1 : ℚ) ≤ (2 * X0 + 1) * X0 ^ (q * n - 1) := by nlinarith
    have he1 : e ≤ 1 := by
      have e5 : 24 * e * (2 * X0 + 1) * X0 ^ (q * n - 1) = 24 * e * ((2 * X0 + 1) * X0 ^ (q * n - 1)) := by ring
      rw [e5] at he
      nlinarith
    have haS' : |a| ≤ S := by exact_mod_cast haS
    -- the four linear errors and bounds
    have hE : ∀ u : Fin n → ℤ, hitL ℓ0 lam0 V0 u (Gv Bs rp rm ε q j u) →
        |yL (bvec Bs rp rm ε q j a P) u - LP.eval a (Gv Bs rp rm ε q j u)| ≤ e ∧
          |LP.eval a (Gv Bs rp rm ε q j u)| ≤ X0 := fun u hu =>
      ⟨yL_err Bs rp rm ε q j a P hu.1, (abs_eval_le hS haS' _).trans (hit_X0 hS hu.2)⟩
    have hprod : ∀ u u' : Fin n → ℤ, hitL ℓ0 lam0 V0 u (Gv Bs rp rm ε q j u) →
        hitL ℓ0 lam0 V0 u' (Gv Bs rp rm ε q j u') →
        |yL (bvec Bs rp rm ε q j a P) u * yL (bvec Bs rp rm ε q j a P) u' -
          LP.eval a (Gv Bs rp rm ε q j u) * LP.eval a (Gv Bs rp rm ε q j u')| ≤ e * (2 * X0 + 1) := by
      intro u u' hu hu'
      obtain ⟨e1, b1⟩ := hE u hu
      obtain ⟨e2, b2⟩ := hE u' hu'
      set p := yL (bvec Bs rp rm ε q j a P) u
      set p' := yL (bvec Bs rp rm ε q j a P) u'
      set r := LP.eval a (Gv Bs rp rm ε q j u)
      set r' := LP.eval a (Gv Bs rp rm ε q j u')
      have hp' : |p'| ≤ X0 + e := by
        have := abs_sub_abs_le_abs_sub p' r'; linarith [abs_sub_comm p' r']
      have : p * p' - r * r' = (p - r) * p' + r * (p' - r') := by ring
      rw [this]
      calc |(p - r) * p' + r * (p' - r')| ≤ |p - r| * |p'| + |r| * |p' - r'| := by
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        _ ≤ e * (X0 + e) + X0 * e := by
            gcongr
        _ ≤ e * (2 * X0 + 1) := by nlinarith
    have h1 := hprod x y hx hy
    have h2 := hprod a' b' ha hb
    have h3 : |yL (bvec Bs rp rm ε q j a P) x * yL (bvec Bs rp rm ε q j a P) y -
        2 * (yL (bvec Bs rp rm ε q j a P) a' * yL (bvec Bs rp rm ε q j a P) b') - LP.eval a G| ≤
        1 / (8 * X0 ^ (q * n - 1)) := by
      rw [hGdef, eval_Gquad_q]
      have e3 : yL (bvec Bs rp rm ε q j a P) x * yL (bvec Bs rp rm ε q j a P) y -
          2 * (yL (bvec Bs rp rm ε q j a P) a' * yL (bvec Bs rp rm ε q j a P) b') -
          (LP.eval a (Gv Bs rp rm ε q j x) * LP.eval a (Gv Bs rp rm ε q j y) -
            2 * (LP.eval a (Gv Bs rp rm ε q j a') * LP.eval a (Gv Bs rp rm ε q j b'))) =
          (yL (bvec Bs rp rm ε q j a P) x * yL (bvec Bs rp rm ε q j a P) y -
            LP.eval a (Gv Bs rp rm ε q j x) * LP.eval a (Gv Bs rp rm ε q j y)) -
          2 * (yL (bvec Bs rp rm ε q j a P) a' * yL (bvec Bs rp rm ε q j a P) b' -
            LP.eval a (Gv Bs rp rm ε q j a') * LP.eval a (Gv Bs rp rm ε q j b')) := by ring
      rw [e3]
      have hX0m : (0 : ℚ) < X0 ^ (q * n - 1) := by positivity
      calc _ ≤ e * (2 * X0 + 1) + 2 * (e * (2 * X0 + 1)) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul]; norm_num; linarith
        _ = 3 * e * (2 * X0 + 1) := by ring
        _ ≤ 1 / (8 * X0 ^ (q * n - 1)) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
    have h4 := (show ((|yL (bvec Bs rp rm ε q j a P) x * yL (bvec Bs rp rm ε q j a P) y -
        2 * (yL (bvec Bs rp rm ε q j a P) a' * yL (bvec Bs rp rm ε q j a P) b') - LP.eval a G| : ℚ) : ℝ) ≤
        ((1 / (8 * X0 ^ (q * n - 1)) : ℚ) : ℝ) by exact_mod_cast h3)
    rw [← eval_cast]
    push_cast at h4 ⊢
    exact h4
  · rfl

/-! ### The point one bisection step finer -/

/-- **The point of the cheap oracle**: the left end of the bracket after `precKB ℓ₀ λ₀ + 1` bisection steps. -/
def rootA (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m ℓ0 lam0 : ℕ) : ℚ :=
  (bisect (rootTest fch d q) lo hi (precKB S lo hi m ℓ0 lam0 + 1)).1

lemma rootA_spec (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S) (m ℓ0 lam0 : ℕ) :
    |(rootA fch d q S lo hi m ℓ0 lam0 : ℝ)| ≤ S ∧
      |(rootA fch d q S lo hi m ℓ0 lam0 : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ (precKB S lo hi m ℓ0 lam0 + 1) := by
  obtain ⟨h1, h2, h3⟩ := bracket_spec hq hmon hdeg hρ hdom ht htq (precKB S lo hi m ℓ0 lam0 + 1) hlo hhi
  have hlohi : lo ≤ hi := by
    have : (lo : ℝ) ≤ hi := hlo.trans hhi.le
    exact_mod_cast this
  have hb := bisect_bounds (rootTest fch d q) (precKB S lo hi m ℓ0 lam0 + 1) lo hi hlohi
  unfold rootA
  set a := (bisect (rootTest fch d q) lo hi (precKB S lo hi m ℓ0 lam0 + 1)).1
  set b := (bisect (rootTest fch d q) lo hi (precKB S lo hi m ℓ0 lam0 + 1)).2
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast hlo0.trans hb.1
  have hS : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
  have hba : (b : ℝ) - a = ((hi : ℝ) - lo) / 2 ^ (precKB S lo hi m ℓ0 lam0 + 1) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h3
    push_cast at this; exact this
  constructor
  · rw [abs_of_nonneg ha0]; linarith
  · rw [abs_le]; constructor <;> linarith

/-! ### The cheap oracle of the runner (`σ ψ_j`, bracket `[0, S]`) -/

/-- **The cheap cached oracle of `σ ψ_j`** (counterpart of `DecideW.rawO`): basis values `cv`, hit range `V₀`, charge
`cq`. -/
def rawOA (fch : List ℤ) (S : ℕ) (Bs : List (Mat n)) (ℓ0 lam0 V0 cq : ℕ) (cv : Fin n → ℚ) (rp rm : Fin n)
    (sg ε : ℤ) (j : ℕ) : Accel.RawO n :=
  if sg = 1 then apxRaw fch n (qW n) (S : ℚ) 0 (S : ℚ) ℓ0 lam0 V0 cq cv Bs rp rm ε j
  else Accel.RawO.neg (apxRaw fch n (qW n) (S : ℚ) 0 (S : ℚ) ℓ0 lam0 V0 cq cv Bs rp rm ε j)

/-- The point of a seed: `rootA` with bracket `[0, S]`, `q = qW n`, `d = n`. -/
def rootAS (fch : List ℤ) (n S ℓ0 lam0 : ℕ) : ℚ :=
  rootA fch n (qW n) (S : ℚ) 0 (S : ℚ) (qW n * n - 1) ℓ0 lam0

/-- The basis values of the grid point `(r₊, r₋, ε, j)` at the point `a`. -/
def bvecS (Bs : List (Mat n)) (rp rm : Fin n) (ε : ℤ) (j : ℕ) (a : ℚ) (P : ℕ) : Fin n → ℚ :=
  bvec Bs rp rm ε (qW n) j a P

/-- **`rawOA` answers every linear query as `rawO`**, under the hypotheses of `Exact.mkOracle`. -/
theorem rawOA_lin_val {fch : List ℤ} {S : ℕ} {Bs : List (Mat n)} (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = n) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ qW n = ρ)
    (c : Mat n) {w : Fin n → ℝ} (hw0 : w ≠ 0) (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w)
    (hS : (1 : ℚ) ≤ S) (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ ((S : ℚ) : ℝ)) (hhi : t < ((S : ℚ) : ℝ))
    {ℓ0 lam0 V0 cq P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * (S : ℚ) ^ ℓ0) + 1) *
      ((lam0 : ℚ) * (S : ℚ) ^ ℓ0) ^ (qW n * n - 1) ≤ 2 ^ P)
    (rp rm : Fin n) (sg ε : ℤ) (j : ℕ) (v : Vec n) :
    ((rawOA fch S Bs ℓ0 lam0 V0 cq (bvecS Bs rp rm ε j (rootAS fch n S ℓ0 lam0) P) rp rm sg ε j).lin v).val =
      ((rawO fch S Bs rp rm sg ε j).lin v).val := by
  have hq : 0 < qW n := by unfold qW; omega
  obtain ⟨haS, hat⟩ := rootA_spec (fch := fch) (d := n) (S := (S : ℚ)) (lo := 0) (hi := (S : ℚ)) hq hmon hdeg hρ
    hdom ht htq le_rfl (by simp [ht.le]) hhi le_rfl (qW n * n - 1) ℓ0 lam0
  have key := apxRaw_lin_val (fch := fch) (d := n) (S := (S : ℚ)) (lo := 0) (hi := (S : ℚ)) (ℓ0 := ℓ0)
    (lam0 := lam0) (V0 := V0) (cq := cq) (Bs := Bs) (rp := rp) (rm := rm) (ε := ε) (j := j) hq hmon hdeg hρ hdom
    ht htq c hw0 hw hS hc le_rfl (by simp [ht.le]) hhi le_rfl haS hat hP v
  unfold rawOA rawO bvecS rootAS
  split_ifs
  · exact key
  · show -(_ : SignType) = -_
    rw [key]

/-- **`rawOA` answers every quadratic query as `rawO`.** -/
theorem rawOA_quad_val {fch : List ℤ} {S : ℕ} {Bs : List (Mat n)} (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = n) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ qW n = ρ)
    (c : Mat n) {w : Fin n → ℝ} (hw0 : w ≠ 0) (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w)
    (hS : (1 : ℚ) ≤ S) (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ ((S : ℚ) : ℝ)) (hhi : t < ((S : ℚ) : ℝ))
    {ℓ0 lam0 V0 cq P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * (S : ℚ) ^ ℓ0) + 1) *
      ((lam0 : ℚ) * (S : ℚ) ^ ℓ0) ^ (qW n * n - 1) ≤ 2 ^ P)
    (rp rm : Fin n) (sg ε : ℤ) (j : ℕ) (x y a b : Vec n) :
    ((rawOA fch S Bs ℓ0 lam0 V0 cq (bvecS Bs rp rm ε j (rootAS fch n S ℓ0 lam0) P) rp rm sg ε j).quad
      x y a b).val = ((rawO fch S Bs rp rm sg ε j).quad x y a b).val := by
  have hq : 0 < qW n := by unfold qW; omega
  obtain ⟨haS, hat⟩ := rootA_spec (fch := fch) (d := n) (S := (S : ℚ)) (lo := 0) (hi := (S : ℚ)) hq hmon hdeg hρ
    hdom ht htq le_rfl (by simp [ht.le]) hhi le_rfl (qW n * n - 1) ℓ0 lam0
  have key := apxRaw_quad_val (fch := fch) (d := n) (S := (S : ℚ)) (lo := 0) (hi := (S : ℚ)) (ℓ0 := ℓ0)
    (lam0 := lam0) (V0 := V0) (cq := cq) (Bs := Bs) (rp := rp) (rm := rm) (ε := ε) (j := j) hq hmon hdeg hρ hdom
    ht htq c hw0 hw hS hc le_rfl (by simp [ht.le]) hhi le_rfl haS hat hP x y a b
  unfold rawOA rawO bvecS rootAS
  split_ifs
  · exact key
  · exact key

/-! ### At a seed -/

/-- **At a seed, the cheap oracle answers every query of every grid point as the exact oracle `rawO`.** -/
theorem rawOA_seed_val {Q L U : Mat n} (sd : SpectralData Q) (hgram : Lᵀ * companion Q * L = U)
    (hU : IsUnitri U) (hcox : coxeter Q * L = L * reflProd (U + Uᵀ) simple) {β : ℕ}
    (hβ : ∀ i k, |U i k| ≤ (β : ℤ)) {ℓ0 lam0 V0 cq P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * ((Sb n β : ℕ) : ℚ) ^ ℓ0) + 1) *
      ((lam0 : ℚ) * ((Sb n β : ℕ) : ℚ) ^ ℓ0) ^ (qW n * n - 1) ≤ 2 ^ P)
    (rp rm : Fin n) (sg ε : ℤ) (j : ℕ) :
    (∀ v, ((rawOA (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
        ℓ0 lam0 V0 cq (bvecS (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j
          (rootAS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) ℓ0 lam0) P) rp rm sg ε j).lin v).val =
      ((rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
        rp rm sg ε j).lin v).val) ∧
    (∀ x y a b, ((rawOA (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β)
        (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ℓ0 lam0 V0 cq
        (bvecS (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j
          (rootAS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) ℓ0 lam0) P) rp rm sg ε j).quad
          x y a b).val =
      ((rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
        rp rm sg ε j).quad x y a b).val) := by
  obtain ⟨t, ht, htq, hhi, hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, hS, hc⟩ := seed_hyps sd hgram hU hcox hβ
  exact ⟨fun v => rawOA_lin_val hmon hdeg hroot hdom ht htq _ hw0 hw hS hc hhi hP rp rm sg ε j v,
    fun x y a b => rawOA_quad_val hmon hdeg hroot hdom ht htq _ hw0 hw hS hc hhi hP rp rm sg ε j x y a b⟩

/-- **The exact cheap oracles at a seed**: for every grid point with `sg = ±1` an exact oracle of `sg • ψ` whose raw
part is `rawOA` (as `oracle_data_cache`). -/
theorem oracle_data_apx {Q L U : Mat n} (sd : SpectralData Q) (hgram : Lᵀ * companion Q * L = U)
    (hU : IsUnitri U) (hcox : coxeter Q * L = L * reflProd (U + Uᵀ) simple) {β : ℕ}
    (hβ : ∀ i k, |U i k| ≤ (β : ℤ)) {ℓ0 lam0 V0 cq P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * ((Sb n β : ℕ) : ℚ) ^ ℓ0) + 1) *
      ((lam0 : ℚ) * ((Sb n β : ℕ) : ℚ) ^ ℓ0) ^ (qW n * n - 1) ≤ 2 ^ P) :
    ∃ t : ℝ, 0 < t ∧ t ^ (2 * n + 1) = sd.ρ ∧
      ∀ (rp rm : Fin n) (sg ε : ℤ) (j : ℕ), (sg = 1 ∨ sg = -1) →
        ∃ O : Accel.Oracle ((sg : ℝ) • psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j t),
          O.toRawO = rawOA (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β)
            (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ℓ0 lam0 V0 cq
            (bvecS (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j
              (rootAS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) ℓ0 lam0) P) rp rm sg ε j := by
  obtain ⟨t, ht, htq, hhi, hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, hS, hc⟩ := seed_hyps sd hgram hU hcox hβ
  refine ⟨t, ht, htq, fun rp rm sg ε j hsg => ?_⟩
  have hq : 0 < qW n := by unfold qW; omega
  set O0 := mkOracle (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (qW n) ((Sb n β : ℕ) : ℚ) 0 ((Sb n β : ℕ) : ℚ)
    (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j (t := t) hq hmon hdeg hroot hdom ht htq _ hw0 hw hS hc
    le_rfl (by simp [ht.le]) hhi le_rfl
  obtain ⟨O', hO'⟩ := exists_oracle O0 rfl hsg
  refine ⟨oracleOfVal O' _ (fun v => ?_) (fun x y a b => ?_), rfl⟩
  · rw [hO']; exact rawOA_lin_val hmon hdeg hroot hdom ht htq _ hw0 hw hS hc hhi hP rp rm sg ε j v
  · rw [hO']; exact rawOA_quad_val hmon hdeg hroot hdom ht htq _ hw0 hw hS hc hhi hP rp rm sg ε j x y a b

end QuiverMutation.E2E.A
