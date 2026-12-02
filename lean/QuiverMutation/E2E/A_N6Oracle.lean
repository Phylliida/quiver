import QuiverMutation.E2E.A_N6Poly

/-!
# E2E (A10): the cheap cached oracle of the balanced grid

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). The oracle of `A_ClosedOracle` with the balanced query polynomials
`GvB`, `GquadB` (`A_N6Poly.lean`): per run the rounded basis values `bvecB` at the point `a₁`; a hit (vectors on
`Small V₀`, polynomials of length `≤ ℓ₀` and norm `≤ λ₀`) is decided by `signY` on `Σ_b v_b c̃_b` (linear) or
`ỹ_x ỹ_y − 2 ỹ_a ỹ_b` (quadratic), a miss by `signOf`.

* **`apxRawB_lin_spec`, `apxRawB_quad_spec`**: under the hypotheses of `Exact.mkOracle`, at a point one bisection step
  finer than `rootCache` and with `24 n V₀ (2X₀ + 1) X₀^m ≤ 2^P`, every answer is the sign of `ψ_B(v)` (resp. of
  `ψ_B(x)ψ_B(y) − 2ψ_B(a)ψ_B(b)`), `ψ_B = Exact.psiB` (the proofs of `A_ClosedOracle` with `eval_GvB`, `eval_GquadB`).
* `rawOAB` (sign `sg`, bracket `[0, S]`), **`oracle_data_apxB`**: at a seed, for every grid point with `sg = ±1`, an
  exact oracle of `sg • ψ_B` whose raw part is `rawOAB` at the point `rootAS`.
* `hit_GvB`, `hit_GquadB`, `cost_rawOAB_lin`, `cost_rawOAB_quad`: on `Small V₀` every query is a hit (lengths
  `≤ ellB n`, norms `≤ lamV n β V₀`) and costs the charge `cq`.
-/

namespace QuiverMutation.E2E.A

open Matrix Polynomial Exact DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- **The rounded basis values** of the balanced grid at the point `a`, with `P` fractional bits. -/
def bvecB (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (a : ℚ) (P : ℕ) : Fin n → ℚ :=
  fun b => rnd P (LP.eval a (GvB Bs rp rm ε q j (simple b)))

/-- The rounding error of a linear query on `Small V₀`: `≤ n V₀ 2^{−P}`. -/
lemma yLB_err (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (a : ℚ) (P : ℕ) {V0 : ℕ}
    {v : Fin n → ℤ} (hv : Accel.Small V0 v) :
    |yL (bvecB Bs rp rm ε q j a P) v - LP.eval a (GvB Bs rp rm ε q j v)| ≤ n * V0 / 2 ^ P := by
  rw [eval_GvB_lin, yL, ← Finset.sum_sub_distrib]
  calc |∑ b, ((v b : ℚ) * bvecB Bs rp rm ε q j a P b - (v b : ℚ) * LP.eval a (GvB Bs rp rm ε q j (simple b)))|
      ≤ ∑ b, |((v b : ℚ) * bvecB Bs rp rm ε q j a P b - (v b : ℚ) * LP.eval a (GvB Bs rp rm ε q j (simple b)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin n, (V0 : ℚ) * (1 / 2 ^ P) := Finset.sum_le_sum fun b _ => by
        rw [← mul_sub, abs_mul]
        have h1 : |(v b : ℚ)| ≤ V0 := by exact_mod_cast hv b
        exact mul_le_mul h1 (rnd_err P _) (abs_nonneg _) (by positivity)
    _ = n * V0 / 2 ^ P := by simp [Finset.sum_const, Finset.card_univ]; ring

/-- A quadratic hit: the four vectors are linear hits and the product polynomial a cache hit. -/
def hitQB (ℓ0 lam0 V0 : ℕ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (x y a b : Fin n → ℤ) : Prop :=
  hitL ℓ0 lam0 V0 x (GvB Bs rp rm ε q j x) ∧ hitL ℓ0 lam0 V0 y (GvB Bs rp rm ε q j y) ∧
    hitL ℓ0 lam0 V0 a (GvB Bs rp rm ε q j a) ∧ hitL ℓ0 lam0 V0 b (GvB Bs rp rm ε q j b) ∧
    cacheHit ℓ0 lam0 (GquadB Bs rp rm ε q j x y a b)

instance (ℓ0 lam0 V0 : ℕ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (x y a b : Fin n → ℤ) : Decidable (hitQB ℓ0 lam0 V0 Bs rp rm ε q j x y a b) := by
  unfold hitQB; infer_instance


variable (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (ℓ0 lam0 V0 cq : ℕ) (cv : Fin n → ℚ)
  (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (j : ℕ)

/-- **The cheap cached oracle of the balanced grid**: on a hit the decision `signY` on the value computed from the basis values `cv`, charged
`cq`; otherwise `signOf`, charged as `Exact.rawOracle`. -/
def apxRawB : Accel.RawO n where
  lin v :=
    if hitL ℓ0 lam0 V0 v (GvB Bs rp rm ε q j v) then
      ⟨signY S (q * n - 1) (yL cv v) (GvB Bs rp rm ε q j v), cq⟩
    else ⟨signOf fch d q S lo hi (q * n - 1) (GvB Bs rp rm ε q j v),
      signCost d q S lo hi (q * n - 1) (GvB Bs rp rm ε q j v)⟩
  quad x y a b :=
    if hitQB ℓ0 lam0 V0 Bs rp rm ε q j x y a b then
      ⟨signY S (q * n - 1) (yL cv x * yL cv y - 2 * (yL cv a * yL cv b)) (GquadB Bs rp rm ε q j x y a b), cq⟩
    else ⟨signOf fch d q S lo hi (q * n - 1) (GquadB Bs rp rm ε q j x y a b),
      signCost d q S lo hi (q * n - 1) (GquadB Bs rp rm ε q j x y a b)⟩


variable {fch d q S lo hi ℓ0 lam0 V0 cq Bs rp rm ε j}

/-- **The balanced cheap oracle is exact on linear queries**: the sign of `ψ_B(v)`, at a point `a` one bisection step
finer than `rootCache` and with `P` bits of rounding, `24 n V₀ (2X₀ + 1) X₀^m ≤ 2^P`. -/
theorem apxRawB_lin_spec (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    {a : ℚ} (haS : |(a : ℝ)| ≤ S)
    (hat : |(a : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ (precKB S lo hi (q * n - 1) ℓ0 lam0 + 1)) {P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * S ^ ℓ0) + 1) * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1) ≤ 2 ^ P)
    (v : Fin n → ℤ) :
    ((apxRawB fch d q S lo hi ℓ0 lam0 V0 cq (bvecB Bs rp rm ε q j a P) Bs rp rm ε j).lin v).val =
      SignType.sign (ev (psiB Bs rp rm ε q j t) v) := by
  show (if hitL ℓ0 lam0 V0 v (GvB Bs rp rm ε q j v) then
      (⟨signY S (q * n - 1) (yL (bvecB Bs rp rm ε q j a P) v) (GvB Bs rp rm ε q j v), cq⟩ : Costed SignType)
    else ⟨signOf fch d q S lo hi (q * n - 1) (GvB Bs rp rm ε q j v),
      signCost d q S lo hi (q * n - 1) (GvB Bs rp rm ε q j v)⟩).val = SignType.sign (ev (psiB Bs rp rm ε q j t) v)
  split_ifs with hh
  · set G := GvB Bs rp rm ε q j v with hG
    have hGt : LP.eval t G = t ^ j * ev (psiB Bs rp rm ε q j t) v := eval_GvB Bs rp rm ε q j v ht
    show signY S (q * n - 1) (yL (bvecB Bs rp rm ε q j a P) v) G = _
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
    have h1 := yLB_err Bs rp rm ε q j a P hh.1
    have h2 : (n : ℚ) * V0 / 2 ^ P ≤ 1 / (8 * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1)) := by
      refine err_budget (by linarith) ?_
      have hp : (0 : ℚ) ≤ (n : ℚ) * V0 * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1) := by positivity
      nlinarith
    have h3 : |yL (bvecB Bs rp rm ε q j a P) v - LP.eval a G| ≤ 1 / (8 * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1)) :=
      h1.trans h2
    have h4 : ((|yL (bvecB Bs rp rm ε q j a P) v - LP.eval a G| : ℚ) : ℝ) ≤
        ((1 / (8 * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1)) : ℚ) : ℝ) := by exact_mod_cast h3
    rw [← eval_cast]
    push_cast at h4 ⊢
    exact h4
  · exact signOf_spec hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS _
      (eval_GvB Bs rp rm ε q j v ht)

/-- **The balanced cheap oracle is exact on quadratic queries.** -/
theorem apxRawB_quad_spec (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    {a : ℚ} (haS : |(a : ℝ)| ≤ S)
    (hat : |(a : ℝ) - t| ≤ ((hi : ℝ) - lo) / 2 ^ (precKB S lo hi (q * n - 1) ℓ0 lam0 + 1)) {P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * S ^ ℓ0) + 1) * ((lam0 : ℚ) * S ^ ℓ0) ^ (q * n - 1) ≤ 2 ^ P)
    (x y a' b' : Fin n → ℤ) :
    ((apxRawB fch d q S lo hi ℓ0 lam0 V0 cq (bvecB Bs rp rm ε q j a P) Bs rp rm ε j).quad x y a' b').val =
      SignType.sign (ev (psiB Bs rp rm ε q j t) x * ev (psiB Bs rp rm ε q j t) y -
        2 * (ev (psiB Bs rp rm ε q j t) a' * ev (psiB Bs rp rm ε q j t) b')) := by
  show (if hitQB ℓ0 lam0 V0 Bs rp rm ε q j x y a' b' then
      (⟨signY S (q * n - 1) (yL (bvecB Bs rp rm ε q j a P) x * yL (bvecB Bs rp rm ε q j a P) y -
        2 * (yL (bvecB Bs rp rm ε q j a P) a' * yL (bvecB Bs rp rm ε q j a P) b'))
        (GquadB Bs rp rm ε q j x y a' b'), cq⟩ : Costed SignType)
    else ⟨signOf fch d q S lo hi (q * n - 1) (GquadB Bs rp rm ε q j x y a' b'),
      signCost d q S lo hi (q * n - 1) (GquadB Bs rp rm ε q j x y a' b')⟩).val =
    SignType.sign (ev (psiB Bs rp rm ε q j t) x * ev (psiB Bs rp rm ε q j t) y -
        2 * (ev (psiB Bs rp rm ε q j t) a' * ev (psiB Bs rp rm ε q j t) b'))
  split_ifs with hh
  · obtain ⟨hx, hy, ha, hb, hG⟩ := hh
    set G := GquadB Bs rp rm ε q j x y a' b' with hGdef
    have hGt := eval_GquadB Bs rp rm ε q j x y a' b' ht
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
    have hE : ∀ u : Fin n → ℤ, hitL ℓ0 lam0 V0 u (GvB Bs rp rm ε q j u) →
        |yL (bvecB Bs rp rm ε q j a P) u - LP.eval a (GvB Bs rp rm ε q j u)| ≤ e ∧
          |LP.eval a (GvB Bs rp rm ε q j u)| ≤ X0 := fun u hu =>
      ⟨yLB_err Bs rp rm ε q j a P hu.1, (abs_eval_le hS haS' _).trans (hit_X0 hS hu.2)⟩
    have hprod : ∀ u u' : Fin n → ℤ, hitL ℓ0 lam0 V0 u (GvB Bs rp rm ε q j u) →
        hitL ℓ0 lam0 V0 u' (GvB Bs rp rm ε q j u') →
        |yL (bvecB Bs rp rm ε q j a P) u * yL (bvecB Bs rp rm ε q j a P) u' -
          LP.eval a (GvB Bs rp rm ε q j u) * LP.eval a (GvB Bs rp rm ε q j u')| ≤ e * (2 * X0 + 1) := by
      intro u u' hu hu'
      obtain ⟨e1, b1⟩ := hE u hu
      obtain ⟨e2, b2⟩ := hE u' hu'
      set p := yL (bvecB Bs rp rm ε q j a P) u
      set p' := yL (bvecB Bs rp rm ε q j a P) u'
      set r := LP.eval a (GvB Bs rp rm ε q j u)
      set r' := LP.eval a (GvB Bs rp rm ε q j u')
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
    have h3 : |yL (bvecB Bs rp rm ε q j a P) x * yL (bvecB Bs rp rm ε q j a P) y -
        2 * (yL (bvecB Bs rp rm ε q j a P) a' * yL (bvecB Bs rp rm ε q j a P) b') - LP.eval a G| ≤
        1 / (8 * X0 ^ (q * n - 1)) := by
      rw [hGdef, eval_GquadB_q]
      have e3 : yL (bvecB Bs rp rm ε q j a P) x * yL (bvecB Bs rp rm ε q j a P) y -
          2 * (yL (bvecB Bs rp rm ε q j a P) a' * yL (bvecB Bs rp rm ε q j a P) b') -
          (LP.eval a (GvB Bs rp rm ε q j x) * LP.eval a (GvB Bs rp rm ε q j y) -
            2 * (LP.eval a (GvB Bs rp rm ε q j a') * LP.eval a (GvB Bs rp rm ε q j b'))) =
          (yL (bvecB Bs rp rm ε q j a P) x * yL (bvecB Bs rp rm ε q j a P) y -
            LP.eval a (GvB Bs rp rm ε q j x) * LP.eval a (GvB Bs rp rm ε q j y)) -
          2 * (yL (bvecB Bs rp rm ε q j a P) a' * yL (bvecB Bs rp rm ε q j a P) b' -
            LP.eval a (GvB Bs rp rm ε q j a') * LP.eval a (GvB Bs rp rm ε q j b')) := by ring
      rw [e3]
      have hX0m : (0 : ℚ) < X0 ^ (q * n - 1) := by positivity
      calc _ ≤ e * (2 * X0 + 1) + 2 * (e * (2 * X0 + 1)) := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul]; norm_num; linarith
        _ = 3 * e * (2 * X0 + 1) := by ring
        _ ≤ 1 / (8 * X0 ^ (q * n - 1)) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
    have h4 := (show ((|yL (bvecB Bs rp rm ε q j a P) x * yL (bvecB Bs rp rm ε q j a P) y -
        2 * (yL (bvecB Bs rp rm ε q j a P) a' * yL (bvecB Bs rp rm ε q j a P) b') - LP.eval a G| : ℚ) : ℝ) ≤
        ((1 / (8 * X0 ^ (q * n - 1)) : ℚ) : ℝ) by exact_mod_cast h3)
    rw [← eval_cast]
    push_cast at h4 ⊢
    exact h4
  · exact signOf_spec hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS _
      (eval_GquadB Bs rp rm ε q j x y a' b' ht)

/-! ### The balanced cheap oracle of the runner (`σ ψ_B`, bracket `[0, S]`) -/

/-- **The balanced cheap cached oracle of `σ ψ_B`**: basis values `cv`, hit range `V₀`, charge `cq`. -/
def rawOAB (fch : List ℤ) (S : ℕ) (Bs : List (Mat n)) (ℓ0 lam0 V0 cq : ℕ) (cv : Fin n → ℚ) (rp rm : Fin n)
    (sg ε : ℤ) (j : ℕ) : Accel.RawO n :=
  if sg = 1 then apxRawB fch n (qW n) (S : ℚ) 0 (S : ℚ) ℓ0 lam0 V0 cq cv Bs rp rm ε j
  else Accel.RawO.neg (apxRawB fch n (qW n) (S : ℚ) 0 (S : ℚ) ℓ0 lam0 V0 cq cv Bs rp rm ε j)

/-- The basis values of the grid point `(r₊, r₋, ε, j)` at the point `a`. -/
def bvecSB (Bs : List (Mat n)) (rp rm : Fin n) (ε : ℤ) (j : ℕ) (a : ℚ) (P : ℕ) : Fin n → ℚ :=
  bvecB Bs rp rm ε (qW n) j a P

/-- **The exact balanced cheap oracles at a seed**: one `t` with `t^{2n+1} = ρ`, and for every grid point with
`sg = ±1` an exact oracle of `sg • ψ_B` whose raw part is `rawOAB` at the point `rootAS`. -/
theorem oracle_data_apxB {Q L U : Mat n} (sd : SpectralData Q) (hgram : Lᵀ * companion Q * L = U)
    (hU : IsUnitri U) (hcox : coxeter Q * L = L * reflProd (U + Uᵀ) simple) {β : ℕ}
    (hβ : ∀ i k, |U i k| ≤ (β : ℤ)) {ℓ0 lam0 V0 cq P : ℕ}
    (hP : 24 * (n : ℚ) * V0 * (2 * ((lam0 : ℚ) * ((Sb n β : ℕ) : ℚ) ^ ℓ0) + 1) *
      ((lam0 : ℚ) * ((Sb n β : ℕ) : ℚ) ^ ℓ0) ^ (qW n * n - 1) ≤ 2 ^ P) :
    ∃ t : ℝ, 0 < t ∧ t ^ (2 * n + 1) = sd.ρ ∧
      ∀ (rp rm : Fin n) (sg ε : ℤ) (j : ℕ), (sg = 1 ∨ sg = -1) →
        ∃ O : Accel.Oracle ((sg : ℝ) • psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j t),
          O.toRawO = rawOAB (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β)
            (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val ℓ0 lam0 V0 cq
            (bvecSB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j
              (rootAS (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (Sb n β) ℓ0 lam0) P) rp rm sg ε j := by
  obtain ⟨t, ht, htq, hhi, hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, hS, hc⟩ := seed_hyps sd hgram hU hcox hβ
  refine ⟨t, ht, htq, fun rp rm sg ε j hsg => ?_⟩
  have hq : 0 < qW n := by unfold qW; omega
  have htq' : t ^ qW n = sd.ρ := htq
  obtain ⟨haS, hat⟩ := rootA_spec (fch := LinAlg.berk n (reflProd (U + Uᵀ) simple)) (d := n)
    (S := ((Sb n β : ℕ) : ℚ)) (lo := 0) (hi := ((Sb n β : ℕ) : ℚ)) hq hmon hdeg hroot hdom ht htq' le_rfl
    (by simp [ht.le]) hhi le_rfl (qW n * n - 1) ℓ0 lam0
  set R := apxRawB (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (qW n) ((Sb n β : ℕ) : ℚ) 0 ((Sb n β : ℕ) : ℚ)
    ℓ0 lam0 V0 cq (bvecB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j
      (rootA (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (qW n) ((Sb n β : ℕ) : ℚ) 0 ((Sb n β : ℕ) : ℚ)
        (qW n * n - 1) ℓ0 lam0) P) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j with hR
  have hl : ∀ v, (R.lin v).val = SignType.sign (ev (psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε
      (qW n) j t) v) := fun v =>
    apxRawB_lin_spec hq hmon hdeg hroot hdom ht htq' _ hw0 hw hS hc le_rfl (by simp [ht.le]) hhi le_rfl haS hat hP v
  have hqd : ∀ x y a b, (R.quad x y a b).val = SignType.sign
      (ev (psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j t) x *
        ev (psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j t) y -
        2 * (ev (psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j t) a *
          ev (psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j t) b)) := fun x y a b =>
    apxRawB_quad_spec hq hmon hdeg hroot hdom ht htq' _ hw0 hw hS hc le_rfl (by simp [ht.le]) hhi le_rfl haS hat hP
      x y a b
  let O : Accel.Oracle (psiB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j t) :=
    ⟨R, hl, hqd⟩
  rcases hsg with rfl | rfl
  · refine ⟨⟨O.toRawO, fun v => ?_, fun x y a b => ?_⟩, ?_⟩
    · simp only [Int.cast_one, one_smul]; exact O.lin_spec v
    · simp only [Int.cast_one, one_smul]; exact O.quad_spec x y a b
    · simp only [rawOAB]; rfl
  · refine ⟨⟨(Accel.Oracle.neg O).toRawO, fun v => ?_, fun x y a b => ?_⟩, ?_⟩
    · simp only [Int.cast_neg, Int.cast_one, neg_one_smul]; exact (Accel.Oracle.neg O).lin_spec v
    · simp only [Int.cast_neg, Int.cast_one, neg_one_smul]; exact (Accel.Oracle.neg O).quad_spec x y a b
    · simp only [rawOAB, if_neg (show (-1 : ℤ) ≠ 1 by decide), Accel.Oracle.neg_toRawO]; rfl

/-! ### Hits and per-query costs -/

section Oracle

variable {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) {rp rm : Fin n} {sg ε : ℤ} {j : ℕ}
  (hε : |ε| ≤ 1) (hj : j ≤ 2 * n)

include hU hε hj in
/-- A balanced linear query on vectors with entries `≤ V₀` is a cache hit (`ℓ₀ = ellB n`, `λ₀ = lamV n β V₀`). -/
lemma hit_GvB {V0 : ℕ} {v : Vec n} (hv : Accel.Small V0 v) :
    cacheHit (ellB n) (lamV n β V0) (GvB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j v) := by
  constructor
  · exact GvB_length_le (length_adjC _) rp rm ε hj v
  · have h := GvB_lnorm (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j hv
      (fun k r a => abs_adjC_le hU k r a) hε
    rw [length_adjC] at h
    refine h.trans ?_
    unfold lamV
    rcases Nat.eq_zero_or_pos (Exact.gW n n V0 (betaB n β)) with h0 | h0
    · simp [h0]
    · have : (1 : ℤ) ≤ Exact.gW n n V0 (betaB n β) := by exact_mod_cast h0
      push_cast; nlinarith

include hU hε hj in
/-- A balanced quadratic query on vectors with entries `≤ V₀` is a cache hit. -/
lemma hit_GquadB {V0 : ℕ} {x y a b : Vec n} (hx : Accel.Small V0 x) (hy : Accel.Small V0 y)
    (ha : Accel.Small V0 a) (hb : Accel.Small V0 b) :
    cacheHit (ellB n) (lamV n β V0)
      (GquadB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j x y a b) := by
  constructor
  · exact GquadB_length_le (length_adjC _) rp rm ε hj x y a b
  · have h := GquadB_lnorm (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j hx hy ha hb
      (fun k r a => abs_adjC_le hU k r a) hε
    rw [length_adjC] at h
    unfold lamV
    push_cast; exact h

include hU hε hj in
/-- **A balanced linear query on `Small V₀` costs the charge `cq`.** -/
theorem cost_rawOAB_lin {V0 cq : ℕ} (cv : Fin n → ℚ) (v : Vec n) (hv : Accel.Small V0 v) :
    ((rawOAB (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      (ellB n) (lamV n β V0) V0 cq cv rp rm sg ε j).lin v).cost = cq := by
  have hh : hitL (ellB n) (lamV n β V0) V0 v
      (GvB (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j v) := ⟨hv, hit_GvB hU hε hj hv⟩
  have key : ((apxRawB (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (ellB n)
      (lamV n β V0) V0 cq cv (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j).lin v).cost = cq := by
    show (if _ then _ else _ : Costed SignType).cost = _
    rw [if_pos hh]
  unfold rawOAB
  by_cases hsg : sg = 1
  · rw [if_pos hsg]; exact key
  · rw [if_neg hsg]; exact key

include hU hε hj in
/-- **A balanced quadratic query on `Small V₀` costs the charge `cq`.** -/
theorem cost_rawOAB_quad {V0 cq : ℕ} (cv : Fin n → ℚ) (x y a b : Vec n) (hx : Accel.Small V0 x)
    (hy : Accel.Small V0 y) (ha : Accel.Small V0 a) (hb : Accel.Small V0 b) :
    ((rawOAB (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      (ellB n) (lamV n β V0) V0 cq cv rp rm sg ε j).quad x y a b).cost = cq := by
  have hh : hitQB (ellB n) (lamV n β V0) V0 (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j x y a b :=
    ⟨⟨hx, hit_GvB hU hε hj hx⟩, ⟨hy, hit_GvB hU hε hj hy⟩, ⟨ha, hit_GvB hU hε hj ha⟩, ⟨hb, hit_GvB hU hε hj hb⟩,
      hit_GquadB hU hε hj hx hy ha hb⟩
  have key : ((apxRawB (LinAlg.berk n (reflProd (U + Uᵀ) simple)) n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (ellB n)
      (lamV n β V0) V0 cq cv (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε j).quad x y a b).cost = cq := by
    show (if _ then _ else _ : Costed SignType).cost = _
    rw [if_pos hh]
  unfold rawOAB
  by_cases hsg : sg = 1
  · rw [if_pos hsg]; exact key
  · rw [if_neg hsg]; exact key

end Oracle

end QuiverMutation.E2E.A
