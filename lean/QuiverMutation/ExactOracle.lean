import QuiverMutation.ListPoly
import QuiverMutation.ExactRoot
import QuiverMutation.ExactSearch
import QuiverMutation.ExactSign
import QuiverMutation.Functional
import QuiverMutation.AccelImpl

/-!
# The concrete exact oracle, part 1: bracketing `t = ρ^{1/q}`

`rootTest f d q m`: `m > 0` and all coefficients of `f(m^q + X)` up to degree `d` are positive. Here `f` is the
integer coefficient list of a monic real-rooted-dominant polynomial of degree `d` (the characteristic
polynomial of the Coxeter matrix, from `LinAlg`).
* `rootTest_iff`: `rootTest f d q m = true ↔ t < m`, where `t^q = ρ` and `ρ` is a root dominating the real
  parts of all roots (`ExactRoot.dominance_test`).
* `bracket_spec`: `k` bisection steps from `[lo, hi] ∋ t` give a bracket of width `(hi − lo)/2^k`.
-/

namespace QuiverMutation

namespace Exact

open Polynomial Matrix

/-- The dominance test at `m^q`. -/
def rootTest (f : List ℤ) (d q : ℕ) (m : ℚ) : Bool :=
  decide (0 < m) && (List.range (d + 1)).all fun k =>
    decide (0 < (LP.shift (m ^ q) (f.map (Int.cast : ℤ → ℚ))).getD k 0)

/-- The real polynomial of an integer coefficient list. -/
noncomputable def realPoly (f : List ℤ) : ℝ[X] := (LP.toPoly f).map (Int.castRingHom ℝ)

lemma coeff_shift_real (f : List ℤ) (b : ℚ) (k : ℕ) :
    ((realPoly f).comp (C (b : ℝ) + X)).coeff k =
      ((LP.shift b (f.map (Int.cast : ℤ → ℚ))).getD k 0 : ℝ) := by
  have h1 : (LP.toPoly (LP.shift b (f.map (Int.cast : ℤ → ℚ)))).map (algebraMap ℚ ℝ) =
      (realPoly f).comp (C (b : ℝ) + X) := by
    rw [LP.toPoly_shift, Polynomial.map_comp, Polynomial.map_add, map_C, map_X, ← LP.toPoly_map]
    unfold realPoly
    rw [← LP.toPoly_map, List.map_map]
    rfl
  rw [← h1, coeff_map, LP.coeff_toPoly]
  rfl

/-- **The root test is exact.** -/
theorem rootTest_iff {f : List ℤ} {d q : ℕ} (hq : 0 < q) (hmon : (realPoly f).Monic)
    (hdeg : (realPoly f).natDegree = d) {ρ : ℝ} (hρ : (realPoly f).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly f) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (m : ℚ) : rootTest f d q m = true ↔ t < m := by
  unfold rootTest
  by_cases hm : (0 : ℚ) < m
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [decide_eq_true hm, Bool.true_and, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    have hcomp : ((realPoly f).comp (C ((m ^ q : ℚ) : ℝ) + X)).natDegree = d := by
      rw [natDegree_comp, hdeg]
      have : (C ((m ^ q : ℚ) : ℝ) + X).natDegree = 1 := by rw [add_comm]; exact natDegree_X_add_C _
      rw [this, mul_one]
    have hdt := dominance_test hmon hρ hdom (((m ^ q : ℚ) : ℝ))
    have hiff : (∀ k, k < d + 1 → 0 < (LP.shift (m ^ q) (f.map (Int.cast : ℤ → ℚ))).getD k 0) ↔
        CoeffPos ((realPoly f).comp (C ((m ^ q : ℚ) : ℝ) + X)) := by
      unfold CoeffPos
      rw [hcomp]
      constructor
      · intro h k hk
        rw [coeff_shift_real]; exact_mod_cast h k (by omega)
      · intro h k hk
        have := h k (by omega)
        rw [coeff_shift_real] at this; exact_mod_cast this
    rw [hiff, hdt, ← htq]
    push_cast
    exact pow_lt_pow_iff_left₀ ht.le hmR.le hq.ne'
  · simp only [decide_eq_false hm, Bool.false_and, Bool.false_eq_true, false_iff, not_lt]
    push Not at hm
    have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    linarith

/-- **The bracket.** -/
theorem bracket_spec {f : List ℤ} {d q : ℕ} (hq : 0 < q) (hmon : (realPoly f).Monic)
    (hdeg : (realPoly f).natDegree = d) {ρ : ℝ} (hρ : (realPoly f).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly f) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (k : ℕ) {lo hi : ℚ} (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) :
    ((bisect (rootTest f d q) lo hi k).1 : ℝ) ≤ t ∧ t < (bisect (rootTest f d q) lo hi k).2 ∧
      (bisect (rootTest f d q) lo hi k).2 - (bisect (rootTest f d q) lo hi k).1 = (hi - lo) / 2 ^ k :=
  bisect_spec (fun m => rootTest_iff hq hmon hdeg hρ hdom ht htq m) k lo hi hlo hhi

/-! ### Bounds for coefficient lists -/

lemma natDegree_toPoly_le : ∀ l : List ℤ, (LP.toPoly l).natDegree ≤ l.length
  | [] => by simp
  | a :: l => by
    have ih := natDegree_toPoly_le l
    simp only [LP.toPoly_cons, List.length_cons]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_mul_le).trans ?_
    have : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
    omega

/-- The `ℓ¹` norm of a coefficient list. -/
def lnorm (l : List ℤ) : ℤ := (l.map fun x => |x|).sum

lemma sum_getD_abs : ∀ l : List ℤ, ∑ i ∈ Finset.range l.length, |((l.getD i 0 : ℤ) : ℝ)| = (lnorm l : ℝ)
  | [] => by simp [lnorm]
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_getD_abs l]
    simp [lnorm, add_comm]

lemma norm1_toPoly_le (l : List ℤ) : norm1 (LP.toPoly l) ≤ (lnorm l : ℝ) := by
  rw [← sum_getD_abs]
  unfold norm1
  simp only [LP.coeff_toPoly]
  rcases Nat.lt_or_ge (LP.toPoly l).natDegree l.length with h | h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      (fun _ _ _ => abs_nonneg _)
  · rw [← Finset.sum_range_add_sum_Ico _ (show l.length ≤ (LP.toPoly l).natDegree + 1 by omega)]
    have : ∑ i ∈ Finset.Ico l.length ((LP.toPoly l).natDegree + 1), |((l.getD i 0 : ℤ) : ℝ)| = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [List.getD_eq_default _ _ (by simp at hi; omega)]; simp
    rw [this, add_zero]

/-! ### The sign oracle with bounds -/

variable {n : ℕ}

/-- `sign_oracle` with upper bounds `X ≥ ‖G‖₁ S^{deg G}` and `D ≥ deg G`. -/
theorem sign_oracle_bd (q : ℕ) (hq : 0 < q) (c : Matrix (Fin n) (Fin n) ℤ) {ρ t : ℝ} (htq : t ^ q = ρ)
    {v : Fin n → ℝ} (hv0 : v ≠ 0) (hv : (c.map (algebraMap ℤ ℝ)) *ᵥ v = ρ • v)
    {S : ℝ} (hS : 1 ≤ S) (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (G : ℤ[X]) (hG : G ≠ 0) {X D : ℝ}
    (hX : norm1 G * S ^ G.natDegree ≤ X) (hD : (G.natDegree : ℝ) ≤ D) {a : ℝ}
    (ha : |a| ≤ S) (ht : |t| ≤ S) (hprec : D * X * |a - t| < (1 / X ^ (q * n - 1)) / 4) :
    (aeval t G = 0 ↔ |aeval a G| < (1 / X ^ (q * n - 1)) / 2) ∧
      (aeval t G ≠ 0 → (0 < aeval a G ↔ 0 < aeval t G)) := by
  have hX1 : 1 ≤ norm1 G * S ^ G.natDegree :=
    one_le_mul_of_one_le_of_one_le (norm1_ge_one hG) (one_le_pow₀ hS)
  have hXX : 1 ≤ X := hX1.trans hX
  have hXm : 0 < X ^ (q * n - 1) := by positivity
  refine sign_decide (by positivity) (fun h0 => ?_) ?_
  · have h1 := liouville_t q hq c htq hv0 hv hS hc G h0
    have h2 : (norm1 G * S ^ G.natDegree) ^ (q * n - 1) ≤ X ^ (q * n - 1) :=
      pow_le_pow_left₀ (by linarith) hX _
    rw [one_div, inv_le_iff_one_le_mul₀ hXm]
    nlinarith [abs_nonneg (aeval t G)]
  · refine (eval_sub_le G hS ha ht).trans_lt (lt_of_le_of_lt ?_ hprec)
    have hn1 : 0 ≤ norm1 G := by unfold norm1; positivity
    have hD0 : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have hat : 0 ≤ |a - t| := abs_nonneg _
    have : (G.natDegree : ℝ) * (norm1 G * S ^ G.natDegree) ≤ D * X :=
      mul_le_mul hD hX (by positivity) (hD0.trans hD)
    nlinarith

/-! ### The descent functional and its query polynomials -/

/-- The descent functional from the adjugate data `B_k`, rows `r₊`, `r₋` and relative sign `ε`, at `t`:
`ψ(e_a) = Σ_k ((B_k)_{r₊a} t^{qk+j} + ε (B_k)_{r₋a} t^{-(qk+j)})`, that is `s λ₊ + ε s⁻¹ λ₋` with `s = t^j`,
`ρ = t^q` and `λ±` rows of `adj(ρ^{±1} I − Φ)`. -/
noncomputable def psiF (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (t : ℝ) :
    Fin n → ℝ :=
  fun a => ∑ k ∈ Finset.range Bs.length,
    (((Bs.getD k 0) rp a : ℝ) * t ^ (q * k + j) + (ε : ℝ) * ((Bs.getD k 0) rm a : ℝ) * (t ^ (q * k + j))⁻¹)

/-- The integer weight `w_k = Σ_a v_a (B_k)_{ra}`. -/
def wt (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (r : Fin n) (v : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ a, v a * (Bs.getD k 0) r a

/-- The monomial `c X^e`. -/
def mono (e : ℕ) (c : ℤ) : List ℤ := List.replicate e 0 ++ [c]

lemma eval_mono {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) (c : ℤ) :
    ∀ e : ℕ, LP.eval x (mono e c) = algebraMap ℤ S c * x ^ e
  | 0 => by simp [mono, LP.eval]
  | e + 1 => by
    have := eval_mono x c e
    simp only [mono, List.replicate_succ, List.cons_append] at this ⊢
    simp only [LP.eval, map_zero, zero_add] at this ⊢
    rw [this]; ring

lemma eval_add {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) (l m : List ℤ) :
    LP.eval x (LP.add l m) = LP.eval x l + LP.eval x m := by
  rw [LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_add, map_add]

/-- Sums of lists. -/
def sumL (F : ℕ → List ℤ) : ℕ → List ℤ
  | 0 => []
  | m + 1 => LP.add (F m) (sumL F m)

lemma eval_sumL {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) (F : ℕ → List ℤ) :
    ∀ m, LP.eval x (sumL F m) = ∑ k ∈ Finset.range m, LP.eval x (F k)
  | 0 => by simp [sumL, LP.eval]
  | m + 1 => by rw [sumL, eval_add, eval_sumL x F m, Finset.sum_range_succ, add_comm]

/-- The exponent shift `N = q (len − 1) + j`. -/
def Nsh (len q j : ℕ) : ℕ := q * (len - 1) + j

/-- **The query polynomial** `G_v = Σ_k (w⁺_k X^{N + qk + j} + ε w⁻_k X^{N − (qk + j)})`, with
`G_v(t) = t^N ψ(v)`. -/
def Gv (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (v : Fin n → ℤ) : List ℤ :=
  sumL (fun k => LP.add (mono (Nsh Bs.length q j + (q * k + j)) (wt Bs rp v k))
    (mono (Nsh Bs.length q j - (q * k + j)) (ε * wt Bs rm v k))) Bs.length

lemma eval_Gv (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (v : Fin n → ℤ)
    {t : ℝ} (ht : 0 < t) :
    LP.eval t (Gv Bs rp rm ε q j v) = t ^ Nsh Bs.length q j * ev (psiF Bs rp rm ε q j t) v := by
  unfold Gv
  rw [eval_sumL]
  have hterm : ∀ k ∈ Finset.range Bs.length,
      LP.eval t (LP.add (mono (Nsh Bs.length q j + (q * k + j)) (wt Bs rp v k))
        (mono (Nsh Bs.length q j - (q * k + j)) (ε * wt Bs rm v k))) =
      t ^ Nsh Bs.length q j * ((wt Bs rp v k : ℝ) * t ^ (q * k + j) +
        (ε : ℝ) * (wt Bs rm v k : ℝ) * (t ^ (q * k + j))⁻¹) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    have hle : q * k + j ≤ Nsh Bs.length q j := by
      unfold Nsh; have : k ≤ Bs.length - 1 := by omega
      nlinarith
    rw [eval_add, eval_mono, eval_mono]
    have htp : t ^ (q * k + j) ≠ 0 := pow_ne_zero _ ht.ne'
    have e1 : t ^ (Nsh Bs.length q j - (q * k + j)) = t ^ Nsh Bs.length q j * (t ^ (q * k + j))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ htp, ← pow_add, Nat.sub_add_cancel hle]
    rw [pow_add, e1]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  unfold ev psiF wt
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-! ### The linear oracle -/

lemma bisect_bounds (test : ℚ → Bool) : ∀ (k : ℕ) (lo hi : ℚ), lo ≤ hi →
    lo ≤ (bisect test lo hi k).1 ∧ (bisect test lo hi k).2 ≤ hi := by
  intro k
  induction k with
  | zero => intro lo hi _; simp [bisect]
  | succ k ih =>
    intro lo hi h
    simp only [bisect]
    split_ifs
    · obtain ⟨h1, h2⟩ := ih lo ((lo + hi) / 2) (by linarith); exact ⟨h1, by linarith⟩
    · obtain ⟨h1, h2⟩ := ih ((lo + hi) / 2) hi (by linarith); exact ⟨by linarith, h2⟩

lemma eval_cast (a : ℚ) : ∀ l : List ℤ, ((LP.eval a l : ℚ) : ℝ) = LP.eval (a : ℝ) l
  | [] => by simp [LP.eval]
  | b :: l => by simp [LP.eval, eval_cast a l]

lemma eval_eq_zero_of_all (x : ℝ) : ∀ l : List ℤ, l.all (· == 0) = true → LP.eval x l = 0
  | [] => fun _ => by simp [LP.eval]
  | b :: l => fun h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [LP.eval, h.1, eval_eq_zero_of_all x l h.2]

lemma toPoly_ne_zero_of_not_all : ∀ l : List ℤ, l.all (· == 0) = false → LP.toPoly l ≠ 0
  | [] => fun h => by simp at h
  | b :: l => fun h hz => by
    have h0 : (LP.toPoly (b :: l)).coeff 0 = b := by rw [LP.coeff_toPoly]; simp
    have hsucc : ∀ k, (LP.toPoly l).coeff k = (LP.toPoly (b :: l)).coeff (k + 1) := fun k => by
      rw [LP.coeff_toPoly, LP.coeff_toPoly]; simp
    rw [hz] at h0 hsucc
    simp only [List.all_cons, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    rcases h with hb | hl
    · exact hb (by simpa using h0.symm)
    · exact toPoly_ne_zero_of_not_all l hl (Polynomial.ext fun k => by simpa using hsucc k)

/-- **The exact sign of `G(t)`**, for an integer coefficient list `G`. `fch` is the characteristic polynomial
(degree `d`), `[lo, hi] ∋ t` a bracket, `S` a bound for `|t|` and the row sums, `m = q·n − 1`. -/
def signOf (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m : ℕ) (G : List ℤ) : SignType :=
  if G.all (· == 0) then 0
  else
    let X : ℚ := (lnorm G : ℚ) * S ^ G.length
    let L : ℚ := 1 / X ^ m
    let k := Nat.size ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat) + 1
    let a := (bisect (rootTest fch d q) lo hi k).1
    let y : ℚ := LP.eval a G
    if |y| < L / 2 then 0 else if 0 < y then 1 else -1

/-- **`signOf` is exact**: if `G(t) = t^M · V`, it returns the sign of `V`. -/
theorem signOf_spec {fch : List ℤ} {d q : ℕ} (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) {t : ℝ} (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) {S lo hi : ℚ} (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    (G : List ℤ) {M : ℕ} {V : ℝ} (hGt : LP.eval t G = t ^ M * V) :
    signOf fch d q S lo hi (q * n - 1) G = SignType.sign V := by
  unfold signOf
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
  have hGne := toPoly_ne_zero_of_not_all G (by simpa using hall)
  -- the bounds and the precision
  set X : ℚ := (lnorm G : ℚ) * S ^ G.length with hX
  set L : ℚ := 1 / X ^ (q * n - 1) with hL
  set k := Nat.size ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat) + 1 with hk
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
  obtain ⟨h1, h2, h3⟩ := bracket_spec hq hmon hdeg hρ hdom ht htq k hlo hhi
  set a := (bisect (rootTest fch d q) lo hi k).1
  set b := (bisect (rootTest fch d q) lo hi k).2
  have hat : |(a : ℝ) - t| ≤ (hi - lo) / 2 ^ k := by
    have : ((b : ℝ) - a) = ((hi - lo) / 2 ^ k : ℚ) := by rw [← h3]; push_cast; ring
    rw [abs_le]; push_cast at this; constructor <;> linarith
  have hprec : (G.length : ℝ) * X * |(a : ℝ) - t| < (1 / (X : ℝ) ^ (q * n - 1)) / 4 := by
    have hpow : ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat : ℝ) < 2 ^ k := by
      have := Nat.lt_size_self ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat)
      have h2k : 2 ^ Nat.size ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat) < 2 ^ k := by
        rw [hk]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      exact_mod_cast this.trans h2k
    have hceil : ((hi - lo) * 4 * G.length * X / L : ℚ) ≤ (⌈(hi - lo) * 4 * G.length * X / L⌉).toNat := by
      have := Int.le_ceil ((hi - lo) * 4 * G.length * X / L)
      exact_mod_cast (this.trans (by exact_mod_cast (Int.self_le_toNat _)))
    have hq' : ((hi - lo) * 4 * G.length * X / L : ℝ) < 2 ^ k := by
      have := (show (((hi - lo) * 4 * G.length * X / L : ℚ) : ℝ) ≤
        ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat : ℝ) by exact_mod_cast hceil).trans_lt hpow
      push_cast at this ⊢; exact this
    have hL' : ((L : ℚ) : ℝ) = 1 / (X : ℝ) ^ (q * n - 1) := by rw [hL]; push_cast; ring
    have hLR : (0 : ℝ) < L := by exact_mod_cast hLq
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hlen : (0 : ℝ) ≤ G.length := Nat.cast_nonneg _
    have hXR0 : (0 : ℝ) ≤ X := by linarith
    calc (G.length : ℝ) * X * |(a : ℝ) - t| ≤ G.length * X * ((hi - lo) / 2 ^ k) :=
          mul_le_mul_of_nonneg_left hat (by positivity)
      _ < L / 4 := by
          rw [div_lt_iff₀ hLR] at hq'
          rw [mul_div_assoc', div_lt_iff₀ h2k]
          nlinarith
      _ = (1 / (X : ℝ) ^ (q * n - 1)) / 4 := by rw [hL']
  have haS : |(a : ℝ)| ≤ S := by
    have hlohi : lo ≤ hi := by exact_mod_cast (hlo.trans hhi.le)
    have ha0 : (0 : ℝ) ≤ a := by
      have := (bisect_bounds (rootTest fch d q) k lo hi hlohi).1
      exact_mod_cast hlo0.trans this
    rw [abs_of_nonneg ha0]
    have : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
    linarith
  have htS : |t| ≤ S := by
    rw [abs_of_pos ht]; have : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
    linarith
  obtain ⟨hz, hs⟩ := sign_oracle_bd q hq c htq hw0 hw hSR hc (LP.toPoly G) hGne hXR
    (show ((LP.toPoly G).natDegree : ℝ) ≤ G.length by exact_mod_cast natDegree_toPoly_le G) haS htS hprec
  have hya : ((LP.eval a G : ℚ) : ℝ) = aeval (a : ℝ) (LP.toPoly G) := by
    rw [eval_cast, LP.eval_eq]
  have hyt : aeval t (LP.toPoly G) = t ^ M * V := by
    rw [← LP.eval_eq]; exact hGt
  have hLR' : (((L / 2 : ℚ)) : ℝ) = (1 / (X : ℝ) ^ (q * n - 1)) / 2 := by rw [hL]; push_cast; ring
  by_cases hsmall : |LP.eval a G| < L / 2
  · rw [if_pos hsmall]
    have hsR : |aeval (a : ℝ) (LP.toPoly G)| < (1 / (X : ℝ) ^ (q * n - 1)) / 2 := by
      rw [← hya, ← hLR']; exact_mod_cast hsmall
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
      rw [← hya, ← hLR'] at this
      exact_mod_cast this
    have hsgn := hs hnz
    rw [hyt] at hnz hsgn
    have hpsi0 : V ≠ 0 := fun h => hnz (by rw [h, mul_zero])
    have hpos_iff : 0 < V ↔ 0 < t ^ M * V :=
      ⟨fun h => mul_pos htN h, fun h => pos_of_mul_pos_right h htN.le⟩
    by_cases hy : 0 < LP.eval a G
    · rw [if_pos hy]
      have hyR : 0 < aeval (a : ℝ) (LP.toPoly G) := by rw [← hya]; exact_mod_cast hy
      have : 0 < V := hpos_iff.2 (hsgn.1 hyR)
      rw [sign_pos this]
    · rw [if_neg hy]
      have hyR : ¬ 0 < aeval (a : ℝ) (LP.toPoly G) := by rw [← hya]; exact_mod_cast hy
      have : ¬ 0 < V := fun h => hyR (hsgn.2 (hpos_iff.1 h))
      have hneg : V < 0 := lt_of_le_of_ne (not_lt.1 this) hpsi0
      rw [sign_neg hneg]


/-- **The linear oracle**: the exact sign of `ψ(v)`. -/
def linOracle (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m : ℕ) (Bs : List (Matrix (Fin n) (Fin n) ℤ))
    (rp rm : Fin n) (ε : ℤ) (j : ℕ) (v : Fin n → ℤ) : SignType :=
  signOf fch d q S lo hi m (Gv Bs rp rm ε q j v)

/-- The query polynomial of the thick test: `G_x G_y − 2 G_a G_b`. -/
def Gquad (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (x y a b : Fin n → ℤ) : List ℤ :=
  LP.add (LP.mul (Gv Bs rp rm ε q j x) (Gv Bs rp rm ε q j y)) (LP.scale (-2) (LP.mul (Gv Bs rp rm ε q j a) (Gv Bs rp rm ε q j b)))

/-- **The quadratic oracle**: the exact sign of `ψ(x)ψ(y) − 2ψ(a)ψ(b)`. -/
def quadOracle (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m : ℕ) (Bs : List (Matrix (Fin n) (Fin n) ℤ))
    (rp rm : Fin n) (ε : ℤ) (j : ℕ) (x y a b : Fin n → ℤ) : SignType :=
  signOf fch d q S lo hi m (Gquad Bs rp rm ε q j x y a b)

lemma eval_Gquad (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (x y a b : Fin n → ℤ)
    {t : ℝ} (ht : 0 < t) :
    LP.eval t (Gquad Bs rp rm ε q j x y a b) = t ^ (2 * Nsh Bs.length q j) *
      (ev (psiF Bs rp rm ε q j t) x * ev (psiF Bs rp rm ε q j t) y -
        2 * (ev (psiF Bs rp rm ε q j t) a * ev (psiF Bs rp rm ε q j t) b)) := by
  have hm : ∀ l m : List ℤ, LP.eval t (LP.mul l m) = LP.eval t l * LP.eval t m := fun l m => by
    rw [LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_mul, map_mul]
  have hs : ∀ (c : ℤ) (l : List ℤ), LP.eval t (LP.scale c l) = c * LP.eval t l := fun c l => by
    rw [LP.eval_eq, LP.eval_eq, LP.toPoly_scale, map_mul, aeval_C]; simp
  unfold Gquad
  rw [eval_add, hm, hs, hm, eval_Gv _ _ _ _ _ _ _ ht, eval_Gv _ _ _ _ _ _ _ ht, eval_Gv _ _ _ _ _ _ _ ht,
    eval_Gv _ _ _ _ _ _ _ ht]
  push_cast; ring

/-! ### The oracle of the computable ACCEL-R -/

/-- The steps charged for one call of `signOf` on `G` (tick convention of `DecideCost`): `k` bisection steps,
each a Taylor shift of the degree-`d` polynomial at a rational of `O(q(k + log S))` bits, plus the evaluation
of `G` at a rational of `O(k + log S)` bits. -/
def signCost (d q : ℕ) (S lo hi : ℚ) (m : ℕ) (G : List ℤ) : ℕ :=
  let X : ℚ := (lnorm G : ℚ) * S ^ G.length
  let L : ℚ := 1 / X ^ m
  let k := Nat.size ((⌈(hi - lo) * 4 * G.length * X / L⌉).toNat) + 1
  let b := k + Nat.size ((⌈S⌉).toNat) + Nat.size (lnorm G).toNat + 2
  (k + 1) * (d + 2) ^ 2 * (q * (d + 1) * b) ^ 2 + (G.length + 1) ^ 2 * (G.length * b) ^ 2

variable (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n)
  (ε : ℤ) (j : ℕ)

/-- **The raw exact oracle**: the two costed sign procedures of `mkOracle`, with no hypotheses. It is defined on
every input; `mkOracle` adds the specification (`mkOracle_toRawO`). -/
def rawOracle : Accel.RawO n where
  lin v := ⟨linOracle fch d q S lo hi (q * n - 1) Bs rp rm ε j v,
    signCost d q S lo hi (q * n - 1) (Gv Bs rp rm ε q j v)⟩
  quad x y a b := ⟨quadOracle fch d q S lo hi (q * n - 1) Bs rp rm ε j x y a b,
    signCost d q S lo hi (q * n - 1) (Gquad Bs rp rm ε q j x y a b)⟩

/-- **The exact oracle for `ψ = psiF Bs rp rm ε q j t`.** -/
def mkOracle {t : ℝ} (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi)
    (hhiS : hi ≤ S) : Accel.Oracle (psiF Bs rp rm ε q j t) where
  lin v := ⟨linOracle fch d q S lo hi (q * n - 1) Bs rp rm ε j v,
    signCost d q S lo hi (q * n - 1) (Gv Bs rp rm ε q j v)⟩
  quad x y a b := ⟨quadOracle fch d q S lo hi (q * n - 1) Bs rp rm ε j x y a b,
    signCost d q S lo hi (q * n - 1) (Gquad Bs rp rm ε q j x y a b)⟩
  lin_spec v := signOf_spec hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS _
    (eval_Gv Bs rp rm ε q j v ht)
  quad_spec x y a b := signOf_spec hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi hhiS _
    (eval_Gquad Bs rp rm ε q j x y a b ht)

/-- The raw part of `mkOracle` is `rawOracle`. -/
lemma mkOracle_toRawO {t : ℝ} (hq : 0 < q) (hmon : (realPoly fch).Monic)
    (hdeg : (realPoly fch).natDegree = d) {ρ : ℝ} (hρ : (realPoly fch).IsRoot ρ)
    (hdom : ∀ μ : ℂ, aeval μ (realPoly fch) = 0 → μ.re ≤ ρ) (ht : 0 < t) (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi)
    (hhiS : hi ≤ S) :
    (mkOracle fch d q S lo hi Bs rp rm ε j hq hmon hdeg hρ hdom ht htq c hw0 hw hS hc hlo0 hlo hhi
      hhiS).toRawO = rawOracle fch d q S lo hi Bs rp rm ε j := rfl

end Exact

end QuiverMutation
