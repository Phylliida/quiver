import QuiverMutation.E2E.A_XDefs
import QuiverMutation.E2E.A_ClosedOracle

/-!
# E2E (A10): the query polynomials of the balanced grid

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A10). The balanced functional `Exact.psiB` (`A_XDefs.lean`) is
`ψ(e_a) = Σ_k ((B_k)_{r₊a} t^{qk+j} + ε (B_k)_{r₋a} t^{q(n−1−k)} t^{−j})`. Multiplied by `t^j` it is a polynomial in `t`
with nonnegative exponents only (`≤ q(len−1) + 2j`), so its query polynomial needs no shift (compare `Exact.Gv`, whose
degree is `2(q(len−1) + j)`):

* `GvB`: `G_v(t) = t^j ψ(v)` (`eval_GvB`), `GquadB = G_x G_y − 2 G_a G_b` (`eval_GquadB`: `t^{2j}(ψ(x)ψ(y) − 2ψ(a)ψ(b))`);
* sizes: `GvB_length`, `GquadB_length` (`≤ ellB n` at the runner's parameters), `GvB_lnorm` (`≤ gW`, as `Gv`),
  `GquadB_lnorm` (`≤ 3 gW²`);
* at rational points: linearity in the query vector (`eval_GvB_lin`) and products (`eval_GquadB_q`), for the cheap
  oracle.
-/

namespace QuiverMutation.E2E.A

open Matrix Polynomial Exact DecideW

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- **The balanced query polynomial** `G_v = Σ_k (w⁺_k X^{qk+2j} + ε w⁻_k X^{q(n−1−k)})`, with `G_v(t) = t^j ψ_B(v)`. -/
def GvB (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (v : Fin n → ℤ) : List ℤ :=
  sumL (fun k => LP.add (mono (q * k + 2 * j) (wt Bs rp v k)) (mono (q * (n - 1 - k)) (ε * wt Bs rm v k)))
    Bs.length

/-- The balanced quadratic query polynomial `G_x G_y − 2 G_a G_b`. -/
def GquadB (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (x y a b : Fin n → ℤ) :
    List ℤ :=
  LP.add (LP.mul (GvB Bs rp rm ε q j x) (GvB Bs rp rm ε q j y))
    (LP.scale (-2) (LP.mul (GvB Bs rp rm ε q j a) (GvB Bs rp rm ε q j b)))

/-! ### Evaluations -/

lemma eval_GvB_eq {S : Type*} [CommRing S] [Algebra ℤ S] (x : S) (Bs : List (Matrix (Fin n) (Fin n) ℤ))
    (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (v : Fin n → ℤ) :
    LP.eval x (GvB Bs rp rm ε q j v) = ∑ k ∈ Finset.range Bs.length,
      (algebraMap ℤ S (wt Bs rp v k) * x ^ (q * k + 2 * j) +
        algebraMap ℤ S (ε * wt Bs rm v k) * x ^ (q * (n - 1 - k))) := by
  unfold GvB
  rw [eval_sumL]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Exact.eval_add, eval_mono, eval_mono]

/-- **`G_v(t) = t^j ψ_B(v)`.** -/
lemma eval_GvB (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (v : Fin n → ℤ)
    {t : ℝ} (ht : 0 < t) :
    LP.eval t (GvB Bs rp rm ε q j v) = t ^ j * ev (psiB Bs rp rm ε q j t) v := by
  rw [eval_GvB_eq]
  have htj : t ^ j ≠ 0 := pow_ne_zero _ ht.ne'
  unfold ev psiB wt
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : ∀ m : ℕ, t ^ (q * m + 2 * j) = t ^ j * t ^ (q * m + j) := fun m => by rw [← pow_add]; ring_nf
  rw [e1]
  field_simp

lemma eval_GquadB (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (x y a b : Fin n → ℤ)
    {t : ℝ} (ht : 0 < t) :
    LP.eval t (GquadB Bs rp rm ε q j x y a b) = t ^ (2 * j) *
      (ev (psiB Bs rp rm ε q j t) x * ev (psiB Bs rp rm ε q j t) y -
        2 * (ev (psiB Bs rp rm ε q j t) a * ev (psiB Bs rp rm ε q j t) b)) := by
  have hm : ∀ l m : List ℤ, LP.eval t (LP.mul l m) = LP.eval t l * LP.eval t m := fun l m => by
    rw [LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_mul, map_mul]
  have hs : ∀ (c : ℤ) (l : List ℤ), LP.eval t (LP.scale c l) = c * LP.eval t l := fun c l => by
    rw [LP.eval_eq, LP.eval_eq, LP.toPoly_scale, map_mul, aeval_C]; simp
  unfold GquadB
  rw [Exact.eval_add, hm, hs, hm, eval_GvB _ _ _ _ _ _ _ ht, eval_GvB _ _ _ _ _ _ _ ht, eval_GvB _ _ _ _ _ _ _ ht,
    eval_GvB _ _ _ _ _ _ _ ht]
  push_cast; ring

/-- **Evaluations at a rational point are linear in the query vector.** -/
lemma eval_GvB_lin (a : ℚ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (v : Fin n → ℤ) :
    LP.eval a (GvB Bs rp rm ε q j v) = ∑ b, (v b : ℚ) * LP.eval a (GvB Bs rp rm ε q j (simple b)) := by
  simp only [eval_GvB_eq, wt_simple, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold wt
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma eval_GquadB_q (a : ℚ) (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (x y a' b' : Fin n → ℤ) :
    LP.eval a (GquadB Bs rp rm ε q j x y a' b') = LP.eval a (GvB Bs rp rm ε q j x) * LP.eval a (GvB Bs rp rm ε q j y) -
      2 * (LP.eval a (GvB Bs rp rm ε q j a') * LP.eval a (GvB Bs rp rm ε q j b')) := by
  have hm : ∀ l m : List ℤ, LP.eval a (LP.mul l m) = LP.eval a l * LP.eval a m := fun l m => by
    rw [LP.eval_eq, LP.eval_eq, LP.eval_eq, LP.toPoly_mul, map_mul]
  have hs : ∀ (c : ℤ) (l : List ℤ), LP.eval a (LP.scale c l) = c * LP.eval a l := fun c l => by
    rw [LP.eval_eq, LP.eval_eq, LP.toPoly_scale, map_mul, aeval_C]; simp
  unfold GquadB
  rw [Exact.eval_add, hm, hs, hm]
  push_cast; ring

/-! ### Sizes -/

/-- The length bound of the balanced query polynomials at `q = qW n`, `j ≤ 2n`, `len = n`. -/
def ellB (n : ℕ) : ℕ := 2 * (qW n * (n - 1) + 4 * n + 1)

lemma GvB_length (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) (v : Fin n → ℤ) :
    (GvB Bs rp rm ε q j v).length ≤ max (q * (Bs.length - 1) + 2 * j) (q * (n - 1)) + 1 := by
  unfold GvB
  refine length_sumL _ _ fun k hk => ?_
  rw [length_add, length_mono, length_mono]
  have h1 : q * k ≤ q * (Bs.length - 1) := Nat.mul_le_mul_left q (by omega)
  have h2 : q * (n - 1 - k) ≤ q * (n - 1) := Nat.mul_le_mul_left q (by omega)
  omega

lemma GquadB_length (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ)
    (x y a b : Fin n → ℤ) :
    (GquadB Bs rp rm ε q j x y a b).length ≤ 2 * (max (q * (Bs.length - 1) + 2 * j) (q * (n - 1)) + 1) := by
  unfold GquadB
  rw [length_add, length_scale]
  have h1 := (length_mul (GvB Bs rp rm ε q j x) (GvB Bs rp rm ε q j y)).trans
    (add_le_add (GvB_length Bs rp rm ε q j x) (GvB_length Bs rp rm ε q j y))
  have h2 := (length_mul (GvB Bs rp rm ε q j a) (GvB Bs rp rm ε q j b)).trans
    (add_le_add (GvB_length Bs rp rm ε q j a) (GvB_length Bs rp rm ε q j b))
  omega

lemma GvB_lnorm (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) {V β : ℕ}
    {v : Fin n → ℤ} (hv : ∀ a, |v a| ≤ V) (hB : ∀ k r a, |(Bs.getD k 0) r a| ≤ β) (hε : |ε| ≤ 1) :
    lnorm (GvB Bs rp rm ε q j v) ≤ (gW Bs.length n V β : ℤ) := by
  unfold GvB gW
  refine (lnorm_sumL _ _).trans ?_
  calc ∑ k ∈ Finset.range Bs.length, lnorm (LP.add (mono (q * k + 2 * j) (wt Bs rp v k))
          (mono (q * (n - 1 - k)) (ε * wt Bs rm v k)))
      ≤ ∑ _k ∈ Finset.range Bs.length, (2 * (n * V * β : ℕ) : ℤ) := Finset.sum_le_sum fun k _ => by
        refine (lnorm_add _ _).trans ?_
        rw [lnorm_mono, lnorm_mono, abs_mul]
        have h1 := wt_abs_le Bs rp hv (fun k a => hB k rp a) k
        have h2 := wt_abs_le Bs rm hv (fun k a => hB k rm a) k
        have h3 : |ε| * |wt Bs rm v k| ≤ |wt Bs rm v k| := by
          nlinarith [abs_nonneg (wt Bs rm v k), abs_nonneg ε]
        linarith
    _ = ((2 * Bs.length * (n * V * β) : ℕ) : ℤ) := by simp [Finset.sum_const]; ring

lemma GquadB_lnorm (Bs : List (Matrix (Fin n) (Fin n) ℤ)) (rp rm : Fin n) (ε : ℤ) (q j : ℕ) {V β : ℕ}
    {x y a b : Fin n → ℤ} (hx : ∀ i, |x i| ≤ V) (hy : ∀ i, |y i| ≤ V) (ha : ∀ i, |a i| ≤ V)
    (hb : ∀ i, |b i| ≤ V) (hB : ∀ k r a, |(Bs.getD k 0) r a| ≤ β) (hε : |ε| ≤ 1) :
    lnorm (GquadB Bs rp rm ε q j x y a b) ≤ 3 * (gW Bs.length n V β : ℤ) ^ 2 := by
  unfold GquadB
  have hx' := GvB_lnorm Bs rp rm ε q j hx hB hε
  have hy' := GvB_lnorm Bs rp rm ε q j hy hB hε
  have ha' := GvB_lnorm Bs rp rm ε q j ha hB hε
  have hb' := GvB_lnorm Bs rp rm ε q j hb hB hε
  have h1 := (lnorm_mul (GvB Bs rp rm ε q j x) (GvB Bs rp rm ε q j y)).trans
    (mul_le_mul hx' hy' (lnorm_nonneg _) (by positivity))
  have h2 := (lnorm_mul (GvB Bs rp rm ε q j a) (GvB Bs rp rm ε q j b)).trans
    (mul_le_mul ha' hb' (lnorm_nonneg _) (by positivity))
  refine (lnorm_add _ _).trans ?_
  rw [lnorm_scale]
  norm_num
  push_cast at h1 h2 ⊢
  nlinarith

/-- At the runner's parameters (`len = n`, `q = qW n`, `j ≤ 2n`) every balanced query polynomial has length
`≤ ellB n`. -/
lemma GvB_length_le {Bs : List (Matrix (Fin n) (Fin n) ℤ)} (hlen : Bs.length = n) (rp rm : Fin n) (ε : ℤ) {j : ℕ}
    (hj : j ≤ 2 * n) (v : Fin n → ℤ) : (GvB Bs rp rm ε (qW n) j v).length ≤ ellB n := by
  have := GvB_length Bs rp rm ε (qW n) j v
  rw [hlen] at this
  unfold ellB; omega

lemma GquadB_length_le {Bs : List (Matrix (Fin n) (Fin n) ℤ)} (hlen : Bs.length = n) (rp rm : Fin n) (ε : ℤ)
    {j : ℕ} (hj : j ≤ 2 * n) (x y a b : Fin n → ℤ) : (GquadB Bs rp rm ε (qW n) j x y a b).length ≤ ellB n := by
  have := GquadB_length Bs rp rm ε (qW n) j x y a b
  rw [hlen] at this
  unfold ellB; omega

end QuiverMutation.E2E.A
