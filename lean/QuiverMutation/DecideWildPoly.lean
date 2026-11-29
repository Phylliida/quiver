import QuiverMutation.DecideWildCost

/-!
# The closed-form cost of `decidePW`

With `Z = n + size β + 2` (`β = max 1 (maxAbs B')`):
* `costW_split`: `costW n β = costP n β + rootW n β · capW n β`, where `costP` is `costW` with the certificate
  rows' entry cap set to `0` (everything but the root-descent steps of the checker) and
  `rootW n β = |choices| · (fuelW + 1) · 2 · n² (3n² + 3n)`;
* `costP_le`: `costP n β ≤ Z ^ KP`, `rootW_le`: `rootW n β ≤ Z ^ KR`, `capW_le`: `capW n β ≤ 2 ^ (Z ^ 14)`.

So `(decidePW B').cost ≤ Z^KP + Z^KR · 2^(Z^14)`: a polynomial in `n` and the bit size of `B'`, plus the steps of
the root descents inside `checkC`, which are bounded only by the (exponential) entry cap of the rows.

Two predicates organise the bookkeeping: `x ≤ Z ^ k` for quantities of polynomial size and `x ≤ 2 ^ (Z ^ k)` for
quantities of polynomial bit length. The exponent side conditions are closed by `norm_num`.
-/

namespace QuiverMutation

namespace DecideW

section Alg

set_option linter.unusedSectionVars false

variable {Z : ℕ} (hZ : 2 ≤ Z)
include hZ

lemma Zpos : 0 < Z := by omega

lemma Pw {x a b : ℕ} (hx : x ≤ Z ^ a) (h : a ≤ b := by norm_num) : x ≤ Z ^ b :=
  hx.trans (Nat.pow_le_pow_right (by omega) h)

lemma Pm {x y a b : ℕ} (hx : x ≤ Z ^ a) (hy : y ≤ Z ^ b) : x * y ≤ Z ^ (a + b) := by
  have := Nat.mul_le_mul hx hy
  rwa [← pow_add] at this

lemma Pa {x y a b : ℕ} (hx : x ≤ Z ^ a) (hy : y ≤ Z ^ b) : x + y ≤ Z ^ (max a b + 1) := by
  have h1 : x ≤ Z ^ max a b := Pw hZ hx (le_max_left _ _)
  have h2 : y ≤ Z ^ max a b := Pw hZ hy (le_max_right _ _)
  rw [pow_succ]; nlinarith

lemma Ppow {x a : ℕ} (m : ℕ) (hx : x ≤ Z ^ a) : x ^ m ≤ Z ^ (a * m) := by
  have := Nat.pow_le_pow_left hx m
  rwa [← pow_mul] at this

lemma Pc {c a : ℕ} (hc : c ≤ 2 ^ a) : c ≤ Z ^ a := hc.trans (Nat.pow_le_pow_left hZ a)

lemma Lw {x a b : ℕ} (hx : x ≤ 2 ^ (Z ^ a)) (h : a ≤ b := by norm_num) : x ≤ 2 ^ (Z ^ b) :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) h))

lemma two_mul_pow_le (m : ℕ) : 2 * Z ^ m ≤ Z ^ (m + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hZ

lemma Lm {x y a b : ℕ} (hx : x ≤ 2 ^ (Z ^ a)) (hy : y ≤ 2 ^ (Z ^ b)) :
    x * y ≤ 2 ^ (Z ^ (max a b + 1)) := by
  have h1 : x ≤ 2 ^ (Z ^ max a b) := Lw hZ hx (le_max_left _ _)
  have h2 : y ≤ 2 ^ (Z ^ max a b) := Lw hZ hy (le_max_right _ _)
  calc x * y ≤ 2 ^ (Z ^ max a b) * 2 ^ (Z ^ max a b) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (2 * Z ^ max a b) := by rw [← pow_add, two_mul]
    _ ≤ 2 ^ (Z ^ (max a b + 1)) := Nat.pow_le_pow_right (by norm_num) (two_mul_pow_le hZ _)

lemma La {x y a b : ℕ} (hx : x ≤ 2 ^ (Z ^ a)) (hy : y ≤ 2 ^ (Z ^ b)) :
    x + y ≤ 2 ^ (Z ^ (max a b + 1)) := by
  have h1 : x ≤ 2 ^ (Z ^ max a b) := Lw hZ hx (le_max_left _ _)
  have h2 : y ≤ 2 ^ (Z ^ max a b) := Lw hZ hy (le_max_right _ _)
  calc x + y ≤ 2 ^ (Z ^ max a b) * 2 := by omega
    _ = 2 ^ (Z ^ max a b + 1) := by rw [pow_succ]
    _ ≤ 2 ^ (Z ^ (max a b + 1)) := Nat.pow_le_pow_right (by norm_num)
        (by have := two_mul_pow_le hZ (max a b); have := Nat.one_le_pow (max a b) Z (Zpos hZ); omega)

lemma Lpow {x a m c : ℕ} (hx : x ≤ 2 ^ (Z ^ a)) (hm : m ≤ Z ^ c) : x ^ m ≤ 2 ^ (Z ^ (a + c)) := by
  calc x ^ m ≤ (2 ^ (Z ^ a)) ^ m := Nat.pow_le_pow_left hx m
    _ = 2 ^ (Z ^ a * m) := by rw [← pow_mul]
    _ ≤ 2 ^ (Z ^ a * Z ^ c) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)
    _ = 2 ^ (Z ^ (a + c)) := by rw [← pow_add]

omit hZ in
lemma LofP {x a : ℕ} {Z : ℕ} (hx : x ≤ Z ^ a) : x ≤ 2 ^ (Z ^ a) :=
  hx.trans (Nat.lt_two_pow_self).le

lemma size_of_L {x a : ℕ} (hx : x ≤ 2 ^ (Z ^ a)) : Nat.size x ≤ Z ^ (a + 1) := by
  have h1 : Nat.size x ≤ Z ^ a + 1 := Nat.size_le.2 (lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by norm_num)
    (Nat.lt_succ_self _)))
  have h2 : Z ^ a + 1 ≤ Z ^ (a + 1) := by
    have := two_mul_pow_le hZ a; have := Nat.one_le_pow a Z (Zpos hZ); omega
  exact h1.trans h2

lemma log_of_L {x a : ℕ} (hx : x ≤ 2 ^ (Z ^ a)) : Nat.log 2 x ≤ Z ^ (a + 1) := by
  refine le_trans ?_ (size_of_L hZ hx)
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp
  · exact (Nat.log_lt_of_lt_pow (Nat.pos_iff_ne_zero.1 hx0) (Nat.lt_size_self x)).le

end Alg

/-! ### The split into the polynomial part and the root-descent part -/

/-- `cRun` with the certificate rows' cap `0`. -/
def cRunP (n β : ℕ) : ℕ :=
  n * (CoW n β + n) +
    Accel.cIter n (CoW n β) (eW n β) (Affine.CFPS n (Nat.size (aW β)) (Nat.size (eW n β)) (xW n β) (CoW n β))
      (ubW n β) * ((budW n β + 1) * (n + 1) + n) +
    cCert n 0 (fuelW n β)

/-- **The polynomial part** of the cost: `costW` with the rows' cap `0`. -/
def costP (n β : ℕ) : ℕ :=
  cPre n + cParam n β + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + 576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    n * (n * (2 * (2 * (2 * n + 1)))) * cRunP n β

/-- **The multiplier of the root-descent part**: the number of certificate checks times the root-descent steps
per unit of entry. -/
def rootW (n β : ℕ) : ℕ :=
  n * (n * (2 * (2 * (2 * n + 1)))) * ((fuelW n β + 1) * (2 * (n * n * (3 * n * n + 3 * n))))

lemma cTry_split (n Xc : ℕ) : cTry n Xc = cTry n 0 + n * n * (3 * n * n + 3 * n) * Xc := by
  unfold cTry; ring

lemma cSearch_split (n Xc f : ℕ) :
    cSearch n Xc f = cSearch n 0 f + (f + 1) * (2 * (n * n * (3 * n * n + 3 * n))) * Xc := by
  unfold cSearch; rw [cTry_split n Xc]; ring

lemma cCert_split (n Xc f : ℕ) :
    cCert n Xc f = cCert n 0 f + (f + 1) * (2 * (n * n * (3 * n * n + 3 * n))) * Xc := by
  unfold cCert; rw [cSearch_split n Xc f]; ring

/-- **`costW = costP + rootW · capW`.** -/
lemma costW_split (n β : ℕ) : costW n β = costP n β + rootW n β * capW n β := by
  unfold costW cSeed costP rootW cRun cRunP
  rw [cCert_split n (capW n β) (fuelW n β)]
  ring

/-! ### The bounds -/

lemma signCostB_nat (d q S m ℓ lam : ℕ) :
    Exact.signCostB d q (S : ℚ) 0 (S : ℚ) m ℓ lam =
      (Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 + 1) * (d + 2) ^ 2 *
        (q * (d + 1) * (Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S +
          Nat.size lam + 2)) ^ 2 +
      (ℓ + 1) ^ 2 * (ℓ * (Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 + Nat.size S +
          Nat.size lam + 2)) ^ 2 := by
  have e1 : ((S : ℚ) - 0) * 4 * (ℓ : ℚ) * ((lam : ℚ) * (S : ℚ) ^ ℓ * ((lam : ℚ) * (S : ℚ) ^ ℓ) ^ m) =
      ((S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) : ℕ) : ℚ) := by push_cast; ring
  have e2 : (⌈(S : ℚ)⌉).toNat = S := by rw [Int.ceil_natCast, Int.toNat_natCast]
  unfold Exact.signCostB
  simp only
  rw [e1, Int.ceil_natCast, Int.toNat_natCast, e2]

lemma checkBase_le (n : ℕ) : checkBase n ≤ 64 * (n + 1) ^ 4 := by
  unfold checkBase
  have h1 : n ≤ n + 1 := Nat.le_succ n
  nlinarith [Nat.zero_le n, sq_nonneg (n : ℕ), pow_le_pow_left₀ (Nat.zero_le n) h1 4,
    pow_le_pow_left₀ (Nat.zero_le n) h1 3, pow_le_pow_left₀ (Nat.zero_le n) h1 2]

lemma hq_aux {n Z : ℕ} (hnZ : n + 2 ≤ Z) : 2 * n + 1 ≤ Z ^ 2 := by
  rw [sq]; nlinarith

section Bounds

variable {n β Z : ℕ} (hZ : 2 ≤ Z) (hZ3 : 3 ≤ Z) (hnZ : n + 2 ≤ Z) (hsb : Nat.size β + 1 ≤ Z)
include hZ hZ3 hnZ hsb

/-- The bounds of the parameters. -/
theorem param_bounds :
    xW n β ≤ Z ^ 13 ∧ bnW n β ≤ 2 ^ (Z ^ 13) ∧ Nat.size (aW β) ≤ Z ^ 3 ∧ ePhi n β ≤ 2 ^ (Z ^ 5) ∧
    Sb n β ≤ 2 ^ (Z ^ 7) ∧ betaB n β ≤ 2 ^ (Z ^ 8) ∧ eW n β ≤ 2 ^ (Z ^ 16) ∧ VW n β ≤ 2 ^ (Z ^ 22) ∧
    lamW n β ≤ 2 ^ (Z ^ 27) ∧ ellW n ≤ Z ^ 7 ∧ qW n ≤ Z ^ 2 ∧ qW n * n - 1 ≤ Z ^ 3 ∧
    ubW n β ≤ Z ^ 38 ∧ budW n β ≤ Z ^ 56 ∧ fuelW n β ≤ Z ^ 8 ∧ aW β ≤ 2 ^ (Z ^ 2) := by
  have en : n ≤ Z ^ 1 := by rw [pow_one]; omega
  have en1 : n + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e2 : 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e3 : 3 ≤ Z ^ 1 := by rw [pow_one]; omega
  have esb1 : Nat.size β + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have l1 : 1 ≤ 2 ^ (Z ^ 0) := by simp
  have l2 : 2 ≤ 2 ^ (Z ^ 0) := by simp
  have lnL : n ≤ 2 ^ (Z ^ 1) := LofP en
  -- β and a
  have lβ : β ≤ 2 ^ (Z ^ 1) :=
    (Nat.lt_size_self β).le.trans (Nat.pow_le_pow_right (by norm_num) (by rw [pow_one]; omega))
  have la : aW β ≤ 2 ^ (Z ^ 2) := by unfold aW; exact Lw hZ (Lm hZ l2 lβ)
  have hsa : Nat.size (aW β) ≤ Z ^ 3 := size_of_L hZ la
  -- Φ
  have lphi : ePhi n β ≤ 2 ^ (Z ^ 5) := by
    unfold ePhi
    have h1 : 1 + aW β ≤ 2 ^ (Z ^ 3) := Lw hZ (La hZ l1 la)
    have h2 : n * (1 + aW β) ≤ 2 ^ (Z ^ 4) := Lw hZ (Lm hZ lnL h1)
    exact Lw hZ (Lpow hZ h2 en)
  have lSb : Sb n β ≤ 2 ^ (Z ^ 7) := by
    unfold Sb
    have h1 : n * ePhi n β ≤ 2 ^ (Z ^ 6) := Lw hZ (Lm hZ lnL lphi)
    exact Lw hZ (La hZ h1 l1)
  have lbB : betaB n β ≤ 2 ^ (Z ^ 8) := by
    unfold betaB
    have h2n : 2 * (n + 1) ≤ 2 ^ (Z ^ 2) := LofP (Pw hZ (Pm hZ e2 en1))
    have h1 : ePhi n β + 1 ≤ 2 ^ (Z ^ 6) := Lw hZ (La hZ lphi l1)
    have h2 : 2 * (n + 1) * (ePhi n β + 1) ≤ 2 ^ (Z ^ 7) := Lw hZ (Lm hZ h2n h1)
    exact Lw hZ (Lpow hZ h2 en)
  -- BnC
  have hxW : xW n β ≤ Z ^ 13 := by
    unfold xW bnW
    refine (Caps.size_BnC n β).trans ?_
    have h103 : 103 ≤ Z ^ 7 := Pc hZ (by norm_num)
    have h1 : (n + 1) ^ 5 ≤ Z ^ 5 := Pw hZ (Ppow hZ 5 en1)
    exact Pw hZ (Pm hZ (Pm hZ h103 h1) esb1)
  have lB : bnW n β ≤ 2 ^ (Z ^ 13) :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) hxW)
  -- E
  have lE : eW n β ≤ 2 ^ (Z ^ 16) := by
    unfold eW
    have hf : n.factorial ≤ 2 ^ (Z ^ 2) := (Nat.factorial_le_pow n).trans (Lw hZ (Lpow hZ lnL en))
    have hm : max 1 (bnW n β) ≤ 2 ^ (Z ^ 13) :=
      max_le (Nat.one_le_two_pow) lB
    have h1 : max 1 (bnW n β) ^ n ≤ 2 ^ (Z ^ 14) := Lw hZ (Lpow hZ hm en)
    have h2 : n.factorial * max 1 (bnW n β) ^ n ≤ 2 ^ (Z ^ 15) := Lw hZ (Lm hZ hf h1)
    exact Lw hZ (Lm hZ lB h2)
  have l2X : 2 ^ xW n β + 1 ≤ 2 ^ (Z ^ 14) := Lw hZ (La hZ (Nat.pow_le_pow_right (by norm_num) hxW) l1)
  -- V
  have lV : VW n β ≤ 2 ^ (Z ^ 22) := by
    unfold VW Accel.qV Affine.Vq Affine.Vw Affine.EsB
    have l8 : 8 ≤ 2 ^ (Z ^ 1) := by
      rw [pow_one]; exact (show 8 = 2 ^ 3 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hZ3
    have lnn : n * n ≤ 2 ^ (Z ^ 2) := Lw hZ (Lm hZ lnL lnL)
    have lnna : n * n * aW β ≤ 2 ^ (Z ^ 3) := Lw hZ (Lm hZ lnn la)
    have lW : eW n β * (2 ^ xW n β + 1) ≤ 2 ^ (Z ^ 17) := Lw hZ (Lm hZ lE l2X)
    have h1 : n * n * aW β + 8 ≤ 2 ^ (Z ^ 4) := Lw hZ (La hZ lnna l8)
    have h2 : eW n β + 1 ≤ 2 ^ (Z ^ 17) := Lw hZ (La hZ lE l1)
    have h3 : (eW n β + 1) ^ 3 ≤ 2 ^ (Z ^ 18) := Lw hZ (Lpow hZ h2 e3)
    have hq : (n * n * aW β + 8) * (eW n β + 1) ^ 3 ≤ 2 ^ (Z ^ 19) := Lw hZ (Lm hZ h1 h3)
    have hv : n * n * aW β * (eW n β * (2 ^ xW n β + 1)) * (eW n β * (2 ^ xW n β + 1)) *
        (eW n β * (2 ^ xW n β + 1)) + eW n β * (2 ^ xW n β + 1) ≤ 2 ^ (Z ^ 21) :=
      by
        have g1 := Lm hZ lnna lW
        have g2 := Lm hZ g1 lW
        have g3 := Lm hZ g2 lW
        exact Lw hZ (La hZ g3 lW)
    exact Lw hZ (La hZ hq hv)
  have llam : lamW n β ≤ 2 ^ (Z ^ 27) := by
    unfold lamW Exact.gW
    have h2n : 2 * n ≤ 2 ^ (Z ^ 2) := LofP (Pw hZ (Pm hZ e2 en))
    have g1 : n * VW n β ≤ 2 ^ (Z ^ 23) := Lw hZ (Lm hZ lnL lV)
    have g2 : n * VW n β * betaB n β ≤ 2 ^ (Z ^ 24) := Lw hZ (Lm hZ g1 lbB)
    have hg : 2 * n * (n * VW n β * betaB n β) ≤ 2 ^ (Z ^ 25) := Lw hZ (Lm hZ h2n g2)
    have g3 : (2 * n * (n * VW n β * betaB n β)) ^ 2 ≤ 2 ^ (Z ^ 26) := Lw hZ (Lpow hZ hg e2)
    exact Lw hZ (Lm hZ (LofP e3) g3)
  -- q, ℓ, m
  have hq : qW n ≤ Z ^ 2 := by unfold qW; rw [sq]; nlinarith
  have hell : ellW n ≤ Z ^ 7 := by
    unfold ellW Exact.Nsh
    have h1 : qW n * (n - 1) ≤ Z ^ 3 := Pm hZ hq (show n - 1 ≤ Z ^ 1 by rw [pow_one]; omega)
    have h2 : qW n * (n - 1) + 2 * n ≤ Z ^ 4 := Pw hZ (Pa hZ h1 (Pm hZ e2 en))
    have h3 : 4 * (qW n * (n - 1) + 2 * n) ≤ Z ^ 6 := Pw hZ (Pm hZ (Pc hZ (by norm_num : 4 ≤ 2 ^ 2)) h2)
    exact Pw hZ (Pa hZ h3 e2)
  have hm : qW n * n - 1 ≤ Z ^ 3 := le_trans (Nat.sub_le _ _) (Pm hZ hq en)
  -- Ub, budget, fuel
  have hub : ubW n β ≤ Z ^ 38 := by
    unfold ubW Accel.ubd UGStrategy.mexp
    have h231 : 231 ≤ Z ^ 8 := Pc hZ (by norm_num)
    have g1 : 231 * bnW n β ≤ 2 ^ (Z ^ 14) := Lw hZ (Lm hZ (LofP h231) lB)
    have hlog : Nat.log 2 (231 * bnW n β) ≤ Z ^ 15 := log_of_L hZ g1
    have g2 : Nat.log 2 (231 * bnW n β) + 1 ≤ Z ^ 16 := Pw hZ (Pa hZ hlog (by simp : 1 ≤ Z ^ 0))
    have hmexp : 231 * (Nat.log 2 (231 * bnW n β) + 1) ≤ Z ^ 24 := Pm hZ h231 g2
    have g3 : 2 * (231 * (Nat.log 2 (231 * bnW n β) + 1)) + 2 ≤ Z ^ 26 := Pw hZ (Pa hZ (Pm hZ e2 hmexp) e2)
    have g4 : (n + 1) ^ 10 ≤ Z ^ 10 := Pw hZ (Ppow hZ 10 en1)
    have g5 := Pm hZ en1 (Pm hZ g4 g3)
    exact Pw hZ (Pa hZ en g5)
  have hbud : budW n β ≤ Z ^ 56 := by
    unfold budW
    have g1 := Pm hZ en hxW
    have g2 : ubW n β + 1 ≤ Z ^ 39 := Pw hZ (Pa hZ hub (by simp : 1 ≤ Z ^ 0))
    have g3 : n * xW n β + 1 ≤ Z ^ 15 := Pw hZ (Pa hZ g1 (by simp : 1 ≤ Z ^ 0))
    have g4 := Pm hZ (Pm hZ en g2) g3
    exact Pw hZ (Pa hZ g1 g4)
  have hfuel : fuelW n β ≤ Z ^ 8 := by
    unfold fuelW
    refine (CertStage.size_mStar n β).trans ?_
    have g1 : (n + 1) ^ 3 ≤ Z ^ 3 := Pw hZ (Ppow hZ 3 en1)
    exact Pw hZ (Pm hZ (Pm hZ (Pc hZ (by norm_num : 11 ≤ 2 ^ 4)) g1) esb1)
  exact ⟨hxW, lB, hsa, lphi, lSb, lbB, lE, lV, llam, hell, hq, hm, hub, hbud, hfuel, la⟩

/-- **The oracle charge** `CoW n β ≤ Z^121`. -/
theorem CoW_le : CoW n β ≤ Z ^ 121 := by
  obtain ⟨-, -, -, -, lSb, -, -, -, llam, hell, hq, hm, -, -, -, -⟩ := param_bounds hZ hZ3 hnZ hsb
  have en1 : n + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have en2 : n + 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e2 : 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e1 : 1 ≤ Z ^ 0 := by simp
  unfold CoW; rw [signCostB_nat]
  generalize Sb n β = S at lSb ⊢
  generalize ellW n = ℓ at hell ⊢
  generalize lamW n β = lam at llam ⊢
  generalize qW n * n - 1 = m at hm ⊢
  generalize qW n = q at hq ⊢
  have g1 : S ^ ℓ ≤ 2 ^ (Z ^ 14) := Lw hZ (Lpow hZ lSb hell)
  have g2 : lam * S ^ ℓ ≤ 2 ^ (Z ^ 28) := Lw hZ (Lm hZ llam g1)
  have g3 : (lam * S ^ ℓ) ^ m ≤ 2 ^ (Z ^ 31) := Lw hZ (Lpow hZ g2 hm)
  have g4 : lam * S ^ ℓ * (lam * S ^ ℓ) ^ m ≤ 2 ^ (Z ^ 32) := Lw hZ (Lm hZ g2 g3)
  have g5 : S * 4 ≤ 2 ^ (Z ^ 8) := Lw hZ (Lm hZ lSb (LofP (Pc hZ (by norm_num : 4 ≤ 2 ^ 2))))
  have g6 : S * 4 * ℓ ≤ 2 ^ (Z ^ 9) := Lw hZ (Lm hZ g5 (LofP hell))
  have g7 : S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m) ≤ 2 ^ (Z ^ 33) := Lw hZ (Lm hZ g6 g4)
  generalize S * 4 * ℓ * (lam * S ^ ℓ * (lam * S ^ ℓ) ^ m) = N at g7 ⊢
  have hk : Nat.size N + 1 ≤ Z ^ 35 := Pw hZ (Pa hZ (size_of_L hZ g7) e1)
  have hsS : Nat.size S ≤ Z ^ 8 := size_of_L hZ lSb
  have hsl : Nat.size lam ≤ Z ^ 28 := size_of_L hZ llam
  have hb : Nat.size N + 1 + Nat.size S + Nat.size lam + 2 ≤ Z ^ 38 :=
    Pw hZ (Pa hZ (Pa hZ (Pa hZ hk hsS) hsl) e2)
  have hk1 : Nat.size N + 1 + 1 ≤ Z ^ 36 := Pw hZ (Pa hZ hk e1)
  have hn2 : (n + 2) ^ 2 ≤ Z ^ 2 := Pw hZ (Ppow hZ 2 en2)
  have hqb : q * (n + 1) * (Nat.size N + 1 + Nat.size S + Nat.size lam + 2) ≤ Z ^ 41 :=
    Pw hZ (Pm hZ (Pm hZ hq en1) hb)
  have t1 := Pm hZ (Pm hZ hk1 hn2) (Ppow hZ 2 hqb)
  have hl1 : (ℓ + 1) ^ 2 ≤ Z ^ 16 := Pw hZ (Ppow hZ 2 (Pa hZ hell e1))
  have hlb : (ℓ * (Nat.size N + 1 + Nat.size S + Nat.size lam + 2)) ^ 2 ≤ Z ^ 90 :=
    Pw hZ (Ppow hZ 2 (Pm hZ hell hb))
  have t2 := Pm hZ hl1 hlb
  exact Pw hZ (Pa hZ t1 t2)

omit hsb hZ3 in
/-- **The fueled affine macro's bound** `CFPS ≤ Z^160`. -/
theorem CFPS_le {Co sa sE X : ℕ} (hCo : Co ≤ Z ^ 121) (hsa : sa ≤ Z ^ 3) (hsE : sE ≤ Z ^ 17)
    (hX : X ≤ Z ^ 13) : Affine.CFPS n sa sE X Co ≤ Z ^ 160 := by
  have en : n ≤ Z ^ 1 := by rw [pow_one]; omega
  have en1 : n + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e2 : 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e1 : 1 ≤ Z ^ 0 := by simp
  have c3 : 3 ≤ Z ^ 2 := Pc hZ (by norm_num)
  have c4 : 4 ≤ Z ^ 2 := Pc hZ (by norm_num)
  have c5 : 5 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c6 : 6 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c8 : 8 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c12 : 12 ≤ Z ^ 4 := Pc hZ (by norm_num)
  have c19 : 19 ≤ Z ^ 5 := Pc hZ (by norm_num)
  have c62 : 62 ≤ Z ^ 6 := Pc hZ (by norm_num)
  have c100 : 100 ≤ Z ^ 7 := Pc hZ (by norm_num)
  have hnn : n * n ≤ Z ^ 2 := Pw hZ (Pm hZ en en)
  have hn3 : 2 * n * n * n ≤ Z ^ 4 := Pw hZ (Pm hZ (Pm hZ (Pm hZ e2 en) en) en)
  have hcb : Affine.classBound n ≤ Z ^ 4 := by
    unfold Affine.classBound; exact Pw hZ (Pm hZ e2 (Ppow hZ 3 en1))
  have hcTp : Affine.cTp n Co ≤ Z ^ 124 := by
    unfold Affine.cTp
    exact Pw hZ (Pa hZ hn3 (Pm hZ en (Pa hZ hCo (Pm hZ e2 en))))
  have hcFl : Affine.cFl n Co ≤ Z ^ 125 := by unfold Affine.cFl; exact Pw hZ (Pa hZ hcTp hCo)
  have hpre : Affine.preCostF n n ≤ Z ^ 32 := by
    unfold Affine.preCostF
    have g1 : 4 * n ^ 2 * n ^ 2 ≤ Z ^ 6 := Pw hZ (Pm hZ (Pm hZ c4 (Ppow hZ 2 en)) (Ppow hZ 2 en))
    have g2 : Affine.classBound n + 2 ≤ Z ^ 5 := Pw hZ (Pa hZ hcb e2)
    have g3 : 100 * (Affine.classBound n + 2) ^ 4 * (n + 1) ^ 4 ≤ Z ^ 31 :=
      Pw hZ (Pm hZ (Pm hZ c100 (Ppow hZ 4 g2)) (Ppow hZ 4 en1))
    exact Pw hZ (Pa hZ g1 g3)
  have hLw : Affine.LwB n ≤ Z ^ 10 := by
    unfold Affine.LwB
    exact Pw hZ (Pa hZ (Pa hZ (Pm hZ c4 en) (Pm hZ c6 (Pa hZ hcb e1))) c8)
  have hδ : Affine.δBnd n ≤ Z ^ 7 := by
    unfold Affine.δBnd; exact Pw hZ (Pm hZ e2 (Pa hZ e1 (Pm hZ e2 hcb)))
  have hbd : Affine.bdBnd n ≤ Z ^ 9 := by
    unfold Affine.bdBnd; exact Pw hZ (Pm hZ (Pm hZ e2 en) hδ)
  have hfuel : Affine.fuelBnd n ≤ Z ^ 16 := by
    unfold Affine.fuelBnd; exact Pw hZ (Pa hZ (Pm hZ hcb (Pa hZ (Pm hZ en hbd) e1)) e1)
  have hsum : n + sa + sE + X + 1 ≤ Z ^ 20 :=
    Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ en hsa) hsE) hX) e1)
  have heP : Affine.ePS n sa sE X ≤ Z ^ 27 := by
    unfold Affine.ePS; exact Pw hZ (Pm hZ (Pa hZ (Pm hZ c19 en) c12) hsum)
  have hnb : Affine.nbPS n sa sE X ≤ Z ^ 27 := by
    unfold Affine.nbPS; exact Pw hZ (Pa hZ (Pm hZ c62 hsum) e2)
  have hRP : Affine.RPS n sa sE X ≤ Z ^ 39 := by
    unfold Affine.RPS
    have g1 : n * (Affine.LwB n + 1) * 5 * n ^ 3 ≤ Z ^ 18 :=
      Pw hZ (Pm hZ (Pm hZ (Pm hZ en (Pa hZ hLw e1)) c5) (Ppow hZ 3 en))
    have g2 : n * (2 * Affine.ePS n sa sE X + 3) * 5 * n ^ 3 ≤ Z ^ 36 :=
      Pw hZ (Pm hZ (Pm hZ (Pm hZ en (Pa hZ (Pm hZ e2 heP) c3)) c5) (Ppow hZ 3 en))
    have g3 : 5 * n ^ 3 ≤ Z ^ 6 := Pw hZ (Pm hZ c5 (Ppow hZ 3 en))
    have g4 : Affine.fuelBnd n * (5 * n ^ 3 + 5 * n) ≤ Z ^ 24 :=
      Pw hZ (Pm hZ hfuel (Pa hZ g3 (Pm hZ c5 en)))
    exact Pw hZ (Pa hZ (Pa hZ (Pa hZ g1 g2) g3) g4)
  have hcX : Affine.cXBnd n Co ≤ Z ^ 126 := by
    unfold Affine.cXBnd; exact Pw hZ (Pa hZ (Pm hZ (Pm hZ e2 en) en) hcFl)
  have hblk : Affine.blkBnd n Co ≤ Z ^ 131 := by
    unfold Affine.blkBnd
    have g1 : 2 * n * n + 6 * n + 8 * n + 2 + Affine.cFl n Co ≤ Z ^ 126 :=
      Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ (Pm hZ (Pm hZ e2 en) en) (Pm hZ c6 en)) (Pm hZ c8 en)) e2) hcFl)
    exact Pw hZ (Pm hZ (Pa hZ hcb e1) g1)
  have hfast : Affine.fastPS n sa sE X Co ≤ Z ^ 157 := by
    unfold Affine.fastPS
    have g1 : Affine.RPS n sa sE X + 4 + Affine.cXBnd n Co ≤ Z ^ 128 := Pw hZ (Pa hZ (Pa hZ hRP c4) hcX)
    have g2 := Pm hZ hnb g1
    exact Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ hpre hcFl) hRP) hcX) g2) hblk)
  have hcomp : Affine.compPS n sa sE X Co ≤ Z ^ 158 := by
    unfold Affine.compPS
    have g1 : (n + 1) ^ 3 + 1 ≤ Z ^ 4 := Pw hZ (Pa hZ (Ppow hZ 3 en1) e1)
    have g2 : Affine.cTp n Co + 4 * n * n * n + 4 ≤ Z ^ 126 :=
      Pw hZ (Pa hZ (Pa hZ hcTp (Pm hZ (Pm hZ (Pm hZ c4 en) en) en)) c4)
    exact Pw hZ (Pa hZ (Pm hZ g1 g2) hfast)
  unfold Affine.CFPS
  exact Pw hZ (Pm hZ en (Pa hZ (Pa hZ (Pm hZ c4 (Ppow hZ 5 en)) hnn) hcomp))

omit hsb hZ3 in
/-- **One iteration of ACCEL-R** `cIter ≤ Z^201`. -/
theorem cIter_le {Co E Ca Ub : ℕ} (hCo : Co ≤ Z ^ 121) (hE : E ≤ 2 ^ (Z ^ 16)) (hCa : Ca ≤ Z ^ 160)
    (hUb : Ub ≤ Z ^ 38) : Accel.cIter n Co E Ca Ub ≤ Z ^ 201 := by
  have en : n ≤ Z ^ 1 := by rw [pow_one]; omega
  have en1 : n + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e2 : 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e1 : 1 ≤ Z ^ 0 := by simp
  have l1 : 1 ≤ 2 ^ (Z ^ 0) := by simp
  have c6 : 6 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c231 : 231 ≤ Z ^ 8 := Pc hZ (by norm_num)
  have hn3 : 2 * n * n * n ≤ Z ^ 4 := Pw hZ (Pm hZ (Pm hZ (Pm hZ e2 en) en) en)
  have hdiv : Accel.divFuel E ≤ Z ^ 20 := by
    unfold Accel.divFuel
    have g1 : 2 * E + 1 ≤ 2 ^ (Z ^ 18) := Lw hZ (La hZ (Lm hZ (LofP e2) hE) l1)
    exact Pw hZ (Pa hZ (log_of_L hZ g1) e1)
  have hC2 : Co + 2 * n ≤ Z ^ 122 := Pw hZ (Pa hZ hCo (Pm hZ e2 en))
  have hcDiv : Accel.cDiv n Co E ≤ Z ^ 142 := by unfold Accel.cDiv; exact Pw hZ (Pm hZ hdiv hC2)
  have hcMac : Accel.cMac n Co E ≤ Z ^ 143 := by
    unfold Accel.cMac
    exact Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pm hZ (Pm hZ e2 en) en) (Pm hZ c6 en)) (Pm hZ e2 hCo)) hcDiv)
  have hcPair : Accel.cPair n Co E ≤ Z ^ 145 := by
    unfold Accel.cPair; exact Pw hZ (Pa hZ (Pa hZ hCo en) (Pa hZ hcMac hCo))
  have hcFind : Accel.cFind n Co E ≤ Z ^ 147 := by
    unfold Accel.cFind; exact Pw hZ (Pm hZ (Pm hZ en en) hcPair)
  have hcTop : Accel.cTop n Co ≤ Z ^ 123 := by unfold Accel.cTop; exact Pw hZ (Pm hZ en (Pa hZ hCo en))
  have hcTpos : Accel.cTpos n Co ≤ Z ^ 124 := by
    unfold Accel.cTpos; exact Pw hZ (Pa hZ hn3 (Pm hZ en hC2))
  have hpsd : Accel.psdCost n ≤ Z ^ 92 := by
    unfold Accel.psdCost; exact Pw hZ (Pm hZ (Ppow hZ 12 en1) (Ppow hZ 10 c231))
  have hcSim : Accel.cSim n Co ((n + 1) ^ 3 + 1) ≤ Z ^ 129 := by
    unfold Accel.cSim
    exact Pw hZ (Pm hZ (Pa hZ (Ppow hZ 3 en1) e1) (Pa hZ hcTpos hn3))
  have hcRed : Accel.cRedStep n Co Ca ≤ Z ^ 161 := by
    unfold Accel.cRedStep
    exact Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ hcTpos hn3) hpsd) hcSim) hCa)
  unfold Accel.cIter
  have g1 : n * n * n ≤ Z ^ 3 := Pw hZ (Pm hZ (Pm hZ en en) en)
  have g2 := Pm hZ (Pa hZ hUb e1) hcRed
  exact Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ g1 hcFind) hcMac) hcTop) g2)

/-- **The polynomial part** `costP n β ≤ Z^269`. -/
theorem costP_le : costP n β ≤ Z ^ 269 := by
  obtain ⟨hxW, -, hsa, lphi, -, -, lE, -, -, -, -, -, hub, hbud, hfuel, -⟩ := param_bounds hZ hZ3 hnZ hsb
  have hCo := CoW_le hZ hZ3 hnZ hsb
  have en : n ≤ Z ^ 1 := by rw [pow_one]; omega
  have en1 : n + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e2 : 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e1 : 1 ≤ Z ^ 0 := by simp
  have c3 : 3 ≤ Z ^ 2 := Pc hZ (by norm_num)
  have c4 : 4 ≤ Z ^ 2 := Pc hZ (by norm_num)
  have c5 : 5 ≤ Z ^ 3 := Pc hZ (by norm_num)
  have c64 : 64 ≤ Z ^ 6 := Pc hZ (by norm_num)
  have c384 : 384 ≤ Z ^ 9 := Pc hZ (by norm_num)
  have c576 : 576 ≤ Z ^ 10 := Pc hZ (by norm_num)
  have hnn : n * n ≤ Z ^ 2 := Pw hZ (Pm hZ en en)
  have hn3 : 2 * n * n * n ≤ Z ^ 4 := Pw hZ (Pm hZ (Pm hZ (Pm hZ e2 en) en) en)
  have h4n3 : 4 * n * n * n ≤ Z ^ 5 := Pw hZ (Pm hZ (Pm hZ (Pm hZ c4 en) en) en)
  have h2nn : 2 * n * n ≤ Z ^ 3 := Pw hZ (Pm hZ (Pm hZ e2 en) en)
  -- one run
  have hsE : Nat.size (eW n β) ≤ Z ^ 17 := size_of_L hZ lE
  have hCa := CFPS_le hZ hnZ (n := n) hCo hsa hsE hxW
  have hIt := cIter_le hZ hnZ (n := n) hCo lE hCa hub
  have hmul : (budW n β + 1) * (n + 1) + n ≤ Z ^ 59 :=
    Pw hZ (Pa hZ (Pm hZ (Pa hZ hbud e1) en1) en)
  have hTry : cTry n 0 ≤ Z ^ 12 := by
    unfold cTry
    simp only [mul_zero, zero_mul, add_zero]
    have g1 : checkBase n ≤ Z ^ 10 := (checkBase_le n).trans (Pw hZ (Pm hZ c64 (Ppow hZ 4 en1)))
    exact Pw hZ (Pa hZ h2nn (Pa hZ g1 (Pm hZ en (Pm hZ c5 en))))
  have hSearch : cSearch n 0 (fuelW n β) ≤ Z ^ 24 := by
    unfold cSearch
    have g1 : 2 * n * n * n + n * n + 2 * cTry n 0 + 2 * n * n * n ≤ Z ^ 15 :=
      Pw hZ (Pa hZ (Pa hZ (Pa hZ hn3 hnn) (Pm hZ e2 hTry)) hn3)
    exact Pw hZ (Pm hZ (Pa hZ hfuel e1) g1)
  have hCert : cCert n 0 (fuelW n β) ≤ Z ^ 25 := by
    unfold cCert cTri
    have g1 : 4 * n * n * n + n * (n * n + n) + 2 * n * n ≤ Z ^ 7 :=
      Pw hZ (Pa hZ (Pa hZ h4n3 (Pm hZ en (Pa hZ hnn en))) h2nn)
    have g2 : n * (2 * n * n * n + 2 * n * n) + n * n ≤ Z ^ 7 :=
      Pw hZ (Pa hZ (Pm hZ en (Pa hZ hn3 h2nn)) hnn)
    exact Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ g1 h4n3) g2) (Pa hZ h4n3 hnn)) hSearch)
  have hRun : cRunP n β ≤ Z ^ 262 := by
    unfold cRunP
    exact Pw hZ (Pa hZ (Pa hZ (Pm hZ en (Pa hZ hCo en)) (Pm hZ hIt hmul)) hCert)
  -- the seed
  have hNch : n * (n * (2 * (2 * (2 * n + 1)))) ≤ Z ^ 6 := by
    have g1 : 2 * n + 1 ≤ Z ^ 2 := by
      have := hq_aux hnZ; exact this
    exact Pw hZ (Pm hZ en (Pm hZ en (Pm hZ e2 (Pm hZ e2 g1))))
  have hPre : cPre n ≤ Z ^ 7 := by
    unfold cPre
    exact Pw hZ (Pa hZ (Pm hZ (Pm hZ c3 en) en) (Pm hZ en (Pa hZ h2nn hn3)))
  have hsphi : ((ePhi n β).size + 1) ^ 2 ≤ Z ^ 14 := Pw hZ (Ppow hZ 2 (Pa hZ (size_of_L hZ lphi) e1))
  have g384 : 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 ≤ Z ^ 31 :=
    Pw hZ (Pm hZ (Pm hZ c384 (Ppow hZ 8 en1)) hsphi)
  have g576 : 576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 ≤ Z ^ 32 :=
    Pw hZ (Pm hZ (Pm hZ c576 (Ppow hZ 8 en1)) hsphi)
  have hParam : cParam n β ≤ Z ^ 17 := by
    unfold cParam
    have c200 : 200 ≤ Z ^ 8 := Pc hZ (by norm_num)
    exact Pw hZ (Pa hZ (Pa hZ (Pa hZ hnn (Pm hZ c200 en1)) (Pm hZ c4 hxW)) (Pm hZ c4 hfuel))
  unfold costP
  exact Pw hZ (Pa hZ (Pa hZ (Pa hZ (Pa hZ hPre hParam) g384) g576) (Pm hZ hNch hRun))

/-- **The multiplier of the root-descent part** `rootW n β ≤ Z^23`. -/
theorem rootW_le : rootW n β ≤ Z ^ 23 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hfuel, -⟩ := param_bounds hZ hZ3 hnZ hsb
  have en : n ≤ Z ^ 1 := by rw [pow_one]; omega
  have e2 : 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e1 : 1 ≤ Z ^ 0 := by simp
  have c3 : 3 ≤ Z ^ 2 := Pc hZ (by norm_num)
  have g1 : 2 * n + 1 ≤ Z ^ 2 := hq_aux hnZ
  have hNch : n * (n * (2 * (2 * (2 * n + 1)))) ≤ Z ^ 6 :=
    Pw hZ (Pm hZ en (Pm hZ en (Pm hZ e2 (Pm hZ e2 g1))))
  have g2 : 2 * (n * n * (3 * n * n + 3 * n)) ≤ Z ^ 8 :=
    Pw hZ (Pm hZ e2 (Pm hZ (Pm hZ en en) (Pa hZ (Pm hZ (Pm hZ c3 en) en) (Pm hZ c3 en))))
  unfold rootW
  exact Pw hZ (Pm hZ hNch (Pm hZ (Pa hZ hfuel e1) g2))

omit hZ3 in
/-- **The entry cap of the certificate rows** `capW n β ≤ 2^(Z^14)`. -/
theorem capW_le : capW n β ≤ 2 ^ (Z ^ 14) := by
  have hRc := CertStage.bd_Rc n β
  unfold Caps.Bd at hRc
  have h1 : capW n β ≤ CertStage.Rc n β ^ 2 := by
    unfold capW CertStage.Rc bnW
    have : Caps.BnC n β ≤ Caps.BnC n β ^ 2 := by
      rcases Nat.eq_zero_or_pos (Caps.BnC n β) with h | h
      · simp [h]
      · exact Nat.le_self_pow (by norm_num) _
    calc (Caps.LamN n β ^ 2 * cCN n β ^ n) ^ 2 * Caps.BnC n β
        ≤ (Caps.LamN n β ^ 2 * cCN n β ^ n) ^ 2 * Caps.BnC n β ^ 2 := Nat.mul_le_mul_left _ this
      _ = (Caps.LamN n β ^ 2 * cCN n β ^ n * Caps.BnC n β) ^ 2 := by ring
  have h2 : CertStage.Rc n β ^ 2 ≤ 2 ^ (224 * ((n + 1) ^ 5 * (Nat.size β + 1))) := by
    calc CertStage.Rc n β ^ 2 ≤ (2 ^ (112 * ((n + 1) ^ 5 * (Nat.size β + 1)))) ^ 2 :=
          Nat.pow_le_pow_left hRc 2
      _ = 2 ^ (224 * ((n + 1) ^ 5 * (Nat.size β + 1))) := by rw [← pow_mul]; ring_nf
  have en1 : n + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have esb1 : Nat.size β + 1 ≤ Z ^ 1 := by rw [pow_one]; omega
  have h3 : 224 * ((n + 1) ^ 5 * (Nat.size β + 1)) ≤ Z ^ 14 :=
    Pw hZ (Pm hZ (Pc hZ (by norm_num : 224 ≤ 2 ^ 8)) (Pm hZ (Ppow hZ 5 en1) esb1))
  exact h1.trans (h2.trans (Nat.pow_le_pow_right (by norm_num) h3))

end Bounds

/-! ### The headline cost theorems -/

variable {n : ℕ}

lemma size_betaW_le (B' : Mat n) : Nat.size (betaW B') ≤ Nat.size (maxAbs B') + 1 := by
  unfold betaW
  rcases Nat.eq_zero_or_pos (maxAbs B') with h | h
  · rw [h]; simp
  · rw [max_eq_right h]; omega

lemma one_le_size_betaW (B' : Mat n) : 1 ≤ Nat.size (betaW B') := by
  have : 0 < betaW B' := by unfold betaW; exact lt_of_lt_of_le one_pos (le_max_left _ _)
  exact Nat.size_pos.2 this

/-- **The cost, split**: the polynomial part plus the root-descent steps of the checker. -/
theorem cost_decidePW_split (B' : Mat n) :
    (decidePW B').cost ≤ costP n (betaW B') + rootW n (betaW B') * capW n (betaW B') :=
  (cost_decidePW_le B').trans (costW_split n (betaW B')).le

/-- The closed form: `(n+s+3)^269 + (n+s+3)^23 · 2^((n+s+3)^14)`, `s` the bit size of the input. The first
summand bounds everything except the root descents of `checkC`; the second bounds those. -/
def PolW (n s : ℕ) : ℕ := (n + s + 3) ^ 269 + (n + s + 3) ^ 23 * 2 ^ ((n + s + 3) ^ 14)

set_option exponentiation.threshold 300 in
/-- **The polynomial part, closed form**: `costP n β ≤ (n + size(maxAbs B') + 3)^269`. -/
theorem costP_decidePW_le (B' : Mat n) :
    costP n (betaW B') ≤ (n + Nat.size (maxAbs B') + 3) ^ 269 := by
  have h1 := size_betaW_le B'
  have h2 := one_le_size_betaW B'
  have hP := costP_le (n := n) (β := betaW B') (Z := n + Nat.size (betaW B') + 2) (by omega) (by omega)
    (by omega) (by omega)
  have hZZ : n + Nat.size (betaW B') + 2 ≤ n + Nat.size (maxAbs B') + 3 := by omega
  exact hP.trans (Nat.pow_le_pow_left hZZ 269)

set_option exponentiation.threshold 300 in
/-- **The cost bound, closed form.** -/
theorem cost_decidePW_poly (B' : Mat n) : (decidePW B').cost ≤ PolW n (Nat.size (maxAbs B')) := by
  have h1 := size_betaW_le B'
  have h2 := one_le_size_betaW B'
  set Z := n + Nat.size (betaW B') + 2 with hZdef
  set Z' := n + Nat.size (maxAbs B') + 3 with hZ'def
  have hZZ : Z ≤ Z' := by omega
  have hZ : 2 ≤ Z := by omega
  have hZ3 : 3 ≤ Z := by omega
  have hnZ : n + 2 ≤ Z := by omega
  have hsb : Nat.size (betaW B') + 1 ≤ Z := by omega
  have hP := costP_le hZ hZ3 hnZ hsb (n := n)
  have hR := rootW_le hZ hZ3 hnZ hsb (n := n)
  have hC := capW_le hZ hnZ hsb (n := n)
  refine (cost_decidePW_split B').trans ?_
  unfold PolW
  rw [← hZ'def]
  have e1 : Z ^ 269 ≤ Z' ^ 269 := Nat.pow_le_pow_left hZZ 269
  have e2 : Z ^ 23 ≤ Z' ^ 23 := Nat.pow_le_pow_left hZZ 23
  have e3 : 2 ^ (Z ^ 14) ≤ 2 ^ (Z' ^ 14) := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hZZ _)
  have e4 : rootW n (betaW B') * capW n (betaW B') ≤ Z' ^ 23 * 2 ^ (Z' ^ 14) :=
    Nat.mul_le_mul (hR.trans e2) (hC.trans e3)
  omega

end DecideW

end QuiverMutation
