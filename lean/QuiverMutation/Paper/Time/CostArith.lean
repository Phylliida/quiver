import QuiverMutation.Paper.Time.Arith

/-!
# Theorem 8.3: the non-descent steps cost `O(n¹⁵λ³)` (schoolbook bill)

`ndBill_le`: `ndBill mulBill n β ≤ C·n¹⁵·λ³` for `n ≥ 2`, `β ≥ 1`, with an explicit constant `C`.
All parameters of the run are bounded by monomials `c·nᵃ·λᵇ` (`MB`), and so is every bill.
-/

namespace QuiverMutation.Paper

section

variable {n β : ℕ}

local notation "Λ" => lam n β

lemma MB.opB_mul {a b c1 c2 a1 a2 b1 b2 : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ Λ) (ha : MB n Λ a c1 a1 b1)
    (hb : MB n Λ b c2 a2 b2) : MB n Λ (opB mulBill a b) ((c1 + 2) * (c2 + 2)) (a1 + a2) (b1 + b2) := by
  have h : opB mulBill a b ≤ (a + 2) * (b + 2) := by unfold opB mulBill; nlinarith
  exact MB.le h (MB.mul (MB.add_const hn hL ha 2) (MB.add_const hn hL hb 2))

lemma MB.up {x c a b a' b' : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ Λ) (h : MB n Λ x c a b) (ha : a ≤ a') (hb : b ≤ b') :
    MB n Λ x c a' b' := MB.mono hn hL h le_rfl ha hb

/-! ### Parameters -/

lemma MB_s (hn : 1 ≤ n) : MB n Λ (Nat.size β) 1 0 1 := by unfold MB; simpa using size_beta_le_lam (β := β) hn
lemma MB_sn : MB n Λ (Nat.size n) 1 0 1 := by unfold MB; simpa using size_n_le_lam (n := n) (β := β)
lemma MB_P (hn : 2 ≤ n) : MB n Λ (gridP n β) 33 4 1 := by
  unfold MB; have := gridP_le (β := β) hn; simpa [mul_assoc] using this
lemma MB_SP (hn : 2 ≤ n) : MB n Λ (SPB n β) 32 4 1 := by
  unfold MB; have := SPB_le (β := β) hn; simpa [mul_assoc] using this
lemma MB_sF0 (hn : 2 ≤ n) : MB n Λ (Nat.size (FB n β)) 4 1 1 := by
  unfold MB; have := size_FB_le (β := β) hn; simpa [mul_assoc] using this
lemma MB_Z (hn : 2 ≤ n) : MB n Λ (Zrow n β) 29 4 1 := by
  unfold MB; have := Zrow_le (β := β) hn; simpa [mul_assoc] using this

lemma size_four_n_le : Nat.size (4 * n) ≤ Nat.size n + 2 := by
  rw [show 4 * n = 2 * (2 * n) by ring]
  have := size_two_mul_le (2 * n); have := size_two_mul_le n; omega

/-- The size of the chain bound. -/
lemma size_chainB_le (hn : 2 ≤ n) (X : ℕ) :
    Nat.size (chainB (n + 1) X) ≤ 4 * n * (4 * Λ + Nat.size X) := by
  have hL := two_le_lam (β := β) hn
  have hsn : Nat.size n ≤ Λ := size_n_le_lam
  unfold chainB
  have h1 : (2 * (n + 1)).factorial ≤ (2 * (n + 1)) ^ (2 * (n + 1)) := Nat.factorial_le_pow _
  have h2 := size_mul_le2 (2 * (n + 1)).factorial (((n + 1) * X) ^ (2 * (n + 1)))
  have h3 := (Nat.size_le_size h1).trans (size_pow_le' (x := 2 * (n + 1)) (k := 2 * (n + 1)) (by omega))
  have h4 := size_pow_le' (x := (n + 1) * X) (k := 2 * (n + 1)) (by omega)
  have h5 := size_mul_le2 (n + 1) X
  have h6 : Nat.size (2 * (n + 1)) ≤ Λ + 2 :=
    (Nat.size_le_size (show 2 * (n + 1) ≤ 4 * n by omega)).trans (size_four_n_le.trans (by omega))
  have h7 : Nat.size (n + 1) ≤ Λ + 1 :=
    (Nat.size_le_size (show n + 1 ≤ 2 * n by omega)).trans ((size_two_mul_le n).trans (by omega))
  have e1 := Nat.mul_le_mul_left (2 * (n + 1)) h6
  have e2 := Nat.mul_le_mul_left (2 * (n + 1)) (h5.trans (Nat.add_le_add_right h7 _))
  have e3 : 2 * (n + 1) * (Λ + 2) + 2 * (n + 1) * (Λ + 1 + Nat.size X) ≤ 4 * n * (4 * Λ + Nat.size X) := by
    have : n + 1 ≤ 2 * n := by omega
    nlinarith
  omega

lemma MB_SF (hn : 2 ≤ n) : MB n Λ (Nat.size (chainB (n + 1) (FB n β))) 32 2 1 := by
  unfold MB; rw [pow_one]
  have h1 := size_chainB_le (β := β) hn (FB n β)
  have h2 := size_FB_le (β := β) hn
  have hL := two_le_lam (β := β) hn
  have : 4 * n * (4 * Λ + Nat.size (FB n β)) ≤ 32 * n ^ 2 * Λ := by
    have : 4 * Λ ≤ 4 * (n * Λ) := by nlinarith
    nlinarith
  omega

lemma MB_SG (hn : 2 ≤ n) : MB n Λ (Nat.size (chainB (n + 1) (chainB (n + 1) (FB n β)))) 144 3 1 := by
  unfold MB; rw [pow_one]
  have h1 := size_chainB_le (β := β) hn (chainB (n + 1) (FB n β))
  have h2 := MB_SF (β := β) hn
  unfold MB at h2; rw [pow_one] at h2
  have hL := two_le_lam (β := β) hn
  have : 4 * n * (4 * Λ + Nat.size (chainB (n + 1) (FB n β))) ≤ 144 * n ^ 3 * Λ := by
    have : 4 * Λ ≤ 4 * (n ^ 2 * Λ) := by nlinarith [Nat.one_le_pow 2 n (by omega)]
    nlinarith
  omega

/-! ### Generic bills -/

lemma MB.ofLe {x y c a b : ℕ} (h : x ≤ y) (hy : MB n Λ y c a b) : MB n Λ x c a b := MB.le h hy

lemma MB_minor (hn : 2 ≤ n) {x c a e : ℕ} (hx : MB n Λ x c a e) (he : 1 ≤ e) :
    MB n Λ (minorBits n x) (c + 2) (a + 1) e := by
  have hL := two_le_lam (β := β) hn
  have h1 : minorBits n x ≤ n * x + n * Λ + 1 := by
    unfold minorBits
    have := Nat.mul_le_mul_left n (Nat.add_le_add_left (size_n_le_lam (n := n) (β := β)) x)
    nlinarith
  refine MB.le h1 ?_
  have t1 : MB n Λ (n * x) c (a + 1) e := by
    have := MB.mul (MB.nn (n := n) (L := Λ)) hx
    exact MB.mono (by omega) (by omega) this (by omega) (by omega) (by omega)
  have t2 : MB n Λ (n * Λ) 1 (a + 1) e := by
    have := MB.mul (MB.nn (n := n) (L := Λ)) (MB.LL (n := n) (L := Λ))
    exact MB.mono (by omega) (by omega) this (by omega) (by omega) (by omega)
  have := MB.add_const (by omega) (by omega) (MB.add t1 t2) 1
  exact MB.mono (by omega) (by omega) this (by omega) le_rfl le_rfl

lemma MB_elim (hn : 2 ≤ n) {x c a e : ℕ} (hx : MB n Λ x c a e) (he : 1 ≤ e) :
    MB n Λ (elimBill mulBill n x) (8 * ((c + 4) * (c + 4))) (2 * a + 5) (2 * e) := by
  have hL := two_le_lam (β := β) hn
  have hm := MB_minor hn hx he
  have ho := MB.opB_mul (by omega) (by omega) hm hm
  have h8 : MB n Λ (8 * n ^ 3) 8 3 0 := by unfold MB; simp
  have := MB.mul h8 ho
  unfold elimBill
  exact MB.mono (by omega) (by omega) this (le_of_eq (by ring)) (by omega) (by omega)

lemma MB.add' (hn : 1 ≤ n) (hL : 1 ≤ Λ) {x y c1 c2 a1 a2 b1 b2 : ℕ} (h1 : MB n Λ x c1 a1 b1)
    (h2 : MB n Λ y c2 a2 b2) : MB n Λ (x + y) (c1 + c2) (max a1 a2) (max b1 b2) :=
  MB.add (MB.up hn hL h1 (le_max_left _ _) (le_max_left _ _)) (MB.up hn hL h2 (le_max_right _ _) (le_max_right _ _))

lemma MB.cmul {x c a b : ℕ} (k : ℕ) (h : MB n Λ x c a b) : MB n Λ (k * x) (k * c) a b := by
  have := MB.mul (MB.const (n := n) (L := Λ) k) h; simpa using this

lemma MB.npow (k : ℕ) : MB n Λ (n ^ k) 1 k 0 := by unfold MB; simp

lemma MB_one_le (hn : 2 ≤ n) {c a b : ℕ} (hc : 1 ≤ c) : MB n Λ 1 c a b := by
  have := MB.one_le (n := n) (L := Λ) (a := a) (b := b) (by omega) (by have := two_le_lam (β := β) hn; omega)
  unfold MB; nlinarith

/-- Small additive constants are absorbed (`k ≤ k·nᵃΛᵇ`). -/
lemma MB.addk (hn : 2 ≤ n) {x c a b : ℕ} (h : MB n Λ x c a b) (k : ℕ) : MB n Λ (x + k) (c + k) a b :=
  MB.add_const (by omega) (by have := two_le_lam (β := β) hn; omega) h k

/-! ### Step 1 and the constants -/

lemma size_nPts_le : Nat.size (nPts n) ≤ 2 * Λ + 1 := by
  unfold nPts
  have h1 := size_two_mul_le (n ^ 2)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have h2 := size_pow_le' (x := n) (k := 2) (by norm_num)
  have h3 := size_n_le_lam (n := n) (β := β)
  omega

lemma MB_ptBits (hn : 2 ≤ n) : MB n Λ (ptBits n (Nat.size β)) 9 1 1 := by
  have hL := two_le_lam (β := β) hn
  have h1 : ptBits n (Nat.size β) ≤ Λ + (4 * (n * Λ) + 2 * n) + 2 := by
    unfold ptBits
    have := Nat.mul_le_mul_left (2 * n) (size_nPts_le (n := n) (β := β))
    have := size_beta_le_lam (n := n) (β := β) (by omega)
    nlinarith
  refine MB.le h1 ?_
  have a1 : MB n Λ (4 * (n * Λ)) 4 1 1 := by
    have := MB.cmul 4 (MB.mul (MB.nn (n := n) (L := Λ)) (MB.LL (n := n) (L := Λ))); simpa using this
  have a2 : MB n Λ (2 * n) 2 1 0 := by have := MB.cmul 2 (MB.nn (n := n) (L := Λ)); simpa using this
  have := MB.addk hn (MB.add' (by omega) (by omega) (MB.LL (n := n) (L := Λ)) (MB.add' (by omega) (by omega) a1 a2)) 2
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

lemma MB_interp (hn : 2 ≤ n) : MB n Λ (interpBits n (Nat.size β)) 23 2 1 := by
  have hL := two_le_lam (β := β) hn
  have hm := MB_minor hn (MB_ptBits (β := β) hn) (by norm_num)
  have h2 : 2 * nPts n * Nat.size (nPts n) ≤ 4 * n ^ 2 * (2 * Λ + 1) := by
    unfold nPts; have := size_nPts_le (n := n) (β := β); unfold nPts at this; nlinarith
  have b1 : MB n Λ (4 * n ^ 2 * (2 * Λ + 1)) 12 2 1 := by
    have t : MB n Λ (2 * Λ + 1) 3 0 1 := by
      have := MB.addk hn (MB.cmul 2 (MB.LL (n := n) (L := Λ))) 1; simpa using this
    have := MB.cmul 4 (MB.mul (MB.npow (n := n) (β := β) 2) t); simpa [mul_assoc] using this
  have := MB.add' (by omega) (by omega) hm (MB.le h2 b1)
  unfold interpBits
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

/-- **Step 1** costs `O(n⁹λ²)`. -/
lemma MB_fBill (hn : 2 ≤ n) : MB n Λ (fBill mulBill n (Nat.size β)) 100000 9 2 := by
  have hL := two_le_lam (β := β) hn
  have hsn := size_n_le_lam (n := n) (β := β)
  have hs := size_beta_le_lam (n := n) (β := β) (by omega)
  have t1 : MB n Λ (n ^ 5 * (2 * Nat.size n + 3)) 5 5 1 := by
    have h : n ^ 5 * (2 * Nat.size n + 3) ≤ n ^ 5 * (2 * Λ + 3) := by gcongr
    refine MB.le h ?_
    have u : MB n Λ (2 * Λ + 3) 5 0 1 := by
      have := MB.addk hn (MB.cmul 2 (MB.LL (n := n) (L := Λ))) 3; simpa using this
    have := MB.mul (MB.npow (n := n) (β := β) 5) u; simpa using this
  have t2 : MB n Λ (n ^ 2 * (Nat.size β + 1)) 2 2 1 := by
    have h : n ^ 2 * (Nat.size β + 1) ≤ n ^ 2 * (Λ + 1) := by gcongr
    refine MB.le h ?_
    have u : MB n Λ (Λ + 1) 2 0 1 := by have := MB.addk hn (MB.LL (n := n) (L := Λ)) 1; simpa using this
    have := MB.mul (MB.npow (n := n) (β := β) 2) u; simpa using this
  have hP : MB n Λ (nPts n) 2 2 0 := by unfold nPts; have := MB.cmul 2 (MB.npow (n := n) (β := β) 2); simpa using this
  have t3 := MB.mul hP (MB_elim hn (MB_ptBits (β := β) hn) (by norm_num))
  have t4 := MB.mul (MB.cmul 4 (MB.pow hP 2))
    (MB.opB_mul (by omega) (by omega) (MB_interp (β := β) hn) (MB_interp (β := β) hn))
  have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) t1 t2) t3) t4
  unfold fBill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

lemma size_n1_le : Nat.size (n + 1) ≤ Λ + 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; have := two_le_lam (n := 0) (β := β); simp [lam] at *
  have := (Nat.size_le_size (show n + 1 ≤ 2 * n by omega)).trans (size_two_mul_le n)
  have := size_n_le_lam (n := n) (β := β); omega

lemma MB_sbT (hn : 2 ≤ n) : MB n Λ (Nat.size ((n + 1) * FB n β * 2 ^ (gridP n β - 1))) 40 4 1 := by
  have hL := two_le_lam (β := β) hn
  have h1 := size_mul_le2 ((n + 1) * FB n β) (2 ^ (gridP n β - 1))
  have h2 := size_mul_le2 (n + 1) (FB n β)
  have h3 : Nat.size (2 ^ (gridP n β - 1)) = gridP n β - 1 + 1 := Nat.size_pow
  have h4 := size_n1_le (n := n) (β := β)
  have h5 := size_FB_le (β := β) hn
  have h6 := gridP_le (β := β) hn
  have h7 := one_le_n4L (β := β) hn
  have h8 : 4 * (n * Λ) ≤ 4 * (n ^ 4 * Λ) := by
    have : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
    nlinarith
  have h9 : Λ ≤ n ^ 4 * Λ := Nat.le_mul_of_pos_left _ (by positivity)
  unfold MB; simp only [pow_one]; rw [show 40 * n ^ 4 * Λ = 40 * (n ^ 4 * Λ) by ring]
  omega

lemma MB_sNB (hn : 2 ≤ n) : MB n Λ (sNB n β) 75 4 1 := by
  have h1 := MB_sbT (β := β) hn
  have h2 := gridP_le (β := β) hn
  have h7 := one_le_n4L (β := β) hn
  unfold MB at *; simp only [pow_one] at *
  unfold sNB
  rw [show 75 * n ^ 4 * Λ = 75 * (n ^ 4 * Λ) by ring]
  rw [show 40 * n ^ 4 * Λ = 40 * (n ^ 4 * Λ) by ring] at h1
  omega

/-- The constants `D`, `𝓗`, `p`, `θ`, `𝓜` cost `O(n⁹λ³)`. -/
lemma MB_precBill (hn : 2 ≤ n) : MB n Λ (precBill mulBill n β) 100000 9 3 := by
  have hL := two_le_lam (β := β) hn
  have hf : 2 * n + 8 * Nat.size (4 * n + 8) + 2 * Nat.size (2 * n ^ 2) ≤ 2 * n + 12 * Λ + 26 := by
    have h1 : Nat.size (4 * n + 8) ≤ Λ + 3 := by
      have := (Nat.size_le_size (show 4 * n + 8 ≤ 2 * (4 * n) by omega)).trans (size_two_mul_le (4 * n))
      have := size_four_n_le (n := n); have := size_n_le_lam (n := n) (β := β); omega
    have h2 := size_nPts_le (n := n) (β := β)
    unfold nPts at h2
    omega
  have mf : MB n Λ (2 * n + 12 * Λ + 26) 40 1 1 := by
    have a := MB.add' (by omega) (by omega) (MB.cmul 2 (MB.nn (n := n) (L := Λ))) (MB.cmul 12 (MB.LL (n := n) (L := Λ)))
    have := MB.addk hn a 26
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have mo := MB.opB_mul (by omega) (by omega) (MB_SP (β := β) hn) (MB_SP (β := β) hn)
  have := MB.addk hn (MB.add' (by omega) (by omega) (MB.mul (MB.le hf mf) mo) (MB_SP (β := β) hn)) 2
  unfold precBill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

/-- `adj M(ρ̂)` and the column choice cost `O(n¹⁵λ²)`. -/
lemma MB_adjBill (hn : 2 ≤ n) :
    MB n Λ (adjBill mulBill n (Nat.size β) (gridP n β) (sNB n β) (SPB n β)) 4000000 15 2 := by
  have hL := two_le_lam (β := β) hn
  have hb : MB n Λ (Nat.size β + 2 * n * (sNB n β + gridP n β)) 217 5 1 := by
    have a := MB.mul (MB.cmul 2 (MB.nn (n := n) (L := Λ))) (MB.add (MB_sNB (β := β) hn) (MB_P (β := β) hn))
    have := MB.add' (by omega) (by omega) (MB_s (β := β) (n := n) (by omega)) a
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have e1 := MB_elim hn hb (by norm_num)
  have hm := MB_minor hn hb (by norm_num)
  have hc := MB.add' (by omega) (by omega) hm (MB.mul (MB.nn (n := n) (L := Λ)) (MB_SP (β := β) hn))
  have e2 := MB.mul (MB.cmul 2 (MB.npow (n := n) (β := β) 2)) (MB.opB_mul (by omega) (by omega) hc hc)
  have := MB.add' (by omega) (by omega) e1 e2
  unfold adjBill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

/-- Step 4 (order) costs `O(n³λ)`. -/
lemma MB_orderBill (hn : 2 ≤ n) : MB n Λ (orderBill mulBill n (Nat.size β)) 1000 3 1 := by
  have hL := two_le_lam (β := β) hn
  have h2 : MB n Λ 2 2 0 0 := MB.const 2
  have hs2 := MB.addk hn (MB_s (β := β) (n := n) (by omega)) 2
  have o := MB.opB_mul (by omega) (by omega) h2 hs2
  have t1 := MB.mul (MB.npow (n := n) (β := β) 2) (MB.cmul 2 o)
  have t2 := MB.mul (MB.npow (n := n) (β := β) 3) (MB.addk hn (MB_sn (n := n) (β := β)) 1)
  have := MB.add' (by omega) (by omega) t1 t2
  unfold orderBill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

lemma MB_n1 (hn : 2 ≤ n) : MB n Λ (n + 1) 2 1 0 := MB.addk hn (MB.nn (n := n) (L := Λ)) 1

/-- The check `det(U + tUᵀ) = f(t)` costs `O(n⁶λ²)`. -/
lemma MB_detCheckBill (hn : 2 ≤ n) :
    MB n Λ (detCheckBill mulBill n (Nat.size β) (Nat.size (FB n β))) 100000 6 2 := by
  have hL := two_le_lam (β := β) hn
  have hb : MB n Λ (Nat.size β + Nat.size n + 2) 4 0 1 :=
    MB.addk hn (MB.add (MB_s (β := β) (n := n) (by omega)) (MB_sn (n := n) (β := β))) 2
  have hsn1 : MB n Λ (Nat.size n + 1) 2 0 1 := MB.addk hn (MB_sn (n := n) (β := β)) 1
  have hx := MB.add' (by omega) (by omega) (MB_sF0 (β := β) hn) (MB.mul (MB_n1 (β := β) hn) hsn1)
  have t1 := MB_elim hn hb (by norm_num)
  have t2 := MB.mul (MB_n1 (β := β) hn) (MB.opB_mul (by omega) (by omega) hsn1 hx)
  have t3 := MB.cmul 2 (MB.add' (by omega) (by omega)
    (MB.add' (by omega) (by omega) (MB_minor hn hb (by norm_num)) (MB_sF0 (β := β) hn))
    (MB.mul (MB_n1 (β := β) hn) hsn1))
  have := MB.mul (MB_n1 (β := β) hn) (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) t1 t2) t3)
  unfold detCheckBill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

lemma MB_b5 (hn : 2 ≤ n) : MB n Λ (Nat.size β + sNB n β + gridP n β + 1) 110 4 1 := by
  have := MB.addk hn (MB.add' (by omega) (by have := two_le_lam (β := β) hn; omega)
    (MB.add' (by omega) (by have := two_le_lam (β := β) hn; omega) (MB_s (β := β) (n := n) (by omega))
      (MB_sNB (β := β) hn)) (MB_P (β := β) hn)) 1
  exact MB.mono (by omega) (by have := two_le_lam (β := β) hn; omega) this (by norm_num) (by norm_num) (by norm_num)

lemma MB_kBits (hn : 2 ≤ n) : MB n Λ (kBits n (Nat.size β) (gridP n β) (sNB n β)) 120 5 1 := by
  have hL := two_le_lam (β := β) hn
  have hm := MB_minor hn (MB_b5 (β := β) hn) (by norm_num)
  have h1 : kBits n (Nat.size β) (gridP n β) (sNB n β) =
      minorBits n (Nat.size β + sNB n β + gridP n β + 1) + 2 * Nat.size n + Nat.size β := rfl
  rw [h1]
  have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) hm (MB.cmul 2 (MB_sn (n := n) (β := β))))
    (MB_s (β := β) (n := n) (by omega))
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

/-- Step 5 (`K(U)` at `ρ̂`, signs, sign test) costs `O(n¹³λ²)`. -/
lemma MB_step5Bill (hn : 2 ≤ n) :
    MB n Λ (step5Bill mulBill n (Nat.size β) (gridP n β) (sNB n β) (SPB n β)) 10000000 13 2 := by
  have hL := two_le_lam (β := β) hn
  have hk := MB_kBits (β := β) hn
  have t1 := MB_elim hn (MB_b5 (β := β) hn) (by norm_num)
  have hs1 : MB n Λ (Nat.size β + 1) 2 0 1 := MB.addk hn (MB_s (β := β) (n := n) (by omega)) 1
  have t2 := MB.mul (MB.cmul 2 (MB.npow (n := n) (β := β) 3)) (MB.opB_mul (by omega) (by omega) hk hs1)
  have hkS := MB.add' (by omega) (by omega) hk (MB.mul (MB.nn (n := n) (L := Λ)) (MB_SP (β := β) hn))
  have t3 := MB.mul (MB.cmul 2 (MB.npow (n := n) (β := β) 2)) (MB.opB_mul (by omega) (by omega) hkS hkS)
  have t4 := MB.mul (MB.cmul 2 (MB.npow (n := n) (β := β) 2))
    (MB.addk hn (MB.cmul 2 (MB_s (β := β) (n := n) (by omega))) 4)
  have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) t1 t2) t3) t4
  unfold step5Bill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

/-- The trial rows cost `O(n¹²λ²)`. -/
lemma MB_trialBill (hn : 2 ≤ n) :
    MB n Λ (trialBill mulBill n (Nat.size β) (gridP n β) (sNB n β) (SPB n β)) 100000000 12 2 := by
  have hL := two_le_lam (β := β) hn
  have hT : MB n Λ (trialBits n (Nat.size β) (gridP n β) (sNB n β) (SPB n β)) 700 5 1 := by
    have h1 : trialBits n (Nat.size β) (gridP n β) (sNB n β) (SPB n β) =
        kBits n (Nat.size β) (gridP n β) (sNB n β) + 4 * (sNB n β + gridP n β) + 2 * SPB n β + Nat.size n + 8 := rfl
    rw [h1]
    have := MB.addk hn (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega)
      (MB.add' (by omega) (by omega) (MB_kBits (β := β) hn)
        (MB.cmul 4 (MB.add (MB_sNB (β := β) hn) (MB_P (β := β) hn))))
      (MB.cmul 2 (MB_SP (β := β) hn))) (MB_sn (n := n) (β := β))) 8
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have hin := MB.addk hn (MB.add' (by omega) (by omega) (MB.cmul 8 (MB.opB_mul (by omega) (by omega) hT hT)) hT) 1
  have := MB.mul (MB.mul (MB_n1 (β := β) hn) (MB.nn (n := n) (L := Λ))) hin
  unfold trialBill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

lemma MB_rowsCheck (hn : 2 ≤ n) : MB n Λ ((n + 1) * (n * (Zrow n β + 1))) 60 6 1 := by
  have hL := two_le_lam (β := β) hn
  have := MB.mul (MB_n1 (β := β) hn) (MB.mul (MB.nn (n := n) (L := Λ)) (MB.addk hn (MB_Z (β := β) hn) 1))
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

/-! ### Step 3: the Sturm counts and the bisection -/

lemma MB_hvalStep (hn : 2 ≤ n) {ℓ S sN P : ℕ} (hℓ : MB n Λ ℓ 2 1 0) (hsℓ : MB n Λ (Nat.size ℓ) 2 0 1)
    (hS : MB n Λ S 144 3 1) (hsN : MB n Λ sN 75 4 1) (hP : MB n Λ P 33 4 1) :
    MB n Λ (hvalStep mulBill ℓ S sN P) 100000 9 2 := by
  have hL := two_le_lam (β := β) hn
  have hX : MB n Λ (Nat.size ℓ + S + ℓ * sN) 300 5 1 := by
    have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) hsℓ hS) (MB.mul hℓ hsN)
    exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)
  have t1 := MB.mul (MB.addk hn hsN 1) (MB.addk hn hX 1)
  have t2 := MB.cmul 2 (MB.addk hn (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega)
    (MB.add' (by omega) (by omega) hS (MB.mul hP hℓ)) hsN) hX) 2)
  have := MB.add' (by omega) (by omega) t1 t2
  unfold hvalStep mulBill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

lemma MB_vatBill (hn : 2 ≤ n) {k ℓ S P sb : ℕ} (hk : MB n Λ k 3 1 0) (hℓ : MB n Λ ℓ 2 1 0)
    (hsℓ : MB n Λ (Nat.size ℓ) 2 0 1) (hS : MB n Λ S 144 3 1) (hP : MB n Λ P 33 4 1)
    (hsb : MB n Λ sb 40 4 1) : MB n Λ (vatBill mulBill k ℓ S P sb) 700000 11 2 := by
  have hL := two_le_lam (β := β) hn
  have hsN : MB n Λ (P + sb + 2) 75 4 1 := MB.addk hn (MB.add hP hsb) 2
  have hh := MB.mul hℓ (MB_hvalStep hn hℓ hsℓ hS hsN hP)
  have := MB.addk hn (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega)
    (MB.addk hn (MB.add' (by omega) (by omega) hP hsb) 3) (MB.mul hk hh)) hk) 1
  unfold vatBill hvalBill
  exact MB.mono (by omega) (by omega) this (by norm_num) (by norm_num) (by norm_num)

lemma MB_nextRem (hn : 2 ≤ n) {ℓ S : ℕ} (hℓ : MB n Λ ℓ 2 1 0) (hS : MB n Λ S 144 3 1) :
    MB n Λ (nextRemBill mulBill ℓ ℓ S S) 1000000000 13 3 := by
  have hL := two_le_lam (β := β) hn
  have hpb : MB n Λ (premBits ℓ ℓ S S) 440 4 1 := by
    have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) hS (MB.mul hℓ (MB.addk hn hS 2))) hℓ
    unfold premBits
    exact MB.mono (by omega) (by omega) (MB.le (le_of_eq (by ring)) this) (by norm_num) (by norm_num) (by norm_num)
  have hf := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB.cmul 2 (MB.pow hℓ 2))
    (MB.mul hℓ (MB.addk hn (MB.cmul 2 hpb) 2))) hℓ
  have t1 := MB.mul hf (MB.opB_mul (by omega) (by omega) hpb hpb)
  have t2 := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB.mul hℓ (MB.addk hn hpb 1))
    (MB.mul hℓ (MB.addk hn hS 1))) (MB.mul hℓ (MB.addk hn hS 1))
  have := MB.add' (by omega) (by omega) t1 t2
  unfold nextRemBill
  exact MB.mono (by omega) (by omega) (MB.le (le_of_eq (by ring)) this) (by norm_num) (by norm_num) (by norm_num)

lemma MB_sturmBill (hn : 2 ≤ n) {ℓ S : ℕ} (hℓ : MB n Λ ℓ 2 1 0) (hsℓ : MB n Λ (Nat.size ℓ) 2 0 1)
    (hS : MB n Λ S 144 3 1) : MB n Λ (sturmBill mulBill ℓ S) 10000000000 14 3 := by
  have hL := two_le_lam (β := β) hn
  have hd := MB.mul hℓ (MB.opB_mul (by omega) (by omega) hsℓ hS)
  have hnr := MB_nextRem hn hℓ hS
  have := MB.add' (by omega) (by omega) (MB.addk hn (MB.add' (by omega) (by omega) hd hℓ) 1)
    (MB.mul hℓ (MB.add' (by omega) (by omega) (MB.addk hn hℓ 1) hnr))
  unfold sturmBill derivBill
  exact MB.mono (by omega) (by omega) (MB.le (le_of_eq (by ring)) this) (by norm_num) (by norm_num) (by norm_num)

/-- **Step 3** (Sturm sequences, bisection, simplicity test) costs `O(n¹⁵λ³)`. -/
lemma MB_rootBill (hn : 2 ≤ n) :
    MB n Λ (rootBill mulBill (n + 1) (FB n β) (gridP n β)) 1000000000000 15 3 := by
  have hL := two_le_lam (β := β) hn
  have hℓ : MB n Λ (n + 1) 2 1 0 := MB_n1 (β := β) hn
  have hk : MB n Λ (n + 1 + 1) 3 1 0 := MB.addk hn hℓ 1
  have hsℓ : MB n Λ (Nat.size (n + 1)) 2 0 1 := by
    unfold MB; have := size_n1_le (n := n) (β := β); simp; omega
  have hSF : MB n Λ (Nat.size (chainB (n + 1) (FB n β))) 144 3 1 :=
    MB.mono (by omega) (by omega) (MB_SF (β := β) hn) (by norm_num) (by norm_num) le_rfl
  have hSG := MB_SG (β := β) hn
  have hP := MB_P (β := β) hn
  have hsb := MB_sbT (β := β) hn
  have v1 := MB_vatBill hn hk hℓ hsℓ hSF hP hsb
  have v2 := MB_vatBill hn hk hℓ hsℓ hSG hP hsb
  have s1 := MB_sturmBill hn hℓ hsℓ hSF
  have s2 := MB_sturmBill hn hℓ hsℓ hSG
  have ht := MB.addk hn (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega)
    (MB.mul hℓ (MB.addk hn (MB_sF0 (β := β) hn) 1)) hP) hsb) 2
  have hbis := MB.mul hsb (MB.add' (by omega) (by omega) (MB.addk hn (MB.cmul 2 hsb) 2) v1)
  have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega)
    (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) s1 ht) (MB.cmul 2 v1)) hbis) s2) (MB.cmul 2 v2)
  unfold rootBill
  exact MB.mono (by omega) (by omega) (MB.le (le_of_eq (by ring)) this) (by norm_num) (by norm_num) (by norm_num)

/-- **The non-descent steps of a run cost `O(n¹⁵λ³)`** (Theorem 8.3, schoolbook bill). -/
theorem ndBill_le (hn : 2 ≤ n) : ndBill mulBill n β ≤ 2000000000000 * n ^ 15 * Λ ^ 3 := by
  have hL := two_le_lam (β := β) hn
  have := MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega)
    (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega)
    (MB.add' (by omega) (by omega) (MB.add' (by omega) (by omega) (MB_fBill (β := β) hn) (MB_precBill (β := β) hn))
      (MB_rootBill (β := β) hn)) (MB_adjBill (β := β) hn)) (MB_orderBill (β := β) hn))
      (MB_detCheckBill (β := β) hn)) (MB_step5Bill (β := β) hn)) (MB_trialBill (β := β) hn))
    (MB_rowsCheck (β := β) hn)
  have h := MB.mono (by omega) (by omega) this (show _ ≤ 2000000000000 by norm_num) (show _ ≤ 15 by norm_num)
    (show _ ≤ 3 by norm_num)
  exact h

end

end QuiverMutation.Paper
