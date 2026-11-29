import QuiverMutation.Affine.CostF

/-!
# An explicit polynomial cost bound for the fueled macro

`CF n a E X Co` (CostF.lean) depends on `E` and `X` through bit lengths. Here `CF n a E X Co ≤
CFP n a (Nat.size E) X Co` for an explicit polynomial `CFP` in `n, a, Nat.size E, X, Co`
(**`cost_affMacroF_le_poly`**). With `W = n + a + size E + X + 1` and `Z = 2^W`, every parameter of the
fast path is at most a fixed power of `Z` (the coefficient cap at most `Z^(19 n)`), so the two bit lengths are
at most `(19 n + 12) W` and `62 W + 2`.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel

/-- The bit length bound of the rounding exponents. -/
def eP (n a s X : ℕ) : ℕ := (19 * n + 12) * (n + a + s + X + 1)
/-- The bisection length bound. -/
def nbP (n a s X : ℕ) : ℕ := 62 * (n + a + s + X + 1) + 2
/-- One random access. -/
def RP (n a s X : ℕ) : ℕ :=
  n * (LwB n + 1) * 5 * n ^ 3 + n * (2 * eP n a s X + 3) * 5 * n ^ 3 + 5 * n ^ 3 +
    fuelBnd n * (5 * n ^ 3 + 5 * n)
/-- The fast path. -/
def fastP (n a s X Co : ℕ) : ℕ :=
  preCostF n n + cFl n Co + RP n a s X + cXBnd n Co + nbP n a s X * (RP n a s X + 4 + cXBnd n Co) +
    blkBnd n Co
/-- One component. -/
def compP (n a s X Co : ℕ) : ℕ :=
  ((n + 1) ^ 3 + 1) * (cTp n Co + 4 * n * n * n + 4) + fastP n a s X Co
/-- **The explicit polynomial cost bound** (in `n`, `a`, `s = Nat.size E`, `X`, `Co`). -/
def CFP (n a s X Co : ℕ) : ℕ := n * (4 * n ^ 5 + n * n + compP n a s X Co)

section Bits

variable {Z : ℕ}

lemma pm {x y i j : ℕ} (hx : x ≤ Z ^ i) (hy : y ≤ Z ^ j) : x * y ≤ Z ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

lemma pa (h2 : 2 ≤ Z) {x y i : ℕ} (hx : x ≤ Z ^ i) (hy : y ≤ Z ^ i) : x + y ≤ Z ^ (i + 1) := by
  rw [pow_succ]; nlinarith

lemma pw (h2 : 2 ≤ Z) {x i j : ℕ} (hij : i ≤ j) (hx : x ≤ Z ^ i) : x ≤ Z ^ j :=
  hx.trans (Nat.pow_le_pow_right (by omega) hij)

lemma log2_le_of_le_two_pow {x k : ℕ} (h : x ≤ 2 ^ k) : Nat.log2 x ≤ k := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have := (Nat.log2_lt hx.ne').2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)))
    omega

end Bits

/-- **The bit lengths are polynomial.** -/
lemma bits_le (n a E X : ℕ) :
    eBnd n a E X ≤ eP n a (Nat.size E) X ∧ nbBnd n a E X ≤ nbP n a (Nat.size E) X := by
  set W := n + a + Nat.size E + X + 1 with hW
  set Z := 2 ^ W with hZ
  have hWpos : 1 ≤ W := by omega
  have h2 : 2 ≤ Z ^ 1 := by
    rw [pow_one, hZ]; calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hWpos
  have h2' : 2 ≤ Z := by simpa using h2
  have hle : ∀ k, k ≤ W → 2 ^ k ≤ Z ^ 1 := fun k hk => by
    rw [pow_one]; exact Nat.pow_le_pow_right (by norm_num) hk
  have h1 : 1 ≤ Z ^ 1 := by omega
  have hn : n ≤ Z ^ 1 := (Nat.lt_two_pow_self).le.trans (hle n (by omega))
  have hn1 : n + 1 ≤ Z ^ 1 := (Nat.lt_two_pow_self).trans_le (hle n (by omega))
  have ha : a ≤ Z ^ 1 := (Nat.lt_two_pow_self).le.trans (hle a (by omega))
  have hE : E ≤ Z ^ 1 := (Nat.lt_size_self E).le.trans (hle _ (by omega))
  have hX1 : 2 ^ X + 1 ≤ Z ^ 1 := by
    have : 2 ^ X + 1 ≤ 2 ^ (X + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := X); omega
    exact this.trans (hle _ (by omega))
  -- the parameters
  have hcb : classBound n ≤ Z ^ 4 := by
    unfold classBound
    have : (n + 1) ^ 3 ≤ Z ^ 3 := by
      calc (n + 1) ^ 3 ≤ (Z ^ 1) ^ 3 := Nat.pow_le_pow_left hn1 3
        _ = Z ^ 3 := by ring
    exact pm h2 this
  have hEs : EsB E X ≤ Z ^ 2 := pm hE hX1
  have hp : pBnd n a E X ≤ Z ^ 7 := by
    unfold pBnd; exact pm (pm (pm (pm hn hn) ha) hEs) hEs
  have hcb1 : 1 + 2 * classBound n ≤ Z ^ 6 := pa h2' (pw h2' (by omega) h1) (pm h2 hcb)
  have hδ : δBnd n ≤ Z ^ 7 := by unfold δBnd; exact pm h2 hcb1
  have hbd : bdBnd n ≤ Z ^ 9 := by unfold bdBnd; exact pm (pm h2 hn) hδ
  have hl : lBnd n a E X ≤ Z ^ 15 := by unfold lBnd; exact pm (pm hn hδ) hp
  have hU : UBnd n X ≤ Z ^ 11 := by
    unfold UBnd
    have : 2 ^ X + 3 ≤ Z ^ 2 := by
      have := pa h2' hX1 h2; simpa [show 2 ^ X + 1 + 2 = 2 ^ X + 3 by ring] using this
    exact pm this hbd
  have hH : HBnd n a E X ≤ Z ^ 25 := by
    unfold HBnd
    have e1 : bdBnd n * (n * pBnd n a E X) ≤ Z ^ 17 := pm hbd (pm hn hp)
    have e2 : 2 * n * lBnd n a E X ≤ Z ^ 17 := pm (pm h2 hn) hl
    have hs : bdBnd n * (n * pBnd n a E X) + 2 * n * lBnd n a E X ≤ Z ^ 18 := pa h2' e1 e2
    exact pa h2' (pm hs hcb1) (pw h2' (by omega) h1)
  have hBv : BvBnd n a E X ≤ Z ^ 18 := by
    unfold BvBnd
    have e1 : bdBnd n * pBnd n a E X ≤ Z ^ 16 := pm hbd hp
    have e2 : 2 * lBnd n a E X ≤ Z ^ 16 := pm h2 hl
    exact pm hn (pa h2' e1 e2)
  have hcv : cvBnd n a E X ≤ Z ^ (19 * n) := by
    unfold cvBnd
    have hf : n.factorial ≤ Z ^ n := (Nat.factorial_le_pow n).trans (by
      calc n ^ n ≤ (Z ^ 1) ^ n := Nat.pow_le_pow_left hn n
        _ = Z ^ n := by rw [pow_one])
    have hm : max 2 (BvBnd n a E X) ≤ Z ^ 18 := max_le (pw h2' (by omega) h2) hBv
    have hmn : (max 2 (BvBnd n a E X)) ^ n ≤ Z ^ (18 * n) := by
      calc (max 2 (BvBnd n a E X)) ^ n ≤ (Z ^ 18) ^ n := Nat.pow_le_pow_left hm n
        _ = Z ^ (18 * n) := by rw [← pow_mul]
    have := pm hf hmn
    rwa [show n + 18 * n = 19 * n by ring] at this
  constructor
  · unfold eBnd eP
    apply log2_le_of_le_two_pow
    have h3 : UBnd n X * cvBnd n a E X + 2 ≤ Z ^ (11 + 19 * n + 1) :=
      pa h2' (pm hU hcv) (pw h2' (by omega) h2)
    calc UBnd n X * cvBnd n a E X + 2 ≤ Z ^ (11 + 19 * n + 1) := h3
      _ = 2 ^ ((19 * n + 12) * (n + a + Nat.size E + X + 1)) := by
        rw [hZ, ← pow_mul]; congr 1; rw [hW]; ring
  · unfold nbBnd nbP
    have h3 : (UBnd n X + 1) * HBnd n a E X ^ 2 ≤ Z ^ 62 := by
      have hU1 : UBnd n X + 1 ≤ Z ^ 12 := pa h2' hU (pw h2' (by omega) h1)
      have hH2 : HBnd n a E X ^ 2 ≤ Z ^ 50 := by
        calc HBnd n a E X ^ 2 ≤ (Z ^ 25) ^ 2 := Nat.pow_le_pow_left hH 2
          _ = Z ^ 50 := by ring
      exact pm hU1 hH2
    have := log2_le_of_le_two_pow (h3.trans (by rw [hZ, ← pow_mul, mul_comm]))
    omega

lemma CF_le_CFP (n a E X Co : ℕ) : CF n a E X Co ≤ CFP n a (Nat.size E) X Co := by
  obtain ⟨he, hnb⟩ := bits_le n a E X
  have hR : RBnd n a E X ≤ RP n a (Nat.size E) X := by
    unfold RBnd RP; gcongr
  unfold CF CFP compBnd compP fastBnd fastP
  gcongr

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n)

/-- **The cost of the fueled macro is polynomial.** On inputs with entries `≤ E`, with `|A i j| ≤ a` and an
oracle whose calls on vectors with entries `≤ V` cost `≤ Co`, with `Vq n a E X ≤ V`: whatever the oracle
answers, the macro costs at most the explicit polynomial `CFP n a (Nat.size E) X Co`. -/
theorem cost_affMacroF_le_poly {Co V a : ℕ} (hO : ∀ v : Vec n, SmallV V v → (O.lin v).cost ≤ Co)
    (hA : ∀ i j, |A i j| ≤ (a : ℤ)) {E X : ℕ} (hV : Vq n a E X ≤ V) {Γ : Fin n → Vec n}
    (hΓ : ∀ i, SmallV E (Γ i)) (P : Finset (Fin n)) :
    (affMacroF A O S y X Γ P).cost ≤ CFP n a (Nat.size E) X Co :=
  (cost_affMacroF_le A O S y hO hA hV hΓ P).trans (CF_le_CFP n a E X Co)

end Affine

end QuiverMutation
