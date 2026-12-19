import QuiverMutation.Paper.TimeD.Cost

/-!
# Theorem 8.3, step 6: the bit cost of one descent

* `descentC_cost`: on every input (`U` upper unitriangular with entries at most `ū`, `w` without zero entry),
  `descentC U w` costs at most `57000 n⁹ Z⁴ + 1700 n⁵ Z² (s + 1)` bit operations (schoolbook), `Z = bl(h̄)` the
  largest bit length of an entry of `w`, `s = bl(ū)`. The paper's accounting: `Ω ≤ 2n³Z` sweeps, `≤ 2n⁴Z` moves,
  each crossing `O(n · Z · K)` with `K` the bit length of the contacts, `K = O(n⁴Z² + s)` by Theorem 5.8;
  the term in `s` comes from the factor `2ū n²` of the contact bound of Theorem 5.8.
* `descentCapC_cost`: the abandoning variant with cap `K₀` (`k = bl(K₀)`) costs at most
  `1900 n⁵ (Z + k + bl(n) + 3)³ + 16 n² (s + 1)` on every input: `O(n⁵Z³)` when `k = O(Z)`.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-! ### Arithmetic -/

/-- One round (step 2 and a sweep of at most `n` moves), schoolbook bill, with a cap of `k` bits or none. -/
lemma round_le (n Z K c : ℕ) (hn : 1 ≤ n) (cap : Option ℕ) (hcap : capBill cap n Z K ≤ c * (n * ((Z + 2) *
    (K + Z + Nat.size n + 3)))) :
    stepBill n Z K + n * moveBill mulBill cap n Z K ≤
      (111 + c) * (n * (n * ((Z + 2) * (K + Z + Nat.size n + 3)))) := by
  set X := K + Z + Nat.size n + 3 with hX
  set P := Z + 2 with hP
  have hX1 : 1 ≤ X := by omega
  have hP1 : 1 ≤ P := by omega
  have hPX : X ≤ P * X := Nat.le_mul_of_pos_left _ hP1
  have hPX' : P ≤ P * X := Nat.le_mul_of_pos_right _ hX1
  have hB1 : P * X ≤ n * (P * X) := Nat.le_mul_of_pos_left _ hn
  have hBn : n ≤ n * (P * X) := Nat.le_mul_of_pos_right _ (by nlinarith)
  have hM : mulBill (Z + 2) (K + Z + 3) ≤ P * X := Nat.mul_le_mul le_rfl (by omega)
  have hnM : n * mulBill (Z + 2) (K + Z + 3) ≤ n * (P * X) := Nat.mul_le_mul_left _ hM
  have hnL : n * (K + Z + 3) ≤ n * (P * X) := Nat.mul_le_mul_left _ (le_trans (by omega) hPX)
  have hnZ : n * (6 * Z + 6) ≤ 6 * (n * (P * X)) := by
    have : n * (6 * Z + 6) ≤ n * (6 * (P * X)) := Nat.mul_le_mul_left _ (by nlinarith)
    linarith
  have hcross : crossBill mulBill n Z K ≤ 87 * (n * (P * X)) := by
    unfold crossBill
    have e : n * (12 * mulBill (Z + 2) (K + Z + 3) + 20 * (K + Z + 3) + 6) =
      12 * (n * mulBill (Z + 2) (K + Z + 3)) + 20 * (n * (K + Z + 3)) + 6 * n := by ring
    rw [e]; omega
  have hmove : moveBill mulBill cap n Z K ≤ (101 + c) * (n * (P * X)) := by
    unfold moveBill
    have : Nat.size n ≤ X := by omega
    nlinarith
  have hstep : stepBill n Z K ≤ 10 * (n * (n * (P * X))) := by
    unfold stepBill
    have h1 : n * (n * (K + 2 * Z + 2 * Nat.size n + 3)) ≤ n * (n * (2 * (P * X))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith))
    have h2 : n * (4 * Z + 2) ≤ n * (4 * (P * X)) := Nat.mul_le_mul_left _ (by nlinarith)
    have h3 : n * (P * X) ≤ n * (n * (P * X)) := Nat.le_mul_of_pos_left _ hn
    nlinarith
  have h4 : n * moveBill mulBill cap n Z K ≤ n * ((101 + c) * (n * (P * X))) := Nat.mul_le_mul_left _ hmove
  nlinarith

/-- `Ω + 1 ≤ 5 n³ Z` (Theorem 5.8: `Ω ≤ (1 + n Z)(n² + 1)`), for `n, Z ≥ 1`. -/
lemma omega_succ_le {Ω n Z : ℕ} (h : Ω ≤ (1 + n * Z) * (n * n + 1)) (hn : 1 ≤ n) (hZ : 1 ≤ Z) :
    Ω + 1 ≤ 5 * (n * (n * (n * Z))) := by
  have h1 : 1 + n * Z ≤ 2 * (n * Z) := by nlinarith
  have h2 : n * n + 1 ≤ 2 * (n * n) := by nlinarith
  have h3 : (1 + n * Z) * (n * n + 1) ≤ 2 * (n * Z) * (2 * (n * n)) := Nat.mul_le_mul h1 h2
  have h4 : 1 ≤ n * (n * (n * Z)) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul hn hn)) hZ
    simpa [mul_assoc] using this
  nlinarith

lemma size_le_of_lt_two_pow {a k : ℕ} (h : a < 2 ^ k) : Nat.size a ≤ k := Nat.size_le.2 h

lemma size_two_mul_add_three_le (h : ℕ) : Nat.size (2 * h + 3) ≤ Nat.size h + 2 := by
  apply size_le_of_lt_two_pow
  have := Nat.lt_size_self h
  rw [pow_add]; omega

lemma size_mul_le' (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := LinAlg.size_mul_le a b

lemma one_le_size_hbar (hw : ∀ ℓ, w ℓ ≠ 0) (ℓ : Fin n) : 1 ≤ Nat.size (hbar w) := by
  have : 1 ≤ hbar w := by
    have := abs_le_hbar w ℓ
    have h0 : 0 < |w ℓ| := abs_pos.2 (hw ℓ)
    omega
  exact Nat.size_pos.2 this

lemma size_two_mul_sq_le (ub n : ℕ) : Nat.size (2 * ub * n ^ 2) ≤ Nat.size ub + 2 * n + 2 := by
  have h1 := size_mul_le' (2 * ub) (n ^ 2)
  have h2 := size_mul_le' 2 ub
  have h3 : Nat.size (n ^ 2) ≤ 2 * n := by
    rw [pow_two]
    have := size_mul_le' n n
    have := LinAlg.size_le_self n
    omega
  have h4 : Nat.size 2 = 2 := by decide
  omega

/-! ### Theorem 8.3, step 6: one descent -/

/-- The bound of `descentC_cost`: `70000 n⁹ Z⁴ + 1700 n⁵ Z² (s + 1)`. -/
def descentBound (n Z s : ℕ) : ℕ := 70000 * n ^ 9 * Z ^ 4 + 1700 * n ^ 5 * Z ^ 2 * (s + 1)

lemma cost_descentC_eq (U : Mat n) (w : Vec n) : (descentC U w).cost = (descentG mulBill none U w).cost := by
  simp [descentC, descentCB]

/-- The final arithmetic: `initBill + (Ω + 1)(round) ≤ descentBound`. -/
lemma runBill_le_descentBound {n Z s Ω K : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (hΩ : Ω + 1 ≤ 5 * (n * (n * (n * Z))))
    (hX : K + Z + Nat.size n + 3 ≤ (s + 1) + 40 * (n * (n * (n * (n * (Z * Z)))))) :
    runBill mulBill none n Ω Z s K ≤ descentBound n Z s := by
  unfold runBill descentBound
  have hround := round_le n Z K 0 hn none (by simp [capBill])
  set X := K + Z + Nat.size n + 3
  have hinit : initBill mulBill none n Z s ≤ 2 * n * (Z + 1) + n * (n * (4 * s + 9)) := by
    unfold initBill capInitBill mulBill; simp only [add_zero]
    have : n * (n * (2 * s + 1 + 2 * 2 + 2 * (s + 2))) = n * (n * (4 * s + 9)) := by ring
    omega
  have hZ2 : Z + 2 ≤ 3 * Z := by omega
  -- the rounds
  have h1 : (Ω + 1) * (stepBill n Z K + n * moveBill mulBill none n Z K) ≤
      5 * (n * (n * (n * Z))) * (111 * (n * (n * ((Z + 2) * X)))) :=
    Nat.mul_le_mul hΩ (by simpa using hround)
  have h2 : 5 * (n * (n * (n * Z))) * (111 * (n * (n * ((Z + 2) * X)))) ≤
      1665 * (n ^ 5 * Z ^ 2) * X := by
    have : (Z + 2) * X ≤ 3 * Z * X := Nat.mul_le_mul_right _ hZ2
    have e : 5 * (n * (n * (n * Z))) * (111 * (n * (n * (3 * Z * X)))) = 1665 * (n ^ 5 * Z ^ 2) * X := by ring
    rw [← e]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
  have h3 : 1665 * (n ^ 5 * Z ^ 2) * X ≤ 1665 * (n ^ 5 * Z ^ 2) * ((s + 1) + 40 * (n * (n * (n * (n * (Z * Z)))))) :=
    Nat.mul_le_mul_left _ hX
  have e3 : 1665 * (n ^ 5 * Z ^ 2) * ((s + 1) + 40 * (n * (n * (n * (n * (Z * Z)))))) =
      1665 * n ^ 5 * Z ^ 2 * (s + 1) + 66600 * n ^ 9 * Z ^ 4 := by ring
  -- step 1
  have hn5 : n ≤ n ^ 9 * Z ^ 4 := by
    have : 1 ≤ n ^ 8 * Z ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n = n * 1 := (mul_one n).symm
      _ ≤ n * (n ^ 8 * Z ^ 4) := Nat.mul_le_mul_left _ this
      _ = n ^ 9 * Z ^ 4 := by ring
  have hnZ : n * Z ≤ n ^ 9 * Z ^ 4 := by
    have : 1 ≤ n ^ 8 * Z ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n * Z = n * Z * 1 := (mul_one _).symm
      _ ≤ n * Z * (n ^ 8 * Z ^ 3) := Nat.mul_le_mul_left _ this
      _ = n ^ 9 * Z ^ 4 := by ring
  have hn2 : n * (n * (4 * s + 9)) ≤ 9 * n ^ 5 * Z ^ 2 * (s + 1) := by
    have : 1 ≤ n ^ 3 * Z ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n * (n * (4 * s + 9)) ≤ n * (n * (9 * (s + 1))) := by
          apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; omega
      _ = 9 * (n ^ 2 * (s + 1)) * 1 := by ring
      _ ≤ 9 * (n ^ 2 * (s + 1)) * (n ^ 3 * Z ^ 2) := Nat.mul_le_mul_left _ this
      _ = 9 * n ^ 5 * Z ^ 2 * (s + 1) := by ring
  have hinit' : 2 * n * (Z + 1) ≤ 4 * (n ^ 9 * Z ^ 4) := by nlinarith
  nlinarith

/-- **Theorem 8.3, step 6: the bit cost of one run of Algorithm 5.2.** On every input (`U` upper unitriangular
with entries at most `ū` in absolute value, `w` an integer row with no zero entry), the costed descent
`descentC U w` (schoolbook multiplication, the charging rules of `Paper/TimeD/Defs.lean`) uses at most
`70000 n⁹ Z⁴ + 1700 n⁵ Z² (s + 1)` bit operations, where `Z = bl(h̄)` is the largest bit length of an entry of `w`
and `s = bl(ū)`. Paper (proof of Theorem 8.3, *Step 6*): `Ω ≤ 2n³Z` sweeps, `≤ 2n⁴Z` moves, vector entries of
`≤ 4n⁴Z²` bits, contacts of `≤ 9n⁴Z²` bits (when `ū` is bounded as in §6), each crossing `O(n · Z · n⁴Z²)`, so one
run costs `O(n⁹Z⁴)`; the term in `s` is the factor `2ūn²` of the contact bound of Theorem 5.8. -/
theorem descentC_cost (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    (descentC U w).cost ≤ descentBound n (Nat.size (hbar w)) (Nat.size ub) := by
  have hT := thm_5_8 hU hw ub hUb
  set K := Nat.size (2 * ub * n ^ 2) + (2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) + 1)
  have hK : BitsBound U w none K := by
    intro c st hc hst _
    refine ⟨fun ℓ i => ?_, fun ℓ ℓ' => hT.2.2.2.2.2.2 c hc st hst ℓ ℓ'⟩
    have h1 := hT.2.2.2.2.2.1 c hc st hst ℓ i
    have h2 : (n - 1) * Omega w * Nat.size (2 * hbar w + 3) ≤ 2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    exact h1.trans (by omega)
  have hG := descentG_cost_le hU hw monoBill_mulBill none hK hUb
  rw [cost_descentC_eq]
  refine hG.trans ?_
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    simp [runBill, initBill, stepBill, capInitBill, descentBound]
  set Z := Nat.size (hbar w)
  set s := Nat.size ub
  have hZ : 1 ≤ Z := one_le_size_hbar hw ⟨0, hn⟩
  have hΩ1 := omega_succ_le hT.2.2.2.2.1 hn hZ
  apply runBill_le_descentBound hn hZ hΩ1
  -- the bit length of the contacts
  have hs2 := size_two_mul_sq_le ub n
  have hs3 := size_two_mul_add_three_le (hbar w)
  have hsn := LinAlg.size_le_self n
  have hA : (n - 1) * Omega w ≤ n * (5 * (n * (n * (n * Z)))) := Nat.mul_le_mul (by omega) (by omega)
  have hB : 2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) ≤
      2 * (n * (5 * (n * (n * (n * Z))))) * (3 * Z) := Nat.mul_le_mul (by omega) (by omega)
  have e : 2 * (n * (5 * (n * (n * (n * Z))))) * (3 * Z) = 30 * (n * (n * (n * (n * (Z * Z))))) := by ring
  have hn4 : 3 * n + Z + 6 ≤ 10 * (n * (n * (n * (n * (Z * Z))))) := by
    have h1 : n ≤ n * (n * (n * (n * (Z * Z)))) := by
      have : 1 ≤ n * (n * (n * (Z * Z))) := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    have h2 : Z ≤ n * (n * (n * (n * (Z * Z)))) := by
      have : 1 ≤ n * (n * (n * (n * Z))) := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    omega
  omega

/-! ### The abandoning variant of Remark 8.4 -/

/-- The bound of `descentCapC_cost`: `700 n⁵ (Z + k + bl(n) + 3)³ + 6 n² (s + 1)`. -/
def capBound (n Z k s : ℕ) : ℕ := 700 * n ^ 5 * (Z + k + Nat.size n + 3) ^ 3 + 6 * n ^ 2 * (s + 1)

lemma cost_descentCapC_eq (U : Mat n) (w : Vec n) (K : ℕ) :
    (descentCapC U w K).cost = (descentG mulBill (some K) U w).cost := by
  simp [descentCapC, descentCapCB]

lemma runBill_le_capBound {n Z s Ω K₀ : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) (hΩ : Ω + 1 ≤ 5 * (n * (n * (n * Z)))) :
    runBill mulBill (some K₀) n Ω Z s (Nat.size K₀) ≤ capBound n Z (Nat.size K₀) s := by
  obtain ⟨X, hX⟩ : ∃ X, X = Nat.size K₀ + Z + Nat.size n + 3 := ⟨_, rfl⟩
  have hcap : capBill (some K₀) n Z (Nat.size K₀) ≤
      12 * (n * ((Z + 2) * (Nat.size K₀ + Z + Nat.size n + 3))) := by
    unfold capBill
    rw [← hX]
    have : 6 * (Nat.size K₀ + 2 * Z + 4) + 6 * (Nat.size K₀ + 1) ≤ 12 * ((Z + 2) * X) := by nlinarith
    calc n * (6 * (Nat.size K₀ + 2 * Z + 4) + 6 * (Nat.size K₀ + 1)) ≤ n * (12 * ((Z + 2) * X)) :=
          Nat.mul_le_mul_left _ this
      _ = 12 * (n * ((Z + 2) * X)) := by ring
  have hround := round_le n Z (Nat.size K₀) 12 hn (some K₀) hcap
  rw [← hX] at hround
  unfold runBill capBound
  have hX' : Z + Nat.size K₀ + Nat.size n + 3 = X := by omega
  rw [hX']
  have hinit : initBill mulBill (some K₀) n Z s ≤
      2 * n * (Z + 1) + n * (n * (5 * s + 2 * Nat.size K₀ + 14)) := by
    unfold initBill capInitBill mulBill
    dsimp only
    have : n * (n * (2 * s + 1 + 2 * 2 + 2 * (s + 2))) + n * (n * (s + 3 + 2 * (Nat.size K₀ + 1))) =
      n * (n * (5 * s + 2 * Nat.size K₀ + 14)) := by ring
    omega
  have hZX : Z + 2 ≤ X := by omega
  have hZX' : Z ≤ X := by omega
  have h1 : (Ω + 1) * (stepBill n Z (Nat.size K₀) + n * moveBill mulBill (some K₀) n Z (Nat.size K₀)) ≤
      5 * (n * (n * (n * Z))) * ((111 + 12) * (n * (n * ((Z + 2) * X)))) := Nat.mul_le_mul hΩ hround
  have h2 : 5 * (n * (n * (n * Z))) * ((111 + 12) * (n * (n * ((Z + 2) * X)))) ≤
      5 * (n * (n * (n * X))) * ((111 + 12) * (n * (n * (X * X)))) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ hZX'))))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hZX))))
  have e2 : 5 * (n * (n * (n * X))) * ((111 + 12) * (n * (n * (X * X)))) = 615 * n ^ 5 * X ^ 3 := by ring
  have hX1 : 1 ≤ X := by omega
  have hnn : 2 * n * (Z + 1) ≤ 2 * (n * n) * (Z + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_mul_self n))
  have h3 : n * (n * (5 * s + 2 * Nat.size K₀ + 14)) + 2 * (n * n) * (Z + 1) ≤
      5 * (n * n * (s + 1)) + 12 * (n * n * X) := by
    have e : n * (n * (5 * s + 2 * Nat.size K₀ + 14)) + 2 * (n * n) * (Z + 1) =
      5 * (n * n * s) + n * n * (2 * Nat.size K₀ + 2 * Z + 16) := by ring
    have e' : 5 * (n * n * (s + 1)) + 12 * (n * n * X) = 5 * (n * n * s) + n * n * (12 * X + 5) := by ring
    rw [e, e']
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega
  have h4 : n * n * X ≤ n ^ 5 * X ^ 3 := by
    have : 1 ≤ n ^ 3 * X ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc n * n * X = n * n * X * 1 := (mul_one _).symm
      _ ≤ n * n * X * (n ^ 3 * X ^ 2) := Nat.mul_le_mul_left _ this
      _ = n ^ 5 * X ^ 3 := by ring
  have e5 : 6 * n ^ 2 * (s + 1) = 6 * (n * n * (s + 1)) := by ring
  have e6 : 700 * n ^ 5 * X ^ 3 = 615 * n ^ 5 * X ^ 3 + 85 * (n ^ 5 * X ^ 3) := by ring
  omega

/-- **The abandoning variant of Remark 8.4: cost on every input.** With the cap `K₀` (`k = bl(K₀)`), on every
input (`U` upper unitriangular with entries at most `ū`, `w` without zero entry), the run costs at most
`700 n⁵ (Z + k + bl(n) + 3)³ + 6 n² (s + 1)` bit operations (`Z = bl(h̄)`, `s = bl(ū)`): at most `n(Ω + 1)` move
calls (Theorem 5.8), each `O(n (Z + k)²)` since every number it handles has `O(Z + k)` bits. So
`O(n⁵Z³)` when `bl(K₀) = O(Z)`. -/
theorem descentCapC_cost (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (K₀ : ℕ) {ub : ℕ}
    (hUb : ∀ i j, |U i j| ≤ ub) :
    (descentCapC U w K₀).cost ≤ capBound n (Nat.size (hbar w)) (Nat.size K₀) (Nat.size ub) := by
  have hT := thm_5_8 hU hw ub hUb
  have hK : BitsBound U w (some K₀) (Nat.size K₀) := by
    intro c st hc hst hcap
    obtain ⟨hv, hC⟩ := hcap K₀ rfl
    exact ⟨fun ℓ i => bits_le_of_abs (hv ℓ i), fun ℓ ℓ' => bits_le_of_abs (hC ℓ ℓ')⟩
  have hG := descentG_cost_le hU hw monoBill_mulBill (some K₀) hK hUb
  rw [cost_descentCapC_eq]
  refine hG.trans ?_
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    simp [runBill, initBill, stepBill, capInitBill, capBound]
  have hZ : 1 ≤ Nat.size (hbar w) := one_le_size_hbar hw ⟨0, hn⟩
  exact runBill_le_capBound hn hZ (omega_succ_le hT.2.2.2.2.1 hn hZ)

end QuiverMutation.Paper
