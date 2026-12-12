import QuiverMutation.SkewFinal.WildS

/-!
# The cost of the wild-branch decider (M5, piece 3)

For `IsSymz d B'` (`β = maxAbs B'`, `D = maxD d`):
* `cost_runOneS_le`: one run costs at most `cRunS n β D = n (Co + n) + 10⁵⁰ Z₀⁸⁰ (Co + 1) + cCertS n (XcS n β D)
  (fuelS n β)`, `Co = CoWS n β D`, `Z₀ = n + size β + size D + 3` (`cost_accel_goodS_poly`, `cost_rawO_linS`,
  `cost_certStageCS_le`);
* `cost_decidePWS_le'`: SELECT plus one seed (`cSeedS`);
* **`cost_decidePWS_le`**: `(decidePWS d B').cost ≤ 10⁶⁷ · Z¹¹³` for every `Z ≥ n + size β + size D + 3`.
-/

namespace QuiverMutation.SkewFinal

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP QuiverMutation.SkewSel
  SkewUG.AccS Accel

variable {n : ℕ}

lemma one_le_VS (n β D : ℕ) : 1 ≤ VS n β D := by
  unfold VS VaccS qV
  have : 1 ≤ (n * n * aS β D + 8) * (eS n (BnCS n β D) + 1) ^ 3 :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

lemma small_simple (n β D : ℕ) (a : Fin n) : Small (VS n β D) (simple a) := fun i => by
  have := one_le_VS n β D
  simp only [simple, Pi.single_apply]; split_ifs <;> simp <;> omega

/-- The bound of one run. -/
def cRunS (n β D : ℕ) : ℕ :=
  n * (CoWS n β D + n) + 10 ^ 50 * (n + Nat.size β + Nat.size D + 3) ^ 80 * (CoWS n β D + 1) +
    cCertS n (XcS n β D) (fuelS n β)

section Run

variable {d : Fin n → ℤ} {B' : Mat n} (hd : IsSymz d B') (σ : Equiv.Perm (Fin n))

include hd in
lemma cost_runOneS_le {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ DecideW.choices n) :
    (runOneS d B' σ (LinAlg.berk n (coxeterAtS B' σ)) (LinAlg.adjC n (coxeterAtS B' σ)).val (maxAbs B') (maxD d)
      ch).cost ≤ cRunS n (maxAbs B') (maxD d) := by
  set β := maxAbs B'
  set D := maxD d
  have hβ : ∀ i j, |B' i j| ≤ β := fun i j => abs_le_maxAbs B' i j
  have hD : ∀ i, d i ≤ D := fun i => le_maxD d i
  obtain ⟨-, hε, hj⟩ := DecideW.mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := DecideW.rawO (LinAlg.berk n (coxeterAtS B' σ)) (SbS n β) (LinAlg.adjC n (coxeterAtS B' σ)).val
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 with hO
  have hlin : ∀ v : Vec n, Small (VS n β D) v → (O.lin v).cost ≤ CoWS n β D :=
    fun v hv => cost_rawO_linS hβ σ hε' hj v hv
  have hquad : ∀ x y a b : Vec n, Small (VS n β D) x → Small (VS n β D) y → Small (VS n β D) a →
      Small (VS n β D) b → (O.quad x y a b).cost ≤ CoWS n β D :=
    fun x y a b hx hy ha hb => cost_rawO_quadS hβ σ hε' hj x y a b hx hy ha hb
  have hstart : (DecideW.tupC fun a => Accel.normPosC O (simple a)).cost ≤ n * (CoWS n β D + n) := by
    simp only [DecideW.tupC]
    calc ∑ a, (Accel.normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoWS n β D + n) :=
          Finset.sum_le_sum fun a _ => Accel.cost_normPosC O hlin (small_simple n β D a)
      _ = n * (CoWS n β D + n) := by simp
  have hacc := cost_accel_goodS_poly hd hβ hD σ O hlin hquad
    (DecideW.tupC fun a => Accel.normPosC O (simple a)).val
  have hcert := fun Γ => cost_certStageCS_le d B' σ (coxeterAtS B' σ) (XcS n β D) (fuelS n β) Γ
  simp only [runOneS, cost_bind, ← hO]
  unfold accelRunS
  split
  · simp only [cost_pure]; unfold cRunS; omega
  · rename_i p _
    have := hcert p.1.1
    unfold cRunS; omega

/-- The bound at one seed order. -/
def cSeedS (n β D : ℕ) : ℕ :=
  cPreS n + 4 * n * n + cParamS n β D + 384 * (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 +
    576 * (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 + n * (n * (2 * (2 * (2 * n + 1)))) * cRunS n β D

include hd in
lemma cost_runSeedS_le : (runSeedS d B' σ).cost ≤ cSeedS n (maxAbs B') (maxD d) := by
  have hβ : ∀ i j, |B' i j| ≤ maxAbs B' := fun i j => abs_le_maxAbs B' i j
  have hA := fun i j => abs_coxeterAtS_le hβ σ i j
  simp only [runSeedS, cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (coxeterAtS B' σ) hA
  have h2 := LinAlg.cost_adjC_poly (coxeterAtS B' σ) hA
  have h3 := DecideW.cost_anyL_le (DecideW.choices n) (runOneS d B' σ (LinAlg.berk n (coxeterAtS B' σ))
    (LinAlg.adjC n (coxeterAtS B' σ)).val (maxAbs B') (maxD d)) (cRunS n (maxAbs B') (maxD d))
    (fun ch hch => cost_runOneS_le hd σ hch)
  rw [DecideW.length_choices] at h3
  unfold cSeedS; omega

end Run

/-- **The cost of `decidePWS`, structured**: SELECT plus one seed order. -/
theorem cost_decidePWS_le' {d : Fin n → ℤ} {B' : Mat n} (hd : IsSymz d B') :
    (decidePWS d B').cost ≤ (candidatesCS B').cost + cSeedS n (maxAbs B') (maxD d) := by
  simp only [decidePWS, cost_bind, val_candidatesCS]
  refine Nat.add_le_add_left ?_ _
  have h := DecideW.cost_anyL_le (candidatesS B') (runSeedS d B') (cSeedS n (maxAbs B') (maxD d))
    (fun σ _ => cost_runSeedS_le hd σ)
  have hl := candidatesS_length_le B'
  calc _ ≤ (candidatesS B').length * cSeedS n (maxAbs B') (maxD d) := h
    _ ≤ 1 * cSeedS n (maxAbs B') (maxD d) := Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

/-! ### The closed form -/

section Closed

variable {n β D Z : ℕ} (hZ : n + Nat.size β + Nat.size D + 3 ≤ Z)
include hZ

lemma Z_pow_le {a b : ℕ} (h : a ≤ b) : Z ^ a ≤ Z ^ b := Nat.pow_le_pow_right (by omega) h

lemma cRunS_le : cRunS n β D ≤ 3 * 10 ^ 65 * Z ^ 110 := by
  have hZ1 : 1 ≤ Z := by omega
  have hnZ : n ≤ Z := by omega
  have hCo : CoWS n β D ≤ 10 ^ 15 * Z ^ 30 :=
    (CoWS_le n β D).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZ 30))
  have h80 : (n + Nat.size β + Nat.size D + 3) ^ 80 ≤ Z ^ 80 := Nat.pow_le_pow_left hZ 80
  have hW : 1 ≤ Z ^ 30 := Nat.one_le_pow _ _ hZ1
  -- the start
  have t1 : n * (CoWS n β D + n) ≤ 2 * 10 ^ 15 * Z ^ 110 := by
    calc n * (CoWS n β D + n) ≤ Z * (10 ^ 15 * Z ^ 30 + Z) := Nat.mul_le_mul hnZ (by omega)
      _ ≤ Z * (10 ^ 15 * Z ^ 30 + 10 ^ 15 * Z ^ 30) := by
          gcongr
          calc Z = Z ^ 1 := (pow_one Z).symm
            _ ≤ Z ^ 30 := Z_pow_le hZ (by norm_num)
            _ ≤ 10 ^ 15 * Z ^ 30 := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 2 * 10 ^ 15 * Z ^ 31 := by ring
      _ ≤ 2 * 10 ^ 15 * Z ^ 110 := Nat.mul_le_mul_left _ (Z_pow_le hZ (by norm_num))
  -- ACCEL-R
  have t2 : 10 ^ 50 * (n + Nat.size β + Nat.size D + 3) ^ 80 * (CoWS n β D + 1) ≤ 2 * 10 ^ 65 * Z ^ 110 := by
    calc 10 ^ 50 * (n + Nat.size β + Nat.size D + 3) ^ 80 * (CoWS n β D + 1)
        ≤ 10 ^ 50 * Z ^ 80 * (10 ^ 15 * Z ^ 30 + 10 ^ 15 * Z ^ 30) := by
          gcongr; have : 1 ≤ 10 ^ 15 * Z ^ 30 := le_trans hW (Nat.le_mul_of_pos_left _ (by norm_num)); omega
      _ = 2 * 10 ^ 65 * Z ^ 110 := by ring
  -- the certificate stage
  have t3 : cCertS n (XcS n β D) (fuelS n β) ≤ 1272 * 10 ^ 9 * Z ^ 110 := by
    refine (cCertS_le n _ _).trans ?_
    have hX := size_XcS n β D
    have hf := fuelS_le n β
    have hs1 : Nat.size β + Nat.size D + 1 ≤ Z := by omega
    have hsb1 : Nat.size β + 1 ≤ Z := by omega
    have hn1 : n + 1 ≤ Z := by omega
    have e1 : n + Nat.size (XcS n β D) + 2 ≤ 106 * Z ^ 5 := by
      have a1 : 105 * (n + 1) ^ 4 * (Nat.size β + Nat.size D + 1) ≤ 105 * Z ^ 5 := by
        calc 105 * (n + 1) ^ 4 * (Nat.size β + Nat.size D + 1) ≤ 105 * Z ^ 4 * Z := by gcongr
          _ = 105 * Z ^ 5 := by ring
      have a2 : n + 2 ≤ Z ^ 5 := by
        calc n + 2 ≤ Z := by omega
          _ = Z ^ 1 := (pow_one Z).symm
          _ ≤ Z ^ 5 := Z_pow_le hZ (by norm_num)
      omega
    have e2 : fuelS n β + 1 ≤ 12 * Z ^ 4 := by
      have a1 : 11 * (n + 1) ^ 3 * (Nat.size β + 1) ≤ 11 * Z ^ 4 := by
        calc 11 * (n + 1) ^ 3 * (Nat.size β + 1) ≤ 11 * Z ^ 3 * Z := by gcongr
          _ = 11 * Z ^ 4 := by ring
      have : 1 ≤ Z ^ 4 := Nat.one_le_pow _ _ hZ1
      omega
    have e3 : (n + 2) ^ 36 ≤ Z ^ 36 := Nat.pow_le_pow_left (by omega) 36
    calc 10 ^ 9 * (n + 2) ^ 36 * (n + Nat.size (XcS n β D) + 2) * (fuelS n β + 1)
        ≤ 10 ^ 9 * Z ^ 36 * (106 * Z ^ 5) * (12 * Z ^ 4) := by gcongr
      _ = 1272 * 10 ^ 9 * Z ^ 45 := by ring
      _ ≤ 1272 * 10 ^ 9 * Z ^ 110 := Nat.mul_le_mul_left _ (Z_pow_le hZ (by norm_num))
  unfold cRunS
  omega

lemma cSeedS_le : cSeedS n β D ≤ 4 * 10 ^ 66 * Z ^ 113 := by
  have hZ1 : 1 ≤ Z := by omega
  have hnZ : n ≤ Z := by omega
  have hn1 : n + 1 ≤ Z := by omega
  have hR := cRunS_le hZ
  -- the choices
  have hch : n * (n * (2 * (2 * (2 * n + 1)))) ≤ 12 * Z ^ 3 := by
    calc n * (n * (2 * (2 * (2 * n + 1)))) ≤ Z * (Z * (2 * (2 * (2 * Z + Z)))) := by gcongr
      _ = 12 * Z ^ 3 := by ring
  have t1 : n * (n * (2 * (2 * (2 * n + 1)))) * cRunS n β D ≤ 36 * 10 ^ 65 * Z ^ 113 := by
    calc n * (n * (2 * (2 * (2 * n + 1)))) * cRunS n β D ≤ 12 * Z ^ 3 * (3 * 10 ^ 65 * Z ^ 110) :=
          Nat.mul_le_mul hch hR
      _ = 36 * 10 ^ 65 * Z ^ 113 := by ring
  -- Berkowitz and the adjugate data
  have hE : (ePhiS n β).size + 1 ≤ Z ^ 2 := by
    have h1 := size_le_of_le_two_pow' (ePhiS_le n β)
    have h2 : n * Nat.size β + 2 ≤ Z * Z := by
      have : n * Nat.size β ≤ n * (Z - n - 3) := Nat.mul_le_mul_left _ (by omega)
      have : n * (Z - n - 3) + 2 ≤ Z * Z := by
        have : n * (Z - n - 3) ≤ Z * (Z - n - 3) := Nat.mul_le_mul_right _ hnZ
        have : Z * (Z - n - 3) + 2 ≤ Z * Z := by
          have : Z - n - 3 + 1 ≤ Z := by omega
          nlinarith
        omega
      omega
    rw [sq]; omega
  have t2 : 384 * (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 + 576 * (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 ≤
      960 * Z ^ 113 := by
    have a : (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 ≤ Z ^ 113 := by
      calc (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 ≤ Z ^ 8 * (Z ^ 2) ^ 2 := by gcongr
        _ = Z ^ 12 := by ring
        _ ≤ Z ^ 113 := Z_pow_le hZ (by norm_num)
    have e : 384 * (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 + 576 * (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 =
        960 * ((n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2) := by ring
    rw [e]; exact Nat.mul_le_mul_left _ a
  -- the parameters and `Φ`
  have t3 : cPreS n + 4 * n * n + cParamS n β D ≤ 4000 * Z ^ 113 := by
    have hB := size_of_bd (SkewSel.bd_BnCS n β D)
    have hB' : Nat.size (BnCS n β D) ≤ 85 * Z ^ 5 := by
      calc Nat.size (BnCS n β D) ≤ (84 + 1) * (n + 1) ^ 4 * (Nat.size β + Nat.size D + 1) := hB
        _ ≤ 85 * Z ^ 4 * Z := by gcongr; omega
        _ = 85 * Z ^ 5 := by ring
    have h2310 : Nat.size (2310 * BnCS n β D) ≤ Nat.size (BnCS n β D) + 12 := by
      rw [Nat.size_le]
      calc 2310 * BnCS n β D < 2 ^ 12 * 2 ^ Nat.size (BnCS n β D) := by
            have := Nat.lt_size_self (BnCS n β D)
            have : 0 < 2 ^ Nat.size (BnCS n β D) := by positivity
            nlinarith
        _ = 2 ^ (Nat.size (BnCS n β D) + 12) := by ring
    have hf := fuelS_le n β
    have hf' : fuelS n β ≤ 11 * Z ^ 4 := by
      calc fuelS n β ≤ 11 * (n + 1) ^ 3 * (Nat.size β + 1) := hf
        _ ≤ 11 * Z ^ 3 * Z := by gcongr; omega
        _ = 11 * Z ^ 4 := by ring
    have m2 : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnZ hnZ
    have m3 : 2 * n * n * n ≤ 2 * Z ^ 3 := by
      calc 2 * n * n * n ≤ 2 * Z * Z * Z := by gcongr
        _ = 2 * Z ^ 3 := by ring
    have m4 : n * (2 * n * n * n) ≤ 2 * Z ^ 4 := by
      calc n * (2 * n * n * n) ≤ Z * (2 * Z * Z * Z) := by gcongr
        _ = 2 * Z ^ 4 := by ring
    have m3' : n * (n * n) ≤ Z ^ 3 := by
      calc n * (n * n) ≤ Z * (Z * Z) := by gcongr
        _ = Z ^ 3 := by ring
    have m2' : 4 * n * n ≤ 4 * Z ^ 2 := by
      calc 4 * n * n ≤ 4 * Z * Z := by gcongr
        _ = 4 * Z ^ 2 := by ring
    have m2'' : 2 * n * n ≤ 2 * Z ^ 2 := by
      calc 2 * n * n ≤ 2 * Z * Z := by gcongr
        _ = 2 * Z ^ 2 := by ring
    have w1 : Z ≤ Z ^ 113 := by simpa using Z_pow_le hZ (a := 1) (b := 113) (by norm_num)
    have w2 := Z_pow_le hZ (a := 2) (b := 113) (by norm_num)
    have w3 := Z_pow_le hZ (a := 3) (b := 113) (by norm_num)
    have w4 := Z_pow_le hZ (a := 4) (b := 113) (by norm_num)
    have w5 := Z_pow_le hZ (a := 5) (b := 113) (by norm_num)
    have w0 : 1 ≤ Z ^ 113 := Nat.one_le_pow _ _ hZ1
    unfold cPreS cParamS SelC.ciTick
    omega
  unfold cSeedS
  omega

end Closed

/-- **The wild-branch decider is polynomial**: for `IsSymz d B'`, `(decidePWS d B').cost ≤ 10⁶⁷ · Z¹¹³` for every
`Z ≥ n + size (maxAbs B') + size (maxD d) + 3`. -/
theorem cost_decidePWS_le {d : Fin n → ℤ} {B' : Mat n} (hd : IsSymz d B') {Z : ℕ}
    (hZ : n + Nat.size (maxAbs B') + Nat.size (maxD d) + 3 ≤ Z) : (decidePWS d B').cost ≤ 10 ^ 67 * Z ^ 113 := by
  refine (cost_decidePWS_le' hd).trans ?_
  have h1 := cost_candidatesCS_le B' (Z := Z) (by omega)
  have h2 := cSeedS_le hZ
  have h3 : Z ^ 32 ≤ Z ^ 113 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 10 ^ 16 * Z ^ 32 ≤ 10 ^ 16 * Z ^ 113 := Nat.mul_le_mul_left _ h3
  omega

end QuiverMutation.SkewFinal
