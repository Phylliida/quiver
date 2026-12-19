import QuiverMutation.Paper.Time.CostRoot

/-!
# Cost of steps 1 and 3–6 of Algorithm 8.1, for every monotone bill

* `trial_natAbs_le`: on every input reaching step 6, the trial rows have entries at most `2𝓗^{4n+6}`
  (paper: "`|w_j| ≤ 3𝓗^{4n+6}` … uses only the entry bounds above, so on every input …");
* `ndBill mb n β`: the bill of all steps of a run except the descents of step 6;
* `runCB_cost`: `cost(run) ≤ ndBill mb n β + (n + 1)·R` when each row of step 6 costs at most `R` on rows of at most
  `Zrow n β = size(2𝓗^{4n+6})` bits.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly Costed

variable {m : ℕ}

/-! ### Monotonicity -/

lemma minorBits_mono {k b b' : ℕ} (h : b ≤ b') : minorBits k b ≤ minorBits k b' := by
  unfold minorBits; have := Nat.mul_le_mul_left k (Nat.add_le_add_right h (Nat.size k)); omega

lemma elimBill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {k b b' : ℕ} (h : b ≤ b') :
    elimBill mb k b ≤ elimBill mb k b' :=
  Nat.mul_le_mul_left _ (opB_mono hmb (minorBits_mono h) (minorBits_mono h))

lemma adjBill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {n s P sN sN' SP : ℕ} (h : sN ≤ sN') :
    adjBill mb n s P sN SP ≤ adjBill mb n s P sN' SP := by
  unfold adjBill
  have h1 : s + 2 * n * (sN + P) ≤ s + 2 * n * (sN' + P) := by
    have := Nat.mul_le_mul_left (2 * n) (Nat.add_le_add_right h P); omega
  have h2 := elimBill_mono hmb (k := n) h1
  have h3 := minorBits_mono (k := n) h1
  have h4 := opB_mono hmb (Nat.add_le_add_right h3 (n * SP)) (Nat.add_le_add_right h3 (n * SP))
  have := Nat.mul_le_mul_left (2 * n ^ 2) h4
  omega

lemma kBits_mono {n s P sN sN' : ℕ} (h : sN ≤ sN') : kBits n s P sN ≤ kBits n s P sN' := by
  unfold kBits; have := minorBits_mono (k := n) (show s + sN + P + 1 ≤ s + sN' + P + 1 by omega); omega

lemma step5Bill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {n s P sN sN' SP : ℕ} (h : sN ≤ sN') :
    step5Bill mb n s P sN SP ≤ step5Bill mb n s P sN' SP := by
  unfold step5Bill
  have h1 := elimBill_mono hmb (k := n) (show s + sN + P + 1 ≤ s + sN' + P + 1 by omega)
  have hk := kBits_mono (n := n) (s := s) (P := P) h
  have h2 := Nat.mul_le_mul_left (2 * n ^ 3) (opB_mono hmb hk (le_refl (s + 1)))
  have h3 := Nat.mul_le_mul_left (2 * n ^ 2) (opB_mono hmb (Nat.add_le_add_right hk (n * SP))
    (Nat.add_le_add_right hk (n * SP)))
  omega

lemma trialBill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {n s P sN sN' SP : ℕ} (h : sN ≤ sN') :
    trialBill mb n s P sN SP ≤ trialBill mb n s P sN' SP := by
  unfold trialBill
  have hT : trialBits n s P sN SP ≤ trialBits n s P sN' SP := by
    unfold trialBits; have := kBits_mono (n := n) (s := s) (P := P) h; omega
  apply Nat.mul_le_mul_left
  have := opB_mono hmb hT hT
  omega

lemma detCheckBill_mono {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {n s sF sF' : ℕ} (h : sF ≤ sF') :
    detCheckBill mb n s sF ≤ detCheckBill mb n s sF' := by
  unfold detCheckBill
  apply Nat.mul_le_mul_left
  have := Nat.mul_le_mul_left (n + 1) (opB_mono hmb (le_refl (Nat.size n + 1))
    (show sF + (n + 1) * (Nat.size n + 1) ≤ sF' + (n + 1) * (Nat.size n + 1) by omega))
  omega

/-! ### The trial rows on every input reaching step 6 -/

/-- `n²β²·n!(β(1+D))ⁿ ≤ 𝓗`. -/
lemma KUmax_le {n β : ℕ} (hn : 2 ≤ n) (hβ : 1 ≤ β) :
    (n : ℝ) ^ 2 * (β : ℝ) ^ 2 * (n.factorial * ((β : ℝ) * (1 + Dn n β)) ^ n) ≤ Hn n β := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hD : (β : ℝ) + 2 ≤ (Dn (k + 2) β : ℝ) := Dn_ge (k + 2) β (by omega)
  set K : ℝ := ((k + 2 : ℕ) : ℝ)
  set D : ℝ := (Dn (k + 2) β : ℝ)
  have hK : 1 ≤ K := by simp only [K]; push_cast; linarith
  have hb : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have hD2 : 2 ≤ D := by linarith
  have hbD : (β : ℝ) ≤ D := by linarith
  have hKD : 1 ≤ K * D := by nlinarith
  have hfac := factorial_le_real (k + 2)
  have h1 : (β : ℝ) * (1 + D) ≤ D ^ 2 := by
    have : (β : ℝ) * (1 + D) ≤ (D - 2) * (1 + D) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  calc K ^ 2 * (β : ℝ) ^ 2 * ((k + 2).factorial * ((β : ℝ) * (1 + D)) ^ (k + 2))
      ≤ K ^ 2 * D ^ 2 * (K ^ (k + 2) * (D ^ 2) ^ (k + 2)) := by gcongr
    _ = K ^ (k + 4) * D ^ (2 * k + 6) := by rw [← pow_mul]; ring
    _ ≤ K ^ (2 * k + 6) * D ^ (2 * k + 6) := by
        gcongr
        omega
    _ = (K * D) ^ (2 * k + 6) := by rw [mul_pow]
    _ ≤ (K * D) ^ (2 * (k + 2) ^ 2) := pow_mono' hKD (by nlinarith)
    _ = Hn (k + 2) β := by rw [Hn_real]

/-- **The trial rows on every input reaching step 6.** -/
theorem trial_natAbs_le {B : Mat (m + 1)} (hm : 1 ≤ m) (o : Equiv.Perm (Fin (m + 1))) {ρ : ℝ}
    (hρ : (realP (fU (companionAt B o))).IsRoot ρ) {lo : ℕ} (hlo : gridX (PB B) lo < ρ) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : j ≤ m + 2) (i : Fin (m + 1)) :
    (trialQ (companionAt B o) (thB B) (tB B lo) (Mn (m + 1) (betaB B)) j i).natAbs ≤
      2 * Hn (m + 1) (betaB B) ^ (4 * (m + 1) + 6) := by
  set U := companionAt B o
  set β := betaB B
  have hn : 2 ≤ m + 1 := by omega
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hβ1 : 1 ≤ β := one_le_betaB B
  have hβU : ∀ a b, a ≠ b → |U a b| ≤ β := companionAt_abs_le (fun a b => abs_le_betaB B a b) o
  have hρD := rho_le_Dn hU hβU hρ
  have hx1 : (1 : ℝ) < gridX (PB B) lo := one_lt_gridX _ _
  set t : ℚ := tB B lo
  have ht : ((t : ℚ) : ℝ) = gridX (PB B) lo := rhoHat_cast _ _
  have hb : ∀ a b, |((U a b : ℤ) : ℝ)| ≤ (β : ℝ) := fun a b => by
    have := abs_le_of_unitri hU hβ1 hβU a b; exact_mod_cast this
  have hK : ∀ a b, |KU U (gridX (PB B) lo) a b| ≤ Hn (m + 1) β := fun a b =>
    (KU_le (n := m + 1) (by exact_mod_cast hβ1) hb (T := Dn (m + 1) β) (by linarith) (by linarith) a b).trans
      (KUmax_le hn hβ1)
  have htj0 : (0 : ℝ) ≤ (tj (m + 1) t j : ℝ) := by
    simp only [tj, dhat]; push_cast; rw [ht]
    have h1 : (0 : ℝ) ≤ gridX (PB B) lo ^ 2 - 1 := by nlinarith
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h2 : (0 : ℝ) ≤ 2 * (j : ℝ) - 1 := by linarith
    have h3 : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 2 := by positivity
    have : 0 ≤ (2 * (j : ℝ) - 1) * ((gridX (PB B) lo ^ 2 - 1) / (2 * ((m : ℝ) + 1) + 2)) :=
      mul_nonneg h2 (div_nonneg h1 h3.le)
    linarith
  have htjD : (tj (m + 1) t j : ℝ) ≤ (Dn (m + 1) β : ℝ) ^ 2 := by
    simp only [tj, dhat]; push_cast; rw [ht]
    have hx2 : gridX (PB B) lo ^ 2 ≤ (Dn (m + 1) β : ℝ) ^ 2 := by nlinarith
    have hj : (2 * (j : ℝ) - 1) ≤ 2 * ((m : ℝ) + 1) + 2 - 1 := by
      have : (j : ℝ) ≤ m + 2 := by exact_mod_cast hj2
      linarith
    have hq : 0 ≤ gridX (PB B) lo ^ 2 - 1 := by nlinarith
    have hden : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 2 := by positivity
    rw [mul_div_assoc']
    have : (2 * (j : ℝ) - 1) * (gridX (PB B) lo ^ 2 - 1) / (2 * ((m : ℝ) + 1) + 2) ≤ gridX (PB B) lo ^ 2 - 1 := by
      rw [div_le_iff₀ hden]; nlinarith
    linarith
  have hDsq := D_sq_le_Hn (β := β) hn
  have hH := two_le_Hn (β := β) hn
  have hMn : (Mn (m + 1) β : ℝ) = (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 4) := by unfold Mn; push_cast; ring
  set q : ℚ := (Mn (m + 1) β : ℚ) * (KQ U t i 0 - (tj (m + 1) t j : ℚ) *
    (-(sZ (sgnQ (thB B) (KQ U t 0 0)) : ℚ) * KQ U t 0 i))
  set σ : ℝ := ((sZ (sgnQ (thB B) (KQ U t 0 0)) : ℤ) : ℝ)
  have hσ : |σ| ≤ 1 := by simp only [σ, sZ]; split_ifs <;> simp
  have hq : (q : ℝ) = Mn (m + 1) β * (KU U (gridX (PB B) lo) i 0 - (tj (m + 1) t j : ℝ) *
      (-σ * KU U (gridX (PB B) lo) 0 i)) := by
    simp only [q, σ]; push_cast
    rw [KQ_cast_apply, KQ_cast_apply, ht]
  have hqb : |(q : ℝ)| ≤ (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 6) := by
    rw [hq, abs_mul, hMn, abs_of_pos (by positivity)]
    have h1 := hK i 0
    have h2 := hK 0 i
    have h3 : |KU U (gridX (PB B) lo) i 0 - (tj (m + 1) t j : ℝ) * (-σ * KU U (gridX (PB B) lo) 0 i)| ≤
        (1 + (Dn (m + 1) β : ℝ) ^ 2) * Hn (m + 1) β := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg htj0]
      have : |σ| * |KU U (gridX (PB B) lo) 0 i| ≤ Hn (m + 1) β := by nlinarith [abs_nonneg σ, abs_nonneg (KU U (gridX (PB B) lo) 0 i)]
      nlinarith [abs_nonneg (KU U (gridX (PB B) lo) 0 i)]
    have h4 : (1 + (Dn (m + 1) β : ℝ) ^ 2) * Hn (m + 1) β ≤ (Hn (m + 1) β : ℝ) ^ 2 := by nlinarith
    calc (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 4) * |KU U (gridX (PB B) lo) i 0 - (tj (m + 1) t j : ℝ) *
          (-σ * KU U (gridX (PB B) lo) 0 i)|
        ≤ (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 4) * (Hn (m + 1) β : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity)
      _ = (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 6) := by rw [← pow_add]
  have hround : |((round q : ℤ) : ℝ) - (q : ℝ)| ≤ 1 / 2 := by
    have := abs_sub_round q
    rw [abs_sub_comm]
    have h2 : (((round q : ℤ) : ℚ) : ℝ) = ((round q : ℤ) : ℝ) := by push_cast; rfl
    rw [← h2, ← Rat.cast_sub, ← Rat.cast_abs]
    have h3 : ((|q - (round q : ℚ)| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.2 this
    simpa using h3
  have hw : trialQ U (thB B) t (Mn (m + 1) β) j i = round q := rfl
  rw [hw]
  have hfin : |((round q : ℤ) : ℝ)| ≤ 2 * (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 6) := by
    have := abs_sub_abs_le_abs_sub ((round q : ℤ) : ℝ) (q : ℝ)
    have h1 : (1 : ℝ) ≤ (Hn (m + 1) β : ℝ) ^ (4 * (m + 1) + 6) := one_le_pow₀ (by linarith)
    linarith
  have : ((round q).natAbs : ℝ) ≤ ((2 * Hn (m + 1) β ^ (4 * (m + 1) + 6) : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; simpa using hfin
  exact_mod_cast this

/-! ### The bill of a run -/

/-- The bit bound for the grid numerators of the bisection. -/
def sNB (n β : ℕ) : ℕ := gridP n β + Nat.size ((n + 1) * FB n β * 2 ^ (gridP n β - 1)) + 2

/-- The bit bound for the entries of the trial rows. -/
def Zrow (n β : ℕ) : ℕ := Nat.size (2 * Hn n β ^ (4 * n + 6))

/-- **The bill of all steps of a run except the descents of step 6** (explicit in the bill `mb`). -/
def ndBill (mb : ℕ → ℕ → ℕ) (n β : ℕ) : ℕ :=
  fBill mb n (Nat.size β) + precBill mb n β + rootBill mb (n + 1) (FB n β) (gridP n β) +
    adjBill mb n (Nat.size β) (gridP n β) (sNB n β) (SPB n β) + orderBill mb n (Nat.size β) +
    detCheckBill mb n (Nat.size β) (Nat.size (FB n β)) +
    step5Bill mb n (Nat.size β) (gridP n β) (sNB n β) (SPB n β) +
    trialBill mb n (Nat.size β) (gridP n β) (sNB n β) (SPB n β) + (n + 1) * (n * (Zrow n β + 1))

lemma one_le_FB (n β : ℕ) : 1 ≤ FB n β :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.mul_pos (by omega) (by omega)) _)

lemma fList_abs_le {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) :
    ∀ c ∈ fList B, |c| ≤ FB (m + 1) (betaB B) := by
  intro c hc
  obtain ⟨k, rfl⟩ := mem_of_getD hc
  exact abs_fList_le hb co k

lemma maxBits_ofFn_le {k : ℕ} {w : Fin k → ℤ} {X : ℕ} (h : ∀ i, (w i).natAbs ≤ X) :
    maxBits (List.ofFn w) ≤ Nat.size X :=
  maxBits_le fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact size_mono' (h i)

/-- **Cost of a run**: everything except the descents costs at most `ndBill`, and each of the `n + 1` rows of
step 6 costs at most `R` when the descent and check cost at most `R` on bounded rows. -/
theorem runCB_cost {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool)
    {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) {R : ℕ}
    (hrow : ∀ (U : Mat (m + 1)) (w : Vec (m + 1)), IsUnitri U → (∀ i j, i ≠ j → |U i j| ≤ betaB B) →
      (∀ ℓ, w ℓ ≠ 0) → (∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn (m + 1) (betaB B) ^ (4 * (m + 1) + 6)) → (row U w).cost ≤ R) :
    (runCB mb row B).cost ≤ ndBill mb (m + 1) (betaB B) + (m + 2) * R := by
  have hR : ndBill mb (m + 1) (betaB B) = fBill mb (m + 1) (sB' B) + precBill mb (m + 1) (betaB B) +
      rootBill mb (m + 2) (FB (m + 1) (betaB B)) (PB B) + adjBill mb (m + 1) (sB' B) (PB B) (sNB (m + 1) (betaB B)) (SPB (m + 1) (betaB B)) +
      orderBill mb (m + 1) (sB' B) + detCheckBill mb (m + 1) (sB' B) (Nat.size (FB (m + 1) (betaB B))) +
      step5Bill mb (m + 1) (sB' B) (PB B) (sNB (m + 1) (betaB B)) (SPB (m + 1) (betaB B)) +
      trialBill mb (m + 1) (sB' B) (PB B) (sNB (m + 1) (betaB B)) (SPB (m + 1) (betaB B)) +
      (m + 2) * ((m + 1) * (Zrow (m + 1) (betaB B) + 1)) := rfl
  rw [hR]
  unfold runCB
  try simp only [cost_bind, cost_tick]
  split_ifs with h1
  · (try simp only [cost_bind, cost_tick, cost_pure]); omega
  have hchk : fCheck B = true := by simpa using h1
  obtain ⟨hFm, hlen⟩ := fCheck_monic hchk
  have hroot := rootLoC_cost hmb (F := fList B) hFm (PB B) (ℓ := m + 2) (X := FB (m + 1) (betaB B)) hlen.le (one_le_FB _ _)
    (fList_abs_le hb co)
  simp only [cost_bind, cost_tick, rootLoC_val]
  split
  · (try simp only [cost_bind, cost_tick, cost_pure]); omega
  rename_i lo hlo
  -- the grid point
  have hlobd : lo ≤ (m + 2) * FB (m + 1) (betaB B) * 2 ^ (PB B - 1) := by
    have h1 : rootLo (fList B) (PB B) = some lo := hlo
    unfold rootLo at h1
    split_ifs at h1 with ha hb'
    simp only [Option.some.injEq] at h1
    rw [← h1]
    have := bisect_bounds (sturmSeq (fList B)) (PB B) (Nat.size (bTop (fList B) (PB B))) 0 (bTop (fList B) (PB B))
      (Vat (sturmSeq (fList B)) (PB B) (bTop (fList B) (PB B))) (bTop (fList B) (PB B)) (Nat.zero_le _) le_rfl
    exact (this.1.trans this.2).trans (bTop_le (PB B) hlen.le (fList_abs_le hb co))
  have hsN : Nat.size (gridN (PB B) lo).natAbs ≤ sNB (m + 1) (betaB B) := by
    refine (size_gridN_le (PB B) lo).trans ?_
    have := size_mono' hlobd
    have e1 : sNB (m + 1) (betaB B) = PB B + Nat.size ((m + 2) * FB (m + 1) (betaB B) * 2 ^ (PB B - 1)) + 2 := rfl
    omega
  have hadj := adjBill_mono hmb (n := m + 1) (s := sB' B) (P := (PB B)) (SP := SPB (m + 1) (betaB B)) hsN
  have hst5 := step5Bill_mono hmb (n := m + 1) (s := sB' B) (P := (PB B)) (SP := SPB (m + 1) (betaB B)) hsN
  have htri := trialBill_mono hmb (n := m + 1) (s := sB' B) (P := (PB B)) (SP := SPB (m + 1) (betaB B)) hsN
  have hdc := detCheckBill_mono hmb (n := m + 1) (s := sB' B) (maxBits_le_of_abs (fList_abs_le hb co))
  try simp only [cost_bind, cost_tick]
  split
  · (try simp only [cost_bind, cost_tick, cost_pure]); omega
  rename_i c hc
  split_ifs with h2
  · (try simp only [cost_bind, cost_tick, cost_pure]); omega
  try simp only [cost_bind, cost_tick]
  split
  · (try simp only [cost_bind, cost_tick, cost_pure]); omega
  rename_i o ho
  try simp only [cost_bind, cost_tick]
  split_ifs with h3 h4
  · (try simp only [cost_bind, cost_tick, cost_pure]); omega
  · (try simp only [cost_bind, cost_tick, cost_pure]); omega
  try simp only [cost_bind, cost_tick]
  -- step 6
  obtain ⟨ρ, hiso⟩ := rootLo_some hFm (one_le_PB B) hlo
  set U := companionAt B o
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hβU : ∀ a b, a ≠ b → |U a b| ≤ (betaB B) := companionAt_abs_le (fun a b => abs_le_betaB B a b) o
  have hdegF : (rP (fList B)).natDegree ≤ m + 1 := by have := hFm.natDegree; omega
  have hfU : fU U = LP.toPoly (fList B) := (detCheck_iff hU (one_le_betaB B) hβU hdegF).1 (by simpa using h3)
  have hroot' : (realP (fU U)).IsRoot ρ := by
    have : realP (fU U) = rP (fList B) := by rw [hfU]; rfl
    rw [this]; exact hiso.top.1
  have h6 : (step6C row U (thB B) (tB B lo) (Mn (m + 1) (betaB B))).cost ≤ (m + 2) * ((m + 1) * (Zrow (m + 1) (betaB B) + 1) + R) := by
    unfold step6C
    rw [anyCo_cost]
    have hsum := List.sum_le_card_nsmul
      ((List.range' 1 (m + 2)).map fun j => (do
        tick ((m + 1) * (maxBits (List.ofFn (trialQ U (thB B) (tB B lo) (Mn (m + 1) (betaB B)) j)) + 1))
        if (List.finRange (m + 1)).all (fun i => decide (trialQ U (thB B) (tB B lo) (Mn (m + 1) (betaB B)) j i ≠ 0))
        then row U (trialQ U (thB B) (tB B lo) (Mn (m + 1) (betaB B)) j) else pure false : Costed Bool).cost)
      ((m + 1) * (Zrow (m + 1) (betaB B) + 1) + R) (by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        have hj' := List.mem_range'.1 hj
        have hwb : ∀ i, (trialQ U (thB B) (tB B lo) (Mn (m + 1) (betaB B)) j i).natAbs ≤
            2 * Hn (m + 1) (betaB B) ^ (4 * (m + 1) + 6) := fun i =>
          trial_natAbs_le hm o hroot' hiso.lo_lt (by omega) (by omega) i
        have hmb6 : maxBits (List.ofFn (trialQ U (thB B) (tB B lo) (Mn (m + 1) (betaB B)) j)) + 1 ≤
            Zrow (m + 1) (betaB B) + 1 := Nat.add_le_add_right (maxBits_ofFn_le hwb) 1
        have hm6 := Nat.mul_le_mul_left (m + 1) hmb6
        simp only [cost_bind, cost_tick]
        split_ifs with h5
        · have hw0 : ∀ ℓ, trialQ U (thB B) (tB B lo) (Mn (m + 1) (betaB B)) j ℓ ≠ 0 := fun ℓ => by
            simpa using (List.all_eq_true.1 h5) ℓ (List.mem_finRange ℓ)
          have := hrow U _ hU hβU hw0 hwb
          omega
        · simp only [cost_pure]
          omega)
    simpa using hsum
  have e6 := Nat.mul_le_mul_left (m + 2) (le_refl ((m + 1) * (Zrow (m + 1) (betaB B) + 1) + R))
  rw [Nat.mul_add] at h6
  omega

end QuiverMutation.Paper
