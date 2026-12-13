import QuiverMutation.IceComp.Lin

/-!
# Lemma 4.1 (evaluation lemma), integer form

`docs/mutation-equivalence/orbit/ICEC-PROOF.md`, Lemma 4.1. `Inv ζ τ κ`:
`κ > 0`, `‖ζ‖₁ ≤ C κ`, and for every block `t ≠ τ`: `κ ≤ 2|Φ_t ζ|`, `50 H |Ψ4_t ζ| ≤ (2L+1)|Φ_t ζ|`
(i.e. `|Ψ_t| ≤ δ λ |Φ_t|` with `δ = 1/(100H)`, `λ = L + ½`). `inv_base`: true for `e_{jb}`;
`inv_step`: preserved by a good letter `T_t(n)`, `t ≠ τ`.
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ}

/-- `μ(n) = Σ n_a h_a²`. -/
def mu (n : Fin 8 → ℤ) : ℤ := ∑ a, n a * (hh a * hh a)
/-- `ν(n) = Σ n_a h_a u_a`. -/
def nu (n : Fin 8 → ℤ) : ℤ := ∑ a, n a * (hh a * uu a)
/-- `‖n‖₁`. -/
def n1 (n : Fin 8 → ℤ) : ℤ := ∑ a, |n a|
/-- A good letter: `n ≠ 0`, `‖n‖₁ ≤ 8|μ(n)|`. -/
def Good (n : Fin 8 → ℤ) : Prop := n ≠ 0 ∧ n1 n ≤ 8 * |mu n|

/-- `H = max h`. -/
def HH : ℤ := 1017
/-- `C = 32(H+1)`. -/
def CC : ℤ := 32576

lemma abs_wv_le (a : Fin 8) : |wv a| ≤ HH := by fin_cases a <;> decide
lemma abs_wv_ge (a : Fin 8) : 985 ≤ |wv a| := by fin_cases a <;> decide
lemma abs_ut (a : Fin 8) : |ut a| = 1 := by fin_cases a <;> decide
lemma abs_hh_le (a : Fin 8) : |hh a| ≤ HH := by fin_cases a <;> decide
lemma hh_pos (a : Fin 8) : 985 ≤ hh a := by fin_cases a <;> decide
lemma wv_wv (a : Fin 8) : wv a * wv a = hh a * hh a := by fin_cases a <;> decide
lemma wv_ut (a : Fin 8) : wv a * ut a = hh a * uu a := by fin_cases a <;> decide
lemma abs_wv (a : Fin 8) : |wv a| = hh a := by fin_cases a <;> decide

lemma abs_nu_le (n : Fin 8 → ℤ) : |nu n| ≤ HH * n1 n := by
  rw [nu, n1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_mul, abs_uu, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_hh_le a) (abs_nonneg _)

lemma Good.one_le {n : Fin 8 → ℤ} (h : Good n) : 1 ≤ |mu n| := by
  obtain ⟨hn, h8⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, n a ≠ 0 := by by_contra hc; push_neg at hc; exact hn (funext hc)
  have : 1 ≤ n1 n := le_trans (Int.one_le_abs ha)
    (Finset.single_le_sum (f := fun a => |n a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  omega

/-- The size hypotheses on `A` and `L` (`ICEC-PROOF.md` §2.3). -/
structure Big (A : Matrix (Fin m) (Fin m) ℤ) (L V : ℤ) : Prop where
  bound : ∀ i j, |A i j| ≤ V
  big : 2 * 10 ^ 18 * (V + 1) ≤ L

variable {A : Matrix (Fin m) (Fin m) ℤ} {L V : ℤ} {o : Fin m → Fin m → ℤ}

lemma Big.V_nonneg (hB : Big A L V) [NeZero m] : 0 ≤ V := le_trans (abs_nonneg _) (hB.bound 0 0)

lemma abs_cPhi_le (ho : IsOrient o) (i j : Fin m) : |cPhi o i j| ≤ 1 := by
  unfold cPhi; split_ifs with h
  · simp
  · rcases (ho i j (Ne.symm h)).2 with e | e <;> simp [e]

lemma abs_cPsi_le (ho : IsOrient o) (hB : Big A L V) (i j : Fin m) : |cPsi A o i j| ≤ V := by
  unfold cPsi; split_ifs with h
  · simpa using le_trans (abs_nonneg _) (hB.bound i j)
  · rw [abs_mul]; rcases (ho i j (Ne.symm h)).2 with e | e <;> simp [e, hB.bound i j]

lemma abs_Phi_le (ho : IsOrient o) (t : Fin m) (z : Vec m) : |Phi o t z| ≤ HH * norm1 z := by
  rw [Phi_eq_lin]; simpa using abs_lin_le (abs_cPhi_le ho t) abs_wv_le z

lemma abs_Psi4_le (ho : IsOrient o) (hB : Big A L V) (t : Fin m) (z : Vec m) :
    |Psi4 A o t z| ≤ V * norm1 z := by
  rw [Psi4_eq_lin]; simpa using abs_lin_le (abs_cPsi_le ho hB t) (fun b => (abs_ut b).le) z

variable (A L o)

/-- The invariant of Lemma 4.1. -/
def Inv (ζ : Vec m) (τ : Fin m) (κ : ℤ) : Prop :=
  0 < κ ∧ norm1 ζ ≤ CC * κ ∧
    ∀ t, t ≠ τ → κ ≤ 2 * |Phi o t ζ| ∧ 50 * HH * |Psi4 A o t ζ| ≤ (2 * L + 1) * |Phi o t ζ|

variable {A L o}

lemma lin_single (c : Fin m → ℤ) (g : Fin 8 → ℤ) (j : Fin m) (b : Fin 8) :
    lin c g (Pi.single (j, b) 1 : Vec m) = c j * g b := by
  have : (Pi.single (j, b) 1 : Vec m) = onBlock j (Pi.single b 1) := by
    funext q; rcases q with ⟨j', b'⟩
    by_cases hj : j' = j
    · subst hj; by_cases hb : b' = b
      · subst hb; simp [onBlock]
      · simp [onBlock, Pi.single_apply, hb]
    · simp [onBlock, Pi.single_apply, hj]
  rw [this, lin_onBlock]; simp [Pi.single_apply]

theorem inv_base (ho : IsOrient o) (hB : Big A L V) (j : Fin m) (b : Fin 8) :
    Inv A L o (Pi.single (j, b) 1) j (hh b) := by
  have hb := hh_pos b
  refine ⟨by omega, ?_, fun t ht => ?_⟩
  · rw [norm1_single]; unfold CC; omega
  · have hPhi : |Phi o t (Pi.single (j, b) 1)| = hh b := by
      rw [Phi_eq_lin, lin_single, cPhi, if_neg (Ne.symm ht), abs_mul, abs_wv]
      rcases (ho t j ht).2 with e | e <;> simp [e]
    have hPsi : |Psi4 A o t (Pi.single (j, b) 1)| ≤ V := by
      rw [Psi4_eq_lin, lin_single, abs_mul, abs_ut, mul_one]; exact abs_cPsi_le ho hB t j
    rw [hPhi]
    refine ⟨by omega, ?_⟩
    have hV : 0 ≤ V := le_trans (abs_nonneg _) (hB.bound j j)
    have h1 : 50 * HH * |Psi4 A o t (Pi.single (j, b) 1)| ≤ 50 * HH * V :=
      mul_le_mul_of_nonneg_left hPsi (by unfold HH; norm_num)
    have h2 : 50 * HH * V ≤ (2 * L + 1) * 985 := by have := hB.big; unfold HH; linarith
    have h3 : (2 * L + 1) * 985 ≤ (2 * L + 1) * hh b :=
      mul_le_mul_of_nonneg_left hb (by have := hB.big; linarith)
    linarith

/-! ### One step -/

lemma four_K (hA : PairHyp A L) (t : Fin m) (n : Fin 8 → ℤ) (ζ : Vec m) :
    4 * ∑ b, wv b * (n b * ev A L o t ζ b) = (4 * L + 2) * Phi o t ζ * mu n - Psi4 A o t ζ * nu n := by
  rw [Finset.mul_sum, mu, nu, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := four_ev o hA t ζ b
  have e1 := wv_wv b
  have e2 := wv_ut b
  linear_combination (wv b * n b) * h + ((4 * L + 2) * Phi o t ζ * n b) * e1 - (Psi4 A o t ζ * n b) * e2

lemma four_D_le (hA : PairHyp A L) (hL : 0 ≤ L) (t : Fin m) (n : Fin 8 → ℤ) (ζ : Vec m) :
    4 * ∑ b, |n b * ev A L o t ζ b| ≤ n1 n * ((4 * L + 2) * HH * |Phi o t ζ| + |Psi4 A o t ζ|) := by
  rw [Finset.mul_sum, n1, Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  have h := four_ev o hA t ζ b
  have : 4 * |n b * ev A L o t ζ b| = |n b| * |(4 * L + 2) * wv b * Phi o t ζ - ut b * Psi4 A o t ζ| := by
    rw [← h, abs_mul, abs_mul]; norm_num; ring
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_ut, one_mul, abs_of_pos (by linarith : (0:ℤ) < 4 * L + 2)]
  have := abs_wv_le b
  have h0 : 0 ≤ 4 * L + 2 := by linarith
  nlinarith [abs_nonneg (Phi o t ζ), mul_le_mul_of_nonneg_left this h0]

lemma Phi_tv (t t' : Fin m) (n : Fin 8 → ℤ) (ζ : Vec m) :
    Phi o t' (tv A L o t n ζ) = Phi o t' ζ + cPhi o t' t * ∑ b, wv b * (n b * ev A L o t ζ b) := by
  rw [tv_eq_add, Phi_eq_lin, lin_add, lin_onBlock, Phi_eq_lin]

lemma Psi4_tv (t t' : Fin m) (n : Fin 8 → ℤ) (ζ : Vec m) :
    Psi4 A o t' (tv A L o t n ζ) = Psi4 A o t' ζ + cPsi A o t' t * ∑ b, ut b * (n b * ev A L o t ζ b) := by
  rw [tv_eq_add, Psi4_eq_lin, lin_add, lin_onBlock, Psi4_eq_lin]

lemma norm1_tv_le (t : Fin m) (n : Fin 8 → ℤ) (ζ : Vec m) :
    norm1 (tv A L o t n ζ) ≤ norm1 ζ + ∑ b, |n b * ev A L o t ζ b| := by
  rw [tv_eq_add]; exact (norm1_add_le _ _).trans (by rw [norm1_onBlock])

lemma abs_sum_ut_le (d : Fin 8 → ℤ) : |∑ b, ut b * d b| ≤ ∑ b, |d b| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => by rw [abs_mul, abs_ut, one_mul]))

set_option maxHeartbeats 1000000 in
/-- **Lemma 4.1, inductive step.** -/
theorem inv_step (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V) {ζ : Vec m} {τ : Fin m} {κ : ℤ}
    (hI : Inv A L o ζ τ κ) {t : Fin m} (ht : t ≠ τ) {n : Fin 8 → ℤ} (hn : Good n) :
    Inv A L o (tv A L o t n ζ) t |∑ b, wv b * (n b * ev A L o t ζ b)| := by
  obtain ⟨hκ, hnorm, hall⟩ := hI
  obtain ⟨hκφ, hψφ⟩ := hall t ht
  have hV : 0 ≤ V := le_trans (abs_nonneg _) (hB.bound t t)
  have hL := hB.big
  have hμ := hn.one_le
  have hN := hn.2
  have hν := abs_nu_le n
  have h4K := four_K (o := o) hA t n ζ
  have h4D := four_D_le (o := o) hA (by nlinarith) t n ζ
  set φ := Phi o t ζ
  set ψ := Psi4 A o t ζ
  set K := ∑ b, wv b * (n b * ev A L o t ζ b)
  set D := ∑ b, |n b * ev A L o t ζ b|
  set μ := |mu n|
  have hn1 : 0 ≤ n1 n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK1 : 2 * (2 * L + 1) * |φ| * μ - |ψ| * |nu n| ≤ 4 * |K| := by
    have h := abs_sub_abs_le_abs_sub ((4 * L + 2) * φ * mu n) (ψ * nu n)
    rw [← h4K, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℤ) < 4),
      abs_of_pos (by nlinarith : (0:ℤ) < 4 * L + 2)] at h
    linarith
  have p1 : |ψ| * |nu n| ≤ |ψ| * (HH * n1 n) := mul_le_mul_of_nonneg_left hν (abs_nonneg _)
  have p2 : |ψ| * n1 n ≤ |ψ| * (8 * μ) := mul_le_mul_of_nonneg_left hN (abs_nonneg _)
  have p3 : 50 * HH * |ψ| * μ ≤ (2 * L + 1) * |φ| * μ := mul_le_mul_of_nonneg_right hψφ (abs_nonneg _)
  have K1 : 23 * ((2 * L + 1) * |φ| * μ) ≤ 50 * |K| := by unfold HH at *; linarith
  have p4 : n1 n * ((4 * L + 2) * HH * |φ| + |ψ|) ≤ 8 * μ * ((4 * L + 2) * HH * |φ| + |ψ|) :=
    mul_le_mul_of_nonneg_right hN (by unfold HH; nlinarith [abs_nonneg φ, abs_nonneg ψ])
  have hψμ : 0 ≤ |ψ| * μ := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have D1 : 4 * D ≤ 16273 * ((2 * L + 1) * |φ| * μ) := by unfold HH at *; linarith
  have D2 : 92 * D ≤ 813650 * |K| := by linarith
  have hφ1 : 1 ≤ |φ| := by omega
  have p5 : (2 * L + 1) * |φ| * 1 ≤ (2 * L + 1) * |φ| * μ :=
    mul_le_mul_of_nonneg_left hμ (by nlinarith)
  have p6 : (2 * L + 1) * κ ≤ (2 * L + 1) * (2 * |φ|) := mul_le_mul_of_nonneg_left hκφ (by nlinarith)
  have p7 : 4 * 10 ^ 18 * κ ≤ (2 * L + 1) * κ := mul_le_mul_of_nonneg_right (by nlinarith) hκ.le
  have Kκ : 92 * 10 ^ 18 * κ ≤ 100 * |K| := by linarith
  have hKpos : 0 < |K| := by linarith
  have hnorm' := norm1_tv_le (A := A) (L := L) (o := o) t n ζ
  refine ⟨hKpos, ?_, fun t' ht' => ?_⟩
  · unfold CC at *; linarith
  · have hc : |cPhi o t' t| = 1 := by
      unfold cPhi; rw [if_neg (Ne.symm ht')]; rcases (ho t' t ht').2 with e | e <;> simp [e]
    have hPhi' := Phi_tv (A := A) (L := L) (o := o) t t' n ζ
    have hPsi' := Psi4_tv (A := A) (L := L) (o := o) t t' n ζ
    have hold := abs_Phi_le ho t' ζ
    have hold' := abs_Psi4_le ho hB t' ζ
    have hcK : |cPhi o t' t * K| = |K| := by rw [abs_mul, hc, one_mul]
    have hlow : |K| - HH * norm1 ζ ≤ |Phi o t' (tv A L o t n ζ)| := by
      rw [hPhi']
      have := abs_sub_abs_le_abs_sub (cPhi o t' t * K) (-Phi o t' ζ)
      rw [hcK, abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
    have hU := abs_sum_ut_le (fun b => n b * ev A L o t ζ b)
    have hcU : |cPsi A o t' t * ∑ b, ut b * (n b * ev A L o t ζ b)| ≤ V * D :=
      by rw [abs_mul]; exact mul_le_mul (abs_cPsi_le ho hB t' t) hU (abs_nonneg _) hV
    have hup : |Psi4 A o t' (tv A L o t n ζ)| ≤ V * norm1 ζ + V * D := by
      rw [hPsi']; exact (abs_add_le _ _).trans (add_le_add hold' hcU)
    have q1 : HH * norm1 ζ ≤ HH * (CC * κ) := mul_le_mul_of_nonneg_left hnorm (by unfold HH; norm_num)
    have half : 2 * (HH * (CC * κ)) ≤ |K| := by unfold HH CC; linarith
    refine ⟨by linarith, ?_⟩
    set P' := |Phi o t' (tv A L o t n ζ)|
    have q2 : V * norm1 ζ ≤ V * (CC * κ) := mul_le_mul_of_nonneg_left hnorm hV
    have q3 : 92 * (CC * κ) ≤ |K| := by unfold CC; linarith
    have q4 : V * (92 * (CC * κ) + 92 * D) ≤ V * (813651 * |K|) :=
      mul_le_mul_of_nonneg_left (by linarith) hV
    have q5 : (2 * L + 1) * |K| ≤ (2 * L + 1) * (2 * P') :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
    have q6 : 41375 * 10 ^ 6 * V * |K| ≤ 46 * (2 * L + 1) * |K| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have q7 : 0 ≤ V * |K| := mul_nonneg hV (abs_nonneg _)
    unfold HH at *; linarith

lemma eps_wv (a : Fin 8) : eps a * wv a = hh a := by fin_cases a <;> decide
lemma eps_ut (a : Fin 8) : eps a * ut a = uu a := by fin_cases a <;> decide

/-- **Lemma 4.1, conclusion**: at a block `i ≠ τ` every evaluation is nonzero with sign
`sign(Φ_i ζ)·ε_a`. -/
theorem ev_sign (hA : PairHyp A L) (hB : Big A L V) {ζ : Vec m} {τ : Fin m} {κ : ℤ}
    (hI : Inv A L o ζ τ κ) {i : Fin m} (hi : i ≠ τ) (a : Fin 8) :
    0 < eps a * Phi o i ζ * ev A L o i ζ a := by
  obtain ⟨hκ, -, hall⟩ := hI
  obtain ⟨hκφ, hψφ⟩ := hall i hi
  have h := four_ev o hA i ζ a
  set φ := Phi o i ζ
  set ψ := Psi4 A o i ζ
  have e : 4 * (eps a * φ * ev A L o i ζ a) = (4 * L + 2) * hh a * (φ * φ) - uu a * (φ * ψ) := by
    have e1 := eps_wv a
    have e2 := eps_ut a
    linear_combination (eps a * φ) * h + ((4 * L + 2) * φ * φ) * e1 - (φ * ψ) * e2
  have hφ : 0 < |φ| := by omega
  have hsq : φ * φ = |φ| * |φ| := (abs_mul_abs_self φ).symm
  have hup : uu a * (φ * ψ) ≤ |φ| * |ψ| := by
    have := le_abs_self (uu a * (φ * ψ))
    rw [abs_mul, abs_uu, one_mul, abs_mul] at this; exact this
  have hL := hB.big
  have hV : 0 ≤ V := le_trans (abs_nonneg _) (hB.bound i i)
  have h1 : 50 * HH * (|φ| * |ψ|) ≤ (2 * L + 1) * (|φ| * |φ|) := by
    have := mul_le_mul_of_nonneg_left hψφ hφ.le; nlinarith
  have h2 : (4 * L + 2) * 985 * (|φ| * |φ|) ≤ (4 * L + 2) * hh a * (|φ| * |φ|) := by
    have := hh_pos a
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h3 : 0 < (2 * L + 1) * (|φ| * |φ|) := mul_pos (by linarith) (mul_pos hφ hφ)
  have h4 : 0 ≤ |φ| * |ψ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  unfold HH at h1
  rw [hsq] at e
  linarith

end IceComp
