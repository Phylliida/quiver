import QuiverMutation.SkewUG.FrameTrAccS
import QuiverMutation.SkewUG.AccelCSProof
import QuiverMutation.SkewSel.AccelInputS
import QuiverMutation.AccelInput

/-!
# The computable symmetrizable ACCEL-R in input coordinates (SKEWAFF5)

Species version of `AccelInput.lean`. The computable loop `accelCS` runs in the *input frame*: pairing
`C + Cᵀ` (`C = companionAtS d B' σ`) and an oracle for `ψ`. The proofs work in the frame of the acyclic seed
(`symz d0 B0`, `φ`), where `accel_implS_poly` analyses the loop; `accelCS_tr` carries the run over.

* `frameChange_ofS`: `Lᵀ U₀ L = C` (`U₀ = companionS d0 B0`, `B0` upper labelled) and `ψ = η φ ∘ L` give the frame change
  `FrameChange (symz d0 B0) (C + Cᵀ) L φ ψ η`.
* `entry_bound_inS`, `hcap_inS`: positive roots of height `≤ H₀` have input coordinates `≤ (H₀/h)·n!·max(1, H'/h)ⁿ`
  (through the input-frame chamber basis `L⁻¹ w₀`); so the entry cap `capOK E` holds along the run.
* `accel_input_runS`: the input-frame loop with any budget `≥ c` returns `Γ''` with `L Γ''` the simple system
  `w₀ Π`, with the polynomial bound on `c`.
* **`accel_at_goodS`**: with the data of `SkewSel.cert_stageS` (`ψ = η φ ∘ L`, chamber frame `w₀`, simple-root
  heights `≥ h`, `|ψ(e_a)| ≤ η h Bn`), the loop with the explicit parameters `X = size Bn`, `E = eS n Bn`,
  `R = Bn`, `F = fuelR2 Bn`, `Ub = ubdS n Bn` and budget `budS n Bn`, started at `normPos ψ e_a`, returns `Γ''`
  with `L Γ''_i = w₀ e_{π i}` — the input of `SkewSel.certStageCS` in `cert_stageS`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel

variable {n : ℕ}

/-- **The frame change at a species seed order.** -/
lemma frameChange_ofS {d0 : Fin n → ℤ} {B0 L C : Mat n} (h0 : IsSymz d0 B0) (hup : UpperLabelled B0)
    (hgram : Lᵀ * companionS d0 B0 * L = C) {φ ψ : Fin n → ℝ} {η : ℝ} (hη : 0 < η)
    (hψ : ∀ v, ev ψ v = η * ev φ (L *ᵥ v)) :
    FrameChange (symz d0 B0) (C + Cᵀ) L φ ψ η where
  gram := by
    rw [symz_eq_companionS_add h0 hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  pos := hη
  fn := hψ

/-! ### The entry cap in input coordinates -/

section Caps

variable {d0 : Fin n → ℤ} {B0 : Mat n} {φ : Fin n → ℝ} {w0 : Mat n}
variable (h0 : IsSymz d0 B0) (hgen : Generic B0 φ) (hw0 : IsW (cartan B0) w0) (hP : PosSys B0 φ = WPos B0 w0)
include h0 hgen hP

/-- The chamber coordinates of a real root `x` are at most `|φ(x)|/h`. -/
lemma coord_root_leS {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {N : Mat n}
    (hN : N * w0 = 1) {x : Vec n} (hr : IsRealRoot (cartan B0) x) {H' : ℝ} (hx : |ev φ x| ≤ H') (i : Fin n) :
    |((N *ᵥ x) i : ℝ)| ≤ H' / h := by
  have hne := hgen _ hr
  obtain ⟨v, hv, hNv, hev⟩ : ∃ v : Vec n, (∀ i, 0 ≤ v i) ∧
      (N *ᵥ x = v ∨ N *ᵥ x = -v) ∧ ev φ (w0 *ᵥ v) = |ev φ x| := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hr' : IsRealRoot (cartan B0) (-x) := by
        simpa using smul_pm_realRoot h0 (ε := -1) (Or.inr rfl) hr
      have hmem : -x ∈ PosSys B0 φ := ⟨hr', by rw [ev_neg]; linarith⟩
      rw [hP] at hmem
      obtain ⟨v, ⟨-, hv⟩, hveq⟩ := hmem
      refine ⟨v, hv, Or.inr ?_, ?_⟩
      · rw [show x = -(w0 *ᵥ v) by rw [← hveq, neg_neg], mulVec_neg, mulVec_mulVec, hN, one_mulVec]
      · rw [← hveq, ev_neg, abs_of_neg hneg]
    · have hmem : x ∈ PosSys B0 φ := ⟨hr, hpos⟩
      rw [hP] at hmem
      obtain ⟨v, ⟨-, hv⟩, hveq⟩ := hmem
      refine ⟨v, hv, Or.inl ?_, ?_⟩
      · rw [hveq, mulVec_mulVec, hN, one_mulVec]
      · rw [← hveq, abs_of_pos hpos]
  have hvi : (0 : ℝ) ≤ v i := by exact_mod_cast hv i
  have habs : |((N *ᵥ x) i : ℝ)| = v i := by
    rcases hNv with h1 | h1
    · rw [h1, abs_of_nonneg hvi]
    · rw [h1, Pi.neg_apply, Int.cast_neg, abs_neg, abs_of_nonneg hvi]
  rw [habs]
  have := coord_abs_le hh hsimple hv i
  rw [hev] at this
  exact this.trans (div_le_div_of_nonneg_right hx hh.le)

include hw0 in
/-- **The entry cap in input coordinates** (species `Accel.entry_bound_in`): for `T` with real-root columns of
heights `|φ(T e_a)| ≤ H'`, every positive root of height `≤ H₀` has input coordinates `T⁻¹ β` of size
`≤ (H₀/h)·n!·max(1, H'/h)ⁿ`. -/
theorem entry_bound_inS {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {T Tinv : Mat n}
    (hTinv : Tinv * T = 1) (hroots : ∀ a, IsRealRoot (cartan B0) (T *ᵥ simple a)) {H' : ℝ}
    (hH' : ∀ a, |ev φ (T *ᵥ simple a)| ≤ H') {H0 : ℝ} {β : Vec n} (hβ : β ∈ PosSys B0 φ)
    (hβH : ev φ β ≤ H0) (i : Fin n) :
    |((Tinv *ᵥ β) i : ℝ)| ≤ H0 / h * (n.factorial * (max 1 (H' / h)) ^ n) := by
  obtain ⟨N, -, hNw, -⟩ := isW_inv hw0
  have hTT : T * Tinv = 1 := mul_eq_one_comm.1 hTinv
  have hNW : (N * T) * (Tinv * w0) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, hTT, Matrix.one_mul, hNw]
  have hent : ∀ a b, |((N * T) a b : ℝ)| ≤ max 1 (H' / h) := fun a b => by
    have : (N * T) a b = (N *ᵥ (T *ᵥ simple b)) a := by
      rw [mulVec_mulVec]; simp [mulVec, dotProduct, simple, Pi.single_apply]
    rw [this]
    exact (coord_root_leS h0 hgen hP hh hsimple hNw (hroots b) (hH' b) a).trans (le_max_right _ _)
  have hW := inv_entry_le hNW (le_max_left _ _) hent
  have hβ' := hβ
  rw [hP] at hβ'
  obtain ⟨v, ⟨-, hv⟩, rfl⟩ := hβ'
  set W := (n.factorial : ℝ) * (max 1 (H' / h)) ^ n
  have hW0 : 0 ≤ W := by positivity
  have hsum := sum_le_of_simple hsimple hv
  have hsum' : ∑ k, (v k : ℝ) ≤ H0 / h := by
    rw [le_div_iff₀ hh]; linarith
  have hexp : ((Tinv *ᵥ (w0 *ᵥ v)) i : ℝ) = ∑ k, ((Tinv * w0) i k : ℝ) * v k := by
    rw [mulVec_mulVec]; simp [mulVec, dotProduct]
  rw [hexp]
  calc |∑ k, ((Tinv * w0) i k : ℝ) * v k| ≤ ∑ k, |((Tinv * w0) i k : ℝ)| * v k := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ v k by exact_mod_cast hv k)]
    _ ≤ ∑ k, W * v k := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (hW i k) (by exact_mod_cast hv k)
    _ = W * ∑ k, (v k : ℝ) := by rw [Finset.mul_sum]
    _ ≤ W * (H0 / h) := mul_le_mul_of_nonneg_left hsum' hW0
    _ = H0 / h * W := by ring

include hw0 in
/-- **The cap holds along the run, in input coordinates.** -/
theorem hcap_inS {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i)) {T Tinv : Mat n}
    (hTinv : Tinv * T = 1) (hroots : ∀ a, IsRealRoot (cartan B0) (T *ᵥ simple a)) {H' : ℝ}
    (hH' : ∀ a, |ev φ (T *ᵥ simple a)| ≤ H') {H0 : ℝ} (E : ℕ)
    (hE : H0 / h * (n.factorial * (max 1 (H' / h)) ^ n) ≤ E) :
    ∀ Γ : StS d0 B0 φ, (∀ i, ev φ (Γ.1 i) ≤ H0) → capOK E (tr Tinv Γ.1) = true := by
  intro Γ hH
  unfold capOK
  exact decide_eq_true fun i j => by
    have := (entry_bound_inS h0 hgen hw0 hP hh hsimple hTinv hroots hH' (Γ.2.pos i) (hH i) j).trans hE
    exact_mod_cast this

end Caps

/-! ### The run in the input frame -/

section Input

variable {d0 : Fin n → ℤ} {B0 : Mat n} (h0 : IsSymz d0 B0) {φ : Fin n → ℝ} (hgen : Generic B0 φ) {w0 : Mat n}
  (hw0 : IsW (cartan B0) w0) (hP : PosSys B0 φ = WPos B0 w0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B0 φ, hmin ≤ ev φ β) (H0 : ℝ) {Bn : ℕ} (hBn : H0 ≤ hmin * Bn)
  {A' T Tinv : Mat n} {ψ : Fin n → ℝ} {η : ℝ} (hF : FrameChange (symz d0 B0) A' T φ ψ η) (hTinv : Tinv * T = 1)
  (O' : Oracle ψ) {X : ℕ} (hX : H0 ≤ hmin * 2 ^ X) (E : ℕ)
  (hcap : ∀ Γ : StS d0 B0 φ, (∀ i, ev φ (Γ.1 i) ≤ H0) → capOK E (tr Tinv Γ.1) = true)
  {R F Ub : ℕ} (hR : Bn ≤ R) (hFu : fuelR2 Bn ≤ F) (hUb : ∀ r < n, ubdS r Bn ≤ Ub)

include h0 hgen hw0 hP hm hmle hBn hF hTinv hX hcap hR hFu hUb

/-- **The computable symmetrizable ACCEL-R in the input frame.** Started from input vectors `Γ₀'` whose images
`T Γ₀'` form a valid seed-frame state with heights `≤ H₀`, the input-frame loop with any budget `≥ c` returns
vectors `Γ''` with `T Γ''` the simple system `w₀ Π`, where `c ≤ n·L + Σ_{r=1}^{n-1} (ubdS(r, Bn) + 1)·(n·L + 1)`,
`L = log₂(H₀/h_min)`. -/
theorem accel_input_runS (Γ0 : StS d0 B0 φ) (hH : ∀ i, ev φ (Γ0.1 i) ≤ H0) (Γ0' : Fin n → Vec n)
    (hΓ0 : tr T Γ0' = Γ0.1) :
    ∃ (Γ'' : Fin n → Vec n) (c : ℕ), (∃ π : Equiv.Perm (Fin n), ∀ i, T *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * L hmin H0 + usum (fun r => ubdS r Bn + 1) n * (n * L hmin H0 + 1) ∧
      ∀ budget, c ≤ budget →
        accelVS A' O' X (capOK E) R F Ub budget Finset.univ Γ0' = some (Γ'', budget - c) := by
  obtain ⟨Γ', c, ⟨π, hπ⟩, hc, himpl⟩ := accel_implS_poly h0 hgen hw0 hP hm hmle H0 hBn (Oracle.ofSpec φ) hX
    (fun Γ => capOK E (tr Tinv Γ)) hcap hR hFu hUb Γ0 hH
  have hcap' : ∀ Γ, (fun Γ => capOK E (tr Tinv Γ)) (tr T Γ) = capOK E Γ := fun Γ => by
    simp only [tr_tr hTinv]
  -- the input-frame run, read off from the seed-frame run
  have hrun : ∀ budget, c ≤ budget → ∃ p : Fin n → Vec n, tr T p = Γ'.1 ∧
      accelVS A' O' X (capOK E) R F Ub budget Finset.univ Γ0' = some (p, budget - c) := by
    intro budget hb
    have h := himpl budget hb
    unfold accelVS at h ⊢
    rw [← hΓ0, accelCS_tr (Oracle.ofSpec φ) O' hF hcap'] at h
    obtain ⟨p, hp, hp'⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at hp'
    refine ⟨p.1.1, hp'.1, ?_⟩
    rw [hp]
    simp only [Option.map_some, ← hp'.2]
  obtain ⟨p, hp, -⟩ := hrun c le_rfl
  refine ⟨tr Tinv Γ'.1, c, ⟨π, fun i => ?_⟩, hc, fun budget hb => ?_⟩
  · rw [← hp, tr_tr hTinv, ← tr_apply, hp, hπ]
  · obtain ⟨q, hq, hrun'⟩ := hrun budget hb
    rw [hrun', ← hq, tr_tr hTinv]

end Input

/-! ### At the certificate-stage data -/

/-- The entry cap of the input-frame run for the height ratio `Bn`. -/
def eS (n Bn : ℕ) : ℕ := Bn * (n.factorial * (max 1 Bn) ^ n)

/-- The budget of the input-frame run for the height ratio `Bn`. -/
def budS (n Bn : ℕ) : ℕ := n * Nat.size Bn + n * (ubdS n Bn + 1) * (n * Nat.size Bn + 1)

lemma usum_ubdS_succ_le (m Bn : ℕ) : usum (fun r => ubdS r Bn + 1) m ≤ m * (ubdS m Bn + 1) := by
  unfold usum
  calc ∑ r ∈ Finset.Ico 1 m, (ubdS r Bn + 1) ≤ ∑ _r ∈ Finset.Ico 1 m, (ubdS m Bn + 1) :=
        Finset.sum_le_sum fun r hr => by have := ubdS_mono (Finset.mem_Ico.1 hr).2.le Bn; omega
    _ = (m - 1) * (ubdS m Bn + 1) := by simp
    _ ≤ m * (ubdS m Bn + 1) := Nat.mul_le_mul_right _ (Nat.sub_le m 1)

lemma logb_le_size (Bn : ℕ) : Real.logb 2 Bn ≤ Nat.size Bn := by
  rcases Nat.eq_zero_or_pos Bn with h | h
  · subst h; simp
  · have h1 : (Bn : ℝ) < 2 ^ Nat.size Bn := by exact_mod_cast Nat.lt_size_self Bn
    have h2 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast h) h1
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h2
    exact h2.le

/-- **The computable symmetrizable ACCEL-R at the certificate-stage data** (species `Accel.accel_input_good_at`,
computable, in input coordinates). Let `L` be a species seed frame (`SeedHypsS`), `φ` generic with chamber `w₀Δ⁺`
and simple-root heights `≥ h > 0`, and `ψ = η φ ∘ L` with `|ψ(e_a)| ≤ η h Bn` — the data produced by
`SkewSel.cert_stageS`. Then for every exact oracle `O'` of `ψ`, the input-frame loop `accelCS` (pairing `C + Cᵀ`,
`C = companionAtS d B' σ`) with the explicit parameters `X = size Bn`, entry cap `eS n Bn`, rank-2 range `Bn`, fuel
`fuelR2 Bn`, macro bound `ubdS n Bn` and budget `budS n Bn`, started at `normPos ψ e_a`, returns vectors `Γ''`
with `L Γ''_i = w₀ e_{π i}`. -/
theorem accel_at_goodS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hS : SkewSel.SeedHypsS d0 d B0 B' σ L)
    {φ ψ : Fin n → ℝ} (hgen : Generic B0 φ) {w0 : Mat n} (hw0 : IsW (cartan B0) w0)
    (hP : PosSys B0 φ = WPos B0 w0) {η hh : ℝ} (hη : 0 < η) (hh0 : 0 < hh)
    (hsimple : ∀ v, hh ≤ ev φ (w0 *ᵥ simple v)) (hψ : ∀ v : Vec n, ev ψ v = η * ev φ (L *ᵥ v)) {Bn : ℕ}
    (hH : ∀ a, |ev ψ (simple a)| ≤ η * hh * Bn) (O' : Oracle ψ) :
    ∃ (Γ'' : Fin n → Vec n) (rest : ℕ), (∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
      accelVS (companionAtS d B' σ + (companionAtS d B' σ)ᵀ) O' (Nat.size Bn) (capOK (eS n Bn)) Bn (fuelR2 Bn)
        (ubdS n Bn) (budS n Bn) Finset.univ (fun a => normPos ψ (simple a)) = some (Γ'', rest) := by
  have hT := hS.frame
  have hF := frameChange_ofS h0 hup hT.1 hη hψ
  have hTinv : L⁻¹ * L = 1 := nonsing_inv_mul L hS.det
  have hmle : ∀ β ∈ PosSys B0 φ, hh ≤ ev φ β := by rw [hP]; exact heightS_ge_of_simple h0 hh0.le hsimple
  have hφL : ∀ a, |ev φ (L *ᵥ simple a)| ≤ hh * Bn := fun a => by
    have h1 := hH a
    rw [hψ, abs_mul, abs_of_pos hη, mul_assoc] at h1
    exact le_of_mul_le_mul_left h1 hη
  set Γ0 : StS d0 B0 φ := ⟨fun a => L *ᵥ normPos ψ (simple a),
    SkewSel.descent_start_invS h0 hT hS.det hgen hη hψ⟩ with hΓ0
  have hH0 : ∀ a, ev φ (Γ0.1 a) ≤ hh * Bn := fun a => by
    show ev φ (L *ᵥ normPos ψ (simple a)) ≤ hh * Bn
    have h1 : ev ψ (normPos ψ (simple a)) = η * ev φ (L *ᵥ normPos ψ (simple a)) := hψ _
    rw [ev_normPos, hψ, abs_mul, abs_of_pos hη] at h1
    have h2 : ev φ (L *ᵥ normPos ψ (simple a)) = |ev φ (L *ᵥ simple a)| :=
      (mul_left_cancel₀ hη.ne' h1).symm
    rw [h2]; exact hφL a
  have hX : hh * Bn ≤ hh * 2 ^ Nat.size Bn := by
    have : (Bn : ℝ) ≤ 2 ^ Nat.size Bn := by exact_mod_cast (Nat.lt_size_self Bn).le
    exact mul_le_mul_of_nonneg_left this hh0.le
  have hq : hh * Bn / hh = Bn := by field_simp
  have hE : hh * Bn / hh * (n.factorial * (max 1 (hh * Bn / hh)) ^ n) ≤ (eS n Bn : ℝ) := by
    rw [hq]; unfold eS; push_cast; exact le_rfl
  have hcap := hcap_inS h0 hgen hw0 hP hh0 hsimple hTinv hT.2.1 hφL (eS n Bn) hE
  obtain ⟨Γ'', c, hπ, hc, hrun⟩ := accel_input_runS h0 hgen hw0 hP hh0 hmle (hh * Bn) le_rfl hF hTinv O' hX
    (eS n Bn) hcap le_rfl le_rfl (fun r hr => ubdS_mono hr.le Bn) Γ0 hH0 (fun a => normPos ψ (simple a)) rfl
  have hL : Accel.L hh (hh * Bn) ≤ Nat.size Bn := by
    unfold Accel.L; rw [hq]; exact logb_le_size Bn
  have hU : (usum (fun r => ubdS r Bn + 1) n : ℝ) ≤ n * (ubdS n Bn + 1) := by
    exact_mod_cast usum_ubdS_succ_le n Bn
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcb : c ≤ budS n Bn := by
    have h1 : (c : ℝ) ≤ n * Nat.size Bn + n * (ubdS n Bn + 1) * (n * Nat.size Bn + 1) := by
      have hU0 : (0 : ℝ) ≤ usum (fun r => ubdS r Bn + 1) n := Nat.cast_nonneg _
      have hS0 : (0 : ℝ) ≤ n * Nat.size Bn + 1 := by positivity
      calc (c : ℝ) ≤ n * Accel.L hh (hh * Bn) + usum (fun r => ubdS r Bn + 1) n * (n * Accel.L hh (hh * Bn) + 1) := hc
        _ ≤ n * Nat.size Bn + usum (fun r => ubdS r Bn + 1) n * (n * Nat.size Bn + 1) := by
            have := mul_le_mul_of_nonneg_left hL hn
            nlinarith
        _ ≤ _ := by gcongr
    unfold budS; exact_mod_cast h1
  exact ⟨Γ'', budS n Bn - c, hπ, hrun _ hcb⟩

end QuiverMutation.SkewUG.AccS
