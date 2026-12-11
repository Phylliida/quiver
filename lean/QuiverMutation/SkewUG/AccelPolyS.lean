import QuiverMutation.SkewUG.DyerS

/-!
# ACCEL-R for skew-symmetrizable `B` in polynomially many macro-steps (SKEWAFF3, milestone M4)

Symmetrizable analogue of `AccelPoly.accel_run_poly` / `AccelUG.accel_poly`, unconditional (the pattern lemma is
`pattern_lemmaS`, used inside `ug_relS`).

* `accel_endS`: a complete run on all indices ends at the simple system `w₀e_{π(1)}, …, w₀e_{π(n)}` of `P_φ`
  (`dyer_simple_systemS`).
* **`accelPolyS`**: from every valid state with heights `≤ H₀ ≤ h_min·B`, the symmetrizable ACCEL-R with PSD-macro
  reductions has a complete run, ending at `Π_φ`, with at most `nX + Σ_{r=1}^{n-1} ubdS(r, B)·(nX + 1)` macro-steps,
  `X = log₂(H₀/h_min)`.
* `accelPolyS'`: the same bound as `n·log₂ B + n·ubdS(n, B)·(n·log₂ B + 1)` when the simple roots of `P_φ` have
  heights `≥ h > 0`; `ubdS(n, B) = n + (n+1)^11·(2·2310·(⌊log₂(2310·B)⌋+1) + 2)` is polynomial in `n` and `log B`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n}

/-- A complete run on all indices ends at the simple system of `P_φ`. -/
theorem accel_endS (h : IsSymz d B) (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)
    {U : ℕ → ℕ} {Γ Γ' : StS d B φ} {c t e : ℕ} {s : Bool}
    (hc : Accel.Call (sysS d B φ) U Finset.univ Γ Γ' c t e s) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i) := by
  have hdone := hc.end_done
  have hobt : ∀ a b, a ≠ b → bil (symz d B) (Γ'.1 a) (Γ'.1 b) ≤ 0 := by
    intro a b hab
    by_contra hpos; push Not at hpos
    exact hdone ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, hab, hpos⟩
  exact dyer_simple_systemS h hw0 Γ'.1 (fun a => (Γ'.2.pos a).1) (fun a => hP ▸ Γ'.2.pos a) hobt
    Γ'.2.gen Γ'.2.unimod

/-- **ACCEL-R runs to completion in polynomially many macro-steps** (skew-symmetrizable `B`, symmetrizer `d`;
symmetrizable analogue of `Accel.accel_run_poly`). From every valid state with heights `≤ H₀`, where
`H₀ ≤ h_min·B` and `h_min` bounds the heights of `P_φ = w₀Δ⁺` from below, ACCEL-R with PSD-macro reductions has a
complete run; it ends at the simple system `Π_φ = w₀Δ`, and it uses at most
`nX + Σ_{r=1}^{n-1} ubdS(r, B)·(nX + 1)` macro-steps, `X = log₂(H₀/h_min)`. -/
theorem accelPolyS (h : IsSymz d B) (hgen : Generic B φ) (hw0 : IsW (cartan B) w0)
    (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    (H0 : ℝ) {Bn : ℕ} (hBn : H0 ≤ hmin * Bn) (Γ : StS d B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : StS d B φ) (c t e : ℕ) (s : Bool),
      Accel.Call (sysUGS d B φ) (fun r => ubdS r Bn) Finset.univ Γ Γ' c t e s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Accel.L hmin H0 + Accel.usum (fun r => ubdS r Bn) n * (n * Accel.L hmin H0 + 1) := by
  obtain ⟨Γ', c, t, e, s, hc, -⟩ := accel_exists_ugS h hgen hw0 hP hm hmle H0 hBn Finset.univ Γ hH
  refine ⟨Γ', c, t, e, s, hc, accel_endS h hw0 hP (call_mapS hc), ?_⟩
  have := accelrS h hgen hw0 hP hm hmle (call_mapS hc) hH
  simpa [Finset.card_univ, Fintype.card_fin] using this

/-! ### The polynomial count from simple-root heights -/

/-- Positive roots of `wΔ⁺` have height at least the least simple-root height. -/
lemma heightS_ge_of_simple (h : IsSymz d B) {w : Mat n} {hh : ℝ} (hh0 : 0 ≤ hh)
    (hsimple : ∀ i, hh ≤ ev φ (w *ᵥ simple i)) : ∀ β ∈ WPos B w, hh ≤ ev φ β := by
  rintro β ⟨u, ⟨hr, hu⟩, rfl⟩
  have hne := Skew.realRoot_ne_zero h hr
  obtain ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hi1 : (1 : ℝ) ≤ u i0 := by
    have := hu i0; exact_mod_cast (show (1 : ℤ) ≤ u i0 by omega)
  rw [mulVec_eq_sum_simple, ev_sum_smul]
  calc hh ≤ (u i0 : ℝ) * hh := by nlinarith
    _ ≤ (u i0 : ℝ) * ev φ (w *ᵥ simple i0) :=
        mul_le_mul_of_nonneg_left (hsimple i0) (by linarith)
    _ ≤ ∑ i, (u i : ℝ) * ev φ (w *ᵥ simple i) :=
        Finset.single_le_sum (f := fun i => (u i : ℝ) * ev φ (w *ᵥ simple i))
          (fun i _ => mul_nonneg (by exact_mod_cast hu i) (hh0.trans (hsimple i))) (Finset.mem_univ i0)

lemma ubdS_mono {r r' : ℕ} (hr : r ≤ r') (Bn : ℕ) : ubdS r Bn ≤ ubdS r' Bn := by
  unfold ubdS; gcongr

lemma usum_ubdS_le (m Bn : ℕ) : Accel.usum (fun r => ubdS r Bn) m ≤ m * ubdS m Bn := by
  unfold Accel.usum
  calc ∑ r ∈ Finset.Ico 1 m, ubdS r Bn ≤ ∑ _r ∈ Finset.Ico 1 m, ubdS m Bn :=
        Finset.sum_le_sum fun r hr => ubdS_mono (Finset.mem_Ico.1 hr).2.le Bn
    _ = (m - 1) * ubdS m Bn := by simp
    _ ≤ m * ubdS m Bn := Nat.mul_le_mul_right _ (Nat.sub_le m 1)

/-- **`accelPolyS` from simple-root heights** (symmetrizable analogue of `Accel.accel_poly'`): if the simple roots
`w₀e_i` of `P_φ` have heights `≥ h > 0` and the initial heights are in `(0, H₀]`, `H₀ ≤ h·B`, the run reaches `Π_φ`
within `n·log₂ B + n·ubdS(n, B)·(n·log₂ B + 1)` macro-steps. -/
theorem accelPolyS' (h : IsSymz d B) (hgen : Generic B φ) (hw0 : IsW (cartan B) w0)
    (hP : PosSys B φ = WPos B w0) {hh : ℝ} (hh0 : 0 < hh) (hsimple : ∀ i, hh ≤ ev φ (w0 *ᵥ simple i))
    {H0 : ℝ} (hH0 : 0 < H0) {Bn : ℕ} (hBn : H0 ≤ hh * Bn) (Γ : StS d B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : StS d B φ) (c t e : ℕ) (s : Bool),
      Accel.Call (sysUGS d B φ) (fun r => ubdS r Bn) Finset.univ Γ Γ' c t e s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * ubdS n Bn * (n * Real.logb 2 Bn + 1) := by
  have hmle : ∀ β ∈ PosSys B φ, hh ≤ ev φ β := by
    rw [hP]; exact heightS_ge_of_simple h hh0.le hsimple
  obtain ⟨Γ', c, t, e, s, hcall, hend, hc⟩ := accelPolyS h hgen hw0 hP hh0 hmle H0 hBn Γ hH
  refine ⟨Γ', c, t, e, s, hcall, hend, hc.trans ?_⟩
  have hL : Accel.L hh H0 ≤ Real.logb 2 Bn := by
    unfold Accel.L
    have hq : 0 < H0 / hh := div_pos hH0 hh0
    exact Real.logb_le_logb_of_le (by norm_num) hq ((div_le_iff₀ hh0).2 (by linarith))
  have hU : (Accel.usum (fun r => ubdS r Bn) n : ℝ) ≤ n * ubdS n Bn := by exact_mod_cast usum_ubdS_le n Bn
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLnn : 0 ≤ (n : ℝ) * Accel.L hh H0 + 1 := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · simp [hn0]
    · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
      have hγ := hmle _ (Γ.2.pos i)
      have : 0 ≤ Accel.L hh H0 := Accel.L_nonneg hh0 (hγ.trans (hH i))
      positivity
  calc (n : ℝ) * Accel.L hh H0 + Accel.usum (fun r => ubdS r Bn) n * (n * Accel.L hh H0 + 1)
      ≤ n * Real.logb 2 Bn + n * ubdS n Bn * (n * Accel.L hh H0 + 1) := by
        gcongr
    _ ≤ n * Real.logb 2 Bn + n * ubdS n Bn * (n * Real.logb 2 Bn + 1) := by
        gcongr

end QuiverMutation.SkewUG.AccS
