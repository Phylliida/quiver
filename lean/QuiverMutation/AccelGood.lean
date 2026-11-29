import QuiverMutation.AccelUG
import QuiverMutation.Gstar
import QuiverMutation.DescentT

/-!
# ACCEL-R at a good value of the axis parameter

Let `B` be upper labelled, connected and wild with weights `≤ β`, and let `u` be `δ`-good. The descent
starts at the transported standard basis `L (normPos ψ e_a)`, where `ψ = η (φ_u ∘ L)` (as at a seed order).
`accel_at_good`: ACCEL-R with PSD-macro reductions runs from there to the simple system within
`n·log₂ B + n·ubd(n, B)·(n·log₂ B + 1)` macro-steps, as soon as `max_a |ψ(e_a)| ≤ η·h_*·B`, with
`h_* = √u · min(δ, 2) · √(νlow · ℓ⁺(y⁺))` the simple-root height bound of Lemma `gstar`. The pattern
hypothesis is the pattern lemma.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ} {B : Mat n}

namespace Accel

/-- **ACCEL-R at a good value.** -/
theorem accel_at_good (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v))
    {H : ℝ} (hHpos : 0 < H) (hH : ∀ a, |ev ψ (simple a)| ≤ H) {Bn : ℕ}
    (hBn : H ≤ η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn)
    (hPat : ∀ (Γ : St B (phiU sd u)) (S : Finset (Fin n)),
      (∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ.1 σ) (Γ.1 τ) ≤ 0) →
      ∀ P, ¬ UGStrategy.PSDon (gram Γ S) P →
        ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧ ∃ v, UGCharge.Witness (gram Γ S) K v ((231 : ℕ) : ℤ)) :
    ∃ (w0 : Mat n) (Γ' : St B (phiU sd u)) (c t d : ℕ) (s : Bool),
      Call (sysUG B (phiU sd u)) (fun r => ubd r Bn) Finset.univ
        ⟨fun a => L *ᵥ normPos ψ (simple a), TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU
          hroots hgenL hη hu (fun x hx => by have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith)
          hψ⟩ Γ' c t d s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * ubd n Bn * (n * Real.logb 2 Bn + 1) := by
  have hugen : ∀ x, tu sd x ≠ u := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  obtain ⟨w, hw, hP, hsimple⟩ := gstar hskew hup hconn hwild sd i0 hβ hu hδ hgood
  set g := min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|) with hgdef
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hnu : 0 < nuLow n (wT n β) := by
    unfold nuLow
    have h1 : (0 : ℝ) < cBound n (wT n β) := by unfold cBound; positivity
    have h2 : (0 : ℝ) < max 1 (n * (1 + (wT n β : ℝ)) * (n.factorial * cBound n (wT n β) ^ n)) :=
      lt_max_of_lt_left one_pos
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact absurd i0.2 (by omega)
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
  have hly : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
  have hg : 0 < g := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos hnu hly))
  set h := Real.sqrt u * g with hhdef
  have hh : 0 < h := mul_pos hsu hg
  have hsimple' : ∀ i, h ≤ ev (phiU sd u) (w *ᵥ simple i) := fun i => by
    have := hsimple i
    rw [le_div_iff₀ hsu] at this
    rw [hhdef]; linarith [mul_comm g (Real.sqrt u)]
  set Γ0 : St B (phiU sd u) := ⟨fun a => L *ᵥ normPos ψ (simple a),
    TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgenL hη hu hugen hψ⟩
  have hH0 : ∀ a, ev (phiU sd u) (Γ0.1 a) ≤ H / η := fun a => by
    show ev (phiU sd u) (L *ᵥ normPos ψ (simple a)) ≤ H / η
    rw [le_div_iff₀ hη, mul_comm, ← hψ, ev_normPos]
    exact hH a
  have hBn' : H / η ≤ h * Bn := by
    rw [div_le_iff₀ hη]
    calc H ≤ η * h * Bn := hBn
      _ = h * Bn * η := by ring
  obtain ⟨Γ', c, t, d, s, hcall, hend, hc⟩ :=
    accel_poly hskew (phiU_generic' hskew hup hconn hwild sd hu hugen) hw hP hh hsimple'
      (div_pos hHpos hη) hBn' hPat Γ0 hH0
  exact ⟨w, Γ', c, t, d, s, hcall, hend, hc⟩

end Accel

end QuiverMutation
