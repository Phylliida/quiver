import QuiverMutation.AccelGood
import QuiverMutation.UGPattern

/-!
# ACCEL-R in polynomially many macro-steps, unconditionally

The pattern lemma (`UGPattern.pattern_lemma`) discharges the hypothesis `hPat` of `accel_run_ug`,
`accel_poly` and `accel_at_good`: the Gram matrix of a set of roots with pairwise nonpositive pairings is a
symmetric generalized Cartan matrix.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

variable {B : Mat n} {φ : Fin n → ℝ}

/-- The pattern lemma for Gram matrices of roots with pairwise nonpositive pairings. -/
theorem pat_gram (hB : IsSkew B) (Γ : St B φ) (S : Finset (Fin n))
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ.1 σ) (Γ.1 τ) ≤ 0) (P : Finset S)
    (hP : ¬ UGStrategy.PSDon (gram Γ S) P) :
    ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ 10 ∧ ∃ v, UGCharge.Witness (gram Γ S) K v ((231 : ℕ) : ℤ) := by
  have hSc := isCartanLike_cartan hB
  have hA : UGFinite.GCM (gram Γ S) :=
    ⟨fun σ => (Γ.2.pos σ).1.bil_self hSc,
     fun σ τ hστ => hS σ σ.2 τ τ.2 (fun h => hστ (Subtype.ext h)),
     fun σ τ => bil_comm hSc _ _⟩
  obtain ⟨K, hKP, hne, hcard, v, hv⟩ := UGPattern.pattern_lemma hA P hP
  exact ⟨K, hKP, hne, hcard, v, by simpa using hv⟩

variable {w0 : Mat n}

/-- **ACCEL-R runs to completion in polynomially many macro-steps** (no hypotheses beyond the descent
setting). -/
theorem accel_run_poly (hB : IsSkew B) (hgen : Generic B φ) (hw0 : IsW (cartan B) w0)
    (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    (H0 : ℝ) {Bn : ℕ} (hBn : H0 ≤ hmin * Bn) (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : St B φ) (c t d : ℕ) (s : Bool),
      Call (sysUG B φ) (fun r => ubd r Bn) Finset.univ Γ Γ' c t d s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * L hmin H0 + usum (fun r => ubd r Bn) n * (n * L hmin H0 + 1) :=
  accel_run_ug hB hgen hw0 hP hm hmle H0 hBn (pat_gram hB) Γ hH

/-- **`accel_poly` without the pattern hypothesis.** -/
theorem accel_poly' (hB : IsSkew B) (hgen : Generic B φ) (hw0 : IsW (cartan B) w0)
    (hP : PosSys B φ = WPos B w0) {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i))
    {H0 : ℝ} (hH0 : 0 < H0) {Bn : ℕ} (hBn : H0 ≤ h * Bn) (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : St B φ) (c t d : ℕ) (s : Bool),
      Call (sysUG B φ) (fun r => ubd r Bn) Finset.univ Γ Γ' c t d s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * ubd n Bn * (n * Real.logb 2 Bn + 1) :=
  accel_poly hB hgen hw0 hP hh hsimple hH0 hBn (pat_gram hB) Γ hH

/-- **ACCEL-R at a good value, unconditionally.** From the transported standard basis at a `δ`-good `u`,
ACCEL-R with PSD-macro reductions reaches the simple system within
`n·log₂ B + n·ubd(n, B)·(n·log₂ B + 1)` macro-steps, whenever `max_a |ψ(e_a)| ≤ η·h_*·B`. -/
theorem accel_at_good' (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β)
    {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v))
    {H : ℝ} (hHpos : 0 < H) (hH : ∀ a, |ev ψ (simple a)| ≤ H) {Bn : ℕ}
    (hBn : H ≤ η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn) :
    ∃ (w0 : Mat n) (Γ' : St B (phiU sd u)) (c t d : ℕ) (s : Bool),
      Call (sysUG B (phiU sd u)) (fun r => ubd r Bn) Finset.univ
        ⟨fun a => L *ᵥ normPos ψ (simple a), TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU
          hroots hgenL hη hu (fun x hx => by have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith)
          hψ⟩ Γ' c t d s ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * ubd n Bn * (n * Real.logb 2 Bn + 1) :=
  accel_at_good hskew hup hconn hwild sd i0 hβ hgram hU hroots hgenL hη hu hδ hgood hψ hHpos hH hBn
    (pat_gram hskew)

end Accel

end QuiverMutation
