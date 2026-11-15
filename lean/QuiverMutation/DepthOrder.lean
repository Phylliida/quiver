import QuiverMutation.DepthDescent
import QuiverMutation.DescentSeed

/-!
# Theorem `depth` in the order frame

Greedy steps are preserved by the transport map of a seed order (heights scale by `η > 0`,
pairings are preserved), so the greedy descent at a seed order, with `φ = φ_{u(s)}` generic, takes
at most `Σ_a dp_P(w_a) - n` steps, where `w_a = L(±e_a)` are the `c`-vectors made `φ`-positive and
depth is measured in the chamber `P` of `φ` (writeup Theorem `depth`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace Depth

/-- Greedy steps are preserved by isometric transport. -/
lemma gstep_transport {S S0 L : Mat n} (hL : Lᵀ * S0 * L = S) {φ0 ψ : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hψ : ∀ v, ev ψ v = c * ev φ0 (L *ᵥ v)) {Γ Γ' : Fin n → Vec n}
    (h : GStep S ψ Γ Γ') : GStep S0 φ0 (fun i => L *ᵥ Γ i) (fun i => L *ᵥ Γ' i) := by
  have hbil : ∀ x y, bil S x y = bil S0 (L *ᵥ x) (L *ᵥ y) := by
    intro x y; rw [bil_mulVec_mulVec, hL]
  have hnorm : ∀ v, L *ᵥ normPos ψ v = normPos φ0 (L *ᵥ v) := by
    intro v; unfold normPos
    have : ev ψ v < 0 ↔ ev φ0 (L *ᵥ v) < 0 := by
      rw [hψ]; constructor
      · intro h'; by_contra h''; push Not at h''; nlinarith
      · intro h'; nlinarith
    by_cases h1 : ev φ0 (L *ᵥ v) < 0
    · rw [if_pos (this.2 h1), if_pos h1, mulVec_neg]
    · rw [if_neg (fun h2 => h1 (this.1 h2)), if_neg h1]
  have hdecr : ∀ i j, decr S ψ Γ i j = c * decr S0 φ0 (fun l => L *ᵥ Γ l) i j := by
    intro i j
    unfold decr
    rw [hψ, hψ, hbil]
    have : |c * ev φ0 (L *ᵥ Γ i) - (bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) : ℝ) * (c * ev φ0 (L *ᵥ Γ j))| =
        c * |ev φ0 (L *ᵥ Γ i) - (bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j)| := by
      rw [show c * |ev φ0 (L *ᵥ Γ i) - (bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j)| =
          |c * (ev φ0 (L *ᵥ Γ i) - (bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j))| by
        rw [abs_mul, abs_of_pos hc]]
      congr 1; ring
    rw [this]; ring
  have hadm : ∀ i j, Adm S ψ Γ i j ↔ Adm S0 φ0 (fun l => L *ᵥ Γ l) i j := by
    intro i j
    unfold Adm
    rw [hbil, hdecr]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, pos_of_mul_pos_right h3 hc.le⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, mul_pos hc h3⟩
  obtain ⟨i, j, hij, hmax⟩ := h
  have e : (fun l => L *ᵥ Function.update Γ i (normPos ψ (Γ i - bil S (Γ i) (Γ j) • Γ j)) l) =
      Function.update (fun l => L *ᵥ Γ l) i
        (normPos φ0 ((L *ᵥ Γ i) - bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) • (L *ᵥ Γ j))) := by
    ext1 l
    by_cases hl : l = i
    · subst hl; simp only [Function.update_self, hnorm, mulVec_sub, mulVec_smul, hbil]
    · simp only [Function.update_of_ne hl]
  rw [e]
  refine GStep.step _ i j ((hadm i j).1 hij) (fun i' j' h' => ?_)
  have := hmax i' j' ((hadm i' j').2 h')
  rw [hdecr, hdecr] at this
  exact le_of_mul_le_mul_left this hc

end Depth

namespace DerivedModel

variable {B : Mat n} (D : DerivedModel B)

/-- **Theorem `depth`** (order frame): the greedy descent at a seed order with transport map `L`,
for `ψ = η φ_u ∘ L` with `u` generic, takes at most `Σ_a dp_P(L(±e_a)) - n` steps. -/
theorem depth_order [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, D.uT sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    ∃ w0 N0 : Mat n, IsW (cartan B) w0 ∧ N0 * w0 = 1 ∧ PosSys B (phiU sd u) = WPos B w0 ∧
      ∀ (N : ℕ) (chain : ℕ → (Fin n → Vec n)), chain 0 = (fun a => normPos ψ (simple a)) →
        (∀ k < N, Depth.GStep (U + Uᵀ) ψ (chain k) (chain (k + 1))) →
        N + n ≤ Depth.Dsum B N0 (fun a => L *ᵥ normPos ψ (simple a)) := by
  have hS := isCartanLike_cartan hskew
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hφgen := D.phiU_generic hskew hup hconn hwild sd hu i0 hugen
  obtain ⟨-, -, -, w0, -, hw0, hP, -⟩ := D.slicechamber hskew hup hconn hwild sd hu i0 hugen
  obtain ⟨N0, hN0, hNw, hwN⟩ := hw0.exists_inv hS
  have hinv0 := D.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  refine ⟨w0, N0, hw0, hNw, hP, fun N chain h0 hchain => ?_⟩
  have := Depth.depth_bound hskew hφgen hw0 hN0 hNw hwN hP hinv0 N (fun k i => L *ᵥ chain k i)
    (by simp only [h0]) (fun k hk => Depth.gstep_transport hiso hη hψ (hchain k hk))
  exact this

end DerivedModel

end QuiverMutation
