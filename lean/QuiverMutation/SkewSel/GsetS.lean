import QuiverMutation.SkewSel.CertStageS
import QuiverMutation.SkewSel.PerronS

/-!
# Lemma `gset` for species: sign coherence and caps of the Coxeter-power coordinates

`gset_coreS` is the species form of `CertStage.gset_core`. Let `P` be a unimodular basis whose coordinates of
`Φ^m e_k` (`Φ = coxUnitS B`) are real roots of a symmetrizable Gram quiver `B0`. Let `λ₊` and `λ₋` be left
eigenvectors of `Φ` for `ρ` and `ρ⁻¹`, and let `ψ = θ λ₊ + λ₋` be positive (`≥ h ≥ 0`) on the columns of `P`.
Then the coordinates are nonzero and sign-coherent, with the sign of `θ ρ^{2m} λ₊(e_k) + λ₋(e_k)`. Each has size
at most `|θ ρ^m λ₊(e_k) + ρ^{-m} λ₋(e_k)| / h`. The theorem supplies the sign and cap hypotheses of
`certStageCS_complete`.

* `ev_coxPowS`: a left eigenvector of `Φ` is one of every power `coxPowS B m`.
* `gset_coreS`: the lemma itself (no `Reachable`, no unitriangularity: the Gram diagonal is arbitrary).
* `signs_gsetS`: at a level where `θ ρ^{2m} λ₊ + λ₋` has the sign pattern `ε`, the `g`-signs of the coordinates
  are `g ε`. So `StOk` for `g ε` is the `StOk` hypothesis of `certStageCS_complete`.
-/

namespace QuiverMutation.SkewSel

open Matrix

variable {n : ℕ}

/-- **Left eigenvectors of `Φ` are eigenvectors of all integral powers.** -/
lemma ev_coxPowS {B : Mat n} {ρ : ℝ} (hρ : 0 < ρ) {l : Fin n → ℝ}
    (hl : ∀ v, ev l ((coxUnitS B).val *ᵥ v) = ρ * ev l v) (m : ℤ) (v : Vec n) :
    ev l (coxPowS B m *ᵥ v) = ρ ^ m * ev l v :=
  ev_unit_zpowS (coxUnitS B) hρ.ne' hl m v

/-- **Lemma `gset`, species form** (the proof is that of `CertStage.gset_core`). -/
theorem gset_coreS {B P B0 : Mat n} {d0 : Fin n → ℤ} (hdetP : IsUnit P.det) (hsym : SignCohSym.IsSymz d0 B0)
    {ρ : ℝ} (hρ : 0 < ρ) {lp lm : Fin n → ℝ}
    (hlp : ∀ v, ev lp ((coxUnitS B).val *ᵥ v) = ρ * ev lp v)
    (hlm : ∀ v, ev lm ((coxUnitS B).val *ᵥ v) = ρ⁻¹ * ev lm v)
    {θ h : ℝ} (h0 : 0 ≤ h) (hpos : ∀ a, h ≤ θ * ev lp (P *ᵥ simple a) + ev lm (P *ᵥ simple a))
    (hpos' : ∀ a, 0 < θ * ev lp (P *ᵥ simple a) + ev lm (P *ᵥ simple a))
    (m : ℤ) (k : Fin n) (hxr : IsRealRoot (cartan B0) (P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k))) :
    θ * ρ ^ (2 * m) * lp k + lm k ≠ 0 ∧
    (Nonneg (P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k)) ↔ 0 < θ * ρ ^ (2 * m) * lp k + lm k) ∧
    (Nonneg (P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k)) ∨ Nonpos (P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k))) ∧
    P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k) ≠ 0 ∧
    ∀ i, |((P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k)) i : ℝ)| * h ≤ |θ * ρ ^ m * lp k + ρ ^ (-m) * lm k| := by
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hdetP
  set x := P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k) with hxdef
  have hPx : P *ᵥ x = coxPowS B m *ᵥ simple k := by
    rw [hxdef, mulVec_mulVec, hPP, one_mulVec]
  set ψ : Vec n → ℝ := fun v => θ * ev lp v + ev lm v with hψdef
  have htm : 0 < ρ ^ m := zpow_pos hρ m
  have hρm : 0 < ρ ^ (-m) := zpow_pos hρ _
  have hinv : ρ ^ (-m) = (ρ ^ m)⁻¹ := zpow_neg ρ m
  have h2m : ρ ^ (2 * m) = ρ ^ m * ρ ^ m := by rw [← zpow_add₀ hρ.ne']; ring_nf
  have hψx' : ψ (P *ᵥ x) = θ * ρ ^ m * lp k + ρ ^ (-m) * lm k := by
    simp only [hψdef, hPx, ev_coxPowS hρ hlp, ev_coxPowS (inv_pos.2 hρ) hlm, ev_simple, _root_.inv_zpow']
    ring
  have hψx : ψ (P *ᵥ x) = ρ ^ (-m) * (θ * ρ ^ (2 * m) * lp k + lm k) := by
    rw [hψx', h2m, hinv]
    field_simp
  have hexp : ∀ z : Vec n, ψ (P *ᵥ z) = ∑ i, (z i : ℝ) * ψ (P *ᵥ simple i) := by
    intro z
    simp only [hψdef, Caps.ev_mulVec_expand _ P z, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨hsc, hnb⟩ := Skew.realRoot_nonneg_xorS hsym hxr
  have hne : x ≠ 0 := by
    intro h0; apply hnb; rw [h0]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := by by_contra hc; push Not at hc; exact hne (funext hc)
  have hsign : (Nonneg x → 0 < ψ (P *ᵥ x)) ∧ (Nonpos x → ψ (P *ᵥ x) < 0) := by
    constructor
    · intro hnn
      rw [hexp]
      have hterm : ∀ i ∈ Finset.univ, 0 ≤ ((x i : ℤ) : ℝ) * ψ (P *ᵥ simple i) := fun i _ =>
        mul_nonneg (by exact_mod_cast hnn i) (hpos' i).le
      have hpos'' : 0 < ((x i0 : ℤ) : ℝ) * ψ (P *ᵥ simple i0) :=
        mul_pos (by exact_mod_cast lt_of_le_of_ne (hnn i0) (Ne.symm hi0)) (hpos' i0)
      exact lt_of_lt_of_le hpos'' (Finset.single_le_sum hterm (Finset.mem_univ i0))
    · intro hnp
      rw [hexp]
      have hterm : ∀ i ∈ Finset.univ, ((x i : ℤ) : ℝ) * ψ (P *ᵥ simple i) ≤ 0 := fun i _ =>
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnp i) (hpos' i).le
      have hneg : ((x i0 : ℤ) : ℝ) * ψ (P *ᵥ simple i0) < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_le_of_ne (hnp i0) hi0) (hpos' i0)
      calc ∑ i, ((x i : ℤ) : ℝ) * ψ (P *ᵥ simple i)
          ≤ ((x i0 : ℤ) : ℝ) * ψ (P *ᵥ simple i0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have hs : ∑ i ∈ Finset.univ.erase i0, ((x i : ℤ) : ℝ) * ψ (P *ᵥ simple i) ≤ 0 :=
              Finset.sum_nonpos fun i hi => hterm i (Finset.mem_of_mem_erase hi)
            linarith
        _ < 0 := hneg
  have hkey : θ * ρ ^ (2 * m) * lp k + lm k ≠ 0 ∧ (Nonneg x ↔ 0 < θ * ρ ^ (2 * m) * lp k + lm k) := by
    obtain ⟨h1, h2⟩ := hsign
    rw [hψx] at h1 h2
    rcases hsc with hnn | hnp
    · have := h1 hnn
      have hp : 0 < θ * ρ ^ (2 * m) * lp k + lm k := pos_of_mul_pos_right this hρm.le
      exact ⟨hp.ne', iff_of_true hnn hp⟩
    · have := h2 hnp
      have hn : θ * ρ ^ (2 * m) * lp k + lm k < 0 := by
        by_contra hc; push Not at hc; nlinarith
      refine ⟨hn.ne, iff_of_false (fun hnn => hne (funext fun i => le_antisymm (hnp i) (hnn i)))
        (not_lt.2 hn.le)⟩
  refine ⟨hkey.1, hkey.2, hsc, hne, fun i => ?_⟩
  rw [← hψx', hexp]
  exact CertStage.coord_le_of_signed hsc h0 (fun j => hpos j) i

/-- **The `g`-signs of the coordinates are `g` times the signs of `θ ρ^{2m} λ₊ + λ₋`.** Under the hypotheses of
`gset_coreS` at every `k`, the sign vector used by `certStageCS_complete` for `g = ±1` is
`k ↦ g · sgn(θ ρ^{2m} λ₊(e_k) + λ₋(e_k))`. -/
theorem signs_gsetS {B P B0 : Mat n} {d0 : Fin n → ℤ} (hdetP : IsUnit P.det) (hsym : SignCohSym.IsSymz d0 B0)
    {ρ : ℝ} (hρ : 0 < ρ) {lp lm : Fin n → ℝ}
    (hlp : ∀ v, ev lp ((coxUnitS B).val *ᵥ v) = ρ * ev lp v)
    (hlm : ∀ v, ev lm ((coxUnitS B).val *ᵥ v) = ρ⁻¹ * ev lm v)
    {θ : ℝ} (hpos' : ∀ a, 0 < θ * ev lp (P *ᵥ simple a) + ev lm (P *ᵥ simple a))
    (m : ℤ) (hxr : ∀ k, IsRealRoot (cartan B0) (P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k)))
    {g : ℤ} (hg : g = 1 ∨ g = -1) :
    (fun k => if Nonneg (g • (P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k))) then (1 : ℤ) else -1) =
      fun k => g * if 0 < θ * ρ ^ (2 * m) * lp k + lm k then 1 else -1 := by
  funext k
  obtain ⟨hne0, hiff, hsc, hne, -⟩ := gset_coreS hdetP hsym hρ hlp hlm le_rfl (fun a => (hpos' a).le) hpos' m k
    (hxr k)
  set x := P⁻¹ *ᵥ (coxPowS B m *ᵥ simple k)
  rcases hg with rfl | rfl
  · simp only [one_smul, one_mul]
    exact if_congr hiff rfl rfl
  · have hneg : Nonneg ((-1 : ℤ) • x) ↔ ¬ Nonneg x := by
      constructor
      · intro h1 h2
        exact hne (funext fun i => le_antisymm (by have := h1 i; simp at this; omega) (h2 i))
      · intro h1 i
        have hxp : Nonpos x := hsc.resolve_left h1
        have := hxp i; simp; omega
    by_cases hp : 0 < θ * ρ ^ (2 * m) * lp k + lm k
    · rw [if_neg (by rw [hneg, hiff]; exact not_not.2 hp), if_pos hp]; norm_num
    · rw [if_pos (by rw [hneg, hiff]; exact hp), if_neg hp]; norm_num

end QuiverMutation.SkewSel
