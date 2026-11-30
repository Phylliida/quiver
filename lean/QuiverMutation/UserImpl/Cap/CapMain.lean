import QuiverMutation.UserImpl.Cap.CapRatio

/-!
# Assembly of the entry bound (CAP-LEAN-BLUEPRINT M9, CAP Theorem 2(b))

`entryBoundOK_of_le`: every `E ≥ capEL n β` satisfies `EntryBoundOK E n β`.

Proof: the setup bundle (M1); the user's chamber frame `w` (`axis_chamber`); every visited vector is
`C_i = Σ_v x_v g_v` with `x ≥ 0` (M2); `ψ(C_i) ≤ |ψ_{j₀}|` (`Visited.heightInv`) and `|ψ_{j₀}| ≤ capRbar·ψ(g_v)`
(M8.2) give `Σ x_v ≤ capRbar`; `|g_v|_∞ ≤ capG` (CAP Lemmas 3, 4); so `|C_ij| ≤ capRbar·capG = capEL`.
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

namespace CapSetup

variable {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : CapSetup B σ ψ)

lemma gvec_ne_zero {w : Mat n} (hw : IsW (cartan S.B0) w) (v : Fin n) : S.gvec w v ≠ 0 := by
  intro h0
  have h1 := S.L_gvec w v
  rw [h0, mulVec_zero] at h1
  have hroot : IsRealRoot (cartan S.B0) (w *ᵥ simple v) := hw.isRealRoot (IsRealRoot.simple v)
  apply realRoot_ne_zero S.hskew0 hroot
  have h2 := congrArg (S.ε0 • ·) h1
  simp only [smul_zero, smul_smul, S.ε0_mul_self, one_smul] at h2
  exact h2.symm

include S in
/-- **The entry bound on visited families** (CAP Theorem 2(b)). -/
theorem visited_entries_le {β : ℕ} (hβ : maxAbs B ≤ β) {C : Fin n → Vec n}
    (hC : Visited (companionAt B σ) ψ C) (i j : Fin n) : (|C i j| : ℝ) ≤ capEL n β := by
  obtain ⟨k, w, hk, hcut, hw, hwpos, hPos, -⟩ :=
    axis_chamber S.hskew0 S.hup0 S.hconn0 S.hwild0 S.sd S.hu S.hugen
  obtain ⟨x, hx0, hCx⟩ := S.visited_coords hPos hC i
  have hgle := S.gvec_le hβ hk hcut hw
  have hgpos := S.gvec_pos hwpos
  -- `capG ≥ 1`: `g_v` is a nonzero integer vector
  have hG1 : 1 ≤ capG n β := by
    obtain ⟨i0, hi0⟩ : ∃ i0, S.gvec w ⟨0, S.npos⟩ i0 ≠ 0 := by
      by_contra h; push_neg at h
      exact S.gvec_ne_zero hw.1 ⟨0, S.npos⟩ (funext h)
    have h1 : (1 : ℝ) ≤ |(S.gvec w ⟨0, S.npos⟩ i0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi0
    exact h1.trans (hgle _ i0)
  have hR : ∀ v j', |ψ j'| ≤ capRbar n β * ev ψ (S.gvec w v) := fun v j' =>
    S.ratio_le hβ hG1 (hgle v) (hgpos v) j'
  -- `Σ x_v ≤ capRbar`
  obtain ⟨-, j0, hj0⟩ := hC.heightInv i
  have hψ0 : 0 < |ψ j0| := abs_pos.2 (by have := S.hψe j0; rwa [ev_simple] at this)
  have hev : ev ψ (C i) = ∑ v, (x v : ℝ) * ev ψ (S.gvec w v) := by rw [hCx, ev_sum_smul]
  have hx0' : ∀ v, (0 : ℝ) ≤ x v := fun v => by exact_mod_cast hx0 v
  have hsumx : (∑ v, (x v : ℝ)) ≤ capRbar n β := by
    have h1 : (∑ v, (x v : ℝ)) * |ψ j0| ≤ capRbar n β * |ψ j0| := by
      calc (∑ v, (x v : ℝ)) * |ψ j0| = ∑ v, (x v : ℝ) * |ψ j0| := Finset.sum_mul _ _ _
        _ ≤ ∑ v, (x v : ℝ) * (capRbar n β * ev ψ (S.gvec w v)) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hR v j0) (hx0' v)
        _ = capRbar n β * ev ψ (C i) := by
            rw [hev, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
        _ ≤ capRbar n β * |ψ j0| := by
            have hRb : 0 ≤ capRbar n β := by
              have := hR ⟨0, S.npos⟩ j0
              by_contra hc; push_neg at hc
              have : capRbar n β * ev ψ (S.gvec w ⟨0, S.npos⟩) < 0 :=
                mul_neg_of_neg_of_pos hc (hgpos _)
              linarith [abs_nonneg (ψ j0)]
            exact mul_le_mul_of_nonneg_left hj0 hRb
    exact le_of_mul_le_mul_right h1 hψ0
  -- the entries
  have hCij : (C i j : ℝ) = ∑ v, (x v : ℝ) * (S.gvec w v j : ℝ) := by
    rw [hCx]; simp [Finset.sum_apply]
  have hG0 : 0 ≤ capG n β := by linarith
  calc (|C i j| : ℝ) = |∑ v, (x v : ℝ) * (S.gvec w v j : ℝ)| := by rw [hCij]
    _ ≤ ∑ v, (x v : ℝ) * |(S.gvec w v j : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
        rw [abs_mul, abs_of_nonneg (hx0' v)]
    _ ≤ ∑ v, (x v : ℝ) * capG n β :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hgle v j) (hx0' v)
    _ = (∑ v, (x v : ℝ)) * capG n β := (Finset.sum_mul _ _ _).symm
    _ ≤ capRbar n β * capG n β := mul_le_mul_of_nonneg_right hsumx hG0
    _ = capEL n β := rfl

end CapSetup

/-- **M9**: every `E ≥ capEL n β` satisfies `EntryBoundOK E n β`. -/
theorem entryBoundOK_of_le {β E : ℕ} (hE : capEL n β ≤ E) : EntryBoundOK E n β := by
  intro B σ hin ψ hψ C hC i j
  obtain ⟨S⟩ := capSetup_exists hin hψ
  have h := S.visited_entries_le hin.2.1 hC i j
  have : (|C i j| : ℝ) ≤ (E : ℝ) := h.trans hE
  exact_mod_cast this

end QuiverMutation.UserImpl
