import QuiverMutation.UserImpl.Cap.CapAux

/-!
# Frame coordinates and the frame vectors (CAP Lemma 4 and Lemma 3, assembled from M3.2, M4–M7)

* `frame_coords_le` (CAP Lemma 4, `R_fr ≤ R₁`): in the chamber frame `w` of the user's parameter `u`, the
  coordinates of every `L e_a` have `ℓ¹`-norm at most `capRfr n β`. Route: the auxiliary good parameter `u'`
  (M5), `gstar_sec` there (M4), the coordinate bound `capHt` (M6), and at most `n` section moves (M7).
* `gvec_le` (CAP Lemma 3): `|g_v|_∞ ≤ capG n β` (M3.2 with `R = capRfr`, `β₀ = capB0`).
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

lemma capHt_nonneg (n β : ℕ) : 0 ≤ capHt n β := by
  unfold capHt
  have := capTheta_nonneg n β
  have := capDelta_pos n β
  apply div_nonneg
  · exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · exact mul_nonneg (le_min this.le (by norm_num)) (Real.sqrt_nonneg _)

namespace CapSetup

variable {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : CapSetup B σ ψ) {β : ℕ}

/-- **Frame coordinates** (CAP Lemma 4): `ht_Π(±L e_a) ≤ capRfr`. -/
theorem frame_coords_le (hβ : maxAbs B ≤ β) {k : Fin n → ℤ} {w : Mat n} (hk : IsSection S.B0 k)
    (hcut : ∀ x : ℤ × Fin n, tu S.sd x < S.u ↔ x.1 ≤ k x.2) (hw : SecFrame S.B0 k w) :
    ∀ a x, S.L *ᵥ simple a = w *ᵥ x → (∑ v, |(x v : ℝ)|) ≤ capRfr n β := by
  obtain ⟨u', hu', hhi, hlo, hgood⟩ := S.exists_good_aux hβ
  obtain ⟨k', w', hk', hcut', hw'f, hw'W, -, hht⟩ :=
    gstar_sec S.hskew0 S.hup0 S.hconn0 S.hwild0 S.sd (S.weights hβ) hu' (capDelta_pos n β) hgood
  have hHt := S.coord_aux_le hβ hu' hlo hhi le_rfl hw'W hht
  have hd := sections_close S.hskew0 S.hup0 S.sd hhi hlo hcut hcut'
  have h := coords_after_moves S.hskew0 S.hup0 (S.weights hβ) S.L hk hw n (capHt n β)
    (capHt_nonneg n β) k' w' hk' hw'f hd hHt
  intro a x hx
  exact h a x hx

/-- **The frame vectors** (CAP Lemma 3): `|g_v|_∞ ≤ capG`. -/
theorem gvec_le (hβ : maxAbs B ≤ β) {k : Fin n → ℤ} {w : Mat n} (hk : IsSection S.B0 k)
    (hcut : ∀ x : ℤ × Fin n, tu S.sd x < S.u ↔ x.1 ≤ k x.2) (hw : SecFrame S.B0 k w) (v i : Fin n) :
    (|S.gvec w v i| : ℝ) ≤ capG n β := by
  have h := S.frame_G_le hβ (S.weights hβ) hw (S.frame_coords_le hβ hk hcut hw) v i
  rw [max_eq_right (one_le_capB0 S.npos)] at h
  exact h

end CapSetup

end QuiverMutation.UserImpl
