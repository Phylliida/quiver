import QuiverMutation.UserImpl.Cap.CapSetup

/-!
# The window and the frame bound (CAP-LEAN-BLUEPRINT M2, M3.2)

Fix a chamber frame `w` of the user's axis parameter `u` (`PosSys B0 φ_u = WPos B0 w`, from `axis_chamber`).
The frame vectors are `g_v = L⁻¹(ε₀ w e_v)`, `ε₀ = sgn η`.
* `gvec_pos`: `ψ(g_v) > 0`.
* `visited_coords` (M2, CAP Lemmas 1.2 and 2): every vector of every visited family is an `ℕ`-combination of
  the `g_v` (`reach_inv`: `L C_i ∈ ε₀·PosSys`).
* `frame_G_le` (M3.2, CAP Lemma 3): if the `w`-coordinates of every `L e_a` have `ℓ¹`-norm `≤ R`, then
  `|g_v|_∞ ≤ A^{n−1}·R·max 1 β₀` (`U g = Mᵀ V e_v` with `V` the section Euler matrix, and `U⁻¹ = companionInv`).
-/

namespace QuiverMutation.UserImpl

open Matrix Polynomial QuiverMutation.AdjDescent

variable {n : ℕ}

namespace CapSetup

variable {B : Mat n} {σ : Equiv.Perm (Fin n)} {ψ : Fin n → ℝ} (S : CapSetup B σ ψ)

/-- The sign `ε₀ = sgn η`. -/
noncomputable def ε0 : ℤ := if 0 < S.η then 1 else -1

/-- The frame vectors `g_v = L⁻¹(ε₀ w e_v)`. -/
noncomputable def gvec (w : Mat n) (v : Fin n) : Vec n := S.L⁻¹ *ᵥ (S.ε0 • (w *ᵥ simple v))

lemma ε0_mul_self : S.ε0 * S.ε0 = 1 := by unfold ε0; split_ifs <;> norm_num

lemma L_gvec (w : Mat n) (v : Fin n) : S.L *ᵥ S.gvec w v = S.ε0 • (w *ᵥ simple v) := by
  rw [gvec, mulVec_mulVec, mul_nonsing_inv _ S.hdetL, one_mulVec]

lemma eta_ε0 : 0 < S.η * S.ε0 := by
  unfold ε0; split_ifs with h
  · simpa using h
  · have h2 : S.η < 0 := lt_of_le_of_ne (not_lt.1 h) S.hη
    push_cast; linarith

lemma gvec_pos {w : Mat n} (hwpos : ∀ a, 0 < ev (phiU S.sd S.u) (w *ᵥ simple a)) (v : Fin n) :
    0 < ev ψ (S.gvec w v) := by
  rw [S.hψφ, S.L_gvec, ev_smul, ← mul_assoc]
  exact mul_pos S.eta_ε0 (hwpos v)

include S in
lemma hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
  intro a; rw [S.hψφ]
  exact mul_ne_zero S.hη
    (phiU_generic' S.hskew0 S.hup0 S.hconn0 S.hwild0 S.sd S.hu S.hugen _ (S.hL.2.1 a))

lemma gvec_sum (w : Mat n) (y : Vec n) :
    S.L⁻¹ *ᵥ (S.ε0 • (w *ᵥ y)) = ∑ v, y v • S.gvec w v := by
  rw [mulVec_eq_sum_simple w y, Finset.smul_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [gvec, smul_comm, mulVec_smul]

/-- **The window** (M2, CAP Lemmas 1.2 and 2): every vector of every visited family is an `ℕ`-combination of
the frame vectors `g_v`. -/
theorem visited_coords {w : Mat n} (hPos : PosSys S.B0 (phiU S.sd S.u) = WPos S.B0 w)
    {C : Fin n → Vec n} (hC : Visited (companionAt B σ) ψ C) (i : Fin n) :
    ∃ x : Vec n, (∀ v, 0 ≤ x v) ∧ C i = ∑ v, x v • S.gvec w v := by
  have hU : IsUnitri (companionAt B σ) := companion_isUnitri _
  have hreach : Relation.ReflTransGen (AStep (companionAt B σ) ψ)
      (fun a => normPos ψ (simple a)) C := (hC.reach hU).1
  obtain ⟨hgram, hroots, hgenL⟩ := S.hL
  have hmem : S.ε0 • (S.L *ᵥ C i) ∈ PosSys S.B0 (phiU S.sd S.u) := by
    unfold ε0
    split_ifs with hη
    · rw [one_smul]
      exact (reach_inv S.hskew0 S.hup0 S.hconn0 S.hwild0 S.sd ⟨0, S.npos⟩ hgram hU hroots hgenL hη
        S.hu S.hugen S.hψφ hreach).2.1 i
    · have hη' : 0 < -S.η := neg_pos.2 (lt_of_le_of_ne (not_lt.1 hη) S.hη)
      have hψ' : ∀ v : Vec n, ev (-ψ) v = (-S.η) * ev (phiU S.sd S.u) (S.L *ᵥ v) := by
        intro v; rw [ev_neg_fun, S.hψφ]; ring
      have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
        funext a
        unfold normPos
        rw [ev_neg_fun]
        rcases lt_or_gt_of_ne (S.hψe a) with h | h
        · rw [if_pos h, if_neg (by linarith), neg_neg]
        · rw [if_neg (by linarith), if_pos (by linarith)]
      have hreach' : Relation.ReflTransGen (AStep (companionAt B σ) (-ψ))
          (fun a => normPos (-ψ) (simple a)) (fun i => -C i) := by
        rw [← hΓ0]
        clear hC
        induction hreach with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (astep_neg hstep)
      have := (reach_inv S.hskew0 S.hup0 S.hconn0 S.hwild0 S.sd ⟨0, S.npos⟩ hgram hU hroots hgenL hη'
        S.hu S.hugen hψ' hreach').2.1 i
      rwa [mulVec_neg, ← neg_one_smul ℤ (S.L *ᵥ C i)] at this
  rw [hPos] at hmem
  obtain ⟨y, ⟨-, hy⟩, hyeq⟩ := hmem
  refine ⟨y, hy, ?_⟩
  have hLC : S.L *ᵥ C i = S.ε0 • (w *ᵥ y) := by
    rw [← hyeq, smul_smul, S.ε0_mul_self, one_smul]
  rw [← S.gvec_sum, ← hLC, mulVec_mulVec, nonsing_inv_mul _ S.hdetL, one_mulVec]

/-- The Gram identity behind `M⁻¹ = U⁻¹MᵀV`: `(U g_v)_a = ε₀ Σ_b x_b V_{bv}` for `L e_a = w x`. -/
lemma U_gvec_apply {k : Fin n → ℤ} {w : Mat n} (hw : SecFrame S.B0 k w) (v a : Fin n) {x : Vec n}
    (hx : S.L *ᵥ simple a = w *ᵥ x) :
    (companionAt B σ *ᵥ S.gvec w v) a = S.ε0 * ∑ b, x b * secE S.B0 k b v := by
  have h1 : (companionAt B σ *ᵥ S.gvec w v) a = simple a ⬝ᵥ (companionAt B σ *ᵥ S.gvec w v) := by
    rw [simple, single_dotProduct, one_mul]
  rw [h1, ← S.hgram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hx,
    S.L_gvec, mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_eq_sum_simple w x, sum_dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_dotProduct, smul_eq_mul, ← hw.2.2 b v]; rfl

/-- **The frame bound** (M3.2, CAP Lemma 3). -/
theorem frame_G_le {β : ℕ} (hβ : maxAbs B ≤ β) {β0 : ℕ} (hβ0 : ∀ i j, |S.B0 i j| ≤ β0)
    {k : Fin n → ℤ} {w : Mat n} (hw : SecFrame S.B0 k w) {R : ℝ}
    (hR : ∀ a x, S.L *ᵥ simple a = w *ᵥ x → (∑ v, |(x v : ℝ)|) ≤ R) (v i : Fin n) :
    (|S.gvec w v i| : ℝ) ≤ (1 + β) ^ (n - 1) * R * max 1 β0 := by
  set g := S.gvec w v
  set U := companionAt B σ
  have hR0 : 0 ≤ R := by
    obtain ⟨winv, -, hwinv, hwwinv⟩ := (hw.1.exists_inv (isCartanLike_cartan S.hskew0))
    set x := winv *ᵥ (S.L *ᵥ simple (⟨0, S.npos⟩ : Fin n))
    have hx : S.L *ᵥ simple (⟨0, S.npos⟩ : Fin n) = w *ᵥ x := by rw [mulVec_mulVec, hwwinv, one_mulVec]
    exact (Finset.sum_nonneg fun v _ => abs_nonneg ((x v : ℝ))).trans (hR _ x hx)
  have hUg : ∀ a, (|((U *ᵥ g) a : ℤ)| : ℝ) ≤ R * max 1 (β0 : ℝ) := by
    intro a
    obtain ⟨winv, -, hwinv, hwwinv⟩ := (hw.1.exists_inv (isCartanLike_cartan S.hskew0))
    set x := winv *ᵥ (S.L *ᵥ simple a)
    have hx : S.L *ᵥ simple a = w *ᵥ x := by rw [mulVec_mulVec, hwwinv, one_mulVec]
    rw [S.U_gvec_apply hw v a hx]
    have hε : |(S.ε0 : ℝ)| = 1 := by unfold ε0; split_ifs <;> norm_num
    push_cast
    rw [abs_mul, hε, one_mul]
    calc |∑ b, (x b : ℝ) * (secE S.B0 k b v : ℝ)| ≤ ∑ b, |(x b : ℝ)| * |(secE S.B0 k b v : ℝ)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => abs_mul _ _))
      _ ≤ ∑ b, |(x b : ℝ)| * (max 1 β0 : ℕ) := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have := secE_abs_le hβ0 k b v
          rw [← Int.cast_abs]; push_cast at this ⊢; exact_mod_cast this
      _ = (∑ b, |(x b : ℝ)|) * (max 1 β0 : ℕ) := by rw [Finset.sum_mul]
      _ ≤ R * max 1 (β0 : ℝ) := by
          rw [Nat.cast_max, Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (hR a x hx) (by positivity)
  -- `g = U⁻¹ (U g)`
  have hg : g = companionInv (relabel σ B) *ᵥ (U *ᵥ g) := by
    rw [mulVec_mulVec, show companionInv (relabel σ B) * U = 1 from companionInv_mul _, one_mulVec]
  have hgi : (g i : ℝ) = ∑ a, (companionInv (relabel σ B) i a : ℝ) * ((U *ᵥ g) a : ℝ) := by
    conv_lhs => rw [hg]
    simp only [mulVec, dotProduct]; push_cast; rfl
  rw [hgi]
  have hrow := companionInv_rowsum_le (relabel_le (σ := σ) hβ) i
  have hrowR : ∑ a, |(companionInv (relabel σ B) i a : ℝ)| ≤ (1 + β) ^ (n - 1) := by
    have : ((∑ a, |companionInv (relabel σ B) i a| : ℤ) : ℝ) ≤ (((1 + β) ^ (n - 1) : ℤ) : ℝ) := by
      exact_mod_cast hrow
    push_cast at this; exact this
  calc |∑ a, (companionInv (relabel σ B) i a : ℝ) * ((U *ᵥ g) a : ℝ)|
      ≤ ∑ a, |(companionInv (relabel σ B) i a : ℝ)| * |((U *ᵥ g) a : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => abs_mul _ _))
    _ ≤ ∑ a, |(companionInv (relabel σ B) i a : ℝ)| * (R * max 1 β0) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hUg a) (abs_nonneg _)
    _ = (∑ a, |(companionInv (relabel σ B) i a : ℝ)|) * (R * max 1 β0) := by rw [Finset.sum_mul]
    _ ≤ (1 + β) ^ (n - 1) * (R * max 1 β0) :=
        mul_le_mul_of_nonneg_right hrowR (mul_nonneg hR0 (by positivity))
    _ = (1 + β) ^ (n - 1) * R * max 1 β0 := by ring

end CapSetup

end QuiverMutation.UserImpl
