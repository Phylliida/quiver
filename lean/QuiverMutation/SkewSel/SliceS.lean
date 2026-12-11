import QuiverMutation.SkewSel.ArrowIneqS
import QuiverMutation.SkewSel.AxisChamberS

/-!
# Axis chambers are slice chambers (species `GenSection`, Theorem 2)

`IsSymz d B`, `B` upper labelled, connected and wild, spectral data `sd`, `φ_u = phiUS d sd u`.

* `SecFrameS.gamma_eq`: `w e_a = x_a − Σ_b pos(−q_ba) x_b`, and `SecFrameS.gamma_eq'`:
  `w e_a = −Φx_a + Σ_b pos(q_ba) Φx_b` (`q = secQ B k`).
* `SecFrameS.ends`, `SecFrameS.phi_pos`: if `u(x_a) < u < u(Φx_a)` for all `a`, then `φ_u(w e_a) > 0`.
* `posSys_eq_wPos_of_posS`: a functional positive on the `w e_a` has positive system `wΔ⁺`.
* `exists_section_of_uS`: `{x : u(x) < u}` is `S'_k` for a section `k`.
* `axis_chamber_secS` (Theorem 2): for generic `u > 0` the positive system of `φ_u` is `wΔ⁺` for a frame `w` of the
  section `{x : u(x) < u}`.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### The reflected quiver -/

lemma secQ_symz (h : IsSymz d B) (k : Fin n → ℤ) : IsSymz d (secQ B k) := by
  refine ⟨h.pos, fun a b => ?_⟩
  unfold secQ
  by_cases hab : k a = k b
  · rw [if_pos hab, if_pos hab.symm, h.2 a b]
  · rw [if_neg hab, if_neg (Ne.symm hab), mul_neg, mul_neg, h.2 a b, neg_neg]

lemma mul_pos_eq {c : ℤ} (hc : 0 < c) (x : ℤ) : c * pos x = pos (c * x) := by
  unfold pos
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_left (mul_nonneg hc.le hx)]
  · rw [max_eq_right hx, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le hx), mul_zero]

/-- `d_a pos(q_ac) = d_c pos(−q_ca)`. -/
lemma secQ_pos_symz (h : IsSymz d B) (k : Fin n → ℤ) (a c : Fin n) :
    d a * pos (secQ B k a c) = d c * pos (-secQ B k c a) := by
  rw [mul_pos_eq (h.pos a), mul_pos_eq (h.pos c), (secQ_symz h k).2 a c, mul_neg]

/-- An arrow `a → b` of `Q_k` is an arrow `x_b → x_a` of `T`. -/
lemma secQ_arrowS (h : IsSymz d B) {k : Fin n → ℤ} (hk : IsSection B k) {a b : Fin n}
    (hq : 0 < secQ B k a b) : TArrow B (k b, b) (k a, a) := by
  unfold secQ at hq
  split_ifs at hq with hab
  · rw [← hab]; exact TArrow.down (k a) hq
  · have hba : 0 < B b a := (pos_iff_neg_symz h b a).2 (by omega)
    have h1 := hk b a hba
    have := TArrow.up (B := B) (k b) hba
    rwa [show k b - 1 = k a by omega] at this

/-! ### Nondegeneracy and the frame in terms of the section -/

lemma det_ne_zero_of_isW {w : Mat n} (hw : IsW (cartan B) w) : w.det ≠ 0 := by
  obtain ⟨N, -, hNw, -⟩ := SkewUG.AccS.isW_inv hw
  intro h0
  have := congrArg det hNw
  rw [det_mul, h0, mul_zero, det_one] at this
  exact zero_ne_one this

lemma eq_zero_of_bilS_frame_left (h : IsSymz d B) {w : Mat n} (hw : IsW (cartan B) w) {z : Vec n}
    (hz : ∀ c, bil (companionS d B) z (w *ᵥ simple c) = 0) : z = 0 := by
  apply Matrix.eq_zero_of_vecMul_eq_zero (M := companionS d B * w)
  · rw [det_mul]; exact mul_ne_zero (det_companionS_ne_zero h) (det_ne_zero_of_isW hw)
  · ext c
    have := hz c
    simp only [bil, mulVec_mulVec, dotProduct_mulVec] at this
    rw [Pi.zero_apply, ← this]
    simp [dotProduct, simple, Pi.single_apply]

lemma eq_zero_of_bilS_frame_right (h : IsSymz d B) {w : Mat n} (hw : IsW (cartan B) w) {z : Vec n}
    (hz : ∀ c, bil (companionS d B) (w *ᵥ simple c) z = 0) : z = 0 := by
  apply Matrix.eq_zero_of_mulVec_eq_zero (M := wᵀ * companionS d B)
  · rw [det_mul, det_transpose]; exact mul_ne_zero (det_ne_zero_of_isW hw) (det_companionS_ne_zero h)
  · ext c
    have := hz c
    simp only [bil] at this
    rw [Pi.zero_apply, ← this, ← mulVec_mulVec]
    simp [mulVec, dotProduct, simple, Pi.single_apply, transpose_apply]

lemma bilS_coxeter_right (h : IsSymz d B) (hup : UpperLabelled B) (x y : Vec n) :
    bil (companionS d B) y (coxeter B *ᵥ x) = -bil (companionS d B) x y := by
  simp only [bil]
  rw [mulVec_mulVec, companionS_mul_coxeter h hup, neg_mulVec, dotProduct_neg,
    dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- **Lemma 3.2(c), first form** (species): `w e_a = x_a − Σ_b pos(−q_ba) x_b`. -/
theorem SecFrameS.gamma_eq (h : IsSymz d B) {k : Fin n → ℤ} {w : Mat n} (hw : SecFrameS d B k w)
    (a : Fin n) : w *ᵥ simple a = tclassS B (k a) a - ∑ b, pos (-secQ B k b a) • tclassS B (k b) b := by
  obtain ⟨hW, hdual, hgram⟩ := hw
  have := eq_zero_of_bilS_frame_left h hW (z := tclassS B (k a) a - ∑ b, pos (-secQ B k b a) •
    tclassS B (k b) b - w *ᵥ simple a) fun c => by
      rw [bil_sub_l, bil_sub_l, bil_sum_l, hgram, hdual]
      simp only [bil_smul_l, hdual, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [secES]
      by_cases hac : a = c
      · subst hac
        have : secQ B k a a = 0 := by unfold secQ; simp [diag_zero_symz h]
        simp [this, pos]
      · rw [if_neg hac, if_neg hac, secQ_pos_symz h k a c]; ring
  exact (sub_eq_zero.1 this).symm

/-- **Lemma 3.2(c), second form** (species): `w e_a = −Φx_a + Σ_b pos(q_ba) Φx_b`. -/
theorem SecFrameS.gamma_eq' (h : IsSymz d B) (hup : UpperLabelled B) {k : Fin n → ℤ} {w : Mat n}
    (hw : SecFrameS d B k w) (a : Fin n) :
    w *ᵥ simple a = -(coxeter B *ᵥ tclassS B (k a) a) +
      ∑ b, pos (secQ B k b a) • (coxeter B *ᵥ tclassS B (k b) b) := by
  obtain ⟨hW, hdual, hgram⟩ := hw
  have hs : ∀ (f : Fin n → Vec n) (y : Vec n), bil (companionS d B) y (∑ b, f b) =
      ∑ b, bil (companionS d B) y (f b) := fun f y => by simp [bil, mulVec_sum, dotProduct_sum]
  have := eq_zero_of_bilS_frame_right h hW (z := -(coxeter B *ᵥ tclassS B (k a) a) +
      ∑ b, pos (secQ B k b a) • (coxeter B *ᵥ tclassS B (k b) b) - w *ᵥ simple a) fun c => by
    rw [bil_sub_r, bil_add_r, bil_neg_r, hs, hgram, bilS_coxeter_right h hup, hdual]
    simp only [bil_smul_r, bilS_coxeter_right h hup, hdual, mul_neg, mul_ite, mul_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, secES]
    by_cases hac : a = c
    · subst hac
      have : secQ B k a a = 0 := by unfold secQ; simp [diag_zero_symz h]
      simp [this, pos]
    · rw [if_neg hac, if_neg (Ne.symm hac)]; ring
  exact (sub_eq_zero.1 this).symm

/-! ### Theorem 2 -/

/-- A vertex of a connected wild quiver has a neighbour: an isolated vertex `a` has `(Φ y)_a = −y_a`. -/
lemma exists_nbrS (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (a : Fin n) :
    ∃ c, B a c ≠ 0 := by
  by_contra hc; push Not at hc
  have hc' : ∀ c, B c a = 0 := fun c => (zero_iff_symz h a c).1 (hc c)
  have hU : toReal (companionS d B) * toReal (coxeter B) = -(toReal (companionS d B))ᵀ := by
    rw [← toReal_mul, companionS_mul_coxeter h hup, toReal_neg, toReal_transpose]
  have := congrArg (fun M => (M *ᵥ sd.yp) a) hU
  simp only [← mulVec_mulVec, sd.yp_eig, neg_mulVec, Pi.neg_apply] at this
  have hrow : ∀ v : Fin n → ℝ, (toReal (companionS d B) *ᵥ v) a = d a * v a := fun v => by
    simp only [mulVec, dotProduct, toReal, map_apply, companionS, hc, mul_zero, neg_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hcol : ∀ v : Fin n → ℝ, ((toReal (companionS d B))ᵀ *ᵥ v) a = d a * v a := fun v => by
    simp only [mulVec, dotProduct, transpose_apply, toReal, map_apply, companionS, hc', mul_zero, neg_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hrow, hcol, Pi.smul_apply, smul_eq_mul] at this
  have hd : (0 : ℝ) < d a := by exact_mod_cast h.pos a
  have hy := sd.yp_pos a
  have hρ := sd.one_lt
  nlinarith [mul_pos hd hy]

section Thm2

variable (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B) (sd : SpectralData B)
include h hup hconn

/-- **Theorem 2, the walls** (species). -/
theorem SecFrameS.ends {k : Fin n → ℤ} (hk : IsSection B k) {w : Mat n} (hw : SecFrameS d B k w)
    (a : Fin n) :
    0 ≤ ev (phiUS d sd (tuS d sd (k a, a))) (w *ᵥ simple a) ∧
      0 ≤ ev (phiUS d sd (tuS d sd (k a + 1, a))) (w *ᵥ simple a) ∧
      (0 < ev (phiUS d sd (tuS d sd (k a, a))) (w *ᵥ simple a) ∨
        0 < ev (phiUS d sd (tuS d sd (k a + 1, a))) (w *ᵥ simple a)) := by
  have hρ1 := sd.one_lt
  set A := tuS d sd (k a, a)
  set C := tuS d sd (k a + 1, a)
  have hA : ev (phiUS d sd A) (w *ᵥ simple a) = ∑ b, -(pos (-secQ B k b a) : ℝ) *
      (ev (qFS d sd) (tclassS B (k b) b) * (A - tuS d sd (k b, b))) := by
    rw [hw.gamma_eq h a, sub_eq_add_neg, ev_add, ev_neg, ev_sum_smul, ev_phiUS_tclassS h hup]
    simp only [ev_phiUS_tclassS h hup, A, sub_self, mul_zero, zero_add, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hC : ev (phiUS d sd C) (w *ᵥ simple a) = ∑ b, (pos (secQ B k b a) : ℝ) *
      (ev (qFS d sd) (tclassS B (k b + 1) b) * (C - tuS d sd (k b + 1, b))) := by
    rw [hw.gamma_eq' h hup a, ev_add, ev_neg, ev_sum_smul, ← tclassS_succ h hup, ev_phiUS_tclassS h hup]
    simp only [← tclassS_succ h hup, ev_phiUS_tclassS h hup, C, sub_self, mul_zero, neg_zero, zero_add]
  have tA : ∀ b, 0 ≤ -(pos (-secQ B k b a) : ℝ) *
      (ev (qFS d sd) (tclassS B (k b) b) * (A - tuS d sd (k b, b))) ∧
      (0 < secQ B k a b → 0 < -(pos (-secQ B k b a) : ℝ) *
        (ev (qFS d sd) (tclassS B (k b) b) * (A - tuS d sd (k b, b)))) := by
    intro b
    have hq := qFS_tclassS_pos h hup sd (k b) b
    by_cases hs : 0 < secQ B k a b
    · have hba : secQ B k b a < 0 := (pos_iff_neg_symz (secQ_symz h k) a b).1 hs
      have hlt := tu_arrowS h hup hconn sd (secQ_arrowS h hk hs)
      have hpos : (pos (-secQ B k b a) : ℝ) = -secQ B k b a := by
        unfold pos; rw [max_eq_left (by omega)]; push_cast; ring
      have hs' : (0 : ℝ) < -secQ B k b a := by exact_mod_cast (by omega : (0 : ℤ) < -secQ B k b a)
      rw [hpos]
      have : 0 < (-secQ B k b a : ℝ) * (ev (qFS d sd) (tclassS B (k b) b) * (tuS d sd (k b, b) - A)) :=
        mul_pos hs' (mul_pos hq (by simp only [A]; linarith))
      constructor <;> [nlinarith; (intro; nlinarith)]
    · have hba : ¬ secQ B k b a < 0 := fun h' => hs ((pos_iff_neg_symz (secQ_symz h k) a b).2 h')
      have hpos : (pos (-secQ B k b a) : ℝ) = 0 := by
        unfold pos; rw [max_eq_right (by omega)]; simp
      rw [hpos]; simp [hs]
  have tC : ∀ b, 0 ≤ (pos (secQ B k b a) : ℝ) *
      (ev (qFS d sd) (tclassS B (k b + 1) b) * (C - tuS d sd (k b + 1, b))) ∧
      (0 < secQ B k b a → 0 < (pos (secQ B k b a) : ℝ) *
        (ev (qFS d sd) (tclassS B (k b + 1) b) * (C - tuS d sd (k b + 1, b)))) := by
    intro b
    have hq := qFS_tclassS_pos h hup sd (k b + 1) b
    by_cases hs : 0 < secQ B k b a
    · have hlt := tu_arrowS h hup hconn sd (secQ_arrowS h hk hs)
      have hpos : (pos (secQ B k b a) : ℝ) = secQ B k b a := by
        unfold pos; rw [max_eq_left hs.le]
      have hs' : (0 : ℝ) < secQ B k b a := by exact_mod_cast hs
      have hlt' : tuS d sd (k b + 1, b) < C := by
        have e1 := tuS_eq h hup sd (k b + 1, b)
        have e2 := tuS_eq h hup sd (k b, b)
        have e3 := tuS_eq h hup sd (k a + 1, a)
        have e4 := tuS_eq h hup sd (k a, a)
        have hρ0 : sd.ρ ≠ 0 := by linarith
        have hz : ∀ m : ℤ, sd.ρ ^ (2 * (m + 1)) = sd.ρ ^ 2 * sd.ρ ^ (2 * m) := fun m => by
          rw [show 2 * (m + 1) = 2 + 2 * m by ring, zpow_add₀ hρ0]; norm_cast
        simp only at e1 e2 e3 e4
        simp only [C]
        rw [e1, e3, hz, hz]
        rw [e2, e4] at hlt
        have : 0 < sd.ρ ^ 2 := by positivity
        nlinarith
      rw [hpos]
      have : 0 < (secQ B k b a : ℝ) * (ev (qFS d sd) (tclassS B (k b + 1) b) *
          (C - tuS d sd (k b + 1, b))) := mul_pos hs' (mul_pos hq (by linarith))
      exact ⟨this.le, fun _ => this⟩
    · have hpos : (pos (secQ B k b a) : ℝ) = 0 := by
        unfold pos; rw [max_eq_right (not_lt.1 hs)]; simp
      rw [hpos]; simp [hs]
  rw [hA, hC]
  refine ⟨Finset.sum_nonneg fun b _ => (tA b).1, Finset.sum_nonneg fun b _ => (tC b).1, ?_⟩
  obtain ⟨c, hc⟩ := exists_nbrS h hup sd a
  have hsc : secQ B k a c ≠ 0 := by unfold secQ; split_ifs <;> omega
  rcases lt_or_gt_of_ne hsc with h' | h'
  · right
    have h'' : 0 < secQ B k c a := (pos_iff_neg_symz (secQ_symz h k) c a).2 h'
    exact Finset.sum_pos' (fun b _ => (tC b).1) ⟨c, Finset.mem_univ _, (tC c).2 h''⟩
  · left
    exact Finset.sum_pos' (fun b _ => (tA b).1) ⟨c, Finset.mem_univ _, (tA c).2 h'⟩

/-- **Theorem 2** (species): if `u(x_a) < u < u(Φx_a)` for all `a`, then `φ_u` is positive on the frame. -/
theorem SecFrameS.phi_pos {k : Fin n → ℤ} (hk : IsSection B k) {w : Mat n} (hw : SecFrameS d B k w)
    {u : ℝ} (hlo : ∀ a, tuS d sd (k a, a) < u) (hhi : ∀ a, u < tuS d sd (k a + 1, a)) (a : Fin n) :
    0 < ev (phiUS d sd u) (w *ᵥ simple a) := by
  obtain ⟨h0, h1, h01⟩ := hw.ends h hup hconn sd hk a
  set A := tuS d sd (k a, a)
  set C := tuS d sd (k a + 1, a)
  have hA := hlo a
  have hC := hhi a
  set v := w *ᵥ simple a
  simp only [ev_phiUS] at h0 h1 h01 ⊢
  have key : (u * ev (qFS d sd) v - ev (pFS d sd) v) * (C - A) =
      (C - u) * (A * ev (qFS d sd) v - ev (pFS d sd) v) +
        (u - A) * (C * ev (qFS d sd) v - ev (pFS d sd) v) := by ring
  have hCA : 0 < C - A := by linarith
  have : 0 < (C - u) * (A * ev (qFS d sd) v - ev (pFS d sd) v) +
      (u - A) * (C * ev (qFS d sd) v - ev (pFS d sd) v) := by
    rcases h01 with h' | h'
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h') (mul_nonneg (by linarith) h1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h0) (mul_pos (by linarith) h')
  rw [← key] at this
  exact pos_of_mul_pos_left this hCA.le

end Thm2

/-- A functional positive on the simple roots `w e_a` of `wΔ⁺` has positive system `wΔ⁺` (species). -/
theorem posSys_eq_wPos_of_posS (h : IsSymz d B) {w : Mat n} (hw : IsW (cartan B) w)
    {φ : Fin n → ℝ} (hpos : ∀ a, 0 < ev φ (w *ᵥ simple a)) :
    PosSys B φ = WPos B w ∧ Generic B φ := by
  obtain ⟨N, hN, hNw, hwN⟩ := SkewUG.AccS.isW_inv hw
  have hev : ∀ u : Vec n, ev φ (w *ᵥ u) = ∑ i, (u i : ℝ) * ev φ (w *ᵥ simple i) := fun u => by
    rw [mulVec_eq_sum_simple w u, ev_sum_smul]
  have hback : ∀ v : Vec n, w *ᵥ (N *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, hwN, one_mulVec]
  have hxor : ∀ v, IsRealRoot (cartan B) v → (Nonneg v ∨ Nonpos v) ∧ ¬ (Nonneg v ∧ Nonpos v) :=
    fun v hv => ⟨realRootS_sign h hv, fun ⟨h1, h2⟩ =>
      Skew.realRoot_ne_zero h hv (funext fun i => le_antisymm (h2 i) (h1 i))⟩
  have hsign : ∀ v, IsRealRoot (cartan B) v →
      (Nonneg (N *ᵥ v) ∧ 0 < ev φ v) ∨ (Nonpos (N *ᵥ v) ∧ ev φ v < 0) := by
    intro v hv
    have hr := hN.isRealRoot hv
    have hne : N *ᵥ v ≠ 0 := Skew.realRoot_ne_zero h hr
    obtain ⟨i1, hi1⟩ : ∃ i, (N *ᵥ v) i ≠ 0 := by
      by_contra h'; push Not at h'; exact hne (funext h')
    rcases (hxor _ hr).1 with hn | hn
    · left; refine ⟨hn, ?_⟩
      rw [← hback v, hev]
      exact lt_of_lt_of_le (mul_pos (by exact_mod_cast lt_of_le_of_ne (hn i1) (Ne.symm hi1))
        (hpos i1)) (Finset.single_le_sum (f := fun i => ((N *ᵥ v) i : ℝ) * ev φ (w *ᵥ simple i))
          (fun i _ => mul_nonneg (by exact_mod_cast hn i) (hpos i).le) (Finset.mem_univ i1))
    · right; refine ⟨hn, ?_⟩
      rw [← hback v, hev]
      have : ∑ i, ((N *ᵥ v) i : ℝ) * ev φ (w *ᵥ simple i) ≤
          ((N *ᵥ v) i1 : ℝ) * ev φ (w *ᵥ simple i1) := by
        have := Finset.single_le_sum (f := fun i => -(((N *ᵥ v) i : ℝ) * ev φ (w *ᵥ simple i)))
          (fun i _ => by
            have : ((N *ᵥ v) i : ℝ) ≤ 0 := by exact_mod_cast hn i
            nlinarith [hpos i]) (Finset.mem_univ i1)
        simp only [Finset.sum_neg_distrib] at this; linarith
      exact lt_of_le_of_lt this (mul_neg_of_neg_of_pos
        (by exact_mod_cast lt_of_le_of_ne (hn i1) hi1) (hpos i1))
  refine ⟨?_, fun v hv => ?_⟩
  · ext v
    constructor
    · rintro ⟨hv, hφ⟩
      rcases hsign v hv with ⟨hn, -⟩ | ⟨-, h'⟩
      · exact ⟨N *ᵥ v, ⟨hN.isRealRoot hv, hn⟩, (hback v).symm⟩
      · linarith
    · rintro ⟨u, ⟨hu, hn⟩, rfl⟩
      have hv := hw.isRealRoot hu
      refine ⟨hv, ?_⟩
      rcases hsign _ hv with ⟨-, h'⟩ | ⟨hn', -⟩
      · exact h'
      · exfalso
        have : N *ᵥ (w *ᵥ u) = u := by rw [mulVec_mulVec, hNw, one_mulVec]
        rw [this] at hn'
        exact (hxor _ hu).2 ⟨hn, hn'⟩
  · rcases hsign v hv with ⟨-, h'⟩ | ⟨-, h'⟩ <;> [exact h'.ne'; exact h'.ne]

/-- **Theorem 2, the section** (species). -/
theorem exists_section_of_uS (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (sd : SpectralData B) {u : ℝ} (hu : 0 < u) :
    ∃ k : Fin n → ℤ, IsSection B k ∧ (∀ x : ℤ × Fin n, tuS d sd x < u ↔ x.1 ≤ k x.2) ∧
      (∀ a, tuS d sd (k a, a) < u) ∧ ((∀ x, tuS d sd x ≠ u) → ∀ a, u < tuS d sd (k a + 1, a)) := by
  obtain ⟨M0, hM0⟩ := tlevel_ltS h hup sd hu
  obtain ⟨M1, hM1⟩ := tlevel_gtS h hup sd u
  have hk : ∀ j : Fin n, ∃ kj : ℤ, tuS d sd (kj, j) < u ∧ ∀ m, tuS d sd (m, j) < u → m ≤ kj := by
    intro j
    obtain ⟨kj, hkj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => tuS d sd (m, j) < u)
      ⟨M1, fun m hm => by by_contra hc; push Not at hc; linarith [hM1 (m, j) hc.le]⟩
      ⟨M0, hM0 (M0, j) le_rfl⟩
    exact ⟨kj, hkj, hmax⟩
  choose k hk1 hk2 using hk
  have htail : ∀ x : ℤ × Fin n, tuS d sd x < u ↔ x.1 ≤ k x.2 := by
    intro x
    refine ⟨fun h' => hk2 x.2 x.1 h', fun h' => ?_⟩
    have e1 := tuS_eq h hup sd x
    have e2 := tuS_eq h hup sd (k x.2, x.2)
    simp only at e1 e2
    have hρ1 := sd.one_lt
    have h1 : sd.ρ ^ (2 * x.1) ≤ sd.ρ ^ (2 * k x.2) := zpow_le_zpow_right₀ hρ1.le (by omega)
    have h2 := hk1 x.2
    have h3 := tuS_pos h hup sd (0, x.2)
    rw [e1]; rw [e2] at h2
    nlinarith
  have hsucc : ∀ x y, TArrow B x y → x ∈ {z | tuS d sd z < u} → y ∈ {z | tuS d sd z < u} := by
    intro x y hxy hx
    have := tu_arrowS h hup hconn sd hxy
    simp only [Set.mem_setOf_eq] at hx ⊢; linarith
  refine ⟨k, isSection_of_succClosed {z | tuS d sd z < u} hsucc k (fun x => htail x), htail, hk1,
    fun hgen a => ?_⟩
  have h' := (htail (k a + 1, a)).not.2 (by simp)
  exact lt_of_le_of_ne (not_lt.1 h') (hgen _).symm

/-- **Theorem 2** (axis chambers are slice chambers, species): for generic `u > 0`, the positive system of
`φ_u` is `wΔ⁺` for a frame `w` of the section `{x : u(x) < u}`, and `φ_u` is generic. -/
theorem axis_chamber_secS (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (sd : SpectralData B) {u : ℝ} (hu : 0 < u) (hgen : ∀ x, tuS d sd x ≠ u) :
    ∃ (k : Fin n → ℤ) (w : Mat n), IsSection B k ∧ (∀ x : ℤ × Fin n, tuS d sd x < u ↔ x.1 ≤ k x.2) ∧
      SecFrameS d B k w ∧ (∀ a, 0 < ev (phiUS d sd u) (w *ᵥ simple a)) ∧
      PosSys B (phiUS d sd u) = WPos B w ∧ Generic B (phiUS d sd u) := by
  obtain ⟨k, hk, htail, hlo, hhi⟩ := exists_section_of_uS h hup hconn sd hu
  obtain ⟨w, hw⟩ := secFrameS_exists h hup hk
  have hpos := hw.phi_pos h hup hconn sd hk hlo (hhi hgen)
  obtain ⟨hP, hG⟩ := posSys_eq_wPos_of_posS h hw.1 hpos
  exact ⟨k, w, hk, htail, hw, hpos, hP, hG⟩

end QuiverMutation.SkewSel
