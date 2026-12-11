import QuiverMutation.ArrowIneq
import QuiverMutation.SkewSel.AxisTransferS
import QuiverMutation.SkewSel.SectionS
import QuiverMutation.SkewSel.TransjectiveS

/-!
# Theorem M for arrows, species form

`IsSymz d B`, `B` upper labelled, connected and wild, spectral data `sd`.

* `arrow_ineqS` (Theorem 1, species form): every arrow `k → l` (`b_kl > 0`) has `r_k < r_l < ρ² r_k` for
  `r = y⁻/y⁺`. Proof by unfolding: with a primitive symmetrizer `e`, the unfolded quiver `Bt e B` is connected
  and has the lifted (orbit-constant) spectral data (`spectralData_liftS`); the lifts `⟨k, 0⟩`, `⟨l, 0⟩` are joined
  by `mlt e B k l > 0` arrows, and the skew-symmetric `arrow_ineq` applies.
* `tuS_zero`: `u(P_i) = ρ⁻² y⁻_i / y⁺_i`.
* `tu_arrowS` (Corollary 1.2): `u` strictly decreases along every arrow of the translation quiver `TArrow B`.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- A symmetrizer can be divided by the gcd of its entries. -/
lemma exists_primitive_symz (h : IsSymz d B) (hn : 0 < n) :
    ∃ e : Fin n → ℤ, IsSymz e B ∧ Finset.univ.gcd e = 1 := by
  obtain ⟨e, he, heG⟩ := Finset.extract_gcd d (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
  let g := Finset.univ.gcd d
  have hge : 0 ≤ g := by
    change 0 ≤ Finset.univ.gcd d
    rw [← Finset.normalize_gcd, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  have hg : 0 < g := by
    by_contra hg
    have hg0 : g = 0 := by omega
    have hd := he ⟨0, hn⟩ (Finset.mem_univ _)
    change d ⟨0, hn⟩ = g * e ⟨0, hn⟩ at hd
    rw [hg0, zero_mul] at hd
    exact (h.pos _).ne' hd
  have hd : d = g • e := funext fun i => he i (Finset.mem_univ _)
  refine ⟨e, ⟨?_, ?_⟩, heG⟩
  · intro i
    exact (mul_pos_iff_of_pos_left hg).1 (by simpa only [hd, Pi.smul_apply, smul_eq_mul] using h.pos i)
  · intro i j
    have hij := h.2 i j
    simp only [hd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_neg] at hij
    apply mul_left_cancel₀ hg.ne'
    simpa only [mul_neg] using hij

/-- **Theorem 1 (the arrow inequality), species form.** -/
theorem arrow_ineqS (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (sd : SpectralData B) {k l : Fin n} (hkl : 0 < B k l) :
    sd.ym k / sd.yp k < sd.ym l / sd.yp l ∧ sd.ym l / sd.yp l < sd.ρ ^ 2 * (sd.ym k / sd.yp k) := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨e, he, hgcd⟩ := exists_primitive_symz h hn
  obtain ⟨st, hρ, hyp, hym⟩ := spectralData_liftS he hconn hgcd sd
  have hT : IsWild (Bt e B) := ⟨(st.ρ : ℂ), by
    rw [← coxPoly_map_complex]; exact st.isRoot.map, by
    simpa [abs_of_pos (lt_trans zero_lt_one st.one_lt)] using st.one_lt⟩
  have hkl' : k < l := by
    rcases lt_trichotomy k l with hlt | rfl | hlt
    · exact hlt
    · rw [diag_zero_symz h] at hkl; exact absurd hkl (lt_irrefl 0)
    · have := lower_nonpos h hup hlt; omega
  set a := (eL e).symm ⟨k, ⟨0, dn_pos he k⟩⟩
  set b := (eL e).symm ⟨l, ⟨0, dn_pos he l⟩⟩
  have hoa : ob (d := e) a = k := by simp [a, ob]
  have hob : ob (d := e) b = l := by simp [b, ob]
  have hab : 0 < Bt e B a b := by
    simp only [Bt, hoa, hob, if_pos hkl', a, b, Equiv.apply_symm_apply]
    have hne : (⟨k, ⟨0, dn_pos he k⟩⟩ : UV e) ≠ ⟨l, ⟨0, dn_pos he l⟩⟩ := fun h' => hkl'.ne (congrArg Sigma.fst h')
    simp only [Atil, if_neg hne, if_neg hkl'.ne, Nat.ModEq.refl, if_true, neg_neg]
    have h1 := mlt_mul he k l
    have h2 := mlt_nonneg (d := e) (B := B) k l
    rcases h2.lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2, zero_mul] at h1; exact absurd h1.symm (abs_pos.2 hkl.ne').ne'
  have := arrow_ineq (Bt_skew he) Bt_upper (isConnected_Bt he hconn hgcd) hT st hab
  rw [hρ, hyp, hym] at this
  simpa [liftRS, hoa, hob] using this

/-- `u(P_i) = ρ⁻² y⁻_i / y⁺_i`. -/
lemma tuS_zero (h : IsSymz d B) (hup : UpperLabelled B) (sd : SpectralData B) (i : Fin n) :
    tuS d sd (0, i) = (sd.ρ ^ 2)⁻¹ * (sd.ym i / sd.yp i) := by
  have hρ : sd.ρ ≠ 0 := (lt_trans zero_lt_one sd.one_lt).ne'
  have hd : (d i : ℝ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  have hy := (sd.yp_pos i).ne'
  simp only [tuS, tclassS_zero, pFS_projClassS h hup, qFS_projClassS h hup]
  field_simp

/-- **Corollary 1.2 (Theorem M for arrows), species form**: `u` strictly decreases along every arrow of `T`. -/
theorem tu_arrowS (h : IsSymz d B) (hup : UpperLabelled B) (hconn : IsConnected B) (sd : SpectralData B)
    {x y : ℤ × Fin n} (hxy : TArrow B x y) : tuS d sd y < tuS d sd x := by
  have hρ1 := sd.one_lt
  have hρ0 : sd.ρ ≠ 0 := by linarith
  rcases hxy with ⟨m, hij⟩ | ⟨m, hij⟩
  · obtain ⟨h1, -⟩ := arrow_ineqS h hup hconn sd hij
    rw [tuS_eq h hup sd (m, _), tuS_eq h hup sd (m, _), tuS_zero h hup sd, tuS_zero h hup sd]
    simp only
    have : 0 < sd.ρ ^ (2 * m) * (sd.ρ ^ 2)⁻¹ := by positivity
    nlinarith
  · rename_i i j
    obtain ⟨-, h2⟩ := arrow_ineqS h hup hconn sd hij
    rw [tuS_eq h hup sd (m, i), tuS_eq h hup sd (m - 1, j), tuS_zero h hup sd i, tuS_zero h hup sd j]
    simp only
    set ri := sd.ym i / sd.yp i
    set rj := sd.ym j / sd.yp j
    set R := sd.ρ ^ 2 with hRdef
    have hR : 0 < R := by positivity
    have he : sd.ρ ^ (2 * (m - 1)) = sd.ρ ^ (2 * m) * R⁻¹ := by
      rw [show 2 * (m - 1) = 2 * m + (-2) by ring, zpow_add₀ hρ0, _root_.zpow_neg, zpow_two, hRdef, sq]
    rw [he]
    have hP : 0 < sd.ρ ^ (2 * m) := by positivity
    have h3 : R⁻¹ * rj < ri := by rw [inv_mul_lt_iff₀ hR]; linarith
    have h4 := mul_lt_mul_of_pos_left h3 (mul_pos hP (inv_pos.2 hR))
    have e : sd.ρ ^ (2 * m) * (R⁻¹ * ri) = sd.ρ ^ (2 * m) * R⁻¹ * ri := by ring
    have e2 : sd.ρ ^ (2 * m) * R⁻¹ * (R⁻¹ * rj) = sd.ρ ^ (2 * m) * R⁻¹ * R⁻¹ * rj := by ring
    nlinarith [h4, e]

end QuiverMutation.SkewSel
