import QuiverMutation.Paper.Heights.Thm63Frame
import QuiverMutation.Paper.Descent.Thm58

/-!
# Remark 8.4 (rem:cost): runs of Algorithm 5.2 under Hypothesis (H), generic bounds

Agent PAPE (2026-12-18). Paper: "Recognizing mutation-acyclic quivers in polynomial time" (draft 4), Remark 8.4,
with (5.2) (`eq:valid`) of §5.3.

Throughout, `(E, L)` is a frame of `U` and `w = ψL` with `ψ > 0` (Hypothesis (H), normalized as in §5.3:
`hypH_pos` absorbs the sign into `L`). For a vector `v` put `r = Lv`.

* `hypH_pos`: (H) gives a frame `(E, L)` and `ψ > 0` with `w = ψL` exactly.
* `run_valid`: on every reached state, `r = L v_ℓ` is a positive real root of `E` with `ψ(r) = h_ℓ`, and
  `0 < h_ℓ ≤ h̄ = max_ℓ |w_ℓ|` ((5.2) plus "heights never increase").
* `cand_reached`: every crossing candidate formed at a reached state is itself a reached state (under (H) the
  crossing does not fail), so all bounds for reached states cover the crossing candidates.
* Arithmetic: `mul_sum_le_ev` (`m Σ r_i ≤ ψ(r)` if all `ψ_i ≥ m`), `abs_entry_le_of_inv`
  (`|v_k| ≤ Λ Σ_i r_i` if the entries of `L⁻¹` are at most `Λ`), `abs_pair_le` (`|(r, r')_E| ≤ 2D(Σr)(Σr')` if the
  entries of `E` are at most `D`), `pair_le_two_sum` (`(r, r')_E ≤ 2 Σ_i r_i r'_i` for an Euler matrix `E`),
  `abs_entry_le_cramer` (Cramer's rule and `|det| ≤ n! Bⁿ`).
-/

namespace QuiverMutation.Paper

open Matrix DState

variable {n : ℕ}

/-! ### Normalizing (H) -/

/-- Hypothesis (H) with the sign absorbed into the frame: `w = ψL` exactly (if `w = -ψL`, use the frame
`(E, -L)`). This is the normalization "we may assume `w = ψL`" of §5.3. -/
lemma hypH_pos {U : Mat n} {w : Vec n} (hH : HypH U w) :
    ∃ (E L : Mat n) (ψ : Fin n → ℝ), IsFrame U E L ∧ (∀ i, 0 < ψ i) ∧
      ∀ j, (w j : ℝ) = ev ψ (col L j) := by
  obtain ⟨E, L, ψ, hfr, hψ, hwψ | hwψ⟩ := hH
  · exact ⟨E, L, ψ, hfr, hψ, hwψ⟩
  · refine ⟨E, -L, ψ, isFrame_neg_L hfr, hψ, fun j => ?_⟩
    rw [ev_col_neg, hwψ j]

/-! ### Arithmetic -/

/-- `m Σ_i r_i ≤ ψ(r)` for `r ≥ 0` when every `ψ_i ≥ m`. -/
lemma mul_sum_le_ev {ψ : Fin n → ℝ} {m : ℝ} (hm : ∀ i, m ≤ ψ i) {r : Vec n} (hr : Nonneg r) :
    m * ∑ i, (r i : ℝ) ≤ ev ψ r := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hm i) (by exact_mod_cast hr i)

/-- `|v_k| ≤ Λ Σ_i (Lv)_i` when `Lv ≥ 0` and every entry of `L⁻¹` is at most `Λ` in absolute value. -/
lemma abs_entry_le_of_inv {L : Mat n} (hdet : IsUnit L.det) {Λ : ℤ} (hΛ : ∀ i k, |L⁻¹ i k| ≤ Λ)
    {v : Vec n} (hr : Nonneg (L *ᵥ v)) (k : Fin n) : |v k| ≤ Λ * ∑ i, (L *ᵥ v) i := by
  have hv : v k = ∑ i, L⁻¹ k i * (L *ᵥ v) i := by
    have : v = L⁻¹ *ᵥ (L *ᵥ v) := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    conv_lhs => rw [this]
    rfl
  rw [hv, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hr i)]
  exact mul_le_mul_of_nonneg_right (hΛ k i) (hr i)

/-- `|(r, r')_E| ≤ 2D (Σ_i r_i)(Σ_k r'_k)` for `r, r' ≥ 0` when every entry of `E` is at most `D`. -/
lemma abs_pair_le {E : Mat n} {Dm : ℤ} (hE : ∀ i k, |E i k| ≤ Dm) {r r' : Vec n} (hr : Nonneg r)
    (hr' : Nonneg r') : |pair E r r'| ≤ 2 * Dm * ((∑ i, r i) * ∑ k, r' k) := by
  have hG : ∀ i k, |(E + Eᵀ) i k| ≤ 2 * Dm := fun i k => by
    rw [add_apply, transpose_apply]
    have := abs_add_le (E i k) (E k i)
    linarith [hE i k, hE k i]
  have hin : ∀ i, |∑ k, (E + Eᵀ) i k * r' k| ≤ 2 * Dm * ∑ k, r' k := fun i => by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (hr' k)]
    exact mul_le_mul_of_nonneg_right (hG i k) (hr' k)
  calc |pair E r r'| = |∑ i, r i * ∑ k, (E + Eᵀ) i k * r' k| := rfl
    _ ≤ ∑ i, |r i * ∑ k, (E + Eᵀ) i k * r' k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, r i * (2 * Dm * ∑ k, r' k) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hr i)]
        exact mul_le_mul_of_nonneg_left (hin i) (hr i)
    _ = 2 * Dm * ((∑ i, r i) * ∑ k, r' k) := by rw [← Finset.sum_mul]; ring

/-- For an Euler matrix `E` (`G_E` has diagonal `2` and off-diagonal entries `≤ 0`) and `r, r' ≥ 0`:
`(r, r')_E ≤ 2 Σ_i r_i r'_i`. -/
lemma pair_le_two_sum {E : Mat n} (hE : IsEuler E) {r r' : Vec n} (hr : Nonneg r) (hr' : Nonneg r') :
    pair E r r' ≤ 2 * ∑ i, r i * r' i := by
  have hG : ∀ i k, (E + Eᵀ) i k ≤ if i = k then 2 else 0 := by
    intro i k
    rw [add_apply, transpose_apply]
    rcases lt_trichotomy i k with h | rfl | h
    · rw [if_neg h.ne, hE.1.lower k i h]; have := hE.2 i k h; linarith
    · rw [if_pos rfl, hE.1.diag]; norm_num
    · rw [if_neg h.ne', hE.1.lower i k h]; have := hE.2 k i h; linarith
  calc pair E r r' = ∑ i, r i * ∑ k, (E + Eᵀ) i k * r' k := rfl
    _ ≤ ∑ i, r i * ∑ k, (if i = k then 2 else 0) * r' k :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hG i k) (hr' k)) (hr i)
    _ = ∑ i, r i * (2 * r' i) := by simp [ite_mul, Finset.sum_ite_eq]
    _ = 2 * ∑ i, r i * r' i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

/-- `Σ_i r_i r'_i ≤ (Σ_i r_i)(Σ_k r'_k)` for `r, r' ≥ 0`. -/
lemma sum_mul_le_sum_mul_sum {r r' : Vec n} (hr : Nonneg r) (hr' : Nonneg r') :
    ∑ i, r i * r' i ≤ (∑ i, r i) * ∑ k, r' k := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => hr' k) (Finset.mem_univ i)) (hr i)

/-- Cramer's rule with Hadamard's crude bound: if `det L = ±1`, every entry of `L` and of `Lv` is at most `B` in
absolute value, then every entry of `v` is at most `n! Bⁿ`. -/
lemma abs_entry_le_cramer {L : Mat n} (hdet : IsUnit L.det) {B : ℤ} (hL : ∀ i ℓ, |L i ℓ| ≤ B) {v : Vec n}
    (hr : ∀ i, |(L *ᵥ v) i| ≤ B) (k : Fin n) : |v k| ≤ n.factorial * B ^ n := by
  have h1 : L.det • v = L.cramer (L *ᵥ v) := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : L.det * v k = (L.updateCol k (L *ᵥ v)).det := by
    have := congrFun h1 k
    rwa [Pi.smul_apply, smul_eq_mul, cramer_apply] at this
  have h3 : |L.det| = 1 := Int.isUnit_iff_abs_eq.1 hdet
  have h4 := Matrix.det_le (abv := AbsoluteValue.abs) (A := L.updateCol k (L *ᵥ v)) (x := B) (fun i j => by
    rw [AbsoluteValue.abs_apply, updateCol_apply]
    split_ifs
    exacts [hr i, hL i j])
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h4
  calc |v k| = |L.det * v k| := by rw [abs_mul, h3, one_mul]
    _ = |(L.updateCol k (L *ᵥ v)).det| := by rw [h2]
    _ ≤ _ := h4

/-! ### The run under (H) -/

section Run

variable {U E L : Mat n} {w : Vec n} {ψ : Fin n → ℝ} (hU : IsUnitri U) (hfr : IsFrame U E L)
  (hψ : ∀ i, 0 < ψ i) (hwψ : ∀ j, (w j : ℝ) = ev ψ (col L j))

include hU hfr hψ hwψ in
/-- **(5.2) along the run, with heights.** Under (H) with `w = ψL`, on every reached state every `r = L v_ℓ` is a
positive real root of `E`, its height is `ψ(r) = h_ℓ`, and `0 < h_ℓ ≤ h̄ = max_ℓ |w_ℓ|`. -/
theorem run_valid {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st) (ℓ : Fin n) :
    IsRealRoot (E + Eᵀ) (L *ᵥ st.v ℓ) ∧ Nonneg (L *ᵥ st.v ℓ) ∧ ev ψ (L *ᵥ st.v ℓ) = st.ht w ℓ ∧
      0 < st.ht w ℓ ∧ st.ht w ℓ ≤ hbar w := by
  have hw := w_ne_zero hfr hψ hwψ
  obtain ⟨h1, h2⟩ := valid_of_reach hU hfr hψ hwψ hc hst ℓ
  obtain ⟨s, m, k, hr⟩ := reach_runC hc
  refine ⟨h1, h2, ?_, (reach_inv hU hw hc hst).1 ℓ, (entry_inv hU hw hr hst).1 ℓ⟩
  rw [← ht_eq_ev hwψ]
  rfl

include hU hfr hψ hwψ in
/-- **Crossing candidates are reached.** Under (H), when the traveller `t` of a reached sweep meets the label `z`
in the next slot with `c(t, z) > 0`, the crossing does not fail, so the candidate state of Definition 5.1 is the
next configuration of the run. -/
theorem cand_reached {st : DState n} {t g : Fin n} (hr : Reach U w (.sweep st t g)) (hg : st.pos t ≠ g)
    (hcon : 0 < st.con U t (st.slot (nbSlot (st.pos t) g))) :
    ∃ c, Reach U w c ∧ c.state = some (crossCand U w st t (st.slot (nbSlot (st.pos t) g))) := by
  have htz : t ≠ st.slot (nbSlot (st.pos t) g) := nb_ne hg
  have hadj : (st.pos (st.slot (nbSlot (st.pos t) g))).val = (st.pos t).val + 1 ∨
      (st.pos t).val = (st.pos (st.slot (nbSlot (st.pos t) g))).val + 1 := by
    rw [pos_slot]; exact nbSlot_adj hg
  have hcr := crossing_ok hU hfr hψ hwψ hr rfl htz hadj hcon
  by_cases hb : BitLoss w st (crossCand U w st t (st.slot (nbSlot (st.pos t) g)))
  · have hm : moveRes U w t g st = .stop (crossCand U w st t (st.slot (nbSlot (st.pos t) g))) := by
      simp only [moveRes, hg, if_false, not_lt.2 hcon.le, hcon.ne', hcr, hb, if_true]
    exact ⟨_, hr.tail ⟨_, Step.moveStop st _ t g hm⟩, rfl⟩
  · have hm : moveRes U w t g st = .next (crossCand U w st t (st.slot (nbSlot (st.pos t) g))) := by
      simp only [moveRes, hg, if_false, not_lt.2 hcon.le, hcon.ne', hcr, hb, if_false]
    exact ⟨_, hr.tail ⟨_, Step.moveNext st _ t g hm⟩, rfl⟩

end Run

end QuiverMutation.Paper
