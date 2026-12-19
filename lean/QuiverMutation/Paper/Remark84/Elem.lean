import QuiverMutation.Paper.Remark84.Core

/-!
# Remark 8.4 (rem:cost), elementary variant: bounds under (H) for any frame

Agent PAPE (2026-12-18). A direct variant of the bounds of Remark 8.4 that needs no frame from the proof of
Theorem 6.3: under Hypothesis (H) with any frame `(E, L)` (normalized so that `w = ψL`, `hypH_pos`),

* `psi_eq_int`, `one_le_psi`: `ψ = wL⁻¹` is an integer row, so the simple-root heights `ψ(e_i) = ψ_i` are
  positive integers;
* `col_sum_le`: each column of `L` is `±` a positive real root of height `|w_ℓ|`, so `Σ_i |L_iℓ| ≤ |w_ℓ|`;
* `rem_8_4_elem_frame` / `rem_8_4_elem`: every contact satisfies `c(x, y) ≤ 2 h_x h_y` (because every vector is a
  positive real root of `E` in `L`-coordinates and `G_E` has diagonal `2` and off-diagonal entries `≤ 0`), and every
  entry of every vector is at most `n! h̄ⁿ` in absolute value, `h̄ = max_ℓ |w_ℓ|` (Cramer's rule: all entries of `L`
  and of `Lv` are at most `h̄`). Crossing candidates are reached states (`cand_reached`), so they are covered.
-/

namespace QuiverMutation.Paper

open Matrix DState

variable {n : ℕ}

section Frame

variable {U E L : Mat n} {w : Vec n} {ψ : Fin n → ℝ} (hU : IsUnitri U) (hfr : IsFrame U E L)
  (hψ : ∀ i, 0 < ψ i) (hwψ : ∀ j, (w j : ℝ) = ev ψ (col L j))

include hU hfr hwψ in
/-- `ψ = wL⁻¹` is an integer row. -/
lemma psi_eq_int (i : Fin n) : ψ i = ((w ᵥ* L⁻¹) i : ℤ) := by
  have hdet := hfr.det_unit hU
  have h1 : ψ ᵥ* toReal L = rowR w := by
    funext c
    rw [← ev_col_toReal, ← col_eq_mulVec, ← hwψ c]
    rfl
  have h2 : ψ = rowR w ᵥ* toReal L⁻¹ := by
    rw [← h1, vecMul_vecMul, ← toReal_mul, mul_nonsing_inv _ hdet, toReal_one, vecMul_one]
  rw [h2]
  simp [vecMul, dotProduct, rowR, toReal]

include hU hfr hψ hwψ in
/-- The simple-root heights `ψ_i` are positive integers, so `ψ_i ≥ 1`. -/
lemma one_le_psi (i : Fin n) : 1 ≤ ψ i := by
  have h := hψ i
  rw [psi_eq_int hU hfr hwψ i] at h ⊢
  have : (0 : ℤ) < (w ᵥ* L⁻¹) i := by exact_mod_cast h
  have : (1 : ℤ) ≤ (w ᵥ* L⁻¹) i := this
  exact_mod_cast this

include hU hfr hψ hwψ in
/-- The `ℓ`-th column of `L` is `±` a positive real root of height `|w_ℓ|`: `Σ_i |L_iℓ| ≤ |w_ℓ|`. -/
lemma col_sum_le (ℓ : Fin n) : ∑ i, |L i ℓ| ≤ |w ℓ| := by
  have h1 := one_le_psi hU hfr hψ hwψ
  rcases (realRoot_sign hfr.1 (hfr.2.2 ℓ)).1 with hnn | hnp
  · have h2 := mul_sum_le_ev h1 hnn
    rw [one_mul, ← hwψ ℓ] at h2
    have h3 : ∑ i, col L ℓ i ≤ w ℓ := by exact_mod_cast h2
    calc ∑ i, |L i ℓ| = ∑ i, col L ℓ i := Finset.sum_congr rfl fun i _ => abs_of_nonneg (hnn i)
      _ ≤ w ℓ := h3
      _ ≤ |w ℓ| := le_abs_self _
  · have hnn : Nonneg (-col L ℓ) := fun i => by
      have := hnp i; simp only [Pi.neg_apply]; omega
    have h2 := mul_sum_le_ev h1 hnn
    rw [one_mul, ev_neg, ← hwψ ℓ] at h2
    have h3 : ∑ i, (-col L ℓ) i ≤ -w ℓ := by exact_mod_cast h2
    calc ∑ i, |L i ℓ| = ∑ i, (-col L ℓ) i :=
          Finset.sum_congr rfl fun i _ => abs_of_nonpos (hnp i)
      _ ≤ -w ℓ := h3
      _ ≤ |w ℓ| := neg_le_abs _

include hU hfr hψ hwψ in
/-- On a reached state, `Σ_i (L v_ℓ)_i ≤ h_ℓ` (the simple-root heights are at least `1`). -/
lemma rsum_le_ht {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st) (ℓ : Fin n) :
    ∑ i, (L *ᵥ st.v ℓ) i ≤ st.ht w ℓ := by
  obtain ⟨-, hnn, hev, -, -⟩ := run_valid hU hfr hψ hwψ hc hst ℓ
  have h := mul_sum_le_ev (one_le_psi hU hfr hψ hwψ) hnn
  rw [one_mul, hev] at h
  exact_mod_cast h

include hU hfr hψ hwψ in
/-- **Remark 8.4, elementary variant, for a given frame** (`w = ψL`): on every state reached by Algorithm 5.2,
every contact satisfies `c(x, y) ≤ 2 h_x h_y`, and every entry of every vector is at most `n! h̄ⁿ` in absolute
value, `h̄ = max_ℓ |w_ℓ|`. -/
theorem rem_8_4_elem_frame {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st) :
    (∀ x y, st.con U x y ≤ 2 * st.ht w x * st.ht w y) ∧
      ∀ ℓ i, |st.v ℓ i| ≤ n.factorial * (hbar w : ℤ) ^ n := by
  have hval := run_valid hU hfr hψ hwψ hc hst
  have hs := rsum_le_ht hU hfr hψ hwψ hc hst
  refine ⟨fun x y => ?_, fun ℓ i => ?_⟩
  · have hnx := (hval x).2.1
    have hny := (hval y).2.1
    have h1 : st.con U x y = pair E (L *ᵥ st.v x) (L *ᵥ st.v y) := (pair_L hfr _ _).symm
    have h0 : 0 ≤ ∑ i, (L *ᵥ st.v y) i := Finset.sum_nonneg fun i _ => hny i
    rw [h1]
    calc pair E (L *ᵥ st.v x) (L *ᵥ st.v y) ≤ 2 * ∑ i, (L *ᵥ st.v x) i * (L *ᵥ st.v y) i :=
          pair_le_two_sum hfr.1 hnx hny
      _ ≤ 2 * ((∑ i, (L *ᵥ st.v x) i) * ∑ i, (L *ᵥ st.v y) i) := by
          have := sum_mul_le_sum_mul_sum hnx hny; linarith
      _ ≤ 2 * (st.ht w x * st.ht w y) := by
          have := mul_le_mul (hs x) (hs y) h0 (hval x).2.2.2.1.le; linarith
      _ = 2 * st.ht w x * st.ht w y := by ring
  · have hL : ∀ a b, |L a b| ≤ (hbar w : ℤ) := fun a b =>
      (Finset.single_le_sum (f := fun a => |L a b|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)).trans
        ((col_sum_le hU hfr hψ hwψ b).trans (abs_le_hbar w b))
    have hr : ∀ a, |(L *ᵥ st.v ℓ) a| ≤ (hbar w : ℤ) := fun a => by
      have hnn := (hval ℓ).2.1
      rw [abs_of_nonneg (hnn a)]
      exact (Finset.single_le_sum (f := fun a => (L *ᵥ st.v ℓ) a) (fun a _ => hnn a)
        (Finset.mem_univ a)).trans ((hs ℓ).trans (hval ℓ).2.2.2.2)
    exact abs_entry_le_cramer (hfr.det_unit hU) hL hr i

end Frame

/-- **Remark 8.4, elementary variant** (no frame from Theorem 6.3 needed). Let `U` be upper unitriangular and let
`w` satisfy Hypothesis (H). Then on every state reached by Algorithm 5.2 on `(U, w)`, every contact satisfies
`c(x, y) ≤ 2 h_x h_y`, and every entry of every vector is at most `n! h̄ⁿ` in absolute value, `h̄ = max_ℓ |w_ℓ|`.
Every crossing candidate formed during the run is a reached state, so the same bounds hold for it. -/
theorem rem_8_4_elem {U : Mat n} {w : Vec n} (hU : IsUnitri U) (hH : HypH U w) :
    (∀ c, Reach U w c → ∀ st, c.state = some st →
      (∀ x y, st.con U x y ≤ 2 * st.ht w x * st.ht w y) ∧
        ∀ ℓ i, |st.v ℓ i| ≤ n.factorial * (hbar w : ℤ) ^ n) ∧
    (∀ st t g, Reach U w (.sweep st t g) → st.pos t ≠ g →
      0 < st.con U t (st.slot (nbSlot (st.pos t) g)) →
      ∃ c, Reach U w c ∧ c.state = some (crossCand U w st t (st.slot (nbSlot (st.pos t) g)))) := by
  obtain ⟨E, L, ψ, hfr, hψ, hwψ⟩ := hypH_pos hH
  exact ⟨fun c hc st hst => rem_8_4_elem_frame hU hfr hψ hwψ hc hst,
    fun st t g hr hg hcon => cand_reached hU hfr hψ hwψ hr hg hcon⟩

end QuiverMutation.Paper
