import QuiverMutation.SkewSel.AdjMinusS
import QuiverMutation.SkewSel.AxisChamberS

/-!
# The functional of the algorithm is a positive multiple of `φ_u ∘ L` (species)

Species form of `PsiLink.psiF_phiU`. The algorithm builds `ψ_j = s λ₊ + ε s⁻¹ λ₋` (`Exact.psiF`, `s = t^j`,
`ρ = t^q`) from rows `r₊`, `r₋` of `adj(ρ^{±1} I − A)`, where `A` is an integer matrix with `Φ L = L A`
(`det L = ±1`; in the decider `A = coxeterAtS B' σ`). By `adj_rowsS` and `adj_rows_minusS` the rows are
`λ₊ = a (ℓ⁺ ∘ L)` and `λ₋ = b (ℓ⁻ ∘ L)` with the weighted Perron functionals `ℓ± = ellPS, ellMS`.

* `psiF_phiUS`: if both rows are nonzero, then for the signs `σ = sgn a`, `ε = −sgn(ab)` and every `j`,
  `σ ψ_j = t^j κ · φ_{A'/t^{2j}} ∘ L` with `κ = |a| > 0`, `A' = |b|/|a| > 0` independent of `j`, where
  `φ_u = u q − p = phiUS d sd u`.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ}

/-- The two adjugate rows in terms of `ℓ± ∘ L`. -/
lemma psiF_rowsS {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {L A : Mat n} (hdetL : IsUnit L.det)
    (hcox : coxeter B * L = L * A) (rp rm : Fin n) :
    ∃ ap bm : ℝ, (∀ a, adjugate (scalar (Fin n) sd.ρ - toReal A) rp a = ap * ev (ellPS d sd) (L *ᵥ simple a)) ∧
      ∀ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal A) rm a = bm * ev (ellMS d sd) (L *ᵥ simple a) := by
  obtain ⟨ap, hap⟩ := adj_rowsS h hup hconn hwild sd hdetL hcox rp
  obtain ⟨bm, hbm⟩ := adj_rows_minusS h hup sd hconn hwild hdetL hcox rm
  exact ⟨ap, bm, hap, hbm⟩

/-- **The functional of the algorithm is a positive multiple of `φ_u ∘ L`** (species `psiF_phiU`). For
rows `r₊`, `r₋` with nonzero `ρ`- and `ρ⁻¹`-adjugate rows there are signs `σ`, `ε` and constants `κ, A' > 0`
such that for every grid index `j`, `σ ψ_j = t^j κ · φ_{A'/t^{2j}} ∘ L`. -/
theorem psiF_phiUS {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {L A : Mat n} (hdetL : IsUnit L.det)
    (hcox : coxeter B * L = L * A) {Bs : List (Matrix (Fin n) (Fin n) ℤ)}
    (hBs : ∀ (μ : ℝ) (i k : Fin n), adjugate (scalar (Fin n) μ - toReal A) i k =
      ∑ m ∈ Finset.range Bs.length, ((Bs.getD m 0) i k : ℝ) * μ ^ m)
    {q : ℕ} {t : ℝ} (ht : 0 < t) (htq : t ^ q = sd.ρ) {rp rm : Fin n}
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal A) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal A) rm a ≠ 0) :
    ∃ (σ ε : ℤ) (κ A' : ℝ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ 0 < κ ∧ 0 < A' ∧
      ∀ (j : ℕ) (v : Vec n), ev ((σ : ℝ) • Exact.psiF Bs rp rm ε q j t) v =
        (t ^ j * κ) * ev (phiUS d sd (A' / (t ^ j) ^ 2)) (L *ᵥ v) := by
  obtain ⟨ap, bm, hlp, hlm⟩ := psiF_rowsS h hup hconn hwild sd hdetL hcox rp rm
  have hap : ap ≠ 0 := by
    obtain ⟨a, ha⟩ := hp0; rw [hlp] at ha; intro h; exact ha (by rw [h, zero_mul])
  have hbm : bm ≠ 0 := by
    obtain ⟨a, ha⟩ := hm0; rw [hlm] at ha; intro h; exact ha (by rw [h, zero_mul])
  have hpsi : ∀ (ε : ℤ) (j : ℕ) (v : Vec n), ev (Exact.psiF Bs rp rm ε q j t) v =
      t ^ j * ap * ev (ellPS d sd) (L *ᵥ v) + ε * (t ^ j)⁻¹ * bm * ev (ellMS d sd) (L *ᵥ v) := by
    intro ε j v
    have hrow : ∀ a, Exact.psiF Bs rp rm ε q j t a =
        t ^ j * (ap * ev (ellPS d sd) (L *ᵥ simple a)) +
          ε * (t ^ j)⁻¹ * (bm * ev (ellMS d sd) (L *ᵥ simple a)) := by
      intro a
      rw [← hlp, ← hlm, hBs, hBs]
      unfold Exact.psiF
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : t ^ (q * m + j) = t ^ j * sd.ρ ^ m := by rw [pow_add, pow_mul, htq, mul_comm]
      rw [h1, mul_inv, inv_pow]
      ring
    rw [Caps.ev_mulVec_expand, Caps.ev_mulVec_expand, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [show ev (Exact.psiF Bs rp rm ε q j t) v = ∑ a, Exact.psiF Bs rp rm ε q j t a * (v a : ℝ) from rfl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hrow]; ring
  have hphi : ∀ (u : ℝ) (v : Vec n), ev (phiUS d sd u) (L *ᵥ v) =
      ev (ellPS d sd) (L *ᵥ v) - u * ev (ellMS d sd) (L *ᵥ v) := by
    intro u v
    rw [ev_phiUS, qFS, pFS, ev_negS, ev_negS]; ring
  refine ⟨if 0 < ap then 1 else -1, if 0 < ap * bm then -1 else 1, |ap|, |bm| / |ap|,
    by split_ifs <;> simp, by split_ifs <;> simp, abs_pos.2 hap, div_pos (abs_pos.2 hbm) (abs_pos.2 hap),
    fun j v => ?_⟩
  rw [ev_smul_fun, hpsi, hphi]
  have htj : t ^ j ≠ 0 := pow_ne_zero _ ht.ne'
  set X := ev (ellPS d sd) (L *ᵥ v)
  set Y := ev (ellMS d sd) (L *ᵥ v)
  rcases lt_or_gt_of_ne hap with ha | ha <;> rcases lt_or_gt_of_ne hbm with hb | hb
  · rw [if_neg (not_lt.2 ha.le), if_pos (mul_pos_of_neg_of_neg ha hb), abs_of_neg ha, abs_of_neg hb]
    field_simp; push_cast; ring
  · rw [if_neg (not_lt.2 ha.le), if_neg (not_lt.2 (mul_neg_of_neg_of_pos ha hb).le), abs_of_neg ha,
      abs_of_pos hb]
    field_simp; push_cast; ring
  · rw [if_pos ha, if_neg (not_lt.2 (mul_neg_of_pos_of_neg ha hb).le), abs_of_pos ha, abs_of_neg hb]
    field_simp; push_cast; ring
  · rw [if_pos ha, if_pos (mul_pos ha hb), abs_of_pos ha, abs_of_pos hb]
    field_simp; push_cast; ring

end QuiverMutation.SkewSel
