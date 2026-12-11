import QuiverMutation.SkewSel.CertCapsS

/-!
# The closed-form cap at a species seed order (species `Caps.caps_closed`)

`caps_closedS`: in the setting of `select_stageS` (`SeedHypsS d0 d B0 B' σ L`, input entries `≤ β`, input
symmetrizer `≤ D`), for the adjugate rows `λ₊ = adj(ρI − Φ_in)_{r₊ ·}`, `λ₋ = adj(ρ⁻¹I − Φ_in)_{r₋ ·}` and any sign and
constant choice satisfying the conclusion of `psiF_phiUS` (`q = 2n+1`, `t^q = ρ`), and every `j ≤ 2n`, with
`u = A/(t^j)²` and `δ = log ρ / (2(2n+1))`:
* (separation) `σλ₊(e_k) = κ ℓ⁺(L e_k)` and `σελ₋(e_k) = −κA ℓ⁻(L e_k)`;
* `ℓ^±(L e_k) ≠ 0`;
* (per-vector cap) `|ℓ⁺(L e_k)| + u|ℓ⁻(L e_k)| ≤ √u √|ℓ⁺·y⁺| · min(δ,2) √(KgS n (wT n β) D) · BnCS n β D`.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ}

lemma ev_phiUS_split {d : Fin n → ℤ} {B : Mat n} (sd : SpectralData B) (u : ℝ) (x : Vec n) :
    ev (phiUS d sd u) x = ev (ellPS d sd) x - u * ev (ellMS d sd) x := by
  rw [ev_phiUS, qFS, pFS, ev_negS, ev_negS]; ring

/-- **The closed-form cap at a species seed order.** -/
theorem caps_closedS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (hS : SeedHypsS d0 d B0 B' σ L) (hd : IsSymz d B') {β D : ℕ}
    (hβ : ∀ i j, |B' i j| ≤ β) (hD : ∀ i, d i ≤ D) {Bs : List (Matrix (Fin n) (Fin n) ℤ)}
    (hBs : ∀ (μ : ℝ) (i k : Fin n), adjugate (scalar (Fin n) μ - toReal (coxeterAtS B' σ)) i k =
      ∑ m ∈ Finset.range Bs.length, ((Bs.getD m 0) i k : ℝ) * μ ^ m)
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {rp rm : Fin n}
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)) rm a ≠ 0)
    {σs ε : ℤ} {κ A : ℝ} (hσ : σs = 1 ∨ σs = -1) (hε : ε = 1 ∨ ε = -1) (hκ : 0 < κ) (hA : 0 < A)
    (hψ : ∀ (j : ℕ) (v : Vec n), ev ((σs : ℝ) • Exact.psiF Bs rp rm ε (2 * n + 1) j t) v =
      (t ^ j * κ) * ev (phiUS d0 sd (A / (t ^ j) ^ 2)) (L *ᵥ v))
    {j : ℕ} (hj : j ≤ 2 * n) :
    (∀ k, (σs : ℝ) * adjugate (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)) rp k =
        κ * ev (ellPS d0 sd) (L *ᵥ simple k) ∧
      ((σs * ε : ℤ) : ℝ) * adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)) rm k =
        -(κ * A * ev (ellMS d0 sd) (L *ᵥ simple k))) ∧
    (∀ k, ev (ellPS d0 sd) (L *ᵥ simple k) ≠ 0 ∧ ev (ellMS d0 sd) (L *ᵥ simple k) ≠ 0) ∧
    ∀ k, |ev (ellPS d0 sd) (L *ᵥ simple k)| + A / (t ^ j) ^ 2 * |ev (ellMS d0 sd) (L *ᵥ simple k)| ≤
      Real.sqrt (A / (t ^ j) ^ 2) * Real.sqrt |ellPS d0 sd ⬝ᵥ sd.yp| *
        (min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 * Real.sqrt (KgS n (wT n β) D) * (BnCS n β D : ℝ)) := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  set lamP : Fin n → ℝ := fun k => adjugate (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)) rp k
  set lamM : Fin n → ℝ := fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (coxeterAtS B' σ)) rm k
  obtain ⟨-, hΛ, hρm1, hbdP⟩ := rows_factsS h0 hup hconn hwild sd hS hβ hp0
  obtain ⟨-, hbdM⟩ := rows_facts_minusS h0 hup hconn hwild sd hS hβ hm0
  have ht1 : 1 < t := by
    by_contra h; push Not at h
    have : t ^ (2 * n + 1) ≤ 1 := pow_le_one₀ ht.le h
    linarith
  have hσabs : |(σs : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  -- the separation
  have hsep : ∀ k, (σs : ℝ) * lamP k = κ * ev (ellPS d0 sd) (L *ᵥ simple k) ∧
      ((σs * ε : ℤ) : ℝ) * lamM k = -(κ * A * ev (ellMS d0 sd) (L *ᵥ simple k)) := by
    intro k
    have h0' := hψ 0 (simple k)
    have h1' := hψ 1 (simple k)
    rw [ev_smul_fun, ev_simple, psiF_splitS hBs htq rp rm ε 0 k, ev_phiUS_split] at h0'
    rw [ev_smul_fun, ev_simple, psiF_splitS hBs htq rp rm ε 1 k, ev_phiUS_split] at h1'
    simp only [pow_zero, pow_one, inv_one, one_mul, mul_one, one_pow, div_one] at h0' h1'
    have e : t * κ * (ev (ellPS d0 sd) (L *ᵥ simple k) - A / t ^ 2 * ev (ellMS d0 sd) (L *ᵥ simple k)) =
        t * (κ * ev (ellPS d0 sd) (L *ᵥ simple k)) +
          t⁻¹ * (-(κ * A * ev (ellMS d0 sd) (L *ᵥ simple k))) := by
      field_simp; ring
    refine CertStage.separate ht1 ?_ ?_
    · push_cast; linear_combination h0'
    · push_cast; linear_combination h1' + e
  have hne : ∀ k, ev (ellPS d0 sd) (L *ᵥ simple k) ≠ 0 ∧ ev (ellMS d0 sd) (L *ᵥ simple k) ≠ 0 := fun k =>
    ⟨ell_neS h0 hup hconn hwild sd (hS.frame.2.1 k), ellM_neS h0 hup hconn hwild sd (hS.frame.2.1 k)⟩
  refine ⟨hsep, hne, fun k => ?_⟩
  -- the grid point
  set s := t ^ j with hsdef
  have hs1 : 1 ≤ s := one_le_pow₀ ht1.le
  have hsρ : s ≤ sd.ρ := by rw [← htq]; exact pow_le_pow_right₀ ht1.le (by omega)
  have hs : 0 < s := by linarith
  set u := A / s ^ 2 with hudef
  have hu : 0 < u := by positivity
  have hE : 0 < |ellPS d0 sd ⬝ᵥ sd.yp| := abs_pos.2 (axisFactsS h0 hup hconn hwild sd).ellP_yp.ne'
  have hlam0 : lamP k ≠ 0 := by
    intro h'; have := (hbdP k).1; simp only [lamP] at h'; rw [h', abs_zero, zero_mul] at this; linarith
  -- the wall ratio
  have hratio : u * |ev (ellMS d0 sd) (L *ᵥ simple k)| / |ev (ellPS d0 sd) (L *ᵥ simple k)| =
      |lamM k| / (s ^ 2 * |lamP k|) := by
    obtain ⟨h1, h2⟩ := hsep k
    have ha : |lamP k| = κ * |ev (ellPS d0 sd) (L *ᵥ simple k)| := by
      have := congrArg abs h1
      rwa [abs_mul, hσabs, one_mul, abs_mul, abs_of_pos hκ] at this
    have hσε : |((σs * ε : ℤ) : ℝ)| = 1 := by
      rcases hσ with h | h <;> rcases hε with h' | h' <;> simp [h, h']
    have hb : |lamM k| = |((σs * ε : ℤ) : ℝ)|⁻¹ * (κ * A * |ev (ellMS d0 sd) (L *ᵥ simple k)|) := by
      have := congrArg abs h2
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hA] at this
      rw [← this]; field_simp [hσε]
    rw [ha, hb, hσε, inv_one, one_mul, hudef]
    have hp := abs_pos.2 (hne k).1
    field_simp
  have hrb := Caps.ratio_bounds hn hlam0 (hbdP k).1 (hbdP k).2 (hbdM k).1 (hbdM k).2 hs1 (hsρ.trans hΛ)
  have hK := K_transportS h0 hup hconn hwild sd hS hd hβ hD k
  have hδ : 1 / (2 * (2 * n + 1) * (Caps.LamN n β : ℝ) * ((Caps.LamN n β : ℝ) + 1) ^ (n - 1)) ≤
      Real.log sd.ρ / (2 * (2 * n + 1)) := by
    have hlog := Caps.log_ge (n - 1) hρ1 hΛ hρm1
    have hK2 : (0 : ℝ) < 2 * (2 * n + 1) := by positivity
    calc 1 / (2 * (2 * n + 1) * (Caps.LamN n β : ℝ) * ((Caps.LamN n β : ℝ) + 1) ^ (n - 1))
        = 1 / ((Caps.LamN n β : ℝ) * ((Caps.LamN n β : ℝ) + 1) ^ (n - 1)) / (2 * (2 * n + 1)) := by
          rw [div_div]; ring_nf
      _ ≤ Real.log sd.ρ / (2 * (2 * n + 1)) := div_le_div_of_nonneg_right hlog hK2.le
  have hΛ0 : (0 : ℝ) < Caps.LamN n β := by linarith
  have hrlo : (0 : ℝ) < 1 / ((Caps.LamN n β : ℝ) ^ 2 * cC n β ^ n) := by
    have := cC_pos n β; positivity
  exact CertStage.sum_le_cap (hne k).1 (hne k).2 hu hE hrlo hK (by rw [hratio]; exact hrb.1)
    (by rw [hratio]; exact hrb.2) (hBn_closedS β D hn hδ)

end QuiverMutation.SkewSel
