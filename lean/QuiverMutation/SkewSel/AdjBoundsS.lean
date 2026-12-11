import QuiverMutation.CapsClosed
import QuiverMutation.CertStage
import QuiverMutation.SkewSel.SizesS
import QuiverMutation.SkewSel.CapsS
import QuiverMutation.SkewSel.ConjugacyS

/-!
# Adjugate caps at a species seed order (`rows_facts`, `ρ` part)

* `adj_entry_boundsS`: for `Φ = coxUnitS B` (entries of `B` at most `β`) and an eigenvalue `μ` of `Φ`, every
  entry of `adj(μI − Φ)` is at most `cC n β`. A nonzero entry is at least `cC n β^{1−n}` (Liouville). This is
  `Caps.adj_entry_bounds` with the species entry and eigenvalue bounds of `SizesS`.
* `rows_factsS`: in the setting of `select_stageS` (`SeedHypsS`, spectral data of the acyclic seed `B0`), let
  `Φ_in = coxeterAtS B' σ` with entries of `B'` at most `β`. Then `det(ρI − Φ_in) = 0`, `ρ ≤ Λ`,
  `(ρ − 1)(Λ + 1)^{n−1} ≥ 1`, and for a row `r₊` of `adj(ρI − Φ_in)` with a nonzero entry, every entry `a`
  satisfies `cC^{1−n} ≤ |adj(ρI − Φ_in)_{r₊ a}| ≤ cC`. This is the `λ₊` part of `CertStage.rows_facts`.
-/

namespace QuiverMutation.SkewSel

open Matrix Polynomial

variable {n : ℕ}

/-- **Caps for the adjugate entries of the species Coxeter matrix.** -/
lemma adj_entry_boundsS {B : Mat n} {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) {μ : ℝ}
    (hμ : ((coxUnitS B).val.charpoly.map (algebraMap ℤ ℂ)).IsRoot (μ : ℂ)) (r a : Fin n) :
    |adjugate (scalar (Fin n) μ - toReal (coxUnitS B).val) r a| ≤ cC n β ∧
    (adjugate (scalar (Fin n) μ - toReal (coxUnitS B).val) r a ≠ 0 →
      1 ≤ |adjugate (scalar (Fin n) μ - toReal (coxUnitS B).val) r a| * cC n β ^ (n - 1)) := by
  set c := (coxUnitS B).val
  have htoR : c.map (algebraMap ℤ ℝ) = toReal c := by rw [algebraMap_int_eq]; rfl
  have hΛ : ∀ l : ℂ, (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ‖l‖ ≤ n * (1 + β) ^ n := by
    intro l hl
    have hne : c.charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic c).map _).ne_zero
    have := coxUnitS_eigenvalue_le hβ (z := l) ((mem_roots hne).2 hl)
    exact_mod_cast this
  have hA : ∀ i j, (|c i j| : ℝ) ≤ (1 + β) ^ n := by
    intro i j; exact_mod_cast coxUnitS_abs_le hβ i j
  have hc1 : (1 : ℝ) ≤ cBound n β := one_le_cBound n β
  have hcz : ‖(μ : ℂ)‖ + (1 + β) ^ n ≤ cBound n β := by
    unfold cBound; have := hΛ _ hμ; linarith
  set W : Matrix (Fin n) (Fin n) ℤ := fun i j => if i = r then (if j = a then 1 else 0) else 0
  have hN : (∑ i, ∑ j, (W i j : ℝ) * adjugate (scalar (Fin n) μ - c.map (algebraMap ℤ ℝ)) i j) =
      adjugate (scalar (Fin n) μ - toReal c) r a := by
    rw [htoR, Finset.sum_eq_single r, Finset.sum_eq_single a]
    · simp [W]
    · intro j _ hj; simp [W, hj]
    · simp
    · intro i _ hi; simp [W, hi]
    · simp
  have hW1 : (∑ i, ∑ j, (|W i j| : ℝ)) = 1 := by
    rw [Finset.sum_eq_single r, Finset.sum_eq_single a]
    · simp [W]
    · intro j _ hj; simp [W, hj]
    · simp
    · intro i _ hi; simp [W, hi]
    · simp
  have hcC1 : 1 ≤ cC n β := by
    unfold cC
    have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : (1 : ℝ) ≤ cBound n β ^ n := one_le_pow₀ hc1
    nlinarith
  constructor
  · have hup := norm_adjVal_le c W (z := (μ : ℂ)) hc1 hA hcz
    rw [adjVal_ofReal, hN, Complex.norm_real, Real.norm_eq_abs, hW1, one_mul] at hup
    exact hup
  · intro h0
    have hlow := adjVal_lower c W hμ (by rw [adjVal_ofReal, hN]; exact_mod_cast h0) hΛ
      (by positivity) hA
    rw [adjVal_ofReal, hN, Complex.norm_real, Real.norm_eq_abs, hW1, one_mul] at hlow
    have e : max 1 ((n.factorial : ℝ) * ((n : ℝ) * (1 + β) ^ n + (1 + β) ^ n + 1) ^ n) = cC n β := by
      exact max_eq_right hcC1
    rw [e] at hlow
    exact hlow

/-- **The `λ₊` adjugate row facts at a species seed order** (the `ρ` part of `CertStage.rows_facts`). -/
theorem rows_factsS {d0 d : Fin n → ℤ} {B0 B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (h0 : SignCohSym.IsSymz d0 B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) (hS : SeedHypsS d0 d B0 B' σ L) {β : ℕ} (hβ : ∀ i j, |B' i j| ≤ β) {rp : Fin n}
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)) rp a ≠ 0) :
    (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)).det = 0 ∧
    sd.ρ ≤ (Caps.LamN n β : ℝ) ∧ 1 ≤ (sd.ρ - 1) * ((Caps.LamN n β : ℝ) + 1) ^ (n - 1) ∧
    ∀ a, 1 ≤ |adjugate (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)) rp a| * cC n β ^ (n - 1) ∧
      |adjugate (scalar (Fin n) sd.ρ - toReal (coxeterAtS B' σ)) rp a| ≤ cC n β := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hβ' : ∀ i j, |relabel σ B' i j| ≤ β := fun i j => by simpa [relabel_apply] using hβ (σ i) (σ j)
  set c := coxeterAtS B' σ with hc
  have hcU : c = (coxUnitS (relabel σ B')).val := rfl
  have hcharp : (coxeter B0).charpoly = c.charpoly := charpoly_eq_of_conj hS.det hS.coxeter
  have hρroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot (sd.ρ : ℂ) := by
    rw [← hcharp]; exact Caps.isRoot_of_eig sd.yp_eig (vec_ne_zero_of_pos hn sd.yp_pos)
  have hΛ : sd.ρ ≤ (Caps.LamN n β : ℝ) := by
    have hne : c.charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic c).map _).ne_zero
    have := coxUnitS_eigenvalue_le hβ' (z := (sd.ρ : ℂ)) ((Polynomial.mem_roots hne).2 hρroot)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    unfold Caps.LamN; push_cast; exact this
  have hρm1 : 1 ≤ (sd.ρ - 1) * ((Caps.LamN n β : ℝ) + 1) ^ (n - 1) := by
    have := coxUnitS_rho_sub_one_ge hβ' hρ1 (by
      rw [← hcU, ← hcharp, algebraMap_int_eq]; exact sd.isRoot)
    unfold Caps.LamN; push_cast; exact this
  have hcpR : (toReal (coxeter B0)).charpoly = (toReal c).charpoly := by
    rw [show toReal (coxeter B0) = (coxeter B0).map (Int.castRingHom ℝ) from rfl,
      show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, Matrix.charpoly_map, hcharp]
  have hdet1 : (scalar (Fin n) sd.ρ - toReal c).det = 0 := by
    rw [← Matrix.eval_charpoly, ← hcpR, Matrix.eval_charpoly]
    exact CertStage.det_eq_zero_of_eig sd.yp_eig (vec_ne_zero_of_pos hn sd.yp_pos)
  obtain ⟨ap, hap⟩ := adj_rowsS h0 hup hconn hwild sd hS.det hS.coxeter rp
  have hap0 : ap ≠ 0 := by
    obtain ⟨a, ha⟩ := hp0; rw [hap] at ha; intro h; exact ha (by rw [h, zero_mul])
  refine ⟨hdet1, hΛ, hρm1, fun a => ?_⟩
  have hne0 : adjugate (scalar (Fin n) sd.ρ - toReal c) rp a ≠ 0 := by
    rw [hap]; exact mul_ne_zero hap0 (ell_neS h0 hup hconn hwild sd (hS.frame.2.1 a))
  have := adj_entry_boundsS hβ' (μ := sd.ρ) hρroot rp a
  exact ⟨this.2 hne0, this.1⟩

end QuiverMutation.SkewSel
