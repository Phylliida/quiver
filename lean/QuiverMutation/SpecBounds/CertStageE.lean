import QuiverMutation.CertStage
import QuiverMutation.SpecBounds.ExpBound
import QuiverMutation.McMullen.Main
import QuiverMutation.WildGap

/-!
# The certificate stage with the endpoint threshold (R15.3, "Exponent")

`CertStage.cert_stage` proves that the certificate passes at every exponent `m` with `cCⁿ ρ² < ρ^{2m}`; the least
such `m` is `Θ(n³ log β / log ρ)` (`cC ≈ Hⁿ`), bounded by `820 (n+1)³ (size β + 1)` (`least_thr_le_mGap`).
Here the threshold is replaced by the endpoint threshold `H^{3n} < ρ^{2m}`, `H = n!(2(βin+1))ⁿ`
(`Endpoint.endpoint_ratio`, Mahler measure), which is met at `m ≤ 7 n ⌈log₂ H⌉ ≤ 7 n² (size n + size βin + 1)`
by McMullen's bound `ρ ≥ λ_L` (and at `m ≤ 241 n ⌈log₂ H⌉` by the classification-free gap `ρ ≥ 1 + 1/231`).

* `cert_stage_E`: `cert_stage` with `CertFactsE` (threshold `H^{3n} < ρ^{2m}`), an instance of
  `CertStage.cert_stage_gen`;
* `cert_exp`: **some `m₀ ≤ 7 n ⌈log₂ H⌉` (also `≤ 241 n ⌈log₂ H⌉`) such that, under the `λ₊` test, the certificate
  at every exponent `m ≥ m₀` passes, and under the `λ₋` test, the one at every `−m`, `m ≥ m₀`, passes**;
* `least_cert_exp`: the least passing exponent (`λ₊` test: `m`; `λ₋` test: `−m`) is `≤ 7 n ⌈log₂ H⌉`.

(The former stand-alone proof of `cert_stage_E`, a copy of that of `cert_stage`, is retired to
`lean/old/SpecBounds/CertStageE.lean`.)
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace CertStage

/-- **`CertFacts` with the endpoint threshold**: as `CertStage.CertFacts`, but the certificate passes at every
`m` with `H^{3n} < ρ^{2m}` (`H = Endpoint.Hb n βin`) instead of `Cⁿ ρ² < ρ^{2m}`. -/
def CertFactsE (U : Mat n) (hU : IsUnitri U) (ρ H Rb : ℝ) (lamP lamM : Fin n → ℝ) (Γ : Fin n → Vec n) :
    Prop :=
  CertFactsT U hU ρ Rb (fun m => H ^ (3 * n) < ρ ^ (2 * m)) lamP lamM Γ

/-- **The two sign comparisons from the endpoint ratio bound** `|λ∓(e_k)| ≤ H^{3n-2} |λ±(e_k)|` and `ρ ≤ H`, at an
exponent with `H^{3n} < ρ^{2m}`: `|λ₋| < ρ^{2m} |λ₊|` and `ρ² |λ₊| < ρ^{2m} |λ₋|`. -/
lemma sep_of_ratio {ρ H a b : ℝ} {m : ℕ} (hn : 0 < n) (hρ0 : 0 < ρ) (hH1 : 1 ≤ H) (hHρ : ρ ≤ H)
    (ha : a ≠ 0) (hb : b ≠ 0) (h1 : |b| ≤ H ^ (3 * n - 2) * |a|) (h2 : |a| ≤ H ^ (3 * n - 2) * |b|)
    (hm : H ^ (3 * n) < ρ ^ (2 * m)) :
    |b| < ρ ^ (2 * m) * |a| ∧ ρ ^ 2 * |a| < ρ ^ (2 * m) * |b| := by
  constructor
  · calc |b| ≤ H ^ (3 * n) * |a| :=
          h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH1 (by omega)) (abs_nonneg _))
      _ < ρ ^ (2 * m) * |a| := mul_lt_mul_of_pos_right hm (abs_pos.2 ha)
  · calc ρ ^ 2 * |a| ≤ H ^ 2 * (H ^ (3 * n - 2) * |b|) :=
          mul_le_mul (pow_le_pow_left₀ hρ0.le hHρ 2) h2 (abs_nonneg _) (by positivity)
      _ = H ^ (3 * n) * |b| := by rw [← mul_assoc, ← pow_add]; congr 2; omega
      _ < ρ ^ (2 * m) * |b| := mul_lt_mul_of_pos_right hm (abs_pos.2 hb)

/-! ### The certificate stage -/

/-- **The certificate stage with the endpoint threshold (R15.3).** `CertStage.cert_stage` with `CertFacts`
replaced by `CertFactsE`: the certificates pass at every exponent `m` with `H^{3n} < ρ^{2m}`, where
`H = n!(2(βin+1))ⁿ`. This is `cert_stage_gen` at that threshold: the two sign comparisons
`|λ₋(e_k)| < ρ^{2m}|λ₊(e_k)|` and `ρ²|λ₊(e_k)| < ρ^{2m}|λ₋(e_k)|` follow from the endpoint bound
`Endpoint.endpoint_ratio` (`≤ H^{3n−2}`) and `ρ ≤ H` (`Endpoint.norm_root_le_Hb`) (`sep_of_ratio`). -/
theorem cert_stage_E {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * mStar n βin) ∧
    (∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 * (Caps.BnC n βin : ℝ) ≤ Rc n βin) ∧
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∀ (O' : Accel.Oracle ((σ : ℝ) •
          Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t))
        {X E Ub : ℕ}, Caps.BnC n βin ≤ 2 ^ X →
        Caps.BnC n βin * (n.factorial * (max 1 (Caps.BnC n βin)) ^ n) ≤ E →
        (∀ r < n, Accel.ubd r (Caps.BnC n βin) ≤ Ub) →
        ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
          (∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
          (c : ℝ) ≤ n * Real.logb 2 (Caps.BnC n βin) +
            n * (Accel.ubd n (Caps.BnC n βin) + 1) * (n * Real.logb 2 (Caps.BnC n βin) + 1) ∧
          (∀ budget, c ≤ budget →
            (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (Accel.capOK E) E Ub
              budget Finset.univ (fun a => normPos ((σ : ℝ) •
                Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t)
                  (simple a))).val.map Subtype.val = some (Γ'', budget - c)) ∧
          CertFactsE U hU sd.ρ (Endpoint.Hb n βin) (Caps.BnC n βin)
            (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k)
            (fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k) Γ'' :=
  cert_stage_gen hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
    (fun m => (Endpoint.Hb n βin : ℝ) ^ (3 * n) < sd.ρ ^ (2 * m)) fun rp rm hp0 hm0 m hm k => by
      obtain ⟨hdet1, hdet2, -, -, hbdP, hbdM⟩ :=
        rows_facts hskew hup hconn hwild sd hgram hU hcox hroots hβin hp0 hm0
      have hne : ∀ x : ℝ, 1 ≤ |x| * cC n βin ^ (n - 1) → x ≠ 0 := fun x hx h0 => by
        rw [h0, abs_zero, zero_mul] at hx; linarith
      exact sep_of_ratio (pos_of_spectralData sd) (by linarith [sd.one_lt]) (Endpoint.one_le_Hb_real n βin)
        ((le_abs_self _).trans ((le_max_right _ _).trans (Endpoint.norm_root_le_Hb hU hβin hdet1)))
        (hne _ (hbdP k).1) (hne _ (hbdM k).1)
        (Endpoint.endpoint_ratio hU hβin hdet1 hdet2 rp rm k (hne _ (hbdP k).1))
        (Endpoint.endpoint_ratio hU hβin hdet2 hdet1 rm rp k (hne _ (hbdM k).1)) hm

/-- **The certificate exponent (R15.3, "Exponent"; RESULTS "Polynomial certificate exponent").** In the setting
of `cert_stage` (wild connected acyclic `B`, seed order `U` with `|U_{ik}| ≤ βin`, `t^{2n+1} = ρ`), there is
`m₀ ≤ 7 n ⌈log₂ H⌉`, `H = n!(2(βin+1))ⁿ` (also `m₀ ≤ 241 n ⌈log₂ H⌉`, and `7 n ⌈log₂ H⌉ ≤ 7 n² (size n +
size βin + 1)`), such that for the run's output `Γ''` and an order `π'` with triangular obtuse Gram matrix:
under the `λ₊` test the certificate at every exponent `m ≥ m₀` passes `Certificate.check (Uᵀ - U)`, and under
the `λ₋` test the certificate at every exponent `−m`, `m ≥ m₀`, passes. -/
theorem cert_exp {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    ∃ m₀ : ℕ, m₀ ≤ 7 * n * Endpoint.bH n βin ∧ m₀ ≤ 241 * n * Endpoint.bH n βin ∧
      7 * n * Endpoint.bH n βin ≤ 7 * n ^ 2 * (Nat.size n + Nat.size βin + 1) ∧
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∀ (O' : Accel.Oracle ((σ : ℝ) •
          Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t))
        {X E Ub : ℕ}, Caps.BnC n βin ≤ 2 ^ X →
        Caps.BnC n βin * (n.factorial * (max 1 (Caps.BnC n βin)) ^ n) ≤ E →
        (∀ r < n, Accel.ubd r (Caps.BnC n βin) ≤ Ub) →
        ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
          (∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
          (c : ℝ) ≤ n * Real.logb 2 (Caps.BnC n βin) +
            n * (Accel.ubd n (Caps.BnC n βin) + 1) * (n * Real.logb 2 (Caps.BnC n βin) + 1) ∧
          (∀ budget, c ≤ budget →
            (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (Accel.capOK E) E Ub
              budget Finset.univ (fun a => normPos ((σ : ℝ) •
                Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t)
                  (simple a))).val.map Subtype.val = some (Γ'', budget - c)) ∧
          ∃ π' : Equiv.Perm (Fin n),
            IsUnitri ((colMat (Γ'' ∘ π'))ᵀ * U * colMat (Γ'' ∘ π')) ∧
            (∀ a b, a < b → ((colMat (Γ'' ∘ π'))ᵀ * U * colMat (Γ'' ∘ π')) a b ≤ 0) ∧
            ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ
                (adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k))) →
              ∀ m : ℕ, m₀ ≤ m → ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' m τ).check (Uᵀ - U) = true) ∧
            ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ
                (adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k))) →
              ∀ m : ℕ, m₀ ≤ m → ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' (-(m : ℤ)) τ).check (Uᵀ - U) = true) := by
  classical
  have hn : 1 ≤ n := pos_of_spectralData sd
  have hL : (1.1762 : ℝ) < sd.ρ :=
    McMullen.lehmer_bounds.1.trans_le (McMullen.SpectralData.rho_ge_lehmer hskew hup sd)
  have hG : 1 + 1 / 231 ≤ sd.ρ := SpectralData.rho_ge_gap hskew hup sd
  obtain ⟨hex, hle⟩ := Endpoint.least_ethr_le_poly (β := βin) hL hn
  obtain ⟨hex', hle'⟩ := Endpoint.least_ethr_le_gap (β := βin) hG hn
  have hmono : ∀ m, Nat.find hex ≤ m → (Endpoint.Hb n βin : ℝ) ^ (3 * n) < sd.ρ ^ (2 * m) := fun m hm =>
    (Nat.find_spec hex).trans_le (pow_le_pow_right₀ sd.one_lt.le (by omega))
  refine ⟨Nat.find hex, hle.1, hle', hle.2, ?_⟩
  obtain ⟨-, -, rp, rm, σ, ε, j, hσ, hε, hj, hrun⟩ :=
    cert_stage_E hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨w0, Γ'', c, hπ, hc, hrun', π', hG1, hG2, -, hplus, hminus⟩ := hrun O' hX hE hUb
  exact ⟨w0, Γ'', c, hπ, hc, hrun', π', hG1, hG2, fun htest m hm => hplus htest m (hmono m hm),
    fun htest m hm => hminus htest m (hmono m hm)⟩

/-- **The least certificate exponent is `≤ 7 n ⌈log₂ H⌉`** (`H = n!(2(βin+1))ⁿ`; `≤ 7 n² (size n + size βin + 1)`).
In the setting of `cert_stage`: for the run's output and a triangular obtuse order `π'`, under the `λ₊` test some
exponent `m` gives a passing certificate, and the least such `m` is `≤ 7 n ⌈log₂ H⌉`; under the `λ₋` test the
least `m` whose certificate at `−m` passes is `≤ 7 n ⌈log₂ H⌉`. -/
theorem least_cert_exp {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin) :
    ∃ (rp rm : Fin n) (σ ε : ℤ) (j : ℕ), (σ = 1 ∨ σ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ j ≤ 2 * n ∧
      ∀ (O' : Accel.Oracle ((σ : ℝ) •
          Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t))
        {X E Ub : ℕ}, Caps.BnC n βin ≤ 2 ^ X →
        Caps.BnC n βin * (n.factorial * (max 1 (Caps.BnC n βin)) ^ n) ≤ E →
        (∀ r < n, Accel.ubd r (Caps.BnC n βin) ≤ Ub) →
        ∃ (w0 : Mat n) (Γ'' : Fin n → Vec n) (c : ℕ),
          (∃ π : Equiv.Perm (Fin n), ∀ i, L *ᵥ Γ'' i = w0 *ᵥ simple (π i)) ∧
          (∀ budget, c ≤ budget →
            (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (Accel.capOK E) E Ub
              budget Finset.univ (fun a => normPos ((σ : ℝ) •
                Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (2 * n + 1) j t)
                  (simple a))).val.map Subtype.val = some (Γ'', budget - c)) ∧
          ∃ π' : Equiv.Perm (Fin n),
            IsUnitri ((colMat (Γ'' ∘ π'))ᵀ * U * colMat (Γ'' ∘ π')) ∧
            (∀ a b, a < b → ((colMat (Γ'' ∘ π'))ᵀ * U * colMat (Γ'' ∘ π')) a b ≤ 0) ∧
            ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ
                (adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k))) →
              ∃ m : ℕ, m ≤ 7 * n * Endpoint.bH n βin ∧
                (∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                  (cert U (colMat (Γ'' ∘ π')) hU g' m τ).check (Uᵀ - U) = true) ∧
                ∀ m' < m, ¬ ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                  (cert U (colMat (Γ'' ∘ π')) hU g' m' τ).check (Uᵀ - U) = true) ∧
            ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ
                (adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k))) →
              ∃ m : ℕ, m ≤ 7 * n * Endpoint.bH n βin ∧
                (∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                  (cert U (colMat (Γ'' ∘ π')) hU g' (-(m : ℤ)) τ).check (Uᵀ - U) = true) ∧
                ∀ m' < m, ¬ ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                  (cert U (colMat (Γ'' ∘ π')) hU g' (-(m' : ℤ)) τ).check (Uᵀ - U) = true) := by
  classical
  obtain ⟨m₀, hm₀, -, -, rp, rm, σ, ε, j, hσ, hε, hj, hrun⟩ :=
    cert_exp hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨w0, Γ'', c, hπ, -, hrun', π', hG1, hG2, hplus, hminus⟩ := hrun O' hX hE hUb
  refine ⟨w0, Γ'', c, hπ, hrun', π', hG1, hG2, fun htest => ?_, fun htest => ?_⟩
  · have h := hplus htest m₀ le_rfl
    have hex : ∃ m : ℕ, ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
        (cert U (colMat (Γ'' ∘ π')) hU g' m τ).check (Uᵀ - U) = true := ⟨m₀, h⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex h).trans hm₀, Nat.find_spec hex,
      fun m' hm' => Nat.find_min hex hm'⟩
  · have h := hminus htest m₀ le_rfl
    have hex : ∃ m : ℕ, ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
        (cert U (colMat (Γ'' ∘ π')) hU g' (-(m : ℤ)) τ).check (Uᵀ - U) = true := ⟨m₀, h⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex h).trans hm₀, Nat.find_spec hex,
      fun m' hm' => Nat.find_min hex hm'⟩

end CertStage

end QuiverMutation
