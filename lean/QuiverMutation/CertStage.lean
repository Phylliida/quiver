import QuiverMutation.SeedRun
import QuiverMutation.Gset
import QuiverMutation.TheoremA
import QuiverMutation.Checker
import QuiverMutation.Q1Axis
import QuiverMutation.AdjDescent.Slice
import QuiverMutation.UserImpl.Yes
import QuiverMutation.Certexists
import QuiverMutation.Gstar

/-!
# The certificate stage after the computable ACCEL-R at a seed order

`seed_run` returns input-frame vectors `Γ''` with `L Γ'' i = w₀ e_{π i}`, but its statement leaves `w₀`
unconstrained. Here the run is re-derived (`Accel.accel_input_good_at`, `Accel.accel_input_affineF_at`: the
proofs of `accel_input_good` / `accel_input_affineF` with the chamber frame `w₀` of `gstar` as input), so
that `L Γ''` is the simple system of the chamber of `φ_u`, `u = A/(t^j)²`, with heights `≥ √u g_*`.

Main results (all with only the standard axioms):
* `cert_stage`: in the setting of `seed_run`, its conclusion plus `CertFacts` for `Γ''`: an order `π'`
  with upper unitriangular, obtuse Euler Gram matrix `Pᵀ U P` (`P = colMat (Γ'' ∘ π')`); the entry bound
  `|P⁻¹ c^m e_k| ≤ ρ^{|m|} · BnC n βin` for all `m ∈ ℤ`; and, under the `λ₊` test `StOk U (g sgn λ₊)`, a
  passing `Certificate.check (Uᵀ - U)` for `cert U P hU g' m τ` at every `m ∈ ℕ` with `cCⁿ ρ² < ρ^{2m}`
  (mirror: the `λ₋` test at `-m`). Also: `mStar n βin` satisfies the threshold, and some `m₀ ≤ mStar`
  satisfies it with `ρ^{m₀} BnC ≤ Rc n βin`. It is the instance of `cert_stage_gen` (the same statement with
  `CertFactsT` for an arbitrary threshold predicate on `m` implying the two sign comparisons
  `|λ₋| < ρ^{2m}|λ₊|`, `ρ²|λ₊| < ρ^{2m}|λ₋|`) at the threshold `cCⁿ ρ² < ρ^{2m}`
  (`SpecBounds/CertStageE.lean` uses the endpoint threshold).
* `cert_stage_plus`, `cert_stage_minus`: the headline forms at `±mStar`, and at `±m₀` with all certificate
  entries `≤ Rc n βin` (`matBox`).
* `size_mStar : Nat.size (mStar n β) ≤ 11 (n+1)³ (size β + 1)`,
  `size_Rc : Nat.size (Rc n β) ≤ 113 (n+1)⁵ (size β + 1)`.

Ingredients:
* `chamber_order`: the triangular order of the chamber basis comes from `SecFrame.sliceChamber` (via
  `simple_system_unique`); the Gram quiver is `relabel σ (secQ B k)`, whose Cartan matrix is `cartan B`
  relabelled, so `P⁻¹` maps real roots of `U + Uᵀ` to real roots of the Gram quiver. This replaces the
  `Reachable` hypothesis of `gset`/`theoremA` (which is not available for `Γ''`: moves preserve an
  exceptional-sequence structure that a chamber basis need not have relative to `(e_a)`).
* `gset_core`: Lemma `gset` with the real-root property as hypothesis, plus the coordinate bound
  `|x_i| h ≤ |ψ(c^m e_k)|` from sign coherence.
* `check_of_signs`: `theoremA_core` for `Uᵀ - U` (`companion (Uᵀ - U) = U`, labelling `1`) and
  `Certificate.check_complete`.
* the entry cap: `σλ₊ = κ ℓ⁺ ∘ L`, `σελ₋ = -κA ℓ⁻ ∘ L` (separating `j = 0, 1` in `psiF_phiU`), the per-vector
  cap of `Accel.caps_height` without cancellation (`sum_le_cap`), and the height floor of `gstar`.

A uniform polynomial-size entry bound at the exponent `mStar n βin` itself is impossible: the entries there
are `≥ ρ^{mStar} / 2^{poly}`, and `mStar` must be `≥ (Λ+1)^{n-1}` while `ρ` can be `≥ 2`. Hence the entry
bound is stated at the least threshold exponent `m₀ ≤ mStar`. See `docs/lean-ug/CERT-LEAN-NOTES.md`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

/-! ### ACCEL-R with the chamber frame as input -/

namespace Accel

/-- `accel_input_good` with the chamber frame `w` of `φ_u` given as input (in `accel_input_good` it is
the existential `w` of `gstar`, which the conclusion forgets). The proof is that of `accel_input_good`. -/
theorem accel_input_good_at {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ}
    {T U : Mat n} (hgram : Tᵀ * companion B * T = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (T *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => T *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (T *ᵥ v))
    {H : ℝ} (hHpos : 0 < H) (hH : ∀ a, |ev ψ (simple a)| ≤ H) {Bn : ℕ}
    (hBn : H ≤ η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn)
    {w : Mat n} (hw : IsW (cartan B) w) (hP : PosSys B (phiU sd u) = WPos B w)
    (hsimple : ∀ v, min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|) ≤
      ev (phiU sd u) (w *ᵥ simple v) / Real.sqrt u)
    (O' : Oracle ψ) {affM affM' : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)}
    (haff : ∀ S y Γ P, (affM S y (tr T Γ) P).val = tr T (affM' S y Γ P).val)
    (hAff : ∀ hmin : ℝ, 0 < hmin → (∀ β ∈ PosSys B (phiU sd u), hmin ≤ ev (phiU sd u) β) →
      ∀ (Γ0 : St B (phiU sd u)) (S : Finset (Fin n)) (y : Fin n), y ∉ S →
      (∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0) →
      (∀ i, ev (phiU sd u) (Γ0.1 i) ≤ hmin * Bn) → AffSpecH S y Γ0 (ev (phiU sd u) (Γ0.1 y)) (affM S y))
    {E Ub : ℕ} (hE : Bn * (n.factorial * (max 1 Bn) ^ n) ≤ E) (hUb : ∀ r < n, ubd r Bn ≤ Ub) :
    ∃ (Γ'' : Fin n → Vec n) (c : ℕ),
      (∃ π : Equiv.Perm (Fin n), ∀ i, T *ᵥ Γ'' i = w *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * Real.logb 2 Bn + 1) ∧
      ∀ budget, c ≤ budget →
        (accelC O' (U + Uᵀ) affM' (capOK E) E Ub budget Finset.univ
          (fun a => normPos ψ (simple a))).val.map Subtype.val = some (Γ'', budget - c) := by
  have hugen : ∀ x, tu sd x ≠ u := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  set g := min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|) with hgdef
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have hnu : 0 < nuLow n (wT n β) := by
    unfold nuLow
    have h1 : (0 : ℝ) < cBound n (wT n β) := by unfold cBound; positivity
    have h2 : (0 : ℝ) < max 1 (n * (1 + (wT n β : ℝ)) * (n.factorial * cBound n (wT n β) ^ n)) :=
      lt_max_of_lt_left one_pos
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact absurd i0.2 (by omega)
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
  have hly : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
  have hg : 0 < g := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos hnu hly))
  set h := Real.sqrt u * g with hhdef
  have hh : 0 < h := mul_pos hsu hg
  have hsimple' : ∀ i, h ≤ ev (phiU sd u) (w *ᵥ simple i) := fun i => by
    have := hsimple i
    rw [le_div_iff₀ hsu] at this
    rw [hhdef]; linarith [mul_comm g (Real.sqrt u)]
  have hgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  have hmle : ∀ β ∈ PosSys B (phiU sd u), h ≤ ev (phiU sd u) β := by
    rw [hP]; exact height_ge_of_simple hskew hh.le hsimple'
  set Γ0 : St B (phiU sd u) := ⟨fun a => T *ᵥ normPos ψ (simple a),
    TF.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgenL hη hu hugen hψ⟩
  have hH0 : ∀ a, ev (phiU sd u) (Γ0.1 a) ≤ H / η := fun a => by
    show ev (phiU sd u) (T *ᵥ normPos ψ (simple a)) ≤ H / η
    rw [le_div_iff₀ hη, mul_comm, ← hψ, ev_normPos]
    exact hH a
  have hBn' : H / η ≤ h * Bn := by
    rw [div_le_iff₀ hη]
    calc H ≤ η * h * Bn := hBn
      _ = h * Bn * η := by ring
  -- the frame change and the inverse of `T`
  have hF := frame_of hskew hup hgram hη hψ
  have hdetT : IsUnit T.det := by
    have h1 : U.det = 1 := det_eq_one_of_unitri hU
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri (companion_isUnitri B),
      mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hTinv : T⁻¹ * T = 1 := nonsing_inv_mul T hdetT
  -- the caps
  have hH' : ∀ a, |ev (phiU sd u) (T *ᵥ simple a)| ≤ H / η := fun a => by
    rw [le_div_iff₀ hη, ← abs_of_pos hη, ← abs_mul, mul_comm, ← hψ]
    exact hH a
  have hq : H / η / h ≤ Bn := by
    rw [div_le_iff₀ hh]; linarith [mul_comm h (Bn : ℝ)]
  have hE' : H / η / h * (n.factorial * (max 1 (H / η / h)) ^ n) ≤ E := by
    calc H / η / h * (n.factorial * (max 1 (H / η / h)) ^ n)
        ≤ (Bn : ℝ) * (n.factorial * (max 1 (Bn : ℝ)) ^ n) := by
          have h0 : 0 ≤ H / η / h := div_nonneg (div_nonneg hHpos.le hη.le) hh.le
          gcongr
      _ ≤ E := by exact_mod_cast hE
  have hcap := hcap_in hskew hgen hw hP hh hsimple' hTinv hroots hH' E hE'
  obtain ⟨Γ'', c, hπ, hc, hrun⟩ := accel_input_run hskew hgen hw hP hh hmle (H / η) hBn' hF hTinv O' haff E Ub
    hcap (fun Γ S y hy hS hH => hAff h hh hmle Γ S y hy hS fun i => (hH i).trans hBn') hUb Γ0 hH0
    (fun a => normPos ψ (simple a)) rfl
  refine ⟨Γ'', c, hπ, hc.trans ?_, hrun⟩
  -- the bound in terms of `B`
  have hL : L h (H / η) ≤ Real.logb 2 Bn := by
    unfold L
    have hq0 : 0 < H / η / h := div_pos (div_pos hHpos hη) hh
    exact Real.logb_le_logb_of_le (by norm_num) hq0 hq
  have hUs : (usum (fun r => ubd r Bn + 1) n : ℝ) ≤ n * (ubd n Bn + 1) := by
    exact_mod_cast usum_ubd_succ_le n Bn
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLnn : 0 ≤ (n : ℝ) * L h (H / η) + 1 := by
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · simp [hn0]
    · obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
      have hγ := hmle _ (Γ0.2.pos i)
      have : 0 ≤ L h (H / η) := L_nonneg hh (hγ.trans (hH0 i))
      positivity
  have h1 : (n : ℝ) * L h (H / η) ≤ n * Real.logb 2 Bn := mul_le_mul_of_nonneg_left hL hn
  calc (n : ℝ) * L h (H / η) + usum (fun r => ubd r Bn + 1) n * (n * L h (H / η) + 1)
      ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * L h (H / η) + 1) := by
        gcongr
    _ ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * Real.logb 2 Bn + 1) := by
        gcongr

/-- `accel_input_affineF` with the chamber frame `w` given as input. -/
theorem accel_input_affineF_at {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {β : ℕ}
    {T U : Mat n} (hgram : Tᵀ * companion B * T = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (T *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => T *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u δ : ℝ} (hη : 0 < η) (hu : 0 < u) (hδ : 0 < δ)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (tu sd x)|)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (T *ᵥ v))
    {H : ℝ} (hHpos : 0 < H) (hH : ∀ a, |ev ψ (simple a)| ≤ H) {Bn : ℕ}
    (hBn : H ≤ η * (Real.sqrt u * (min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|))) * Bn)
    {w : Mat n} (hw : IsW (cartan B) w) (hP : PosSys B (phiU sd u) = WPos B w)
    (hsimple : ∀ v, min δ 2 * Real.sqrt (nuLow n (wT n β) * |ellP sd ⬝ᵥ sd.yp|) ≤
      ev (phiU sd u) (w *ᵥ simple v) / Real.sqrt u)
    (O' : Oracle ψ) {X : ℕ} (hX : Bn ≤ 2 ^ X)
    {E Ub : ℕ} (hE : Bn * (n.factorial * (max 1 Bn) ^ n) ≤ E) (hUb : ∀ r < n, ubd r Bn ≤ Ub) :
    ∃ (Γ'' : Fin n → Vec n) (c : ℕ),
      (∃ π : Equiv.Perm (Fin n), ∀ i, T *ᵥ Γ'' i = w *ᵥ simple (π i)) ∧
      (c : ℝ) ≤ n * Real.logb 2 Bn + n * (ubd n Bn + 1) * (n * Real.logb 2 Bn + 1) ∧
      ∀ budget, c ≤ budget →
        (accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y X) (capOK E) E Ub budget
          Finset.univ (fun a => normPos ψ (simple a))).val.map Subtype.val = some (Γ'', budget - c) := by
  have hugen : ∀ x, tu sd x ≠ u := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  have hgen := phiU_generic' hskew hup hconn hwild sd hu hugen
  have haff : ∀ S y Γ P,
      (Affine.affMacroF (cartan B) (Oracle.ofSpec (phiU sd u)) S y X (tr T Γ) P).val =
        tr T (Affine.affMacroF (U + Uᵀ) O' S y X Γ P).val := fun S y Γ P =>
    Affine.affMacroF_tr (Oracle.ofSpec (phiU sd u)) O' (frame_of hskew hup hgram hη hψ) S y X Γ P
  have hXr : (Bn : ℝ) ≤ 2 ^ X := by exact_mod_cast hX
  exact accel_input_good_at hskew hup hconn hwild sd i0 hgram hU hroots hgenL hη hu hδ hgood hψ hHpos hH hBn
    hw hP hsimple O' (affM := fun S y => Affine.affMacroF (cartan B) (Oracle.ofSpec (phiU sd u)) S y X) haff
    (fun hmin hm hmle Γ0 S y hy hS hH0 => Affine.affMacroF_affSpecH_le _ hskew hgen Γ0 hy hS hm hmle
      fun i => (hH0 i).trans (mul_le_mul_of_nonneg_left hXr hm.le)) hE hUb

end Accel

namespace CertStage

/-! ### Linear-algebra helpers -/

/-- A row of `adj(μI - M)` is a left eigenvector of `M` for `μ` when `det(μI - M) = 0`. -/
lemma adj_row_eig {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (hdet : (scalar (Fin n) μ - M).det = 0)
    (r : Fin n) (x : Fin n → ℝ) :
    (fun a => adjugate (scalar (Fin n) μ - M) r a) ⬝ᵥ (M *ᵥ x) =
      μ * ((fun a => adjugate (scalar (Fin n) μ - M) r a) ⬝ᵥ x) := by
  set A := adjugate (scalar (Fin n) μ - M)
  have h : A * (scalar (Fin n) μ - M) = 0 := by
    rw [adjugate_mul (scalar (Fin n) μ - M), hdet, zero_smul]
  rw [Matrix.mul_sub] at h
  have e : A * scalar (Fin n) μ = μ • A := by
    rw [scalar_eq_smul_one, Matrix.mul_smul, Matrix.mul_one]
  rw [e] at h
  have h2 : A * M = μ • A := (sub_eq_zero.1 h).symm
  have hrow : (fun a => A r a) ᵥ* M = μ • fun a => A r a := by
    ext b
    have := congrFun (congrFun h2 r) b
    simpa [vecMul, dotProduct, mul_apply] using this
  rw [dotProduct_mulVec, hrow, smul_dotProduct, smul_eq_mul]

/-- A real number `μ` with an eigenvector of `toReal M` makes `det(μI - toReal M) = 0`. -/
lemma det_eq_zero_of_eig {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {y : Fin n → ℝ} (hy : M *ᵥ y = μ • y)
    (hy0 : y ≠ 0) : (scalar (Fin n) μ - M).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.1
  refine ⟨y, hy0, ?_⟩
  have : (scalar (Fin n) μ) *ᵥ y = μ • y := by
    ext i; simp [Matrix.scalar_apply, mulVec_diagonal]
  rw [sub_mulVec, this, hy, sub_self]

/-- For a sign-coherent integer vector `z` and weights `c_j ≥ h ≥ 0`: `|z_i| h ≤ |Σ z_j c_j|`. -/
lemma coord_le_of_signed {z : Vec n} (hsc : Nonneg z ∨ Nonpos z) {c : Fin n → ℝ} {h : ℝ} (h0 : 0 ≤ h)
    (hc : ∀ j, h ≤ c j) (i : Fin n) : |(z i : ℝ)| * h ≤ |∑ j, (z j : ℝ) * c j| := by
  rcases hsc with hnn | hnp
  · have hz : ∀ j, (0 : ℝ) ≤ z j := fun j => by exact_mod_cast hnn j
    have hterm : ∀ j ∈ Finset.univ, 0 ≤ (z j : ℝ) * c j := fun j _ => mul_nonneg (hz j) (h0.trans (hc j))
    have hs : (z i : ℝ) * c i ≤ ∑ j, (z j : ℝ) * c j := Finset.single_le_sum hterm (Finset.mem_univ i)
    rw [abs_of_nonneg (hz i), abs_of_nonneg (Finset.sum_nonneg hterm)]
    calc (z i : ℝ) * h ≤ (z i : ℝ) * c i := mul_le_mul_of_nonneg_left (hc i) (hz i)
      _ ≤ _ := hs
  · have hz : ∀ j, (z j : ℝ) ≤ 0 := fun j => by exact_mod_cast hnp j
    have hterm : ∀ j ∈ Finset.univ, (z j : ℝ) * c j ≤ 0 := fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (hz j) (h0.trans (hc j))
    have hs : ∑ j, (z j : ℝ) * c j ≤ (z i : ℝ) * c i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : ∑ j ∈ Finset.univ.erase i, (z j : ℝ) * c j ≤ 0 :=
        Finset.sum_nonpos fun j hj => hterm j (Finset.mem_of_mem_erase hj)
      linarith
    rw [abs_of_nonpos (hz i), abs_of_nonpos (Finset.sum_nonpos hterm)]
    have : (z i : ℝ) * c i ≤ (z i : ℝ) * h := mul_le_mul_of_nonpos_left (hc i) (hz i)
    nlinarith

/-- **Lemma `gset` without `Reachable`.** For a basis `P` with triangular Euler Gram matrix whose
coordinates of `c^m e_k` are real roots of the Gram quiver, and `ψ = θ λ₊ + λ₋` positive (`≥ h ≥ 0`) on
the columns of `P`: the coordinates are nonzero, sign-coherent with the sign of
`θ ρ^{2m} λ₊(e_k) + λ₋(e_k)`, and each is at most `|θ ρ^m λ₊(e_k) + ρ^{-m} λ₋(e_k)| / h` in size. -/
theorem gset_core {U : Mat n} (hU : IsUnitri U) {P : Mat n}
    (hG1 : IsUnitri (Pᵀ * U * P)) {ρ : ℝ} (hρ : 0 < ρ) {lp lm : Fin n → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = ρ⁻¹ * (lm ⬝ᵥ x))
    {θ h : ℝ} (h0 : 0 ≤ h) (hpos : ∀ a, h ≤ θ * (lp ⬝ᵥ vR (P *ᵥ simple a)) + lm ⬝ᵥ vR (P *ᵥ simple a))
    (hpos' : ∀ a, 0 < θ * (lp ⬝ᵥ vR (P *ᵥ simple a)) + lm ⬝ᵥ vR (P *ᵥ simple a))
    (m : ℤ) (k : Fin n)
    (hxr : IsRealRoot (cartan (quiverOfGram (Pᵀ * U * P))) (P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k))) :
    θ * ρ ^ (2 * m) * lp k + lm k ≠ 0 ∧
    (Nonneg (P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) ↔ 0 < θ * ρ ^ (2 * m) * lp k + lm k) ∧
    (Nonneg (P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) ∨ Nonpos (P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k))) ∧
    P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k) ≠ 0 ∧
    ∀ i, |((P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℝ)| * h ≤
      |θ * ρ ^ m * lp k + ρ ^ (-m) * lm k| := by
  set G := Pᵀ * U * P
  have hB0skew : IsSkew (quiverOfGram G) := quiverOfGram_isSkew G
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    have h2 : U.det = 1 := det_eq_one_of_unitri hU
    simp only [G, det_mul, det_transpose, h2, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hdetP
  set x := P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k) with hxdef
  have hPx : P *ᵥ x = coxPow hU m *ᵥ simple k := by
    rw [hxdef, mulVec_mulVec, hPP, one_mulVec]
  set ψ : Fin n → ℝ := θ • lp + lm
  have hψγ : ∀ a, ψ ⬝ᵥ vR (P *ᵥ simple a) = θ * (lp ⬝ᵥ vR (P *ᵥ simple a)) + lm ⬝ᵥ vR (P *ᵥ simple a) := by
    intro a
    simp only [ψ, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hψx : ψ ⬝ᵥ vR (P *ᵥ x) = ρ ^ (-m) * (θ * ρ ^ (2 * m) * lp k + lm k) := by
    rw [hPx, vR_mulVec]
    have hs : vR (simple k : Vec n) = Pi.single k 1 := by ext i; simp [vR, simple, Pi.single_apply]
    simp only [ψ, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [dot_coxPow hU hρ hlp, dot_coxPow hU (inv_pos.2 hρ) (l := lm) hlm, hs,
      dotProduct_single, dotProduct_single, mul_one, mul_one, _root_.inv_zpow']
    have e : ρ ^ (2 * m) = ρ ^ m * ρ ^ m := by rw [← zpow_add₀ hρ.ne']; ring_nf
    rw [e, _root_.zpow_neg]
    field_simp
  have hψx' : ψ ⬝ᵥ vR (P *ᵥ x) = θ * ρ ^ m * lp k + ρ ^ (-m) * lm k := by
    rw [hψx]
    have e : ρ ^ (2 * m) = ρ ^ m * ρ ^ m := by rw [← zpow_add₀ hρ.ne']; ring_nf
    rw [e, _root_.zpow_neg]
    have : ρ ^ m ≠ 0 := zpow_ne_zero _ hρ.ne'
    field_simp
  have hexp : ∀ z : Vec n, ψ ⬝ᵥ vR (P *ᵥ z) = ∑ i, (z i : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i)) := by
    intro z
    have hcol : ∀ i, vR (P *ᵥ simple i) = fun j => (P j i : ℝ) := by
      intro i; ext j; simp [vR, mulVec, dotProduct, simple, Pi.single_apply]
    simp_rw [hcol]
    simp only [dotProduct, vR, mulVec, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsc := realRoot_nonneg_or_nonpos _ hB0skew hxr
  have hne := realRoot_ne_zero hB0skew hxr
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := by by_contra hc; push Not at hc; exact hne (funext hc)
  have hsign : (Nonneg x → 0 < ψ ⬝ᵥ vR (P *ᵥ x)) ∧ (Nonpos x → ψ ⬝ᵥ vR (P *ᵥ x) < 0) := by
    constructor
    · intro hnn
      rw [hexp]
      have hterm : ∀ i ∈ Finset.univ, 0 ≤ ((x i : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i)) := fun i _ =>
        mul_nonneg (by exact_mod_cast hnn i) (by rw [hψγ]; exact (hpos' i).le)
      have hpos'' : 0 < ((x i0 : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i0)) :=
        mul_pos (by exact_mod_cast lt_of_le_of_ne (hnn i0) (Ne.symm hi0)) (by rw [hψγ]; exact hpos' i0)
      exact lt_of_lt_of_le hpos'' (Finset.single_le_sum hterm (Finset.mem_univ i0))
    · intro hnp
      rw [hexp]
      have hterm : ∀ i ∈ Finset.univ, ((x i : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i)) ≤ 0 := fun i _ =>
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnp i) (by rw [hψγ]; exact (hpos' i).le)
      have hneg : ((x i0 : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i0)) < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast lt_of_le_of_ne (hnp i0) hi0) (by rw [hψγ]; exact hpos' i0)
      calc ∑ i, ((x i : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i))
          ≤ ((x i0 : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i0)) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have hs : ∑ i ∈ Finset.univ.erase i0, ((x i : ℤ) : ℝ) * (ψ ⬝ᵥ vR (P *ᵥ simple i)) ≤ 0 :=
              Finset.sum_nonpos fun i hi => hterm i (Finset.mem_of_mem_erase hi)
            linarith
        _ < 0 := hneg
  have hρm : 0 < ρ ^ (-m) := zpow_pos hρ _
  have hkey : θ * ρ ^ (2 * m) * lp k + lm k ≠ 0 ∧
      (Nonneg x ↔ 0 < θ * ρ ^ (2 * m) * lp k + lm k) := by
    obtain ⟨h1, h2⟩ := hsign
    rw [hψx] at h1 h2
    rcases hsc with hnn | hnp
    · have := h1 hnn
      have hp : 0 < θ * ρ ^ (2 * m) * lp k + lm k := pos_of_mul_pos_right this hρm.le
      exact ⟨hp.ne', iff_of_true hnn hp⟩
    · have := h2 hnp
      have hn : θ * ρ ^ (2 * m) * lp k + lm k < 0 := by
        by_contra hc; push Not at hc; nlinarith
      refine ⟨hn.ne, iff_of_false (fun hnn => hne (funext fun i => le_antisymm (hnp i) (hnn i)))
        (not_lt.2 hn.le)⟩
  refine ⟨hkey.1, hkey.2, hsc, hne, fun i => ?_⟩
  rw [← hψx', hexp]
  exact coord_le_of_signed hsc h0 (fun j => by rw [hψγ]; exact hpos j) i

/-! ### The chamber basis in a triangular order -/

lemma mul_colMat (L : Mat n) (f : Fin n → Vec n) : L * colMat f = colMat (fun a => L *ᵥ f a) := by
  ext r c; simp [colMat, mulVec, dotProduct, mul_apply]

/-- **The input-frame chamber basis in a triangular order.** Let `w₀ Δ⁺` be the positive system of a
generic `φ_u` and let `L Γ_i = w₀ e_{π i}` (transport data `Lᵀ U₀ L = U`). Then for some order `π'` the
Euler Gram matrix `G = Pᵀ U P` of `P = (Γ_{π' a})_a` is upper unitriangular with nonpositive
off-diagonal entries (it is the slice chamber's, `SecFrame.sliceChamber`), and `P⁻¹` maps real roots of
`U + Uᵀ` to real roots of `cartan (quiverOfGram G)` (which is `cartan B` relabelled). No `Reachable`
hypothesis is involved. -/
theorem chamber_order {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {u : ℝ} (hu : 0 < u) (hugen : ∀ x, tu sd x ≠ u)
    {w0 : Mat n} (hw0 : IsW (cartan B) w0) (hP0 : PosSys B (phiU sd u) = WPos B w0)
    {L U : Mat n} (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    {Γ : Fin n → Vec n} {π : Equiv.Perm (Fin n)} (hΓ : ∀ i, L *ᵥ Γ i = w0 *ᵥ simple (π i)) :
    ∃ π' : Equiv.Perm (Fin n),
      IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) ∧
      (∀ a b, a < b → ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) a b ≤ 0) ∧
      ∀ v, IsRealRoot (U + Uᵀ) v →
        IsRealRoot (cartan (quiverOfGram ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π'))))
          ((colMat (Γ ∘ π'))⁻¹ *ᵥ v) := by
  have hS := isCartanLike_cartan hskew
  obtain ⟨k, w, hk, -, hwf, -, hP, -⟩ := axis_chamber hskew hup hconn hwild sd hu hugen
  set σs := Tuple.sort (secKey k) with hσs
  obtain ⟨⟨hw, hG1, hG2, -⟩, hq⟩ := hwf.sliceChamber hskew hup hk
  have hWP : WPos B w = WPos B w0 := hP.symm.trans hP0
  choose f hf using simple_system_unique hskew hw hw0 hWP
  obtain ⟨N, hN, hNw, hwN⟩ := hw.exists_inv hS
  have hfinj : Function.Injective f := by
    intro i i' h
    have h1 : w *ᵥ simple i = w *ᵥ simple i' := by rw [hf, hf, h]
    have h2 := congrArg (N *ᵥ ·) h1
    simp only [mulVec_mulVec, hNw, one_mulVec] at h2
    by_contra hne
    have h3 := congrFun h2 i
    simp [simple, Ne.symm hne] at h3
  set e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  set π' : Equiv.Perm (Fin n) := (σs.trans e).trans π.symm
  have hLΓ : ∀ a, L *ᵥ (Γ ∘ π') a = w *ᵥ simple (σs a) := by
    intro a
    simp only [Function.comp_apply, π', Equiv.trans_apply]
    rw [hΓ, Equiv.apply_symm_apply, hf]; rfl
  set P := colMat (Γ ∘ π') with hPdef
  set Psl := colMat fun a => w *ᵥ simple (σs a) with hPsl
  have hLP : L * P = Psl := by rw [mul_colMat]; congr 1; funext a; exact hLΓ a
  have hGeq : Pᵀ * U * P = Pslᵀ * companion B * Psl := by
    rw [← hgram, ← hLP, transpose_mul]; simp only [Matrix.mul_assoc]
  have hG1' : IsUnitri (Pᵀ * U * P) := by rw [hGeq]; exact hG1
  refine ⟨π', hG1', by rw [hGeq]; exact hG2, fun v hv => ?_⟩
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hLv := isRealRoot_transport hS hiso hroots hv
  set y := N *ᵥ (L *ᵥ v) with hy
  have hyr : IsRealRoot (cartan B) y := hN.isRealRoot hLv
  have hyr' := AdjDescent.isRealRoot_reindex hyr σs
  have hcart : cartan (quiverOfGram (Pᵀ * U * P)) = (cartan B).submatrix σs σs := by
    rw [hGeq, hq, AdjDescent.cartan_relabel_secQ]
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B) hU hgram
  have hPy : P *ᵥ (y ∘ σs) = v := by
    have h1 : Psl *ᵥ (y ∘ σs) = w *ᵥ y := AdjDescent.colMat_frame_mulVec w σs y
    have h2 : w *ᵥ y = L *ᵥ v := by rw [hy, mulVec_mulVec, hwN, one_mulVec]
    have h3 : L *ᵥ (P *ᵥ (y ∘ σs)) = L *ᵥ v := by rw [mulVec_mulVec, hLP, h1, h2]
    have h4 := congrArg (L⁻¹ *ᵥ ·) h3
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul L hdetL, Matrix.one_mul,
      one_mulVec] at h4
    exact h4
  have hdetP : IsUnit P.det := det_isUnit_of_gram hU hG1' rfl
  rw [hcart, ← hPy, mulVec_mulVec, nonsing_inv_mul P hdetP, one_mulVec]
  exact hyr'

/-! ### Scalar helpers -/

/-- Two values of `t^j` (`j = 0, 1`, `t > 1`) separate the two terms. -/
lemma separate {a b c d t : ℝ} (ht1 : 1 < t) (h0 : a + b = c + d)
    (h1 : t * a + t⁻¹ * b = t * c + t⁻¹ * d) : a = c ∧ b = d := by
  have ht : 0 < t := by linarith
  have hk : (a - c) * (t - t⁻¹) = 0 := by linear_combination h1 - t⁻¹ * h0
  have htt : t - t⁻¹ ≠ 0 := by
    have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht1
    linarith
  have hac : a = c := by
    rcases mul_eq_zero.1 hk with h | h
    · linarith
    · exact absurd h htt
  exact ⟨hac, by linarith⟩

/-- `|a| + u|b|` under the cap data (the per-vector bound of `Accel.caps_height`, without cancellation). -/
lemma sum_le_cap {a b u E Kmax rlo rhi D : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hu : 0 < u) (hE : 0 < E)
    (hrlo : 0 < rlo) (hK : |a * b| / E ≤ Kmax) (hr1 : rlo ≤ u * |b| / |a|) (hr2 : u * |b| / |a| ≤ rhi)
    (hD : Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi) ≤ D) :
    |a| + u * |b| ≤ Real.sqrt u * Real.sqrt E * D := by
  have hA : 0 < |a| := abs_pos.2 ha
  have hB : 0 < |b| := abs_pos.2 hb
  have hr : 0 < u * |b| / |a| := by positivity
  have e1 : Real.sqrt u * Real.sqrt E * Real.sqrt (|a * b| / E) = Real.sqrt (u * |a| * |b|) := by
    rw [← Real.sqrt_mul hu.le, ← Real.sqrt_mul (by positivity), abs_mul]
    congr 1; field_simp
  have e2 : Real.sqrt (u * |a| * |b|) * (1 / Real.sqrt (u * |b| / |a|)) = |a| := by
    rw [mul_one_div, ← Real.sqrt_div' _ hr.le]
    rw [show u * |a| * |b| / (u * |b| / |a|) = |a| ^ 2 by field_simp]
    exact Real.sqrt_sq hA.le
  have e3 : Real.sqrt (u * |a| * |b|) * Real.sqrt (u * |b| / |a|) = u * |b| := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show u * |a| * |b| * (u * |b| / |a|) = (u * |b|) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  have hid : |a| + u * |b| = Real.sqrt u * Real.sqrt E * Real.sqrt (|a * b| / E) *
      (1 / Real.sqrt (u * |b| / |a|) + Real.sqrt (u * |b| / |a|)) := by
    rw [e1, mul_add, e2, e3]
  rw [hid]
  have hKa : Real.sqrt (|a * b| / E) ≤ Real.sqrt Kmax := Real.sqrt_le_sqrt hK
  have hsum : 1 / Real.sqrt (u * |b| / |a|) + Real.sqrt (u * |b| / |a|) ≤
      1 / Real.sqrt rlo + Real.sqrt rhi := by
    have h1 : 1 / Real.sqrt (u * |b| / |a|) ≤ 1 / Real.sqrt rlo :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hrlo) (Real.sqrt_le_sqrt hr1)
    have h2 : Real.sqrt (u * |b| / |a|) ≤ Real.sqrt rhi := Real.sqrt_le_sqrt hr2
    linarith
  have hpos1 : 0 ≤ 1 / Real.sqrt (u * |b| / |a|) + Real.sqrt (u * |b| / |a|) := by positivity
  calc Real.sqrt u * Real.sqrt E * Real.sqrt (|a * b| / E) *
        (1 / Real.sqrt (u * |b| / |a|) + Real.sqrt (u * |b| / |a|))
      ≤ Real.sqrt u * Real.sqrt E * Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi) := by
        gcongr
    _ = Real.sqrt u * Real.sqrt E * (Real.sqrt Kmax * (1 / Real.sqrt rlo + Real.sqrt rhi)) := by ring
    _ ≤ Real.sqrt u * Real.sqrt E * D := by gcongr

/-- `σ · sgn(σ x) = sgn x` for `σ = ±1`, `x ≠ 0`. -/
lemma sigma_sgn {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : x ≠ 0) :
    σ * (if 0 < (σ : ℝ) * x then (1 : ℤ) else -1) = sgnZ x := by
  unfold sgnZ
  rcases hσ with rfl | rfl
  · simp
  · have e : ((-1 : ℤ) : ℝ) * x = -x := by push_cast; ring
    rw [e]
    by_cases h : 0 < x
    · rw [if_neg (by linarith), if_pos h]; norm_num
    · have : x < 0 := lt_of_le_of_ne (not_lt.1 h) hx
      rw [if_pos (by linarith), if_neg h]; norm_num

lemma ev_phiU_split {B : Mat n} (sd : SpectralData B) (u : ℝ) (x : Vec n) :
    ev (phiU sd u) x = ev (ellP sd) x - u * ev (ellM sd) x := by
  simp only [phiU, pF, qF, ev, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-! ### The exponent: thresholds -/

/-- **The threshold at `mStar`.** From `ρ - 1 ≥ (Λ+1)^{1-n}` (Bernoulli). -/
lemma thr_of_ge {ρ Λ C : ℝ} {M : ℕ} (hρ1 : 1 < ρ) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ)
    (hρm1 : 1 ≤ (ρ - 1) * (Λ + 1) ^ (n - 1)) (hM : C ^ n * (Λ + 1) ^ (n - 1) ≤ M) :
    C ^ n * ρ ^ 2 < ρ ^ (2 * (M + 1)) := by
  have hρ0 : 0 < ρ := by linarith
  have hCn : 1 ≤ C ^ n := one_le_pow₀ hC
  have hb := one_add_mul_le_pow (a := ρ ^ 2 - 1) (by nlinarith) M
  rw [show 1 + (ρ ^ 2 - 1) = ρ ^ 2 by ring] at hb
  have hL : 0 ≤ (Λ + 1) ^ (n - 1) := by positivity
  have h1 : C ^ n ≤ (M : ℝ) * (ρ - 1) := by
    calc C ^ n = C ^ n * 1 := by ring
      _ ≤ C ^ n * ((ρ - 1) * (Λ + 1) ^ (n - 1)) := by gcongr
      _ = (C ^ n * (Λ + 1) ^ (n - 1)) * (ρ - 1) := by ring
      _ ≤ M * (ρ - 1) := by gcongr; linarith
  have h2 : (M : ℝ) * (ρ - 1) ≤ M * (ρ ^ 2 - 1) := by
    gcongr; nlinarith
  have h3 : C ^ n < (ρ ^ 2) ^ M := by linarith
  rw [show 2 * (M + 1) = 2 + 2 * M by ring, pow_add, pow_mul]
  have : 0 < ρ ^ 2 := by positivity
  nlinarith

/-- **A small threshold exponent.** The least `m₀` with `Cⁿ ρ² < ρ^{2 m₀}` has `ρ^{m₀} ≤ Λ² Cⁿ`. -/
lemma exists_small_thr {ρ Λ C : ℝ} {M : ℕ} (hρ1 : 1 < ρ) (hρΛ : ρ ≤ Λ) (hC : 1 ≤ C)
    (hthr : C ^ n * ρ ^ 2 < ρ ^ (2 * M)) :
    ∃ m0 ≤ M, C ^ n * ρ ^ 2 < ρ ^ (2 * m0) ∧ ρ ^ m0 ≤ Λ ^ 2 * C ^ n := by
  classical
  have hex : ∃ m, C ^ n * ρ ^ 2 < ρ ^ (2 * m) := ⟨M, hthr⟩
  have hρ0 : 0 < ρ := by linarith
  have hCn : 1 ≤ C ^ n := one_le_pow₀ hC
  refine ⟨Nat.find hex, Nat.find_min' hex hthr, Nat.find_spec hex, ?_⟩
  have hρ2 : ρ ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hρ0.le hρΛ 2
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]
    have : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1.le
    nlinarith
  · obtain ⟨m', hm'⟩ : ∃ m', Nat.find hex = m' + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hnot : ¬ C ^ n * ρ ^ 2 < ρ ^ (2 * m') := Nat.find_min hex (by omega)
    push Not at hnot
    rw [hm']
    have hx0 : 0 ≤ ρ ^ (m' + 1) := by positivity
    have hsq : (ρ ^ (m' + 1)) ^ 2 ≤ (ρ ^ 2 * C ^ n) ^ 2 := by
      have e : (ρ ^ (m' + 1)) ^ 2 = ρ ^ 2 * ρ ^ (2 * m') := by ring
      rw [e]
      have : 0 < ρ ^ 2 := by positivity
      calc ρ ^ 2 * ρ ^ (2 * m') ≤ ρ ^ 2 * (C ^ n * ρ ^ 2) := by gcongr
        _ = (ρ ^ 2) ^ 2 * C ^ n := by ring
        _ ≤ (ρ ^ 2) ^ 2 * C ^ n * C ^ n := by
            have : 0 ≤ (ρ ^ 2) ^ 2 * C ^ n := by positivity
            nlinarith
        _ = (ρ ^ 2 * C ^ n) ^ 2 := by ring
    have hle : ρ ^ (m' + 1) ≤ ρ ^ 2 * C ^ n := by
      have hy0 : 0 ≤ ρ ^ 2 * C ^ n := by positivity
      by_contra hc; push Not at hc; nlinarith
    calc ρ ^ (m' + 1) ≤ ρ ^ 2 * C ^ n := hle
      _ ≤ Λ ^ 2 * C ^ n := by gcongr

/-! ### The explicit exponent and entry cap -/

/-- **The explicit exponent** `mStar n β = cCⁿ (Λ+1)^{n-1} + 1`, `Λ = n(1+β)ⁿ`, `cC = n!(Λ+(1+β)ⁿ+1)ⁿ`. -/
def mStar (n β : ℕ) : ℕ := cCN n β ^ n * (Caps.LamN n β + 1) ^ (n - 1) + 1

/-- **The explicit entry cap** `Rc n β = Λ² cCⁿ · BnC n β`. -/
def Rc (n β : ℕ) : ℕ := Caps.LamN n β ^ 2 * cCN n β ^ n * Caps.BnC n β

theorem bd_mStar (n β : ℕ) : Caps.Bd n (Nat.size β) (mStar n β) 10 3 := by
  have hb0 := Caps.Bd.size n β
  have hCn : Caps.Bd n (Nat.size β) (cCN n β ^ n) 6 3 := (Caps.Bd.cCN' hb0).pow (m := n) (by omega)
  have hL : Caps.Bd n (Nat.size β) (Caps.LamN n β) 2 1 := Caps.Bd.lamN hb0
  have hL1 : Caps.Bd n (Nat.size β) ((Caps.LamN n β + 1) ^ (n - 1)) 3 2 :=
    hL.add_one.pow (m := n - 1) (by omega)
  have := (hCn.mul (hL1.mono le_rfl (by omega : 2 ≤ 3))).add_one
  unfold mStar
  exact this.mono (by norm_num) le_rfl

/-- `Nat.size (mStar n β) ≤ 11 (n+1)³ (size β + 1)`. -/
theorem size_mStar (n β : ℕ) : Nat.size (mStar n β) ≤ 11 * (n + 1) ^ 3 * (Nat.size β + 1) := by
  have h := bd_mStar n β
  unfold Caps.Bd at h
  rw [Nat.size_le]
  have hM := Caps.Bd.one_le_M n (Nat.size β) 3
  calc mStar n β ≤ 2 ^ (10 * ((n + 1) ^ 3 * (Nat.size β + 1))) := h
    _ < 2 ^ (11 * (n + 1) ^ 3 * (Nat.size β + 1)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

theorem bd_Rc (n β : ℕ) : Caps.Bd n (Nat.size β) (Rc n β) 112 5 := by
  have hb0 := Caps.Bd.size n β
  have hCn : Caps.Bd n (Nat.size β) (cCN n β ^ n) 6 3 := (Caps.Bd.cCN' hb0).pow (m := n) (by omega)
  have hL : Caps.Bd n (Nat.size β) (Caps.LamN n β) 2 1 := Caps.Bd.lamN hb0
  have hL2 : Caps.Bd n (Nat.size β) (Caps.LamN n β ^ 2) 4 5 := by
    have := (hL.mul hL).mono (c' := 4) (k' := 5) le_rfl (by omega)
    rwa [← pow_two] at this
  have := (hL2.mul (hCn.mono le_rfl (by omega : 3 ≤ 5))).mul (Caps.bd_BnC n β)
  unfold Rc
  exact this.mono (by norm_num) le_rfl

/-- `Nat.size (Rc n β) ≤ 113 (n+1)⁵ (size β + 1)`. -/
theorem size_Rc (n β : ℕ) : Nat.size (Rc n β) ≤ 113 * (n + 1) ^ 5 * (Nat.size β + 1) := by
  have h := bd_Rc n β
  unfold Caps.Bd at h
  rw [Nat.size_le]
  have hM := Caps.Bd.one_le_M n (Nat.size β) 5
  calc Rc n β ≤ 2 ^ (112 * ((n + 1) ^ 5 * (Nat.size β + 1))) := h
    _ < 2 ^ (113 * (n + 1) ^ 5 * (Nat.size β + 1)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-! ### Facts about the adjugate rows at a seed order -/

/-- The adjugate rows of the algorithm are left eigenvectors (their determinants vanish), `ρ ≤ Λ`,
`ρ - 1 ≥ (Λ+1)^{1-n}`, and every entry of the rows satisfies `cC^{1-n} ≤ |λ±(e_a)| ≤ cC` (extracted from
the proof of `Caps.caps_closed`). -/
theorem rows_facts {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a)) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin)
    {rp rm : Fin n}
    (hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0)
    (hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) :
    (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)).det = 0 ∧
    (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)).det = 0 ∧
    sd.ρ ≤ (Caps.LamN n βin : ℝ) ∧ 1 ≤ (sd.ρ - 1) * ((Caps.LamN n βin : ℝ) + 1) ^ (n - 1) ∧
    (∀ a, 1 ≤ |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a| *
        cC n βin ^ (n - 1) ∧
      |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a| ≤ cC n βin) ∧
    (∀ a, 1 ≤ |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a| *
        cC n βin ^ (n - 1) ∧
      |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a| ≤ cC n βin) := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  set c := reflProd (U + Uᵀ) simple with hc
  set Q' := quiverOfGram U with hQ'
  have hcU : companion Q' = U := companion_quiverOfGram hU
  have hβ' : ∀ i k, |Q' i k| ≤ βin := Caps.quiverOfGram_abs_le hβin
  have hcQ : reflProd (companion Q' + (companion Q')ᵀ) simple = c := by rw [hcU]
  have hdetL : IsUnit L.det := det_isUnit_of_gram (companion_isUnitri B) hU hgram
  have hcharp : (coxeter B).charpoly = c.charpoly := charpoly_eq_of_conj hdetL hcox
  have hρroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot (sd.ρ : ℂ) := by
    rw [← hcharp]; exact Caps.isRoot_of_eig sd.yp_eig (vec_ne_zero_of_pos hn sd.yp_pos)
  have hρiroot : (c.charpoly.map (algebraMap ℤ ℂ)).IsRoot ((sd.ρ⁻¹ : ℝ) : ℂ) := by
    rw [← hcharp]; exact Caps.isRoot_of_eig sd.ym_eig (vec_ne_zero_of_pos hn sd.ym_pos)
  have hΛ : sd.ρ ≤ (Caps.LamN n βin : ℝ) := by
    have hne : c.charpoly.map (algebraMap ℤ ℂ) ≠ 0 := ((Matrix.charpoly_monic c).map _).ne_zero
    have := cox_eigenvalue_le hβ' (z := (sd.ρ : ℂ)) (by rw [hcQ]; exact (Polynomial.mem_roots hne).2 hρroot)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    unfold Caps.LamN; push_cast; exact this
  have hρm1 : 1 ≤ (sd.ρ - 1) * ((Caps.LamN n βin : ℝ) + 1) ^ (n - 1) := by
    have := rho_sub_one_ge hβ' hρ1 (by
      rw [hcQ, ← hcharp, algebraMap_int_eq]; exact sd.isRoot)
    unfold Caps.LamN; push_cast; exact this
  have hcpR : (toReal (coxeter B)).charpoly = (toReal c).charpoly := by
    rw [show toReal (coxeter B) = (coxeter B).map (Int.castRingHom ℝ) from rfl,
      show toReal c = c.map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map, Matrix.charpoly_map, hcharp]
  have hdet1 : (scalar (Fin n) sd.ρ - toReal c).det = 0 := by
    rw [← Matrix.eval_charpoly, ← hcpR, Matrix.eval_charpoly]
    exact det_eq_zero_of_eig sd.yp_eig (vec_ne_zero_of_pos hn sd.yp_pos)
  have hdet2 : (scalar (Fin n) sd.ρ⁻¹ - toReal c).det = 0 := by
    rw [← Matrix.eval_charpoly, ← hcpR, Matrix.eval_charpoly]
    exact det_eq_zero_of_eig sd.ym_eig (vec_ne_zero_of_pos hn sd.ym_pos)
  have hne := Caps.ell_ne hskew hup hconn hwild sd hroots
  obtain ⟨⟨ap, hap⟩, -⟩ := Caps.adj_rows hskew hup hconn hwild sd hgram hU hcox rp
  obtain ⟨-, ⟨bm, hbm⟩⟩ := Caps.adj_rows hskew hup hconn hwild sd hgram hU hcox rm
  rw [← hc] at hap hbm
  have hap0 : ap ≠ 0 := by
    obtain ⟨a, ha⟩ := hp0; rw [hap] at ha; intro h; exact ha (by rw [h, zero_mul])
  have hbm0 : bm ≠ 0 := by
    obtain ⟨a, ha⟩ := hm0; rw [hbm] at ha; intro h; exact ha (by rw [h, zero_mul])
  refine ⟨hdet1, hdet2, hΛ, hρm1, fun a => ?_, fun a => ?_⟩
  · have h0 : adjugate (scalar (Fin n) sd.ρ - toReal c) rp a ≠ 0 := by
      rw [hap]; exact mul_ne_zero hap0 (hne a).1
    have := Caps.adj_entry_bounds hβ' (μ := sd.ρ) (by rw [hcQ]; exact hρroot) rp a
    rw [hcQ] at this
    exact ⟨this.2 h0, this.1⟩
  · have h0 : adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal c) rm a ≠ 0 := by
      rw [hbm]; exact mul_ne_zero hbm0 (hne a).2
    have := Caps.adj_entry_bounds hβ' (μ := sd.ρ⁻¹) (by rw [hcQ]; exact hρiroot) rm a
    rw [hcQ] at this
    exact ⟨this.2 h0, this.1⟩

/-! ### The certificate -/

/-- **The certificate built from an ordered basis `P` and the vectors `c^m e_k`**: the acyclic quiver
`B⁰ = quiverOfGram (Pᵀ U P)`, the rows `r_k = g · P⁻¹ c^m e_k` listed in the order `τ`, and the
labelling `τ`. It is checked against the input exchange matrix `Uᵀ - U`. -/
noncomputable def cert (U P : Mat n) (hU : IsUnitri U) (g m : ℤ) (τ : Equiv.Perm (Fin n)) :
    Certificate n :=
  ⟨quiverOfGram (Pᵀ * U * P), (fun k => g • (P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k))) ∘ τ, τ⟩

/-- **From signs to a passing certificate** (Theorem A, algorithmic form, without `Reachable`): if the
`P`-coordinates of `c^m e_k` are nonzero and sign-coherent, `StOk` holds for the signs of
`g P⁻¹ c^m e_k`, and `P⁻¹` maps real roots to real roots of the Gram quiver, then `cert` passes
`Certificate.check` for `Uᵀ - U` (with `U = U(Uᵀ - U, id)`). -/
theorem check_of_signs {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n} {π : Equiv.Perm (Fin n)}
    (hG1 : IsUnitri ((colMat (γ ∘ π))ᵀ * U * colMat (γ ∘ π)))
    (hG2 : ∀ a b, a < b → ((colMat (γ ∘ π))ᵀ * U * colMat (γ ∘ π)) a b ≤ 0)
    (hRR : ∀ v, IsRealRoot (U + Uᵀ) v →
      IsRealRoot (cartan (quiverOfGram ((colMat (γ ∘ π))ᵀ * U * colMat (γ ∘ π)))) ((colMat (γ ∘ π))⁻¹ *ᵥ v))
    (m g : ℤ) (hg : g = 1 ∨ g = -1)
    (hne : ∀ k, (colMat (γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k) ≠ 0)
    (hsc : ∀ k, Nonneg ((colMat (γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) ∨
      Nonpos ((colMat (γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
    (hst : StOk U (fun k => if Nonneg (g • ((colMat (γ ∘ π))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
      then 1 else -1)) :
    ∃ τ : Equiv.Perm (Fin n), (cert U (colMat (γ ∘ π)) hU g m τ).check (Uᵀ - U) = true := by
  have hB : IsSkew (Uᵀ - U) := UserImpl.isSkew_transpose_sub U
  have hUB : companionAt (Uᵀ - U) 1 = U := UserImpl.companion_transpose_sub hU
  have hcox : coxPow (companion_isUnitri (relabel 1 (Uᵀ - U))) m = coxPow hU m :=
    UserImpl.coxPow_congr _ _ hUB m
  set P := colMat (γ ∘ π) with hPdef
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P (det_isUnit_of_gram hU hG1 rfl)
  set r : Fin n → Vec n := fun k => g • (P⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) with hr
  have hS0 : IsCartanLike (cartan (quiverOfGram (Pᵀ * U * P))) := isCartanLike_cartan (quiverOfGram_isSkew _)
  obtain ⟨τ, hv⟩ := theoremA_core hB 1 (γ := γ) π (by rw [hUB]; exact hG1) (by rw [hUB]; exact hG2) m g hg r
    (fun k => by
      rw [hcox, ← hPdef]
      simp only [r, mulVec_smul]
      rw [mulVec_mulVec, hPP, one_mulVec])
    (fun k => by
      intro h0; apply hne k
      have := congrArg (g • ·) h0
      simp only [r, smul_smul, smul_zero] at this
      rcases hg with rfl | rfl <;> simpa using this)
    (fun k => by
      rcases hsc k with h | h <;> rcases hg with rfl | rfl
      · left; simpa [r] using h
      · right; intro i; simp only [r, Pi.smul_apply, smul_eq_mul]; linarith [h i]
      · right; simpa [r] using h
      · left; intro i; simp only [r, Pi.smul_apply, smul_eq_mul]; linarith [h i])
    (by rw [hUB]; exact hst)
    (fun k => by
      rw [hUB]
      exact smul_pm_isRealRoot hS0 hg (hRR _ ((isW_coxPow hU m).isRealRoot (.simple k))))
  refine ⟨τ, ?_⟩
  rw [hUB] at hv
  have hτ : τ.trans (1 : Equiv.Perm (Fin n)) = τ := by ext; simp
  rw [hτ] at hv
  exact Certificate.check_complete hv

/-- **What `cert_stage_gen` proves about the output `Γ` of the run**, at the order `U` with `ρ`, the entry
factor `Rb = BnC n βin`, a threshold predicate `Thr` on exponents and the adjugate rows `λ₊ = lamP`,
`λ₋ = lamM`: for some order `π'` of `Γ`, with `P = colMat (Γ ∘ π')`,
* `Pᵀ U P` is upper unitriangular with nonpositive off-diagonal entries;
* for every `m ∈ ℤ`, the `P`-coordinates of `c^m e_k` are at most `ρ^{|m|} · Rb`;
* if `StOk U (g · sgn λ₊)` for a sign `g` (the `λ₊` test), then at every `m ∈ ℕ` with `Thr m`,
  `cert U P hU g' m τ` passes `Certificate.check (Uᵀ - U)` for a sign `g'` and an order `τ`;
* likewise for the `λ₋` test at the exponent `-m`. -/
def CertFactsT (U : Mat n) (hU : IsUnitri U) (ρ Rb : ℝ) (Thr : ℕ → Prop) (lamP lamM : Fin n → ℝ)
    (Γ : Fin n → Vec n) : Prop :=
  ∃ π' : Equiv.Perm (Fin n),
    IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) ∧
    (∀ a b, a < b → ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) a b ≤ 0) ∧
    (∀ (m : ℤ) (k i : Fin n),
      |((((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| ≤ ρ ^ m.natAbs * Rb) ∧
    ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ (lamP k))) →
      ∀ m : ℕ, Thr m →
        ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
          (cert U (colMat (Γ ∘ π')) hU g' m τ).check (Uᵀ - U) = true) ∧
    ((∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun k => g * sgnZ (lamM k))) →
      ∀ m : ℕ, Thr m →
        ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
          (cert U (colMat (Γ ∘ π')) hU g' (-(m : ℤ)) τ).check (Uᵀ - U) = true)

/-- **What `cert_stage` proves about the output `Γ` of the run**: `CertFactsT` with the constant
`C = cC n βin` and the threshold `Cⁿ ρ² < ρ^{2m}`, i.e. for some order `π'` of `Γ`, with `P = colMat (Γ ∘ π')`,
* `Pᵀ U P` is upper unitriangular with nonpositive off-diagonal entries;
* for every `m ∈ ℤ`, the `P`-coordinates of `c^m e_k` are at most `ρ^{|m|} · Rb`;
* if `StOk U (g · sgn λ₊)` for a sign `g` (the `λ₊` test), then at every `m ∈ ℕ` with `Cⁿ ρ² < ρ^{2m}`,
  `cert U P hU g' m τ` passes `Certificate.check (Uᵀ - U)` for a sign `g'` and an order `τ`;
* likewise for the `λ₋` test at the exponent `-m`. -/
def CertFacts (U : Mat n) (hU : IsUnitri U) (ρ C Rb : ℝ) (lamP lamM : Fin n → ℝ) (Γ : Fin n → Vec n) :
    Prop :=
  CertFactsT U hU ρ Rb (fun m => C ^ n * ρ ^ 2 < ρ ^ (2 * m)) lamP lamM Γ

/-- `1 ≤ cC n β`. -/
lemma one_le_cC (n β : ℕ) : 1 ≤ cC n β := by
  unfold cC
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2 : (1 : ℝ) ≤ cBound n β ^ n := one_le_pow₀ (one_le_cBound n β)
  nlinarith

/-- **The two sign comparisons from `C^{1-n} ≤ |λ±(e_k)| ≤ C`** at an exponent with `Cⁿ ρ² < ρ^{2m}`:
`|λ₋| < ρ^{2m} |λ₊|` and `ρ² |λ₊| < ρ^{2m} |λ₋|`. -/
lemma sep_of_bounds {ρ C a b : ℝ} {m : ℕ} (hn : 0 < n) (hρ1 : 1 < ρ) (hC1 : 1 ≤ C)
    (ha : 1 ≤ |a| * C ^ (n - 1) ∧ |a| ≤ C) (hb : 1 ≤ |b| * C ^ (n - 1) ∧ |b| ≤ C)
    (hthr : C ^ n * ρ ^ 2 < ρ ^ (2 * m)) :
    |b| < ρ ^ (2 * m) * |a| ∧ ρ ^ 2 * |a| < ρ ^ (2 * m) * |b| := by
  have hC0 : 0 < C := by linarith
  have hCn : C ^ n = C * C ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : ∀ x : ℝ, 1 ≤ |x| * C ^ (n - 1) → 0 < |x| := fun x hx => by
    by_contra h; push Not at h
    rw [le_antisymm h (abs_nonneg _), zero_mul] at hx; linarith
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ1.le
  constructor
  · calc |b| ≤ C := hb.2
      _ ≤ C * (|a| * C ^ (n - 1)) := le_mul_of_one_le_right hC0.le ha.1
      _ = C ^ n * |a| := by rw [hCn]; ring
      _ ≤ C ^ n * ρ ^ 2 * |a| := by
          have h := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ C ^ n * |a|)
          linarith
      _ < ρ ^ (2 * m) * |a| := mul_lt_mul_of_pos_right hthr (hpos a ha.1)
  · calc ρ ^ 2 * |a| ≤ ρ ^ 2 * C := mul_le_mul_of_nonneg_left ha.2 (by positivity)
      _ ≤ ρ ^ 2 * (C ^ n * |b|) := by
          gcongr
          calc C ≤ C * (|b| * C ^ (n - 1)) := le_mul_of_one_le_right hC0.le hb.1
            _ = C ^ n * |b| := by rw [hCn]; ring
      _ = (C ^ n * ρ ^ 2) * |b| := by ring
      _ < ρ ^ (2 * m) * |b| := mul_lt_mul_of_pos_right hthr (hpos b hb.1)

/-! ### The certificate stage -/

/-- **The certificate stage at a seed order, for any threshold.** In the setting of `seed_run`, for a
threshold predicate `Thr` on exponents which implies the two sign comparisons `|λ₋(e_k)| < ρ^{2m} |λ₊(e_k)|`
and `ρ² |λ₊(e_k)| < ρ^{2m} |λ₋(e_k)|` for all adjugate rows `λ₊ = adj(ρI - Φ_in)_{r₊ ·}`,
`λ₋ = adj(ρ⁻¹I - Φ_in)_{r₋ ·}` that are nonzero:
* (exponent) the explicit `mStar n βin` passes the threshold `cCⁿ ρ² < ρ^{2 mStar}`, and some `m₀ ≤ mStar`
  passes it with `ρ^{m₀} · BnC n βin ≤ Rc n βin`;
* (run) the conclusion of `seed_run`, now with `w₀` the chamber frame of the functional;
* (certificate) `CertFactsT` for the returned `Γ''`, the order `U`, `Rb = BnC n βin`, `Thr` and the adjugate
  rows `λ₊`, `λ₋` of the algorithm. -/
theorem cert_stage_gen {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n} (hgram : Lᵀ * companion B * L = U)
    (hU : IsUnitri U) (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgenL : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) {βin : ℕ} (hβin : ∀ i k, |U i k| ≤ βin)
    (Thr : ℕ → Prop)
    (hThr : ∀ rp rm : Fin n,
      (∃ a, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp a ≠ 0) →
      (∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm a ≠ 0) →
      ∀ m, Thr m → ∀ k,
        |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k| <
          sd.ρ ^ (2 * m) * |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k| ∧
        sd.ρ ^ 2 * |adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k| <
          sd.ρ ^ (2 * m) * |adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k|) :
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
          CertFactsT U hU sd.ρ (Caps.BnC n βin) Thr
            (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k)
            (fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k) Γ'' := by
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hBs := fun μ i k => adjugate_scalar_sub_eq (reflProd (U + Uᵀ) simple) μ i k
  obtain ⟨⟨rp, hp0⟩, ⟨rm, hm0⟩⟩ := exists_nonzero_rows hskew hup hconn hwild sd hgram hU hcox
  obtain ⟨hdet1, hdet2, hΛ, hρm1, hbdP, hbdM⟩ :=
    rows_facts hskew hup hconn hwild sd hgram hU hcox hroots hβin hp0 hm0
  have hC1 : 1 ≤ cC n βin := one_le_cC n βin
  -- the exponent
  have hthr : cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * mStar n βin) := by
    have hΛ0 : (0 : ℝ) ≤ Caps.LamN n βin := Nat.cast_nonneg _
    have := thr_of_ge (M := cCN n βin ^ n * (Caps.LamN n βin + 1) ^ (n - 1)) hρ1 hC1 hΛ0 hρm1
      (by rw [cC_eq]; push_cast; exact le_rfl)
    unfold mStar; exact this
  have hsmall : ∃ m0 ≤ mStar n βin, cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m0) ∧
      sd.ρ ^ m0 * (Caps.BnC n βin : ℝ) ≤ Rc n βin := by
    obtain ⟨m0, hm0le, hm0thr, hm0bd⟩ := exists_small_thr hρ1 hΛ hC1 hthr
    refine ⟨m0, hm0le, hm0thr, ?_⟩
    unfold Rc; push_cast; rw [← cC_eq]
    have : (0 : ℝ) ≤ Caps.BnC n βin := Nat.cast_nonneg _
    calc sd.ρ ^ m0 * (Caps.BnC n βin : ℝ) ≤ ((Caps.LamN n βin : ℝ) ^ 2 * cC n βin ^ n) * Caps.BnC n βin := by
          gcongr
      _ = _ := by ring
  refine ⟨hthr, hsmall, ?_⟩
  -- the functional, as in `Caps.caps_closed_height`
  obtain ⟨σ, ε, κ, A, hσ, hε, hκ, hA, hψall⟩ :=
    psiF_phiU hskew hup hconn hwild sd hgram hU hcox hBs ht htq hp0 hm0
  obtain ⟨j, hj, hgood⟩ := exists_good_grid hskew hup sd hA ht htq
  obtain ⟨hwt, hne, Kmax, rlo, rhi, hrlo, hK, hr, hBn⟩ :=
    Caps.caps_closed hskew hup hconn hwild sd hgram hU hcox hBs ht htq hp0 hm0 hroots hβin hσ hε hκ hA hj
      (hψall j)
  have hη : 0 < t ^ j * κ := by positivity
  have hu : 0 < A / (t ^ j) ^ 2 := by positivity
  have hδ : 0 < Real.log sd.ρ / (2 * (2 * n + 1)) := by have := Real.log_pos hρ1; positivity
  obtain ⟨hH0, hH⟩ := Accel.caps_height hskew hup hconn hwild sd i0 hwt hgram hU hroots hgenL hη hu hδ
    hgood (hψall j) hne hrlo hK hr hBn
  obtain ⟨w0, hw0, hP0, hsimple0⟩ := gstar hskew hup hconn hwild sd i0 hwt hu hδ hgood
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨Γ'', c, ⟨π, hπ⟩, hc, hrun⟩ := Accel.accel_input_affineF_at hskew hup hconn hwild sd i0 hgram hU
    hroots hgenL hη hu hδ hgood (hψall j) hH0 hH le_rfl hw0 hP0 hsimple0 O' hX hE hUb
  refine ⟨w0, Γ'', c, ⟨π, hπ⟩, hc, hrun, ?_⟩
  -- the chamber basis in a triangular order
  have hugen : ∀ x, tu sd x ≠ A / (t ^ j) ^ 2 := fun x hx => by
    have := hgood x; rw [hx, sub_self, abs_zero] at this; linarith
  obtain ⟨π', hG1, hG2, hRR⟩ := chamber_order hskew hup hconn hwild sd hu hugen hw0 hP0 hgram hU hroots hπ
  -- the adjugate rows and the functional `ψ_g = θ λ₊' + λ₋'`
  obtain ⟨lamP, hlamP⟩ : ∃ f : Fin n → ℝ,
      f = fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k := ⟨_, rfl⟩
  obtain ⟨lamM, hlamM⟩ : ∃ f : Fin n → ℝ,
      f = fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k := ⟨_, rfl⟩
  rw [← hlamP, ← hlamM]
  have hlamPk : ∀ k, adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k = lamP k :=
    fun k => by rw [hlamP]
  have hlamMk : ∀ k, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k = lamM k :=
    fun k => by rw [hlamM]
  have hlamPe : ∀ x, lamP ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lamP ⬝ᵥ x) := by
    rw [hlamP]; exact adj_row_eig hdet1 rp
  have hlamMe : ∀ x, lamM ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ⁻¹ * (lamM ⬝ᵥ x) := by
    rw [hlamM]; exact adj_row_eig hdet2 rm
  have hbdP' : ∀ k, 1 ≤ |lamP k| * cC n βin ^ (n - 1) ∧ |lamP k| ≤ cC n βin := fun k => by
    rw [← hlamPk]; exact hbdP k
  have hbdM' : ∀ k, 1 ≤ |lamM k| * cC n βin ^ (n - 1) ∧ |lamM k| ≤ cC n βin := fun k => by
    rw [← hlamMk]; exact hbdM k
  have hlamPpos : ∀ k, 0 < |lamP k| := fun k => by
    by_contra h; push Not at h
    have h0 : |lamP k| = 0 := le_antisymm h (abs_nonneg _)
    have := (hbdP' k).1; rw [h0, zero_mul] at this; linarith
  have hlamMpos : ∀ k, 0 < |lamM k| := fun k => by
    by_contra h; push Not at h
    have h0 : |lamM k| = 0 := le_antisymm h (abs_nonneg _)
    have := (hbdM' k).1; rw [h0, zero_mul] at this; linarith
  have hsepT : ∀ m, Thr m → ∀ k, |lamM k| < sd.ρ ^ (2 * m) * |lamP k| ∧
      sd.ρ ^ 2 * |lamP k| < sd.ρ ^ (2 * m) * |lamM k| := fun m hm k => by
    rw [← hlamPk, ← hlamMk]; exact hThr rp rm hp0 hm0 m hm k
  have hσabs : |(σ : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  have hσεpm : σ * ε = 1 ∨ σ * ε = -1 := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
  have hσεabs : |((σ * ε : ℤ) : ℝ)| = 1 := by rcases hσεpm with h | h <;> simp [h]
  obtain ⟨lp, hlp_def⟩ : ∃ f : Fin n → ℝ, f = (σ : ℝ) • lamP := ⟨_, rfl⟩
  obtain ⟨lm, hlm_def⟩ : ∃ f : Fin n → ℝ, f = ((σ * ε : ℤ) : ℝ) • lamM := ⟨_, rfl⟩
  have hlpk : ∀ k, lp k = σ * lamP k := fun k => by rw [hlp_def]; rfl
  have hlmk : ∀ k, lm k = ((σ * ε : ℤ) : ℝ) * lamM k := fun k => by rw [hlm_def]; rfl
  have habs1 : ∀ k, |lp k| = |lamP k| := fun k => by rw [hlpk, abs_mul, hσabs, one_mul]
  have habs2 : ∀ k, |lm k| = |lamM k| := fun k => by rw [hlmk, abs_mul, hσεabs, one_mul]
  have hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lp ⬝ᵥ x) := fun x => by
    rw [hlp_def, smul_dotProduct, smul_dotProduct, hlamPe, smul_eq_mul, smul_eq_mul]; ring
  have hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ⁻¹ * (lm ⬝ᵥ x) := fun x => by
    rw [hlm_def, smul_dotProduct, smul_dotProduct, hlamMe, smul_eq_mul, smul_eq_mul]; ring
  -- the separation `σ λ₊ = κ ℓ⁺ ∘ L`, `σ ε λ₋ = -κ A ℓ⁻ ∘ L`
  have ht1 : 1 < t := by
    by_contra h; push Not at h
    have : t ^ (2 * n + 1) ≤ 1 := pow_le_one₀ ht.le h
    linarith
  have hsep : ∀ k, (σ : ℝ) * lamP k = κ * ev (ellP sd) (L *ᵥ simple k) ∧
      ((σ * ε : ℤ) : ℝ) * lamM k = -(κ * A * ev (ellM sd) (L *ᵥ simple k)) := by
    intro k
    have h0 := hψall 0 (simple k)
    have h1 := hψall 1 (simple k)
    rw [ev_smul_fun, ev_simple, Caps.psiF_split hBs htq rp rm ε 0 k, ev_phiU_split] at h0
    rw [ev_smul_fun, ev_simple, Caps.psiF_split hBs htq rp rm ε 1 k, ev_phiU_split] at h1
    rw [hlamPk, hlamMk] at h0 h1
    simp only [pow_zero, pow_one, inv_one, one_mul, mul_one, one_pow, div_one] at h0 h1
    have e : t * κ * (ev (ellP sd) (L *ᵥ simple k) - A / t ^ 2 * ev (ellM sd) (L *ᵥ simple k)) =
        t * (κ * ev (ellP sd) (L *ᵥ simple k)) + t⁻¹ * (-(κ * A * ev (ellM sd) (L *ᵥ simple k))) := by
      field_simp; ring
    refine separate ht1 ?_ ?_
    · push_cast; linear_combination h0
    · push_cast; linear_combination h1 + e
  -- the grid value
  have hψj := hψall j
  set s := t ^ j with hsdef
  have hs1 : 1 ≤ s := one_le_pow₀ ht1.le
  have hsρ : s ≤ sd.ρ := by rw [← htq]; exact pow_le_pow_right₀ ht1.le (by omega)
  have hs0 : 0 < s := by linarith
  set u := A / s ^ 2 with hudef
  have hψdef : ∀ v, ev ((σ : ℝ) • Exact.psiF (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε
      (2 * n + 1) j t) v = s * ev lp v + s⁻¹ * ev lm v := by
    intro v
    rw [hlp_def, hlm_def]
    simp only [ev_smul_fun]
    unfold ev
    simp only [Caps.psiF_split hBs htq rp rm ε j, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hlamPk, hlamMk, ← hsdef]; push_cast; ring
  have hψg : ∀ v : Vec n, s ^ 2 * (lp ⬝ᵥ vR v) + lm ⬝ᵥ vR v =
      s * ((s * κ) * ev (phiU sd u) (L *ᵥ v)) := by
    intro v
    rw [← hψj v, hψdef, ev_eq_dotProduct, ev_eq_dotProduct]
    field_simp
  -- the height floor of the chamber basis
  set g0 := min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 *
    Real.sqrt (nuLow n (wT n (wT n βin)) * |ellP sd ⬝ᵥ sd.yp|) with hg0
  have hnu : 0 < nuLow n (wT n (wT n βin)) := nuLow_pos n _ hn
  have hly : 0 < |ellP sd ⬝ᵥ sd.yp| := abs_pos.2 (ellP_yp_pos_comb hskew hup hconn hwild sd).ne'
  have hg0pos : 0 < g0 := mul_pos (lt_min hδ two_pos) (Real.sqrt_pos.2 (mul_pos hnu hly))
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  set hmin := s * ((s * κ) * (Real.sqrt u * g0)) with hhmin
  have hmin0 : 0 < hmin := by positivity
  have hpos : ∀ a, hmin ≤ s ^ 2 * (lp ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a)) +
      lm ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a) := by
    intro a
    rw [hψg, colMat_mulVec_simple, Function.comp_apply, hπ]
    have h1 := hsimple0 (π (π' a))
    rw [le_div_iff₀ hsu] at h1
    rw [hhmin]
    apply mul_le_mul_of_nonneg_left _ hs0.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [mul_comm g0 (Real.sqrt u)]
  have hpos' : ∀ a, 0 < s ^ 2 * (lp ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a)) +
      lm ⬝ᵥ vR (colMat (Γ'' ∘ π') *ᵥ simple a) := fun a => lt_of_lt_of_le hmin0 (hpos a)
  have hgs := fun (m : ℤ) k => gset_core hU hG1 hρ0 hlp hlm hmin0.le hpos hpos' m k
    (hRR _ ((isW_coxPow hU m).isRealRoot (.simple k)))
  -- the entry bound
  have hEnt : ∀ (m : ℤ) (k i : Fin n),
      |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| ≤
        sd.ρ ^ m.natAbs * Caps.BnC n βin := by
    intro m k i
    have hx := (hgs m k).2.2.2.2 i
    have hρm : sd.ρ ^ m ≤ sd.ρ ^ m.natAbs := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ hρ1.le Int.le_natAbs
    have hρm' : sd.ρ ^ (-m) ≤ sd.ρ ^ m.natAbs := by
      rw [← zpow_natCast, ← Int.natAbs_neg]; exact zpow_le_zpow_right₀ hρ1.le Int.le_natAbs
    have hzp : 0 < sd.ρ ^ m := zpow_pos hρ0 m
    have hzm : 0 < sd.ρ ^ (-m) := zpow_pos hρ0 (-m)
    have hs2 : 0 < s ^ 2 := by positivity
    have htri : |s ^ 2 * sd.ρ ^ m * lp k + sd.ρ ^ (-m) * lm k| ≤
        sd.ρ ^ m.natAbs * (s ^ 2 * |lamP k| + |lamM k|) := by
      calc |s ^ 2 * sd.ρ ^ m * lp k + sd.ρ ^ (-m) * lm k|
          ≤ |s ^ 2 * sd.ρ ^ m * lp k| + |sd.ρ ^ (-m) * lm k| := abs_add_le _ _
        _ = s ^ 2 * sd.ρ ^ m * |lamP k| + sd.ρ ^ (-m) * |lamM k| := by
            rw [abs_mul, abs_mul, abs_mul, habs1, habs2, abs_of_pos hs2, abs_of_pos hzp, abs_of_pos hzm]
        _ ≤ s ^ 2 * sd.ρ ^ m.natAbs * |lamP k| + sd.ρ ^ m.natAbs * |lamM k| := by gcongr
        _ = _ := by ring
    have hcap : s ^ 2 * |lamP k| + |lamM k| ≤ hmin * Caps.BnC n βin := by
      obtain ⟨h1, h2⟩ := hsep k
      have ha : |lamP k| = κ * |ev (ellP sd) (L *ᵥ simple k)| := by
        have := congrArg abs h1
        rwa [abs_mul, hσabs, one_mul, abs_mul, abs_of_pos hκ] at this
      have hb : |lamM k| = κ * A * |ev (ellM sd) (L *ᵥ simple k)| := by
        have := congrArg abs h2
        rwa [abs_mul, hσεabs, one_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hA] at this
      obtain ⟨hr1, hr2⟩ := hr k
      have hsum := sum_le_cap (hne k).1 (hne k).2 hu hly hrlo (hK k) hr1 hr2 hBn
      have hsqrt : Real.sqrt u * Real.sqrt |ellP sd ⬝ᵥ sd.yp| *
          (min (Real.log sd.ρ / (2 * (2 * n + 1))) 2 * Real.sqrt (nuLow n (wT n (wT n βin))) *
            (Caps.BnC n βin : ℝ)) = Real.sqrt u * g0 * Caps.BnC n βin := by
        rw [hg0, Real.sqrt_mul hnu.le]; ring
      rw [hsqrt] at hsum
      have hid : s ^ 2 * |lamP k| + |lamM k| = s ^ 2 * κ *
          (|ev (ellP sd) (L *ᵥ simple k)| + u * |ev (ellM sd) (L *ᵥ simple k)|) := by
        rw [ha, hb, hudef]; field_simp
      rw [hid, hhmin]
      calc s ^ 2 * κ * (|ev (ellP sd) (L *ᵥ simple k)| + u * |ev (ellM sd) (L *ᵥ simple k)|)
          ≤ s ^ 2 * κ * (Real.sqrt u * g0 * Caps.BnC n βin) := by gcongr
        _ = s * (s * κ * (Real.sqrt u * g0)) * Caps.BnC n βin := by ring
    have hfin : |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)) i : ℤ) : ℝ)| * hmin ≤
        sd.ρ ^ m.natAbs * Caps.BnC n βin * hmin := by
      calc _ ≤ _ := hx
        _ ≤ sd.ρ ^ m.natAbs * (s ^ 2 * |lamP k| + |lamM k|) := htri
        _ ≤ sd.ρ ^ m.natAbs * (hmin * Caps.BnC n βin) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right hfin hmin0
  refine ⟨π', hG1, hG2, hEnt, ?_, ?_⟩
  · -- the `λ₊` test
    rintro ⟨g, hg, hst⟩ m hthrm
    have hgσ : g * σ = 1 ∨ g * σ = -1 := by
      rcases hg with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
    have hbig : ∀ k, |lm k| < s ^ 2 * sd.ρ ^ (2 * (m : ℤ)) * |lp k| := by
      intro k
      rw [show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast, habs1, habs2]
      have hθ1 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
      calc |lamM k| < sd.ρ ^ (2 * m) * |lamP k| := (hsepT m hthrm k).1
        _ ≤ s ^ 2 * sd.ρ ^ (2 * m) * |lamP k| := by
            have : 0 ≤ sd.ρ ^ (2 * m) * |lamP k| := by positivity
            rw [mul_assoc]; exact le_mul_of_one_le_left this hθ1
    have hpat : (fun k => if Nonneg ((g * σ) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m *ᵥ simple k)))
        then (1 : ℤ) else -1) = fun k => g * sgnZ (lamP k) := by
      funext k
      obtain ⟨-, h2, h3, h4, -⟩ := hgs m k
      rw [pattern_smul h4 h3 hgσ h2]
      have hlam0 : lamP k ≠ 0 := abs_pos.1 (hlamPpos k)
      have e1 : (if 0 < s ^ 2 * sd.ρ ^ (2 * (m : ℤ)) * lp k + lm k then (1 : ℤ) else -1) =
          if 0 < (σ : ℝ) * lamP k then 1 else -1 := by
        rw [← hlpk]
        by_cases h : 0 < lp k
        · rw [if_pos ((pos_iff_of_big (hbig k)).2 h), if_pos h]
        · rw [if_neg (fun h' => h ((pos_iff_of_big (hbig k)).1 h')), if_neg h]
      rw [e1, mul_assoc, sigma_sgn hσ hlam0]
    have hst' : StOk U (fun k => if Nonneg ((g * σ) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ
        (coxPow hU m *ᵥ simple k))) then (1 : ℤ) else -1) := by rw [hpat]; exact hst
    obtain ⟨τ, hτ⟩ := check_of_signs hU hG1 hG2 hRR m (g * σ) hgσ (fun k => (hgs m k).2.2.2.1)
      (fun k => (hgs m k).2.2.1) hst'
    exact ⟨g * σ, τ, hgσ, hτ⟩
  · -- the `λ₋` test, at the exponent `-m`
    rintro ⟨g, hg, hst⟩ m hthrm
    have hgσ : g * (σ * ε) = 1 ∨ g * (σ * ε) = -1 := by
      rcases hg with rfl | rfl <;> rcases hσεpm with h | h <;> rw [h] <;> simp
    have hsmall : ∀ k, s ^ 2 * sd.ρ ^ (2 * (-(m : ℤ))) * |lp k| < |lm k| := by
      intro k
      have hz : sd.ρ ^ (2 * (-(m : ℤ))) = (sd.ρ ^ (2 * m))⁻¹ := by
        rw [show 2 * (-(m : ℤ)) = -((2 * m : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
      rw [hz, habs1, habs2]
      have hpow : 0 < sd.ρ ^ (2 * m) := by positivity
      have hθρ : s ^ 2 ≤ sd.ρ ^ 2 := pow_le_pow_left₀ hs0.le hsρ 2
      have key : s ^ 2 * |lamP k| < sd.ρ ^ (2 * m) * |lamM k| := by
        calc s ^ 2 * |lamP k| ≤ sd.ρ ^ 2 * |lamP k| := by gcongr
          _ < sd.ρ ^ (2 * m) * |lamM k| := (hsepT m hthrm k).2
      calc s ^ 2 * (sd.ρ ^ (2 * m))⁻¹ * |lamP k| = (s ^ 2 * |lamP k|) / sd.ρ ^ (2 * m) := by
            field_simp
        _ < |lamM k| := by rw [div_lt_iff₀ hpow]; linarith
    have hpat : (fun k => if Nonneg ((g * (σ * ε)) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ
        (coxPow hU (-(m : ℤ)) *ᵥ simple k))) then (1 : ℤ) else -1) = fun k => g * sgnZ (lamM k) := by
      funext k
      obtain ⟨-, h2, h3, h4, -⟩ := hgs (-(m : ℤ)) k
      rw [pattern_smul h4 h3 hgσ h2]
      have hlam0 : lamM k ≠ 0 := abs_pos.1 (hlamMpos k)
      have ht0 : 0 ≤ s ^ 2 * sd.ρ ^ (2 * (-(m : ℤ))) := by positivity
      have e1 : (if 0 < s ^ 2 * sd.ρ ^ (2 * (-(m : ℤ))) * lp k + lm k then (1 : ℤ) else -1) =
          if 0 < ((σ * ε : ℤ) : ℝ) * lamM k then 1 else -1 := by
        rw [← hlmk]
        by_cases h : 0 < lm k
        · rw [if_pos ((pos_iff_of_small ht0 (hsmall k)).2 h), if_pos h]
        · rw [if_neg (fun h' => h ((pos_iff_of_small ht0 (hsmall k)).1 h')), if_neg h]
      rw [e1, mul_assoc, sigma_sgn hσεpm hlam0]
    have hst' : StOk U (fun k => if Nonneg ((g * (σ * ε)) • ((colMat (Γ'' ∘ π'))⁻¹ *ᵥ
        (coxPow hU (-(m : ℤ)) *ᵥ simple k))) then (1 : ℤ) else -1) := by rw [hpat]; exact hst
    obtain ⟨τ, hτ⟩ := check_of_signs hU hG1 hG2 hRR (-(m : ℤ)) (g * (σ * ε)) hgσ
      (fun k => (hgs (-(m : ℤ)) k).2.2.2.1) (fun k => (hgs (-(m : ℤ)) k).2.2.1) hst'
    exact ⟨g * (σ * ε), τ, hgσ, hτ⟩

/-- **The certificate stage at a seed order.** In the setting of `seed_run`:
* (exponent) the explicit `mStar n βin` passes the threshold `cCⁿ ρ² < ρ^{2 mStar}`, and some `m₀ ≤ mStar`
  passes it with `ρ^{m₀} · BnC n βin ≤ Rc n βin`;
* (run) the conclusion of `seed_run`, now with `w₀` the chamber frame of the functional;
* (certificate) `CertFacts` for the returned `Γ''`, the order `U`, `C = cC n βin`, `Rb = BnC n βin` and the
  adjugate rows `λ₊ = adj(ρI - Φ_in)_{r₊ ·}`, `λ₋ = adj(ρ⁻¹I - Φ_in)_{r₋ ·}` of the algorithm.
(`cert_stage_gen` at the threshold `cCⁿ ρ² < ρ^{2m}`, via `cC^{1-n} ≤ |λ±(e_k)| ≤ cC`.) -/
theorem cert_stage {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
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
          CertFacts U hU sd.ρ (cC n βin) (Caps.BnC n βin)
            (fun k => adjugate (scalar (Fin n) sd.ρ - toReal (reflProd (U + Uᵀ) simple)) rp k)
            (fun k => adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k) Γ'' :=
  cert_stage_gen hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
    (fun m => cC n βin ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * m)) fun _ _ hp0 hm0 _ hm k =>
      have h := rows_facts hskew hup hconn hwild sd hgram hU hcox hroots hβin hp0 hm0
      sep_of_bounds (pos_of_spectralData sd) sd.one_lt (one_le_cC n βin) (h.2.2.2.2.1 k) (h.2.2.2.2.2 k) hm

/-! ### Headline forms -/

/-- **The certificate stage, `λ₊` test.** In the setting and with the conclusion of `seed_run`: if the
order passes the `λ₊` test `StOk U (g · sgn λ₊)` (`λ₊ = adj(ρI - Φ_in)_{r₊ ·}`, `g = ±1`), then for an
order `π'` of the returned `Γ''` with triangular Gram matrix, the certificate built from
`P = colMat (Γ'' ∘ π')` and the vectors `c^{mStar} e_k` passes `Certificate.check` for the input exchange
matrix `Uᵀ - U`; and so does the one at some exponent `m₀ ≤ mStar`, whose rows have all entries
`≤ Rc n βin`. -/
theorem cert_stage_plus {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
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
              (∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' (mStar n βin) τ).check (Uᵀ - U) = true) ∧
              ∃ m0 ≤ mStar n βin, ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' m0 τ).check (Uᵀ - U) = true ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' m0 τ).r ∈ matBox n (Rc n βin)) := by
  obtain ⟨hthr, ⟨m0, hm0le, hm0thr, hm0bd⟩, rp, rm, σ, ε, j, hσ, hε, hj, hrun⟩ :=
    cert_stage hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨w0, Γ'', c, hπ, hc, hrun', π', hG1, hG2, hEnt, hplus, -⟩ := hrun O' hX hE hUb
  refine ⟨w0, Γ'', c, hπ, hc, hrun', π', hG1, hG2, fun htest => ?_⟩
  obtain ⟨g', τ, hg', hτ⟩ := hplus htest (mStar n βin) hthr
  obtain ⟨g'', τ', hg'', hτ'⟩ := hplus htest m0 hm0thr
  refine ⟨⟨g', τ, hg', hτ⟩, m0, hm0le, g'', τ', hg'', hτ', ?_⟩
  rw [mem_matBox]; intro a i
  simp only [cert, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  have h := hEnt m0 (τ' a) i
  rw [Int.natAbs_natCast] at h
  have hg1 : |g''| = 1 := by rcases hg'' with rfl | rfl <;> simp
  rw [abs_mul, hg1, one_mul]
  have : |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU m0 *ᵥ simple (τ' a))) i : ℤ) : ℝ)| ≤ (Rc n βin : ℝ) :=
    h.trans hm0bd
  exact_mod_cast this

/-- **The certificate stage, `λ₋` test** (the mirror statement, at the exponents `-mStar` and `-m₀`). -/
theorem cert_stage_minus {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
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
                (adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal (reflProd (U + Uᵀ) simple)) rm k))) →
              (∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' (-(mStar n βin : ℤ)) τ).check (Uᵀ - U) = true) ∧
              ∃ m0 ≤ mStar n βin, ∃ (g' : ℤ) (τ : Equiv.Perm (Fin n)), (g' = 1 ∨ g' = -1) ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' (-(m0 : ℤ)) τ).check (Uᵀ - U) = true ∧
                (cert U (colMat (Γ'' ∘ π')) hU g' (-(m0 : ℤ)) τ).r ∈ matBox n (Rc n βin)) := by
  obtain ⟨hthr, ⟨m0, hm0le, hm0thr, hm0bd⟩, rp, rm, σ, ε, j, hσ, hε, hj, hrun⟩ :=
    cert_stage hskew hup hconn hwild sd i0 hgram hU hcox hroots hgenL ht htq hβin
  refine ⟨rp, rm, σ, ε, j, hσ, hε, hj, fun O' X E Ub hX hE hUb => ?_⟩
  obtain ⟨w0, Γ'', c, hπ, hc, hrun', π', hG1, hG2, hEnt, -, hminus⟩ := hrun O' hX hE hUb
  refine ⟨w0, Γ'', c, hπ, hc, hrun', π', hG1, hG2, fun htest => ?_⟩
  obtain ⟨g', τ, hg', hτ⟩ := hminus htest (mStar n βin) hthr
  obtain ⟨g'', τ', hg'', hτ'⟩ := hminus htest m0 hm0thr
  refine ⟨⟨g', τ, hg', hτ⟩, m0, hm0le, g'', τ', hg'', hτ', ?_⟩
  rw [mem_matBox]; intro a i
  simp only [cert, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  have h := hEnt (-(m0 : ℤ)) (τ' a) i
  rw [Int.natAbs_neg, Int.natAbs_natCast] at h
  have hg1 : |g''| = 1 := by rcases hg'' with rfl | rfl <;> simp
  rw [abs_mul, hg1, one_mul]
  have : |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU (-(m0 : ℤ)) *ᵥ simple (τ' a))) i : ℤ) : ℝ)| ≤
      (Rc n βin : ℝ) := h.trans hm0bd
  exact_mod_cast this

end CertStage

end QuiverMutation
