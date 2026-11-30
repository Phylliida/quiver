import QuiverMutation.UserImpl.SearchHalt
import QuiverMutation.Certexists
import QuiverMutation.TheoremA
import QuiverMutation.DecideExp

/-!
# A readable decision procedure for mutation-acyclicity: definitions, soundness, halting

`docs/lean-ug/READABLE-DECIDE-BLUEPRINT.md` (version 3: no descent). For a connected skew-symmetric `B`:

* **Box search** (`BoxYes`): some quiver reached from `B` by mutations inside the box `|b_ij| ≤ 2` is acyclic.
* **Certified orders** (`OrderCertifies B σ`). Let `U = U(B, σ)` be the companion at the order `σ` and let the
  program's spectral data exist at `U` (`SpecData`: Sage's asserts `EigenOK`, echelon eigenvectors, the eigenspace
  check `EigenLines`, and `v₊` with no zero entry). Let `ψ` be the beacon at Sage's parameter `s = sageS n`.
  * The candidates compatible with the start family form the finite set `Cand0 U ψ` (`cand0_finite`).
  * For a candidate `(N, S)` the rows `r_k = S c_U^m e_k` (`rowsAt`) are the coordinates of `c^m e_k` in the
    candidate basis (the columns of `S⁻¹`). Let `m*` be the first `m ≥ 0` at which every row is strictly
    sign-coherent with the pattern `± sgn v₊` (`IsFirstCoherent`); it exists (`exists_firstCoherent`).
  * The candidate **certifies** (`CandCertifies`) if for some `g = ±1` the rows `g r_k` at `m*` pass the test of
    Theorem A (`RowsCertify`: real roots of the candidate quiver `Q = quiverOfGram (1 − N)`, nonzero,
    sign-coherent, `StOk`). The order certifies if some candidate does.
* `ReadableYes B`: the box search succeeds or some order certifies.

Results of this file:
* `orderCertifies_sound` (**(S)**): a certified order proves `MutationAcyclic B` (Theorem A, `theoremA_core`, and the
  Speyer–Thomas seed `Certificate.Valid.exists_seed`). No descent and no reachability are used.
* `boxYes_sound`: a successful box search proves `MutationAcyclic B`.
* `cand0_finite'`, `exists_firstCoherent` (**(H)**): at every order with spectral data `Cand0` is finite and every
  candidate has its `m*` (`window_plus`: candidates are connected and wild with spectral radius `λ₊`).
-/

namespace QuiverMutation.Readable

open Matrix QuiverMutation.UserImpl QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### Definitions -/

/-- The program's spectral data at `U`: Sage's eigen data with its asserts, echelonized, the eigenspace check, and
`v₊` with no zero entry. -/
def SpecData (U : Mat n) (lp lm : ℝ) (vp vm : Fin n → ℝ) : Prop :=
  EigenOK U lp lm vp vm ∧ IsEchelon vp ∧ IsEchelon vm ∧ EigenLines U lp lm vp vm ∧ ∀ k, vp k ≠ 0

/-- The beacon at Sage's default parameter `s = sageS n`. -/
noncomputable def beacon (U : Mat n) (vp vm : Fin n → ℝ) : Fin n → ℝ := beaconOfR U (sageS n) vp vm

/-- The candidates compatible with the start family (finite: `cand0_finite'`). -/
def Cand0 (U : Mat n) (ψ : Fin n → ℝ) : Set (Mat n × Mat n) :=
  {p | IsCand U ψ p.1 p.2 ∧ CandOK p.2 (initFamily ψ)}

/-- The `k`-th row at time `m`: the coordinates `S c_U^m e_k` of `c_U^m e_k` in the candidate basis (the columns of
`S⁻¹`). -/
def rowsAt (U S : Mat n) (m : ℕ) (k : Fin n) : Vec n := S *ᵥ (coxU U ^ m *ᵥ simple k)

/-- At time `m` every row is strictly sign-coherent, with the sign pattern `± sgn v₊`. -/
def Coherent (U S : Mat n) (vp : Fin n → ℝ) (m : ℕ) : Prop :=
  ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ k i, 0 < (s * sgnZ (vp k)) * rowsAt U S m k i

/-- `m` is the first coherent time `m*`. -/
def IsFirstCoherent (U S : Mat n) (vp : Fin n → ℝ) (m : ℕ) : Prop :=
  Coherent U S vp m ∧ ∀ j < m, ¬ Coherent U S vp j

/-- The rows `g r_k` at time `m` pass the test of Theorem A (`theoremA_core`) for the candidate quiver
`quiverOfGram (1 − N)`: real roots, nonzero, sign-coherent, and `StOk` for their sign pattern. -/
def RowsCertify (U N S : Mat n) (m : ℕ) (g : ℤ) : Prop :=
  (g = 1 ∨ g = -1) ∧ (∀ k, IsRealRoot (cartan (quiverOfGram (1 - N))) (g • rowsAt U S m k)) ∧
    (∀ k, g • rowsAt U S m k ≠ 0) ∧
    (∀ k, Nonneg (g • rowsAt U S m k) ∨ Nonpos (g • rowsAt U S m k)) ∧
    StOk U (fun k => if Nonneg (g • rowsAt U S m k) then 1 else -1)

/-- The candidate `p = (N, S)` certifies: at the first coherent time `m*` the rows pass Theorem A's test. -/
def CandCertifies (U : Mat n) (vp : Fin n → ℝ) (p : Mat n × Mat n) : Prop :=
  ∃ m, IsFirstCoherent U p.2 vp m ∧ ∃ g : ℤ, RowsCertify U p.1 p.2 m g

/-- **The order `σ` certifies**: with some spectral data at `U = U(B, σ)`, some candidate compatible with the start
family certifies. -/
def OrderCertifies (B : Mat n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ), SpecData (companionAt B σ) lp lm vp vm ∧
    ∃ p ∈ Cand0 (companionAt B σ) (beacon (companionAt B σ) vp vm), CandCertifies (companionAt B σ) vp p

/-- **The box search succeeds**: the breadth-first search inside `|b_ij| ≤ 2` reaches an acyclic quiver. -/
def BoxYes (B : Mat n) : Prop := ∃ M ∈ reach 2 B, IsAcyclic M

/-- **The answer YES** of the readable procedure (connected case). -/
def ReadableYes (B : Mat n) : Prop := BoxYes B ∨ ∃ σ, OrderCertifies B σ

/-! ### Candidate bases -/

section Basis

variable {U : Mat n} {ψ : Fin n → ℝ} {N S : Mat n}

lemma colMat_cols (M : Mat n) : colMat (fun a => M *ᵥ simple a) = M := by
  ext i a; simp [colMat, mulVec, dotProduct, simple, Pi.single_apply]

/-- The Gram matrix of the candidate basis is `1 − N`. -/
lemma cand_gram (h : IsCand U ψ N S) : (S⁻¹)ᵀ * U * S⁻¹ = 1 - N := by
  have hS : IsUnit S.det := h.2.2.1
  rw [← h.2.2.2.1]
  have hT : (S⁻¹)ᵀ * Sᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv S hS, transpose_one]
  calc (S⁻¹)ᵀ * (Sᵀ * (1 - N) * S) * S⁻¹ = ((S⁻¹)ᵀ * Sᵀ) * (1 - N) * (S * S⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = 1 - N := by rw [hT, mul_nonsing_inv S hS, Matrix.one_mul, Matrix.mul_one]

lemma cand_obtuse (h : IsCand U ψ N S) : ∀ a b, a < b → (1 - N) a b ≤ 0 := fun a b hab => by
  simp only [Matrix.sub_apply, Matrix.one_apply, if_neg (ne_of_lt hab)]
  linarith [h.1 a b]

/-- The candidate quiver: `quiverOfGram (1 − N) = N − Nᵀ`. -/
lemma quiverOfGram_cand (h : IsCand U ψ N S) : quiverOfGram (1 - N) = quivN N := by
  ext a b
  simp only [quiverOfGram, quivN, Matrix.sub_apply, Matrix.one_apply, Matrix.transpose_apply]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_pos hab, if_neg (ne_of_lt hab), h.2.1 b a hab.le]; ring
  · simp
  · rw [if_neg (not_lt_of_gt hab), if_pos hab, if_neg (ne_of_lt hab), h.2.1 a b hab.le]

lemma coxPow_natCast {V : Mat n} (hV : IsUnitri V) (m : ℕ) : coxPow hV (m : ℤ) = coxU V ^ m := by
  rw [coxPow, zpow_natCast, Units.val_pow_eq_pow_val]; rfl

end Basis

/-! ### (S) Soundness -/

/-- A certifying candidate gives a valid Speyer–Thomas certificate, by Theorem A. -/
theorem candCertifies_sound {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)} {ψ vp : Fin n → ℝ}
    {p : Mat n × Mat n} (hp : IsCand (companionAt B σ) ψ p.1 p.2)
    (hc : CandCertifies (companionAt B σ) vp p) : MutationAcyclic B := by
  obtain ⟨N, S⟩ := p
  obtain ⟨m, -, g, hg, hroots, hne, hsc, hst⟩ := hc
  set U := companionAt B σ
  set γ : Fin n → Vec n := fun a => S⁻¹ *ᵥ simple a
  have hγ : colMat (γ ∘ (1 : Equiv.Perm (Fin n))) = S⁻¹ := colMat_cols S⁻¹
  have hG : (colMat (γ ∘ (1 : Equiv.Perm (Fin n))))ᵀ * U * colMat (γ ∘ (1 : Equiv.Perm (Fin n))) = 1 - N := by
    rw [hγ]; exact cand_gram hp
  have hS : IsUnit S.det := hp.2.2.1
  have hr : ∀ k, colMat (γ ∘ (1 : Equiv.Perm (Fin n))) *ᵥ (g • rowsAt U S m k) =
      g • (coxPow (companion_isUnitri (relabel σ B)) (m : ℤ) *ᵥ simple k) := by
    intro k
    rw [hγ, coxPow_natCast, mulVec_smul, rowsAt, mulVec_mulVec, nonsing_inv_mul S hS, one_mulVec]
    rfl
  obtain ⟨τ, hv⟩ := theoremA_core hB σ (γ := γ) 1 (by rw [hG]; exact cand_B_unitri hp)
    (by rw [hG]; exact cand_obtuse hp) m g hg (fun k => g • rowsAt U S m k) hr hne hsc hst
    (by rw [hG]; exact hroots)
  obtain ⟨ks, π, hks⟩ := hv.exists_seed
  simp only at hks
  rw [hG] at hks
  exact mutationAcyclic_of_mutateSeq (quiverOfGram_upper (cand_obtuse hp)).isAcyclic ks π hks

/-- **(S) A certified order proves mutation-acyclicity.** -/
theorem orderCertifies_sound {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)}
    (h : OrderCertifies B σ) : MutationAcyclic B := by
  obtain ⟨lp, lm, vp, vm, hd, p, hp, hc⟩ := h
  exact candCertifies_sound hB hp.1 hc

/-- **A successful box search proves mutation-acyclicity** (every element of `reach` is a mutation of `B`). -/
theorem boxYes_sound {B : Mat n} (h : BoxYes B) : MutationAcyclic B := by
  obtain ⟨M, hM, hac⟩ := h
  obtain ⟨l, rfl⟩ := exists_seq_of_mem_reach hM
  exact ⟨l, hac⟩

/-- **Soundness of the readable procedure.** -/
theorem readableYes_sound {B : Mat n} (hB : IsSkew B) (h : ReadableYes B) : MutationAcyclic B := by
  rcases h with h | ⟨σ, h⟩
  · exact boxYes_sound h
  · exact orderCertifies_sound hB h

/-! ### (H) Halting: finitely many candidates, each with a first coherent time -/

/-- **The candidates compatible with the start family are finitely many** (`cand0_finite`). -/
theorem cand0_finite' {U : Mat n} (hU : IsUnitri U) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (hd : SpecData U lp lm vp vm) : (Cand0 U (beacon U vp vm)).Finite :=
  cand0_finite hU hd.1 hd.2.2.2.1 (sageS_pos n) rfl

/-- **Every candidate has a first coherent time `m*`**: the candidate quiver is connected and wild with spectral
radius `λ₊` (`cand_connected`, `cand_wild`, `cand_rho`), so `window_plus` gives a coherent time, with the pattern
`± sgn v₊`. -/
theorem exists_firstCoherent {B : Mat n} {σ : Equiv.Perm (Fin n)} {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (hd : SpecData (companionAt B σ) lp lm vp vm) {p : Mat n × Mat n}
    (hp : IsCand (companionAt B σ) (beacon (companionAt B σ) vp vm) p.1 p.2) :
    ∃ m, IsFirstCoherent (companionAt B σ) p.2 vp m := by
  classical
  obtain ⟨N, S⟩ := p
  obtain ⟨he, -, -, hchk, hnz⟩ := hd
  set U := companionAt B σ
  have hU : IsUnitri U := companion_isUnitri _
  have hq := quiverOfGram_cand hp
  have hG2 := cand_obtuse hp
  have hconnQ : IsConnected (quiverOfGram (1 - N)) := by
    rw [hq]; exact cand_connected hU he hchk (sageS_pos n) rfl hp
  have hwildQ : IsWild (quiverOfGram (1 - N)) := by rw [hq]; exact cand_wild hU hp he
  obtain ⟨sdQ⟩ := spectralData_nonempty (quiverOfGram_isSkew _) (quiverOfGram_upper hG2) hconnQ hwildQ
  obtain ⟨sd⟩ := spectralData_nonempty (quivN_skew N) (quivN_upper hp) (hq ▸ hconnQ) (hq ▸ hwildQ)
  have hρ : sdQ.ρ = lp := (rho_eq_of_coxPoly_eq (by rw [hq]) sdQ sd).trans (cand_rho hU hp he sd)
  have hlam : ∀ x, vp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sdQ.ρ * (vp ⬝ᵥ x) := by
    intro x
    have h1 : vp ᵥ* coxR U = lp • vp := eigOK_vp hU he
    rw [dotProduct_mulVec, show toReal (reflProd (U + Uᵀ) simple) = coxR U from rfl, h1, smul_dotProduct,
      smul_eq_mul, hρ]
  set γ : Fin n → Vec n := fun a => S⁻¹ *ᵥ simple a
  have hγ : colMat (γ ∘ (1 : Equiv.Perm (Fin n))) = S⁻¹ := colMat_cols S⁻¹
  have hG : (colMat (γ ∘ (1 : Equiv.Perm (Fin n))))ᵀ * U * colMat (γ ∘ (1 : Equiv.Perm (Fin n))) = 1 - N := by
    rw [hγ]; exact cand_gram hp
  obtain ⟨m0, s0, hs0, hwin⟩ :=
    window_plus σ 1 hG (cand_B_unitri hp) hG2 hconnQ hwildQ sdQ hlam hnz
  have hcoh : ∃ m, Coherent U S vp m := by
    refine ⟨m0, s0, hs0, fun k i => ?_⟩
    have := hwin m0 le_rfl k i
    rwa [hγ, nonsing_inv_nonsing_inv S hp.2.2.1, coxPow_natCast] at this
  exact ⟨Nat.find hcoh, Nat.find_spec hcoh, fun j hj => Nat.find_min hcoh hj⟩

end QuiverMutation.Readable
