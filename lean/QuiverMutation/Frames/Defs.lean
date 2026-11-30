import QuiverMutation.SmallWild
import QuiverMutation.SeedOrder

/-!
# Decidability via frames modulo Coxeter shift (v4): definitions, soundness, completeness

`docs/lean-ug/FRAMES-DECIDE-BLUEPRINT.md`. For a quiver `B`, an order `σ` and a target quiver `Q` (upper labelled):

* `IsFrame U Q L`: `L` is integral with `Lᵀ (companion Q) L = U` (here `U = companionAt B σ`) and its columns are real
  roots of `cartan Q`.
* `frameRow B σ L m k = L c_U^m e_k` (`m ∈ ℤ`), which is `Φ^m (L e_k)` for a frame (`frameRow_eq`, `Φ = coxeter Q`).
* `RowsOK B σ Q L m g`: the rows `g • frameRow … m k` pass the test of Theorem A (`theoremA_core`) for the basis
  `L⁻¹`, whose Gram matrix is `companion Q`: real roots of `cartan Q`, nonzero, sign-coherent, and `StOk` for their
  sign pattern. `OrbitCertifies B σ Q L`: `RowsOK` for some `m ∈ ℤ` and `g`.

Results:
* `orbitCertifies_sound` (**(S)**): a certifying frame proves `MutationAcyclic B` (`theoremA_core`, then the
  Speyer–Thomas seed `Certificate.Valid.exists_seed`).
* `seed_frame` (**(C)**): if `mutateSeq ks B₀ = relabel π B` with `B₀` upper labelled, the `c`-vectors of the seed at
  its seed order (`seedOrder`) form a frame with target `B₀` that certifies at `m = 0`, `g = 1`.
* The Coxeter shift: `phiPow Q j * L` is again a frame (`isFrame_shift`), and its rows are those of `L` shifted by
  `j` (`frameRow_shift`), so certification is shift invariant (`orbitCertifies_shift`).
-/

namespace QuiverMutation.Frames

open Matrix

variable {n : ℕ}

/-! ### Definitions -/

/-- **A frame** of `U` with target `Q`. -/
def IsFrame (U Q L : Mat n) : Prop :=
  Lᵀ * companion Q * L = U ∧ ∀ k, IsRealRoot (cartan Q) (L *ᵥ simple k)

/-- `c_U^m` for `U = U(B, σ)`, `m ∈ ℤ`. -/
def cpow (B : Mat n) (σ : Equiv.Perm (Fin n)) (m : ℤ) : Mat n := coxPow (companion_isUnitri (relabel σ B)) m

/-- The Coxeter shift `Φ^m` of the target `Q`, `m ∈ ℤ`. -/
def phiPow (Q : Mat n) (m : ℤ) : Mat n := coxPow (companion_isUnitri Q) m

/-- The `k`-th row of `L` at time `m`: the coordinates `L c_U^m e_k` of `c_U^m e_k` in the basis `L⁻¹`. -/
def frameRow (B : Mat n) (σ : Equiv.Perm (Fin n)) (L : Mat n) (m : ℤ) (k : Fin n) : Vec n :=
  L *ᵥ (cpow B σ m *ᵥ simple k)

/-- The rows `g • frameRow … m k` pass the test of Theorem A for the target `Q`. -/
def RowsOK (B : Mat n) (σ : Equiv.Perm (Fin n)) (Q L : Mat n) (m g : ℤ) : Prop :=
  (g = 1 ∨ g = -1) ∧ (∀ k, IsRealRoot (cartan Q) (g • frameRow B σ L m k)) ∧
    (∀ k, g • frameRow B σ L m k ≠ 0) ∧
    (∀ k, Nonneg (g • frameRow B σ L m k) ∨ Nonpos (g • frameRow B σ L m k)) ∧
    StOk (companionAt B σ) (fun k => if Nonneg (g • frameRow B σ L m k) then 1 else -1)

/-- **The orbit of the frame `L` certifies**: the rows pass Theorem A's test at some time `m ∈ ℤ`. -/
def OrbitCertifies (B : Mat n) (σ : Equiv.Perm (Fin n)) (Q L : Mat n) : Prop :=
  ∃ m g : ℤ, RowsOK B σ Q L m g

/-! ### Basic facts -/

lemma companion_obtuse {Q : Mat n} (hup : UpperLabelled Q) : ∀ a b, a < b → companion Q a b ≤ 0 := by
  intro a b hab
  simp only [companion, if_neg (ne_of_lt hab), if_pos hab]
  linarith [hup a b hab]

lemma IsFrame.det {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) :
    IsUnit L.det :=
  det_isUnit_of_gram (companion_isUnitri Q) (companion_isUnitri _) hL.1

/-- The Gram matrix of the basis `L⁻¹` is `companion Q`. -/
lemma IsFrame.gram_inv {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) :
    (L⁻¹)ᵀ * companionAt B σ * L⁻¹ = companion Q := by
  have hLL : L * L⁻¹ = 1 := mul_nonsing_inv L hL.det
  rw [← hL.1]
  calc (L⁻¹)ᵀ * (Lᵀ * companion Q * L) * L⁻¹ = (L * L⁻¹)ᵀ * companion Q * (L * L⁻¹) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = companion Q := by rw [hLL]; simp

/-- `L c_U = Φ L`, hence `L c_U^m = Φ^m L` for all `m ∈ ℤ`. -/
lemma IsFrame.conj {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) (m : ℤ) :
    L * cpow B σ m = phiPow Q m * L := by
  refine coxPow_conj _ _ ?_ m
  rw [coxPow_one_val, coxPow_one_val]
  exact (coxeter_conj_of_gram (companion_isUnitri Q) (companion_isUnitri _) hL.1).symm

/-- The rows of a frame are `Φ^m (L e_k)`. -/
lemma frameRow_eq {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) (m : ℤ)
    (k : Fin n) : frameRow B σ L m k = phiPow Q m *ᵥ (L *ᵥ simple k) := by
  rw [frameRow, mulVec_mulVec, hL.conj m, ← mulVec_mulVec]

/-- `Φ^m` is in the Weyl group of `cartan Q`. -/
lemma isW_phiPow {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (m : ℤ) : IsW (cartan Q) (phiPow Q m) := by
  rw [cartan_eq_companion_add hskew hup]; exact isW_coxPow _ m

/-- The rows of a frame are real roots, at every time and for both global signs. -/
lemma frameRow_isRealRoot {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hL : IsFrame (companionAt B σ) Q L) (m g : ℤ) (hg : g = 1 ∨ g = -1) (k : Fin n) :
    IsRealRoot (cartan Q) (g • frameRow B σ L m k) := by
  rw [frameRow_eq hL]
  exact smul_pm_isRealRoot (isCartanLike_cartan hskew) hg ((isW_phiPow hskew hup m).isRealRoot (hL.2 k))

/-! ### The Coxeter shift -/

/-- **Shifted frames are frames.** -/
theorem isFrame_shift {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hL : IsFrame (companionAt B σ) Q L) (j : ℤ) : IsFrame (companionAt B σ) Q (phiPow Q j * L) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [transpose_mul]
    calc Lᵀ * (phiPow Q j)ᵀ * companion Q * (phiPow Q j * L)
        = Lᵀ * ((phiPow Q j)ᵀ * companion Q * phiPow Q j) * L := by simp only [Matrix.mul_assoc]
      _ = companionAt B σ := by rw [phiPow, coxPow_preserves]; exact hL.1
  · rw [← mulVec_mulVec]; exact (isW_phiPow hskew hup j).isRealRoot (hL.2 k)

/-- The rows of the shifted frame are the rows of `L`, shifted in time. -/
lemma frameRow_shift {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L) (j m : ℤ) :
    frameRow B σ (phiPow Q j * L) m = frameRow B σ L (j + m) := by
  funext k
  rw [frameRow, frameRow, show cpow B σ (j + m) = cpow B σ j * cpow B σ m from coxPow_add _ j m]
  simp only [mulVec_mulVec]
  rw [← Matrix.mul_assoc L, hL.conj j]

/-- **Certification is invariant under the shift.** -/
theorem orbitCertifies_shift {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hL : IsFrame (companionAt B σ) Q L)
    (j : ℤ) : OrbitCertifies B σ Q (phiPow Q j * L) ↔ OrbitCertifies B σ Q L := by
  constructor
  · rintro ⟨m, g, h⟩
    refine ⟨j + m, g, ?_⟩
    simpa only [RowsOK, frameRow_shift hL] using h
  · rintro ⟨m, g, h⟩
    refine ⟨m - j, g, ?_⟩
    have e : j + (m - j) = m := by ring
    simpa only [RowsOK, frameRow_shift hL, e] using h

/-! ### (S) Soundness -/

/-- **(S) A certifying frame proves mutation-acyclicity** (Theorem A for the basis `L⁻¹`). -/
theorem orbitCertifies_sound {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hB : IsSkew B) (hskew : IsSkew Q)
    (hup : UpperLabelled Q) (hL : IsFrame (companionAt B σ) Q L) (h : OrbitCertifies B σ Q L) :
    MutationAcyclic B := by
  obtain ⟨m, g, hg, hroots, hne, hsc, hst⟩ := h
  set γ : Fin n → Vec n := fun a => L⁻¹ *ᵥ simple a
  have hγ : colMat (γ ∘ (1 : Equiv.Perm (Fin n))) = L⁻¹ := colMat_cols L⁻¹
  have hG : (colMat (γ ∘ (1 : Equiv.Perm (Fin n))))ᵀ * companionAt B σ * colMat (γ ∘ (1 : Equiv.Perm (Fin n))) =
      companion Q := by rw [hγ]; exact hL.gram_inv
  have hr : ∀ k, colMat (γ ∘ (1 : Equiv.Perm (Fin n))) *ᵥ (g • frameRow B σ L m k) =
      g • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k) := by
    intro k
    rw [hγ, mulVec_smul, frameRow, mulVec_mulVec, nonsing_inv_mul L hL.det, one_mulVec]
    rfl
  obtain ⟨τ, hv⟩ := theoremA_core hB σ (γ := γ) 1 (by rw [hG]; exact companion_isUnitri Q)
    (by rw [hG]; exact companion_obtuse hup) m g hg (fun k => g • frameRow B σ L m k) hr hne hsc hst
    (by rw [hG, quiverOfGram_companion hskew]; exact hroots)
  obtain ⟨ks, π, hks⟩ := hv.exists_seed
  simp only at hks
  rw [hG, quiverOfGram_companion hskew] at hks
  exact mutationAcyclic_of_mutateSeq hup.isAcyclic ks π hks

/-! ### (C) Completeness -/

/-- **(C) The seed frame certifies.** If `mutateSeq ks B₀ = relabel π B` with `B₀` upper labelled, then at the seed
order the `c`-vectors of the seed form a frame with target `B₀`, and its orbit certifies at `m = 0`, `g = 1`. -/
theorem seed_frame {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B) :
    ∃ (σ : Equiv.Perm (Fin n)) (L : Mat n), IsFrame (companionAt B σ) B0 L ∧ RowsOK B σ B0 L 0 1 := by
  obtain ⟨σ0, hgram0, hst0, -, -, hroot0⟩ := seedOrder hskew0 hup0 ks
  have htB : (seedOf B0 ks).B = relabel π B := by rw [seedOf_B, hks]
  have hU : companionAt (seedOf B0 ks).B σ0 = companionAt B (σ0.trans π) := by
    rw [htB]; simp only [companionAt, relabel_relabel]
  set L := colMat fun a => (seedOf B0 ks).cvec (σ0 a)
  have hLe : ∀ a, L *ᵥ simple a = (seedOf B0 ks).cvec (σ0 a) := fun a => colMat_mulVec_simple _ a
  have hrow : ∀ k, (1 : ℤ) • frameRow B (σ0.trans π) L 0 k = (seedOf B0 ks).cvec (σ0 k) := by
    intro k
    rw [one_smul, frameRow, cpow, coxPow, zpow_zero, Units.val_one, one_mulVec, hLe]
  refine ⟨σ0.trans π, L, ⟨?_, fun a => ?_⟩, Or.inl rfl, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  · rw [hLe]; exact hroot0 a
  · rw [hrow]; exact hroot0 k
  · rw [hrow]; exact realRoot_ne_zero hskew0 (hroot0 k)
  · rw [hrow]; exact ST.realRoot_nonneg_or_nonpos hskew0 (hroot0 k)
  · simp only [hrow]; rw [← hU]; exact hst0

end QuiverMutation.Frames
