import QuiverMutation.Frames.Defs
import QuiverMutation.Certexists
import QuiverMutation.GenPSet

/-!
# The window (**(W)**): the orbit test is finitely many checks

For a frame `L` with a connected wild target `Q` (spectral data `sd`), the covectors `λ₊ = ℓ⁺ ∘ L` and `λ₋ = ℓ⁻ ∘ L`
are left eigenvectors of `c_U` for `ρ` and `ρ⁻¹` (`lamP_eig`, `lamM_eig`; `Φ L = L c_U`) with no zero entry
(`lamP_ne_zero`: `ℓ^± ≠ 0` on real roots, `pq_ne_zero`). By the Perron windows `window_plus` and `window_minus`
the rows `L c_U^m e_k` are strictly sign-coherent, with a fixed pattern `± sgn λ₊` for `m ≥ M` and `± sgn λ₋` for
`m ≤ −M`. Since the rows are real roots at every time (`frameRow_isRealRoot`), the test of Theorem A then depends
only on that pattern (`rowsOK_iff_of_coherent`), so it is the same for all `m ≥ M` and for all `m ≤ −M`
(`window`), and the orbit certifies iff it certifies at some `|m| ≤ M` (`orbitCertifies_iff_window`).
-/

namespace QuiverMutation.Frames

open Matrix

variable {n : ℕ}

/-- `λ₊ = ℓ⁺ ∘ L`. -/
noncomputable def lamP {Q : Mat n} (sd : SpectralData Q) (L : Mat n) : Fin n → ℝ := ellP sd ᵥ* toReal L

/-- `λ₋ = ℓ⁻ ∘ L`. -/
noncomputable def lamM {Q : Mat n} (sd : SpectralData Q) (L : Mat n) : Fin n → ℝ := ellM sd ᵥ* toReal L

lemma vecMul_toReal_apply (φ : Fin n → ℝ) (L : Mat n) (k : Fin n) :
    (φ ᵥ* toReal L) k = ev φ (L *ᵥ simple k) := by
  simp [vecMul, dotProduct, ev, mulVec, simple, toReal, Pi.single_apply]

section Window

variable {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hskew : IsSkew Q) (hup : UpperLabelled Q)
  (hconn : IsConnected Q) (hwild : IsWild Q) (sd : SpectralData Q)

include hskew hup in
/-- `Φ L = L c_U` over the reals. -/
lemma toReal_conj (hL : IsFrame (companionAt B σ) Q L) :
    toReal L * toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) =
      toReal (coxeter Q) * toReal L := by
  have h := hL.conj 1
  rw [cpow, phiPow, coxPow_one_val, coxPow_one_eq hskew hup] at h
  rw [← toReal_mul, ← toReal_mul, ← h]; rfl

include hskew hup in
lemma lamP_eig (hL : IsFrame (companionAt B σ) Q L) (x : Fin n → ℝ) :
    lamP sd L ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ * (lamP sd L ⬝ᵥ x) := by
  rw [lamP, ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, toReal_conj hskew hup hL,
    ← mulVec_mulVec, ellP_coxeter hskew hup]

include hskew hup in
lemma lamM_eig (hL : IsFrame (companionAt B σ) Q L) (x : Fin n → ℝ) :
    lamM sd L ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sd.ρ⁻¹ * (lamM sd L ⬝ᵥ x) := by
  rw [lamM, ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, toReal_conj hskew hup hL,
    ← mulVec_mulVec, ellM_coxeter hskew hup]

include hskew hup hconn hwild in
lemma lamP_ne_zero (hL : IsFrame (companionAt B σ) Q L) (k : Fin n) : lamP sd L k ≠ 0 := by
  have := (pq_ne_zero hskew hup hconn hwild sd (hL.2 k)).1
  rw [lamP, vecMul_toReal_apply]
  intro h; apply this; rw [pF, ev_neg_fun, h, neg_zero]

include hskew hup hconn hwild in
lemma lamM_ne_zero (hL : IsFrame (companionAt B σ) Q L) (k : Fin n) : lamM sd L k ≠ 0 := by
  have := (pq_ne_zero hskew hup hconn hwild sd (hL.2 k)).2
  rw [lamM, vecMul_toReal_apply]
  intro h; apply this; rw [qF, ev_neg_fun, h, neg_zero]

include hskew hup in
/-- **Once the rows are strictly sign-coherent with a pattern `s₀ sgn λ`, the test of Theorem A depends only on
that pattern.** -/
lemma rowsOK_iff_of_coherent (hL : IsFrame (companionAt B σ) Q L) (hn : 0 < n) {m g s0 : ℤ}
    {lam : Fin n → ℝ} (hs0 : s0 = 1 ∨ s0 = -1)
    (hcoh : ∀ k i, 0 < (s0 * sgnZ (lam k)) * frameRow B σ L m k i) :
    RowsOK B σ Q L m g ↔
      (g = 1 ∨ g = -1) ∧ StOk (companionAt B σ) (fun k => g * (s0 * sgnZ (lam k))) := by
  have hfacts : (g = 1 ∨ g = -1) → ∀ k, g • frameRow B σ L m k ≠ 0 ∧
      (Nonneg (g • frameRow B σ L m k) ∨ Nonpos (g • frameRow B σ L m k)) ∧
      (if Nonneg (g • frameRow B σ L m k) then (1 : ℤ) else -1) = g * (s0 * sgnZ (lam k)) := by
    intro hg k
    have he : g * (s0 * sgnZ (lam k)) = 1 ∨ g * (s0 * sgnZ (lam k)) = -1 := by
      rcases hg with rfl | rfl <;> rcases hs0 with rfl | rfl <;> rcases sgnZ_pm (lam k) with h | h <;>
        simp [h]
    refine sign_facts hn he fun i => ?_
    have hgg : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
    have e : g * (s0 * sgnZ (lam k)) * (g • frameRow B σ L m k) i =
        (g * g) * ((s0 * sgnZ (lam k)) * frameRow B σ L m k i) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, hgg, one_mul]; exact hcoh k i
  constructor
  · rintro ⟨hg, -, -, -, hst⟩
    refine ⟨hg, ?_⟩
    have e : (fun k => if Nonneg (g • frameRow B σ L m k) then (1 : ℤ) else -1) =
        fun k => g * (s0 * sgnZ (lam k)) := funext fun k => (hfacts hg k).2.2
    rwa [e] at hst
  · rintro ⟨hg, hst⟩
    refine ⟨hg, frameRow_isRealRoot hskew hup hL m g hg, fun k => (hfacts hg k).1,
      fun k => (hfacts hg k).2.1, ?_⟩
    have e : (fun k => if Nonneg (g • frameRow B σ L m k) then (1 : ℤ) else -1) =
        fun k => g * (s0 * sgnZ (lam k)) := funext fun k => (hfacts hg k).2.2
    rw [e]; exact hst

include hskew hup hconn hwild sd in
/-- **(W) The window.** For some `M`, the test of Theorem A gives the same answer at every `m ≥ M` as at `M`, and at
every `m ≤ −M` as at `−M`. -/
theorem window (hL : IsFrame (companionAt B σ) Q L) :
    ∃ M : ℕ, ∀ g : ℤ, (∀ m : ℤ, (M : ℤ) ≤ m → (RowsOK B σ Q L m g ↔ RowsOK B σ Q L M g)) ∧
      ∀ m : ℤ, m ≤ -(M : ℤ) → (RowsOK B σ Q L m g ↔ RowsOK B σ Q L (-(M : ℤ)) g) := by
  have hn : 0 < n := pos_of_spectralData sd
  set U := companionAt B σ
  set Γ : Fin n → Vec n := fun a => L⁻¹ *ᵥ simple a
  have hγ : colMat (Γ ∘ (1 : Equiv.Perm (Fin n))) = L⁻¹ := colMat_cols L⁻¹
  have hGdef : (colMat (Γ ∘ (1 : Equiv.Perm (Fin n))))ᵀ * U * colMat (Γ ∘ (1 : Equiv.Perm (Fin n))) =
      companion Q := by rw [hγ]; exact hL.gram_inv
  have hγi : (colMat (Γ ∘ (1 : Equiv.Perm (Fin n))))⁻¹ = L := by
    rw [hγ, nonsing_inv_nonsing_inv L hL.det]
  have hq := quiverOfGram_companion hskew
  have hconnQ : IsConnected (quiverOfGram (companion Q)) := by rw [hq]; exact hconn
  have hwildQ : IsWild (quiverOfGram (companion Q)) := by rw [hq]; exact hwild
  obtain ⟨sdQ⟩ := spectralData_nonempty (quiverOfGram_isSkew _) (quiverOfGram_upper (companion_obtuse hup))
    hconnQ hwildQ
  have hρ : sdQ.ρ = sd.ρ := rho_eq_of_coxPoly_eq (by rw [hq]) sdQ sd
  obtain ⟨mp, sp, hsp, hwp⟩ := window_plus σ 1 hGdef (companion_isUnitri Q) (companion_obtuse hup)
    hconnQ hwildQ sdQ (lam := lamP sd L) (fun x => by rw [hρ]; exact lamP_eig hskew hup sd hL x)
    (lamP_ne_zero hskew hup hconn hwild sd hL)
  obtain ⟨mm, sm, hsm, hwm⟩ := window_minus σ 1 hGdef (companion_isUnitri Q) (companion_obtuse hup)
    hconnQ hwildQ sdQ (lam := lamM sd L) (fun x => by rw [hρ]; exact lamM_eig hskew hup sd hL x)
    (lamM_ne_zero hskew hup hconn hwild sd hL)
  rw [hγi] at hwp hwm
  refine ⟨max mp mm, fun g => ⟨fun m hm => ?_, fun m hm => ?_⟩⟩
  · have hcoh : ∀ m' : ℤ, ((max mp mm : ℕ) : ℤ) ≤ m' → ∀ k i, 0 < (sp * sgnZ (lamP sd L k)) * frameRow B σ L m' k i := by
      intro m' hm' k i
      have h0 : (0 : ℤ) ≤ m' := le_trans (by positivity) hm'
      have := hwp m'.toNat (by have := le_max_left mp mm; omega) k i
      rwa [Int.toNat_of_nonneg h0] at this
    rw [rowsOK_iff_of_coherent hskew hup hL hn hsp (hcoh m hm),
      rowsOK_iff_of_coherent hskew hup hL hn hsp (hcoh _ le_rfl)]
  · have hcoh : ∀ m' : ℤ, m' ≤ -((max mp mm : ℕ) : ℤ) → ∀ k i,
        0 < (sm * sgnZ (lamM sd L k)) * frameRow B σ L m' k i := by
      intro m' hm' k i
      have h0 : m' ≤ 0 := le_trans hm' (by simp)
      have := hwm (-m').toNat (by have := le_max_right mp mm; omega) k i
      rwa [Int.toNat_of_nonneg (by omega), neg_neg] at this
    rw [rowsOK_iff_of_coherent hskew hup hL hn hsm (hcoh m hm),
      rowsOK_iff_of_coherent hskew hup hL hn hsm (hcoh _ le_rfl)]

include hskew hup hconn hwild sd in
/-- **(W) The orbit test is finitely many checks**: the orbit certifies iff the rows pass at some `|m| ≤ M`. -/
theorem orbitCertifies_iff_window (hL : IsFrame (companionAt B σ) Q L) :
    ∃ M : ℕ, OrbitCertifies B σ Q L ↔ ∃ m : ℤ, |m| ≤ M ∧ ∃ g : ℤ, RowsOK B σ Q L m g := by
  obtain ⟨M, hM⟩ := window hskew hup hconn hwild sd hL
  refine ⟨M, ⟨fun ⟨m, g, h⟩ => ?_, fun ⟨m, _, g, h⟩ => ⟨m, g, h⟩⟩⟩
  rcases le_or_gt (|m|) M with hm | hm
  · exact ⟨m, hm, g, h⟩
  · rcases le_or_gt 0 m with h0 | h0
    · rw [abs_of_nonneg h0] at hm
      exact ⟨M, by simp, g, ((hM g).1 m hm.le).1 h⟩
    · rw [abs_of_neg h0] at hm
      exact ⟨-(M : ℤ), by simp, g, ((hM g).2 m (by linarith)).1 h⟩

end Window

end QuiverMutation.Frames
