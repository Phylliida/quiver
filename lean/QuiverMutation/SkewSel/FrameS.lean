import QuiverMutation.SkewSel.ProjRootsS
import QuiverMutation.SkewSel.CertificateS
import QuiverMutation.SelectPass

/-! # Seed frames for skew-symmetrizable exchange matrices -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew
open QuiverMutation.ST (transpose_colMat_mul_mul_apply)

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

/-- **Lemma `seedframe`** (⇐). -/
theorem seed_of_frameS {B0 : Mat n} (h : IsSymz d B0) (hup : UpperLabelled B0) {U : Mat n}
    (hU : ∀ a b, b < a → U a b = 0) (v : Fin n → Vec n) (hroots : ∀ a, IsRealRoot (cartan B0) (v a))
    (hgram : ∀ a b, bil (symz d B0) (v a) (v b) = U a b + U b a)
    (hcox : reflProdS d B0 v = coxeter B0)
    (hst : StOk U (fun a => if Nonneg (v a) then 1 else -1)) :
    ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a := by
  have hnn_np : ∀ a, Nonpos (v a) → Nonneg (v a) → False := fun a h1 h2 =>
    Skew.realRoot_ne_zero h (hroots a) (funext fun i => le_antisymm (h1 i) (h2 i))
  have hobt : ∀ a b, a ≠ b → SameSign (v a) (v b) → bil (symz d B0) (v a) (v b) ≤ 0 := by
    intro a b hab hss
    have hε : (if Nonneg (v a) then (1 : ℤ) else -1) = (if Nonneg (v b) then 1 else -1) := by
      rcases hss with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · have ha : ¬ Nonneg (v a) := fun h => hnn_np a h1 h
        have hb : ¬ Nonneg (v b) := fun h => hnn_np b h2 h
        simp [ha, hb]
    rw [hgram]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [hU b a h]; have := (hst a b h).1 hε; linarith
    · rw [hU a b h]; have := (hst b a h).1 hε.symm; linarith
  obtain ⟨τ, hτpos, hτprod⟩ := exists_perm_filter_first (fun k => Nonneg (v k))
  have hcomm : ∀ a b, a < b → ¬ Nonneg (v a) → Nonneg (v b) →
      Commute (reflMatS d B0 (v a)) (reflMatS d B0 (v b)) := by
    intro a b hab ha hb
    have hU0 : U a b = 0 := (hst a b hab).2 (by simp [ha]) (by simp [hb])
    have horth : bil (symz d B0) (v a) (v b) = 0 := by rw [hgram, hU0, hU b a hab]; simp
    have horth' : bil (symz d B0) (v b) (v a) = 0 := by rw [bil_symz_comm h (v b) (v a), horth]
    rw [Commute, SemiconjBy, ext_iff_mulVec]; intro x
    simp only [← mulVec_mulVec, reflMatS_mulVec h (hroots a), reflMatS_mulVec h (hroots b),
      bil_sub_smul_right, horth, horth', mul_zero, sub_zero]
    ext i; simp; ring
  refine (speyerThomasS d B0 h hup v).2 ⟨hroots, hobt, τ, fun a b hab ⟨hna, hpb⟩ =>
    hnn_np (τ a) hna (hτpos a b hab hpb), ?_⟩
  change ((List.finRange n).map ((fun k => reflMatS d B0 (v k)) ∘ τ)).prod = _
  rw [hτprod _ hcomm]; exact hcox

/-- An upper triangular Euler Gram matrix of real roots gives the Coxeter product. -/
lemma reflProdS_eq_of_bil_lower (h : IsSymz d B0) (hup : UpperLabelled B0)
    {v : Fin n → Vec n} (hr : ∀ a, IsRealRoot (cartan B0) (v a))
    (hlo : ∀ a b, b < a → bil (companionS d B0) (v a) (v b) = 0) :
    reflProdS d B0 v = coxeter B0 := by
  apply reflProdS_eq_coxeter_of_gram h hup
  refine ⟨?_, ?_, fun a => (realRoot_rootLen_pos h (hr a)).ne', ?_⟩
  · intro a b hab
    rw [transpose_colMat_mul_mul_apply]
    exact hlo a b hab
  · intro a
    rw [transpose_colMat_mul_mul_apply, rootLen, bil_symz_addS h hup]
    omega
  · intro a j
    rw [vecMul_symz_apply]
    exact realRoot_rootLen_dvd h (hr a) (simple j)

/-- A signed Coxeter translate of a frame preserves the Gram identity and the Coxeter product. -/
theorem frame_powS {U L : Mat n} (h : IsSymz d B0) (hup : UpperLabelled B0)
    (hU : ∀ a b, b < a → U a b = 0) (hgram : Lᵀ * companionS d B0 * L = U)
    (hroots : ∀ a, IsRealRoot (cartan B0) (L *ᵥ simple a)) (m : ℤ) {g : ℤ} (hg : g = 1 ∨ g = -1) :
    let v := fun a => g • (coxPowS B0 m *ᵥ (L *ᵥ simple a))
    (∀ a, IsRealRoot (cartan B0) (v a)) ∧
      (∀ a b, bil (symz d B0) (v a) (v b) = U a b + U b a) ∧
      reflProdS d B0 v = coxeter B0 := by
  dsimp only
  let C := coxPowS B0 m
  let v := fun a => g • (C *ᵥ (L *ᵥ simple a))
  have hr (a : Fin n) : IsRealRoot (cartan B0) (v a) := by
    have ha := (isW_coxPowS h hup m).isRealRoot (hroots a)
    rcases hg with rfl | rfl
    · simpa only [v, one_smul] using ha
    · simpa only [v, neg_one_smul] using Skew.realRoot_neg h ha
  have hg' : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
  have he (a b : Fin n) : bil (companionS d B0) (v a) (v b) = U a b := by
    dsimp only [v]
    rw [bil_smul_smul, hg', one_mul, bil_mulVec_mulVec, coxPowS_preserves h m,
      bil_mulVec_mulVec, hgram, Skew.bil_simple_simple]
  exact ⟨hr, fun a b => by rw [bil_symz_addS h hup, he, he],
    reflProdS_eq_of_bil_lower h hup hr (fun a b hab => (he a b).trans (hU a b hab))⟩

end QuiverMutation.SkewSel
