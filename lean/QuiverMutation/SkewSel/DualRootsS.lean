import QuiverMutation.SkewSel.DualFormS
import QuiverMutation.SkewSel.TransjectiveS

/-! # Real roots and projective signs for normalized Euler-dual columns -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B0 : Mat n}

/-- `s_{v_{m-1}} ⋯ s_{v_{a+1}} (v_a)` (the reflections at the indices `b` with `a < b < m`). -/
def reflSeqS (d : Fin n → ℤ) (B0 : Mat n) (V : Fin n → Vec n) (a : Fin n) : ℕ → Vec n
  | 0 => V a
  | m + 1 => if h : m < n ∧ (a : ℕ) < m then reflMatS d B0 (V ⟨m, h.1⟩) *ᵥ reflSeqS d B0 V a m
      else reflSeqS d B0 V a m

section Dual

variable (h : IsSymz d B0) (hup : UpperLabelled B0) (V : Fin n → Vec n)
  (hV : ∀ a, IsRealRoot (cartan B0) (V a))
  (hlow : ∀ a b, b < a → bil (companionS d B0) (V a) (V b) = 0)

local notation "U₀" => companionS d B0

include h hup hV hlow in
lemma reflSeq_invS (a : Fin n) (m : ℕ) :
    (∃ c : Fin n → ℤ, (∀ b, ¬ (a < b ∧ (b : ℕ) < m) → c b = 0) ∧
      reflSeqS d B0 V a m = V a + ∑ b, c b • V b) ∧
    ∀ b : Fin n, a < b → (b : ℕ) < m → bil U₀ (reflSeqS d B0 V a m) (V b) = 0 := by
  induction m with
  | zero =>
    refine ⟨⟨0, fun _ _ => rfl, by simp [reflSeqS]⟩, fun b _ hb => absurd hb (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨⟨c, hc0, hc⟩, h2⟩ := ih
    by_cases hm : m < n ∧ (a : ℕ) < m
    · set mm : Fin n := ⟨m, hm.1⟩
      have hstep : reflSeqS d B0 V a (m + 1) =
          reflSeqS d B0 V a m - (bil (symz d B0) (V mm) (reflSeqS d B0 V a m) / rootLen d B0 (V mm)) • V mm := by
        rw [reflSeqS, dif_pos hm]
        exact reflMatS_mulVec h (hV mm) _
      set w := reflSeqS d B0 V a m
      set t := bil (symz d B0) (V mm) w / rootLen d B0 (V mm)
      -- `χ(v_m, w) = 0`: `w` lies in the span of `v_b`, `b < m`
      have hmw : bil U₀ (V mm) w = 0 := by
        rw [hc]
        simp only [bil, mulVec_add, dotProduct_add, mulVec_sum, mulVec_smul, dotProduct_sum,
          dotProduct_smul, smul_eq_mul]
        have h1 : V mm ⬝ᵥ (U₀ *ᵥ V a) = 0 := hlow mm a (Fin.lt_def.2 hm.2)
        rw [h1, zero_add]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : a < b ∧ (b : ℕ) < m
        · have : V mm ⬝ᵥ (U₀ *ᵥ V b) = 0 := hlow mm b (Fin.lt_def.2 hb.2)
          rw [this, mul_zero]
        · rw [hc0 b hb, zero_mul]
      refine ⟨⟨c + Pi.single mm (-t), fun b hb => ?_, ?_⟩, fun b hab hb => ?_⟩
      · have hb' : ¬ (a < b ∧ (b : ℕ) < m) := fun h' => hb ⟨h'.1, by omega⟩
        have hbm : b ≠ mm := by
          intro e; apply hb; rw [e]; exact ⟨Fin.lt_def.2 hm.2, by simp [mm]⟩
        simp [hc0 b hb', Pi.single_apply, hbm]
      · have hsing : ∑ b, (Pi.single mm (-t) : Fin n → ℤ) b • V b = (-t) • V mm := by
          rw [Finset.sum_eq_single mm (fun b _ hb => by simp [hb]) (by simp)]
          simp
        rw [hstep, hc]
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsing, neg_smul]
        abel
      · rw [hstep]
        by_cases hbm : (b : ℕ) < m
        · have := h2 b hab hbm
          have h3 := hlow mm b (Fin.lt_def.2 hbm)
          simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul] at this h3 ⊢
          rw [this, h3, mul_zero, sub_zero]
        · have hbm' : b = mm := Fin.ext (by simp [mm]; omega)
          subst hbm'
          have ht : t * rootLen d B0 (V mm) = bil U₀ w (V mm) := by
            rw [mul_comm t, show t = _ from rfl, Int.mul_ediv_cancel' (realRoot_rootLen_dvd h (hV mm) w),
              bil_symz_addS h hup, hmw, zero_add]
          have hd : bil U₀ (V mm) (V mm) = rootLen d B0 (V mm) := by
            rw [rootLen, bil_symz_addS h hup]
            omega
          simp only [bil] at hd ht ⊢
          rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hd, ht, sub_self]
    · have hstep : reflSeqS d B0 V a (m + 1) = reflSeqS d B0 V a m := by
        simp only [reflSeqS, dif_neg hm]
      rw [hstep]
      refine ⟨⟨c, fun b hb => hc0 b fun h' => hb ⟨h'.1, by omega⟩, hc⟩, fun b hab hb => ?_⟩
      by_cases hbm : (b : ℕ) < m
      · exact h2 b hab hbm
      · exfalso
        have : (b : ℕ) = m := by omega
        apply hm
        refine ⟨by rw [← this]; exact b.isLt, by rw [← this]; exact Fin.lt_def.1 hab⟩

include h hup hV hlow in
/-- **The dual basis**: `χ(r_a, v_b) = δ_ab`. -/
theorem bil_reflSeqS (a b : Fin n) :
    bil U₀ (reflSeqS d B0 V a n) (V b) = if a = b then rootLen d B0 (V a) else 0 := by
  obtain ⟨⟨c, hc0, hc⟩, h2⟩ := reflSeq_invS h hup V hV hlow a n
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_neg (ne_of_lt hab), h2 b hab b.isLt]
  · rw [if_pos rfl, hc]
    simp only [bil, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have hd : bil U₀ (V a) (V a) = rootLen d B0 (V a) := by
      rw [rootLen, bil_symz_addS h hup]
      omega
    simp only [bil] at hd
    rw [hd]
    rw [Finset.sum_eq_zero]; · ring
    intro b _
    by_cases hb : a < b
    · have := hlow b a hb; simp only [bil] at this; rw [this, mul_zero]
    · rw [hc0 b (fun h => hb h.1), zero_mul]
  · rw [if_neg (ne_of_gt hab), hc]
    simp only [bil, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    have := hlow a b hab; simp only [bil] at this; rw [this, zero_add]
    refine Finset.sum_eq_zero fun c' _ => ?_
    by_cases hc' : a < c'
    · have := hlow c' b (lt_trans hab hc'); simp only [bil] at this; rw [this, mul_zero]
    · rw [hc0 c' (fun h => hc' h.1), zero_mul]

end Dual

/-- Iterated coroot reflections preserve real roots. -/
lemma reflSeqS_isRealRoot (h : IsSymz d B0) {V : Fin n → Vec n}
    (hV : ∀ a, IsRealRoot (cartan B0) (V a)) (a : Fin n) (m : ℕ) :
    IsRealRoot (cartan B0) (reflSeqS d B0 V a m) := by
  induction m with
  | zero => exact hV a
  | succ m ih =>
    simp only [reflSeqS]
    split_ifs
    · exact realRoot_reflMatS h (hV _) ih
    · exact ih

/-- Pairings with the seed columns determine a vector. -/
lemma eq_of_bil_cvecS (h : IsSymz d B0) (ks : List (Fin n)) {x y : Vec n}
    (he : ∀ a, bil (companionS d B0) x ((seedOf B0 ks).cvec a) =
               bil (companionS d B0) y ((seedOf B0 ks).cvec a)) : x = y := by
  let U := companionS d B0
  let C := (seedOf B0 ks).C
  let A := (U * C)ᵀ
  have ha : A.det ≠ 0 := by
    dsimp only [A]
    rw [det_transpose, det_mul]
    exact mul_ne_zero (det_companionS_ne_zero h) (det_cmat_isUnitS h ks).ne_zero
  have hb (v : Vec n) (a : Fin n) : bil U v ((seedOf B0 ks).cvec a) = (A *ᵥ v) a := by
    have hc : (seedOf B0 ks).cvec a = C *ᵥ simple a := by ext i; simp [C, Seed.cvec, simple]
    rw [hc, bil, mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp [A, simple]
  have hv : A *ᵥ x = A *ᵥ y := by
    ext a
    rw [← hb, ← hb, he]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero ha (by rw [mulVec_sub, hv, sub_self]))

/-- The Euler-dual columns of every seed are real roots. -/
theorem dvec_isRealRootS (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (a : Fin n) :
    IsRealRoot (cartan B0) (dvecS B0 ks a) := by
  obtain ⟨σ, hgram, -, -, -, hroots⟩ := seedOrderS h hup ks
  let V := fun a => (seedOf B0 ks).cvec (σ a)
  have hlo (a b : Fin n) (hab : b < a) : bil (companionS d B0) (V a) (V b) = 0 := by
    rw [hgram]
    exact companionS_lower _ _ a b hab
  have hd (a : Fin n) : rootLen d B0 (V a) = d (σ a) := rootLen_cvec h hup ks (σ a)
  obtain ⟨a, rfl⟩ := σ.surjective a
  have he : dvecS B0 ks (σ a) = reflSeqS d B0 V a n := by
    apply eq_of_bil_cvecS h ks
    intro b
    obtain ⟨b, rfl⟩ := σ.surjective b
    rw [bil_dvec_cvecS h, show (seedOf B0 ks).cvec (σ b) = V b from rfl,
      bil_reflSeqS h hup V hroots hlo, hd]
    by_cases hab : a = b
    · subst b
      simp
    · rw [diagonal_apply_ne _ (σ.injective.ne hab), if_neg hab]
  rw [he]
  exact reflSeqS_isRealRoot h hroots a n

/-- Every Euler-dual vector is nonpositive or a projective class. -/
theorem dvec_signS (h : IsSymz d B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (a : Fin n) :
    Nonpos (dvecS B0 ks a) ∨ ∃ i, dvecS B0 ks a = projClassS B0 i := by
  obtain ⟨hneg, hpos⟩ := dvec_nonpos_and_leftDual_nonnegS h hup ks a
  rcases cvec_signCoherentS h hup ks a with hp | hn
  · let v := dvecS B0 ks a
    have hv : IsRealRoot (cartan B0) (-(coxeter B0 *ᵥ v)) :=
      Skew.realRoot_neg h ((isW_reflProd _).isRealRoot (dvec_isRealRootS h hup ks a))
    have he : coxPowS B0 (-1) *ᵥ -(coxeter B0 *ᵥ v) = -v := by
      rw [mulVec_neg, ← coxPowS_one_eq h hup]
      congr 1
      exact coxPowS_mulVec_cancel _ (-1) _
    rcases coxeter_inv_nonneg_or_eq_injClassS h hup hv (hpos hp) with hv' | ⟨i, hi⟩
    · rw [he] at hv'
      exact Or.inl (nonneg_neg_iff_nonpos.1 hv')
    · rw [hi, coxInv_mulVec_injClassS h hup] at he
      exact Or.inr ⟨i, (neg_inj.mp he).symm⟩
  · exact Or.inl (hneg hn)

end QuiverMutation.SkewSel
