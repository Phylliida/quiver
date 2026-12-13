import QuiverMutation.Affine.Sort

/-!
# PHASE: sorted totals in value form (`PHASE-PROOF.md` §4.2)

For a functional `q` of negative level on an affine block (`Affine.AffData`), `EndTot A q R` says that `R` is the
fired total of a sort of `q`. It is unique (`endTot_unique`, from `Affine.sorted_unique`), and a preliminary letter
of **any sign** does not change it (`pre_letter`): `R*(q) = q_i e_i + R*(q − q_i G e_i)`. By induction the same
holds for every preliminary word (`pre_word`). Unlike `Affine.isAct_word` no regularity hypothesis is needed,
because only the values at `q` are compared. Totals of positive plays are nonnegative (`regG_nonneg`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Affine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {δ : ι → ℤ}

/-- `R` is the fired total of a sort of `q`. -/
def EndTot (A : Matrix ι ι ℤ) (q : ι → ℤ) (R : ι → ℤ) : Prop := ∃ w, Sorted A q w ∧ regG A q w = R

lemma endTot_unique (hA : AffData A δ) {q : ι → ℤ} (hlev : evG q δ < 0) {R R' : ι → ℤ}
    (h1 : EndTot A q R) (h2 : EndTot A q R') : R = R' := by
  obtain ⟨w, hw, rfl⟩ := h1
  obtain ⟨w', hw', rfl⟩ := h2
  obtain ⟨hf, -⟩ := hw.ncard hA
  have := sorted_unique hA _ q hlev hf rfl w w' hw hw'
  rw [← actR_mats, ← actR_mats, this]

/-- **A preliminary letter of any sign.** -/
lemma pre_letter (hA : AffData A δ) {q : ι → ℤ} (hlev : evG q δ < 0) (i : ι) {R : ι → ℤ}
    (h : EndTot A (fireG A q i) R) : EndTot A q (Pi.single i (q i) + R) := by
  have hG := hA.gcm
  rcases lt_trichotomy (q i) 0 with hneg | hzero | hpos
  · obtain ⟨w₁, hw₁, rfl⟩ := h
    have hq'i : 0 < fireG A q i i := by rw [fireG_apply_self hG]; omega
    have hf' : (Nset A (fireG A q i)).Finite := (hw₁.ncard hA).1
    have hf : (Nset A q).Finite := by
      have := (Nset_fire_finite_iff hA hq'i).2 hf'
      rwa [fireG_fireG hG] at this
    obtain ⟨w₀, hw₀⟩ := exists_sorted' hA hf
    refine ⟨w₀, hw₀, ?_⟩
    have hs : Sorted A (fireG A q i) (i :: w₀) := by
      refine ⟨⟨hq'i, ?_⟩, ?_⟩
      · rw [fireG_fireG hG]; exact hw₀.1
      · intro j; rw [playG_cons, fireG_fireG hG]; exact hw₀.2 j
    have hlev' : evG (fireG A q i) δ < 0 := by rw [evG_fire_delta hA]; exact hlev
    have := endTot_unique hA hlev' ⟨_, hs, rfl⟩ ⟨w₁, hw₁, rfl⟩
    funext a
    have ha := congrFun this a
    simp only [regG, fireG_fireG hG, fireG_apply_self hG, Pi.add_apply] at ha
    simp only [Pi.add_apply]
    rw [← ha]
    by_cases hai : a = i
    · subst hai; simp
    · simp [Pi.single_apply, hai]
  · have hq : fireG A q i = q := by funext j; simp [fireG, hzero]
    rw [hq] at h
    simpa [hzero] using h
  · obtain ⟨w, hw, rfl⟩ := h
    exact ⟨i :: w, ⟨⟨hpos, hw.1⟩, hw.2⟩, rfl⟩

/-- **A preliminary word of any signs** (value form of `Affine.isAct_word`). -/
lemma pre_word (hA : AffData A δ) :
    ∀ (E : List ι) (q R : ι → ℤ), evG q δ < 0 → EndTot A (playG A q E) R → EndTot A q (regG A q E + R)
  | [], q, R, _, h => by simpa [regG] using h
  | i :: E, q, R, hlev, h => by
    have hlev' : evG (fireG A q i) δ < 0 := by rw [evG_fire_delta hA]; exact hlev
    have h1 := pre_word hA E (fireG A q i) R hlev' h
    have h2 := pre_letter hA hlev i h1
    simpa [regG, add_assoc] using h2

lemma regG_append (q : ι → ℤ) :
    ∀ (E : List ι) (i : ι), regG A q (E ++ [i]) = regG A q E + Pi.single i (playG A q E i)
  | [], i => by simp [regG]
  | j :: E, i => by
    simp only [List.cons_append, regG, playG_cons]
    rw [regG_append (fireG A q j) E i, add_assoc]

lemma regG_nonneg : ∀ (w : List ι) (q : ι → ℤ), PosPlay A q w → ∀ a, 0 ≤ regG A q w a
  | [], _, _, a => by simp [regG]
  | i :: w, q, ⟨hi, hw⟩, a => by
    simp only [regG, Pi.add_apply]
    have := regG_nonneg w _ hw a
    have : 0 ≤ (Pi.single i (q i) : ι → ℤ) a := by
      by_cases hai : a = i
      · subst hai; simp; omega
      · simp [Pi.single_apply, hai]
    omega

lemma EndTot.nonneg {q R : ι → ℤ} (h : EndTot A q R) (a : ι) : 0 ≤ R a := by
  obtain ⟨w, hw, rfl⟩ := h
  exact regG_nonneg w q hw.1 a

end QuiverMutation.SimpleDesc.Phase
