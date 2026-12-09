import QuiverMutation.SkewP.UnitPivotS
import QuiverMutation.UnitPivotGame

/-!
# The pivot companion survives the second source game, skew-symmetrizable (SKEWP, M3)

Symmetrizable version of `UnitPivotGame.lean`. `DFormS d S B π`: `S` is the pivot companion `DmatS d B π` up to
simultaneous sign changes. In the second source game every mutation is at a vertex `k ≠ π` that is a source of the
part off `π` with `b_πk ≥ 0`; such a mutation keeps `DFormS` for the c-vector companion (`dform_mutateS`): for `k`
green the signs stay (red/green rule `green_outS`), for `k` red the sign of `k` flips (`red_inS`). The new feature is
the symmetrizer: the coefficient `m_π = -b_kπ` of a red `k` satisfies `d_k m_π = d_π b_πk`.

`game2_noblockS`: the second source game never blocks.
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ}

/-- `S` is the pivot companion up to simultaneous sign changes. -/
def DFormS (d : Fin n → ℤ) (S B : Mat n) (π : Fin n) : Prop :=
  ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, S i j = ε i * ε j * DmatS d B π i j

/-- Rows `k`, `π` and the block off `{k, π}` determine a symmetric companion with `2d` on the diagonal. -/
lemma dform_assembleS {S B : Mat n} (hsym : ∀ i j, S i j = S j i) (hdiag : ∀ i, S i i = 2 * d i)
    (hB : IsSymz d B) {π k : Fin n} {ε : Fin n → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hk : ∀ j, j ≠ k → S k j = ε k * ε j * DmatS d B π k j)
    (hπ : ∀ j, j ≠ π → j ≠ k → S π j = ε π * ε j * DmatS d B π π j)
    (hJ : ∀ i j, i ≠ π → j ≠ π → i ≠ k → j ≠ k → i ≠ j → S i j = ε i * ε j * DmatS d B π i j) :
    ∀ i j, S i j = ε i * ε j * DmatS d B π i j := by
  intro i j
  by_cases hij : i = j
  · rw [hij, hdiag, DmatS_diag, sign_sq hε]; ring
  by_cases hik : i = k
  · rw [hik]; exact hk j fun h => hij (hik.trans h.symm)
  by_cases hjk : j = k
  · rw [hjk, hsym, hk i hik, DmatS_symm hB π k i]; ring
  by_cases hiπ : i = π
  · rw [hiπ]; exact hπ j (fun h => hij (hiπ.trans h.symm)) hjk
  by_cases hjπ : j = π
  · rw [hjπ, hsym, hπ i hiπ hik, DmatS_symm hB π π i]; ring
  exact hJ i j hiπ hjπ hik hjk hij

section Seed

variable {Q0 : Mat n} (hST : STAllS) (h : IsSymz d Q0) (hup : UpperLabelled Q0)
include hST h hup

/-- **One step of the second source game keeps the pivot form** (skew-symmetrizable). -/
theorem dform_mutateS (ks : List (Fin n)) {π k : Fin n} (hkπ : k ≠ π)
    (hsrc : ∀ j, j ≠ π → (seedOf Q0 ks).B j k ≤ 0) (hπk : 0 ≤ (seedOf Q0 ks).B π k)
    (hD : DFormS d (cGramS d Q0 ks) (seedOf Q0 ks).B π) :
    DFormS d (cGramS d Q0 (ks ++ [k])) (seedOf Q0 (ks ++ [k])).B π := by
  classical
  obtain ⟨ε, hε, hA⟩ := hD
  have hBs : IsSymz d (seedOf Q0 ks).B := seedB_symz h ks
  have hpos_iff := BT_pos_iff h ks
  rw [seedB_mutateS ks k]
  set t := seedOf Q0 ks with ht
  set B := t.B with hBdef
  have hB's : IsSymz d (mutate k B) := hBs.mutate k
  change ∀ i j, aTS d Q0 ks i j = ε i * ε j * DmatS d B π i j at hA
  change ∃ ε' : Fin n → ℤ, (∀ i, ε' i = 1 ∨ ε' i = -1) ∧
    ∀ i j, aTS d Q0 (ks ++ [k]) i j = ε' i * ε' j * DmatS d (mutate k B) π i j
  have hkj : ∀ j, j ≠ π → 0 ≤ B k j := fun j hj => sz_nonneg_of_nonpos hBs (hsrc j hj)
  have hkπ0 : B k π ≤ 0 := sz_nonpos_of_nonneg hBs hπk
  have hrel : d k * B k π = -(d π * B π k) := hBs.2 k π
  -- the mutated matrix
  have hM_π : ∀ j, j ≠ π → j ≠ k → mutate k B π j = B π j + B π k * B k j := fun j hjπ hjk => by
    simp only [mutate, if_neg (show ¬ (π = k ∨ j = k) by tauto)]
    rw [show pos (B π k) = B π k from max_eq_left hπk, show pos (B k j) = B k j from max_eq_left (hkj j hjπ),
      show pos (-B k j) = 0 from max_eq_right (by linarith [hkj j hjπ])]
    ring
  have hM_J : ∀ i j, i ≠ π → i ≠ k → j ≠ π → j ≠ k → mutate k B i j = B i j := fun i j hiπ hik hjπ hjk => by
    simp only [mutate, if_neg (show ¬ (i = k ∨ j = k) by tauto)]
    rw [show pos (B i k) = 0 from max_eq_right (hsrc i hiπ),
      show pos (-B k j) = 0 from max_eq_right (by linarith [hkj j hjπ])]
    ring
  -- entries of the old and new pivot companions
  have hDkj : ∀ j, j ≠ π → j ≠ k → DmatS d B π k j = -(d k * B k j) := fun j hjπ hjk => by
    rw [DmatS_off (Ne.symm hjk) hkπ hjπ, abs_of_nonneg (mul_nonneg (h.pos k).le (hkj j hjπ))]
  have hDjk : ∀ j, j ≠ π → j ≠ k → DmatS d B π j k = -(d k * B k j) := fun j hjπ hjk => by
    rw [DmatS_symm hBs]; exact hDkj j hjπ hjk
  have hDkπ : DmatS d B π k π = d π * B π k := DmatS_right hkπ
  have hDπk : DmatS d B π π k = d π * B π k := DmatS_left hkπ.symm
  have hDπj : ∀ j, j ≠ π → DmatS d B π π j = d π * B π j := fun j hjπ => DmatS_left (Ne.symm hjπ)
  have hD'kj : ∀ j, j ≠ π → j ≠ k → DmatS d (mutate k B) π k j = -(d k * B k j) := fun j hjπ hjk => by
    rw [DmatS_off (Ne.symm hjk) hkπ hjπ]
    simp only [mutate, true_or, if_true]
    rw [mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (h.pos k).le (hkj j hjπ))]
  have hD'kπ : DmatS d (mutate k B) π k π = -(d π * B π k) := by
    rw [DmatS_right hkπ]; simp [mutate]
  have hD'πj : ∀ j, j ≠ π → j ≠ k →
      DmatS d (mutate k B) π π j = d π * (B π j + B π k * B k j) := fun j hjπ hjk => by
    rw [DmatS_left (Ne.symm hjπ), hM_π j hjπ hjk]
  have hD'ij : ∀ i j, i ≠ π → j ≠ π → i ≠ k → j ≠ k → i ≠ j →
      DmatS d (mutate k B) π i j = DmatS d B π i j := fun i j hiπ hjπ hik hjk hij => by
    rw [DmatS_off hij hiπ hjπ, DmatS_off hij hiπ hjπ, hM_J i j hiπ hik hjπ hjk]
  have hsym' := aTS_symm h (ks ++ [k])
  have hdiag' := aTS_self hST h hup (ks ++ [k])
  by_cases hg : Nonneg (t.cvec k)
  · -- green: the signs stay
    have hm : ∀ j, j ≠ π → mcoef t k j = B k j := fun j hj => by
      unfold mcoef; rw [if_pos hg]; exact max_eq_left (hkj j hj)
    have hmπ : mcoef t k π = 0 := by unfold mcoef; rw [if_pos hg]; exact max_eq_right hkπ0
    have hsg : ∀ j, j ≠ π → j ≠ k → ε k * ε j * B k j = B k j := fun j hjπ hjk => by
      rcases (hkj j hjπ).lt_or_eq with hpos | h0
      · have hh := green_outS hST h hup ks hg ((hpos_iff k j).2 hpos)
        rw [hA, hDkj j hjπ hjk] at hh
        have hdk := h.pos k
        rcases sign_prod hε k j with e | e
        · rw [e, one_mul]
        · rw [e] at hh; nlinarith
      · rw [← h0, mul_zero]
    refine ⟨ε, hε, dform_assembleS (π := π) (k := k) hsym' hdiag' hB's hε (fun j hjk => ?_)
      (fun j hjπ hjk => ?_) (fun i j hiπ hjπ hik hjk hij => ?_)⟩
    · rw [aTS_mutate_k hST h hup ks k hjk]
      by_cases hjπ : j = π
      · rw [hjπ, hmπ, hA, hDkπ, hD'kπ]; ring
      · rw [hm j hjπ, hA, hDkj j hjπ hjk, hD'kj j hjπ hjk]
        linear_combination (2 * d k) * hsg j hjπ hjk
    · rw [aTS_mutate hST h hup ks k hkπ.symm hjk, hm j hjπ, hmπ]
      simp only [hA]
      rw [hDπj j hjπ, hDπk, hD'πj j hjπ hjk]
      linear_combination (d π * ε π * B π k) * (ε j * hsg j hjπ hjk - ε k * B k j * sign_sq hε j)
    · rw [aTS_mutate hST h hup ks k hik hjk, hm i hiπ, hm j hjπ]
      simp only [hA]
      rw [hDjk i hiπ hik, hDkj j hjπ hjk, hD'ij i j hiπ hjπ hik hjk hij]
      linear_combination (-(d k * B k j)) * hsg i hiπ hik + (-(d k * B k i)) * hsg j hjπ hjk
  · -- red: the sign of `k` flips
    have hm : ∀ j, j ≠ π → mcoef t k j = 0 := fun j hj => by
      unfold mcoef; rw [if_neg hg]; exact max_eq_right (by linarith [hkj j hj])
    have hmπ : mcoef t k π = -B k π := by
      unfold mcoef; rw [if_neg hg]; exact max_eq_left (by linarith)
    have hsr : ε π * ε k * B π k = -B π k := by
      rcases hπk.lt_or_eq with hpos | h0
      · have hh := red_inS hST h hup ks hg ((hpos_iff π k).2 hpos)
        rw [hA, hDπk] at hh
        have hdπ := h.pos π
        rcases sign_prod hε π k with e | e
        · rw [e] at hh; nlinarith
        · rw [e]; ring
      · rw [← h0]; ring
    set ε' := Function.update ε k (-ε k) with hε'def
    have e'k : ε' k = -ε k := Function.update_self _ _ _
    have e'j : ∀ j, j ≠ k → ε' j = ε j := fun j hj => Function.update_of_ne hj _ _
    have hε' : ∀ i, ε' i = 1 ∨ ε' i = -1 := fun i => by
      by_cases hi : i = k
      · rw [hi, e'k]; rcases hε k with h | h <;> rw [h] <;> norm_num
      · rw [e'j i hi]; exact hε i
    refine ⟨ε', hε', dform_assembleS (π := π) (k := k) hsym' hdiag' hB's hε' (fun j hjk => ?_)
      (fun j hjπ hjk => ?_) (fun i j hiπ hjπ hik hjk hij => ?_)⟩
    · rw [aTS_mutate_k hST h hup ks k hjk, e'k, e'j j hjk]
      by_cases hjπ : j = π
      · rw [hjπ, hmπ, hA, hDkπ, hD'kπ]
        linear_combination (-2 * d π) * hsr + 2 * hrel
      · rw [hm j hjπ, hA, hDkj j hjπ hjk, hD'kj j hjπ hjk]; ring
    · rw [aTS_mutate hST h hup ks k hkπ.symm hjk, hm j hjπ, hmπ, e'j π hkπ.symm, e'j j hjk]
      simp only [hA]
      rw [hDπj j hjπ, hDπk, hDkj j hjπ hjk, hD'πj j hjπ hjk]
      linear_combination (ε k * ε j * B k j) * hrel +
        (-(d π) * ε j * B k j) * (ε π * hsr - ε k * B π k * sign_sq hε π)
    · rw [aTS_mutate hST h hup ks k hik hjk, hm i hiπ, hm j hjπ, e'j i hik, e'j j hjk]
      simp only [hA]
      rw [hD'ij i j hiπ hjπ hik hjk hij]; ring

end Seed

/-- Admissibility survives simultaneous sign changes. -/
lemma admissible_conjS {S D B : Mat n} {ε : Fin n → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hSD : ∀ i j, S i j = ε i * ε j * D i j) (hB : IsSymz d B) (hadm : AdmissibleS d S B) :
    AdmissibleS d D B := by
  obtain ⟨hd, habs, hcyc⟩ := hadm
  have habsD : ∀ i j, |S i j| = |D i j| := fun i j => by
    rw [hSD, abs_mul, abs_mul]
    rcases hε i with h | h <;> rcases hε j with h' | h' <;> simp [h, h']
  refine ⟨fun i => ?_, fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · have := hd i; rwa [hSD, sign_sq hε, one_mul] at this
  · rw [← habsD]; exact habs i j hij
  · have hD0 : ∀ i, D (w i) (w (finRotate ℓ i)) ≠ 0 := fun i h0 => by
      have := habs _ _ (cyc_neS hB hw i); rw [habsD, h0, abs_zero] at this
      exact hw.adj i ((mul_eq_zero.1 (abs_eq_zero.1 this.symm)).resolve_left (hB.pos _).ne')
    exact (parity_conj hε hSD hD0).symm.trans (hcyc ℓ w hw)

/-- **The second source game never blocks** (skew-symmetrizable). -/
theorem game2_noblockS {S B : Mat n} (hB : IsSymz d B) (hadm : AdmissibleS d S B) {π : Fin n}
    (hD : DFormS d S B π)
    (r : Fin n → ℕ) (hr : ∀ a b, a ≠ π → b ≠ π → 0 < B a b → r a < r b) {i0 : Fin n} (hz : 0 < B π i0)
    (hanc : ∀ k f, IsPathIn B (fun j => j ≠ π) f k → 0 < k → f k = i0 → B π (f 0) ≤ 0)
    (hblk : ∃ k f, IsPathIn B (fun j => j ≠ π) f k ∧ f k = i0 ∧ B π (f 0) < 0) : False := by
  classical
  obtain ⟨ε, hε, hSD⟩ := hD
  have hDadm := admissible_conjS hε hSD hB hadm
  obtain ⟨ℓ, w, hw, hno, -, ⟨iπ, hiπ⟩, ⟨ii, hii⟩, -, hpos⟩ :=
    block_cycleS hB (H := fun j => j ≠ π) (fun h => h rfl) r hr hz hanc hblk
  have hcyc := hDadm.2.2 ℓ w hw
  rw [iff_false_intro hno, iff_false] at hcyc
  apply hcyc
  have hπi : π ≠ i0 := fun h => by rw [h] at hz; rw [hB.diag] at hz; exact lt_irrefl _ hz
  have hadj : ii = finRotate ℓ iπ ∨ iπ = finRotate ℓ ii := by
    by_contra hna
    push Not at hna
    have := hw.chordless iπ ii (fun h => hπi (by rw [← hiπ, ← hii, h])) hna.1 hna.2
    rw [hiπ, hii] at this; omega
  rcases hadj with h | h
  · have hF : (Finset.univ.filter fun i => 0 < DmatS d B π (w i) (w (finRotate ℓ i))) = {iπ} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        rcases DmatS_pos hB (cyc_neS hB hw i) hp with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hw.inj (h1.trans hiπ.symm)
        · have e1 := hw.inj ((hpos i h2).trans hii.symm)
          have e2 := hw.inj (h1.trans hiπ.symm)
          rw [e1, h] at e2; exact absurd e2 (rot_rot_ne hw.three iπ)
      · rintro rfl; rw [hiπ, ← h, hii, DmatS_left hπi]; exact mul_pos (hB.pos π) hz
    rw [hF, Finset.card_singleton]; exact odd_one
  · have hF : (Finset.univ.filter fun i => 0 < DmatS d B π (w i) (w (finRotate ℓ i))) = {ii} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        rcases DmatS_pos hB (cyc_neS hB hw i) hp with ⟨h1, h2⟩ | ⟨-, h2⟩
        · have e1 := hw.inj (h1.trans hiπ.symm)
          have e2 := hw.inj ((hpos _ h2).trans hii.symm)
          rw [e1, h] at e2; exact absurd e2 (rot_rot_ne hw.three ii)
        · exact hw.inj ((hpos i h2).trans hii.symm)
      · rintro rfl; rw [hii, ← h, hiπ, DmatS_right (Ne.symm hπi)]; exact mul_pos (hB.pos π) hz
    rw [hF, Finset.card_singleton]; exact odd_one

end QuiverMutation.SkewP
