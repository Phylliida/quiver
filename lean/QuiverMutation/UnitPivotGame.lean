import QuiverMutation.UnitPivot

/-!
# The pivot companion survives the second source game

`DForm S B π`: `S` is the pivot companion `Dmat B π` up to simultaneous sign changes. In the second source game
(distinguished vertex `π`) every mutation is at a vertex `k ≠ π` that is a source of the part off `π`
(`b_jk ≤ 0` for `j ≠ π`) with `b_πk ≥ 0`. Such a mutation keeps `DForm` for the c-vector companion
(`dform_mutate`):
* `k` green: the red/green rule (`green_out`) makes `ε_k = ε_j` on the out-neighbours of `k`; the signs stay;
* `k` red: the rule (`red_in`) makes `ε_k = -ε_π` when `π → k`; the sign of `k` flips.
In both cases row `π` becomes `b_πj + b_πk b_kj = b'_πj` and the part off `π` keeps its Cartan signs.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `S` is the pivot companion up to simultaneous sign changes. -/
def DForm (S B : Mat n) (π : Fin n) : Prop :=
  ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, S i j = ε i * ε j * Dmat B π i j

lemma sign_sq {ε : Fin n → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i : Fin n) : ε i * ε i = 1 := by
  rcases hε i with h | h <;> rw [h] <;> norm_num

lemma sign_prod {ε : Fin n → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i j : Fin n) :
    ε i * ε j = 1 ∨ ε i * ε j = -1 := by
  rcases hε i with h | h <;> rcases hε j with h' | h' <;> rw [h, h'] <;> norm_num

lemma Dmat_diag (B : Mat n) (π i : Fin n) : Dmat B π i i = 2 := by simp [Dmat]

lemma Dmat_off {B : Mat n} {π i j : Fin n} (hij : i ≠ j) (hi : i ≠ π) (hj : j ≠ π) :
    Dmat B π i j = -|B i j| := by
  unfold Dmat; rw [if_neg hij, if_neg hi, if_neg hj]

/-- Rows `k`, `π` and the block off `{k, π}` determine a symmetric companion with `2` on the diagonal. -/
lemma dform_assemble {S B : Mat n} (hsym : ∀ i j, S i j = S j i) (hdiag : ∀ i, S i i = 2) (hB : IsSkew B)
    {π k : Fin n} {ε : Fin n → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hk : ∀ j, j ≠ k → S k j = ε k * ε j * Dmat B π k j)
    (hπ : ∀ j, j ≠ π → j ≠ k → S π j = ε π * ε j * Dmat B π π j)
    (hJ : ∀ i j, i ≠ π → j ≠ π → i ≠ k → j ≠ k → i ≠ j → S i j = ε i * ε j * Dmat B π i j) :
    ∀ i j, S i j = ε i * ε j * Dmat B π i j := by
  intro i j
  by_cases hij : i = j
  · rw [hij, hdiag, Dmat_diag, sign_sq hε]; ring
  by_cases hik : i = k
  · rw [hik]; exact hk j fun h => hij (hik.trans h.symm)
  by_cases hjk : j = k
  · rw [hjk, hsym, hk i hik, Dmat_symm hB π k i]; ring
  by_cases hiπ : i = π
  · rw [hiπ]; exact hπ j (fun h => hij (hiπ.trans h.symm)) hjk
  by_cases hjπ : j = π
  · rw [hjπ, hsym, hπ i hiπ hik, Dmat_symm hB π π i]; ring
  exact hJ i j hiπ hjπ hik hjk hij

section Seed

variable {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
include hskew hup

/-- **One step of the second source game keeps the pivot form.** -/
theorem dform_mutate (ks : List (Fin n)) {π k : Fin n} (hkπ : k ≠ π)
    (hsrc : ∀ j, j ≠ π → (seedOf Q0 ks).B j k ≤ 0) (hπk : 0 ≤ (seedOf Q0 ks).B π k)
    (hD : DForm (cGram Q0 ks) (seedOf Q0 ks).B π) :
    DForm (cGram Q0 (ks ++ [k])) (seedOf Q0 (ks ++ [k])).B π := by
  classical
  obtain ⟨ε, hε, hA⟩ := hD
  have hBs : IsSkew (seedOf Q0 ks).B := seedB_skew hskew hup ks
  rw [seedB_mutate hskew hup ks k]
  set t := seedOf Q0 ks with ht
  set B := t.B with hBdef
  have hB's : IsSkew (mutate k B) := mutate_isSkew hBs
  change ∀ i j, aT Q0 ks i j = ε i * ε j * Dmat B π i j at hA
  change ∃ ε' : Fin n → ℤ, (∀ i, ε' i = 1 ∨ ε' i = -1) ∧
    ∀ i j, aT Q0 (ks ++ [k]) i j = ε' i * ε' j * Dmat (mutate k B) π i j
  have hkj : ∀ j, j ≠ π → 0 ≤ B k j := fun j hj => by have := hsrc j hj; rw [hBs j k]; linarith
  have hkπ0 : B k π ≤ 0 := by rw [hBs π k]; linarith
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
  have hDkj : ∀ j, j ≠ π → j ≠ k → Dmat B π k j = -B k j := fun j hjπ hjk => by
    rw [Dmat_off (Ne.symm hjk) hkπ hjπ, abs_of_nonneg (hkj j hjπ)]
  have hDjk : ∀ j, j ≠ π → j ≠ k → Dmat B π j k = -B k j := fun j hjπ hjk => by
    rw [Dmat_symm hBs]; exact hDkj j hjπ hjk
  have hDkπ : Dmat B π k π = B π k := Dmat_right hkπ
  have hDπk : Dmat B π π k = B π k := Dmat_left hkπ.symm
  have hDπj : ∀ j, j ≠ π → Dmat B π π j = B π j := fun j hjπ => Dmat_left (Ne.symm hjπ)
  have hD'kj : ∀ j, j ≠ π → j ≠ k → Dmat (mutate k B) π k j = -B k j := fun j hjπ hjk => by
    rw [Dmat_off (Ne.symm hjk) hkπ hjπ]
    simp only [mutate, true_or, if_true]
    rw [abs_neg, abs_of_nonneg (hkj j hjπ)]
  have hD'kπ : Dmat (mutate k B) π k π = -B π k := by
    rw [Dmat_right hkπ]; simp [mutate]
  have hD'πj : ∀ j, j ≠ π → j ≠ k → Dmat (mutate k B) π π j = B π j + B π k * B k j := fun j hjπ hjk => by
    rw [Dmat_left (Ne.symm hjπ), hM_π j hjπ hjk]
  have hD'ij : ∀ i j, i ≠ π → j ≠ π → i ≠ k → j ≠ k → i ≠ j →
      Dmat (mutate k B) π i j = Dmat B π i j := fun i j hiπ hjπ hik hjk hij => by
    rw [Dmat_off hij hiπ hjπ, Dmat_off hij hiπ hjπ, hM_J i j hiπ hik hjπ hjk]
  have hsym' := aT_symm hskew hup (ks ++ [k])
  have hdiag' := aT_self hskew hup (ks ++ [k])
  by_cases hg : Nonneg (t.cvec k)
  · -- green: the signs stay
    have hm : ∀ j, j ≠ π → mcoef t k j = B k j := fun j hj => by
      unfold mcoef; rw [if_pos hg]; exact max_eq_left (hkj j hj)
    have hmπ : mcoef t k π = 0 := by unfold mcoef; rw [if_pos hg]; exact max_eq_right hkπ0
    have hsg : ∀ j, j ≠ π → j ≠ k → ε k * ε j * B k j = B k j := fun j hjπ hjk => by
      rcases (hkj j hjπ).lt_or_eq with hpos | h0
      · have h := green_out hskew hup ks hg hpos
        rw [hA, hDkj j hjπ hjk] at h
        rcases sign_prod hε k j with e | e
        · rw [e, one_mul]
        · rw [e] at h; linarith
      · rw [← h0, mul_zero]
    refine ⟨ε, hε, dform_assemble (π := π) (k := k) hsym' hdiag' hB's hε (fun j hjk => ?_) (fun j hjπ hjk => ?_)
      (fun i j hiπ hjπ hik hjk hij => ?_)⟩
    · rw [aT_mutate_k hskew hup ks k hjk]
      by_cases hjπ : j = π
      · rw [hjπ, hmπ, hA, hDkπ, hD'kπ]; ring
      · rw [hm j hjπ, hA, hDkj j hjπ hjk, hD'kj j hjπ hjk]
        linear_combination 2 * hsg j hjπ hjk
    · rw [aT_mutate hskew hup ks k hkπ.symm hjk, hm j hjπ, hmπ]
      simp only [hA]
      rw [hDπj j hjπ, hDπk, hD'πj j hjπ hjk]
      linear_combination (ε π * B π k) * (ε j * hsg j hjπ hjk - ε k * B k j * sign_sq hε j)
    · rw [aT_mutate hskew hup ks k hik hjk, hm i hiπ, hm j hjπ]
      simp only [hA]
      rw [hDjk i hiπ hik, hDkj j hjπ hjk, hD'ij i j hiπ hjπ hik hjk hij]
      have hi := hsg i hiπ hik
      linear_combination (-B k j) * hi + (-B k i) * hsg j hjπ hjk
  · -- red: the sign of `k` flips
    have hm : ∀ j, j ≠ π → mcoef t k j = 0 := fun j hj => by
      unfold mcoef; rw [if_neg hg]; exact max_eq_right (by linarith [hkj j hj])
    have hmπ : mcoef t k π = B π k := by
      unfold mcoef; rw [if_neg hg]
      show max (-B k π) 0 = B π k
      rw [hBs π k, neg_neg]; exact max_eq_left hπk
    have hsr : ε π * ε k * B π k = -B π k := by
      rcases hπk.lt_or_eq with hpos | h0
      · have h := red_in hskew hup ks hg hpos
        rw [hA, hDπk] at h
        rcases sign_prod hε π k with e | e
        · rw [e] at h; linarith
        · rw [e]; ring
      · rw [← h0]; ring
    set ε' := Function.update ε k (-ε k) with hε'def
    have e'k : ε' k = -ε k := Function.update_self _ _ _
    have e'j : ∀ j, j ≠ k → ε' j = ε j := fun j hj => Function.update_of_ne hj _ _
    have hε' : ∀ i, ε' i = 1 ∨ ε' i = -1 := fun i => by
      by_cases hi : i = k
      · rw [hi, e'k]; rcases hε k with h | h <;> rw [h] <;> norm_num
      · rw [e'j i hi]; exact hε i
    refine ⟨ε', hε', dform_assemble (π := π) (k := k) hsym' hdiag' hB's hε' (fun j hjk => ?_) (fun j hjπ hjk => ?_)
      (fun i j hiπ hjπ hik hjk hij => ?_)⟩
    · rw [aT_mutate_k hskew hup ks k hjk, e'k, e'j j hjk]
      by_cases hjπ : j = π
      · rw [hjπ, hmπ, hA, hDkπ, hD'kπ]
        linear_combination (-2) * hsr
      · rw [hm j hjπ, hA, hDkj j hjπ hjk, hD'kj j hjπ hjk]; ring
    · rw [aT_mutate hskew hup ks k hkπ.symm hjk, hm j hjπ, hmπ, e'j π hkπ.symm, e'j j hjk]
      simp only [hA]
      rw [hDπj j hjπ, hDπk, hDkj j hjπ hjk, hD'πj j hjπ hjk]
      linear_combination (-ε j * B k j) * (ε π * hsr - ε k * B π k * sign_sq hε π)
    · rw [aT_mutate hskew hup ks k hik hjk, hm i hiπ, hm j hjπ, e'j i hik, e'j j hjk]
      simp only [hA]
      rw [hD'ij i j hiπ hjπ hik hjk hij]; ring

end Seed

/-- On a cycle, a simultaneous sign change keeps the parity of the number of positive entries. -/
lemma parity_conj {S D : Mat n} {ε : Fin n → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hSD : ∀ i j, S i j = ε i * ε j * D i j) {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hD0 : ∀ i, D (w i) (w (finRotate ℓ i)) ≠ 0) :
    Odd (Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card ↔
      Odd (Finset.univ.filter fun i => 0 < D (w i) (w (finRotate ℓ i))).card := by
  have he : ∀ i, edgeSgn S w i = ε (w i) * ε (w (finRotate ℓ i)) * edgeSgn D w i := fun i => by
    unfold edgeSgn; rw [hSD]
    rcases sign_prod hε (w i) (w (finRotate ℓ i)) with e | e <;> rw [e]
    · simp
    · rcases lt_or_gt_of_ne (hD0 i) with h | h
      · rw [if_pos (by linarith), if_neg (not_lt.2 h.le)]; norm_num
      · rw [if_neg (not_lt.2 (by linarith)), if_pos h]; norm_num
  have hrot := Equiv.prod_comp (finRotate ℓ) (fun i => ε (w i))
  simp only at hrot
  have hprod : ∏ i, ε (w i) * ε (w (finRotate ℓ i)) = 1 := by
    rw [Finset.prod_mul_distrib, hrot]; exact prod_sq_one _ _ fun i => sign_sq hε (w i)
  have key : ∏ i, edgeSgn S w i = ∏ i, edgeSgn D w i := by
    rw [Finset.prod_congr rfl fun i _ => he i, Finset.prod_mul_distrib, hprod, one_mul]
  rw [prod_edgeSgn, prod_edgeSgn] at key
  constructor <;> intro h
  · rcases Nat.even_or_odd (Finset.univ.filter fun i => 0 < D (w i) (w (finRotate ℓ i))).card with hb | hb
    · rw [h.neg_one_pow, hb.neg_one_pow] at key; norm_num at key
    · exact hb
  · rcases Nat.even_or_odd (Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card with ha | ha
    · rw [h.neg_one_pow, ha.neg_one_pow] at key; norm_num at key
    · exact ha

/-- Admissibility survives simultaneous sign changes. -/
lemma admissible_conj {S D B : Mat n} {ε : Fin n → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hSD : ∀ i j, S i j = ε i * ε j * D i j) (hB : IsSkew B) (hadm : Admissible S B) : Admissible D B := by
  obtain ⟨hd, habs, hcyc⟩ := hadm
  have habsD : ∀ i j, |S i j| = |D i j| := fun i j => by
    rw [hSD, abs_mul, abs_mul]
    rcases hε i with h | h <;> rcases hε j with h' | h' <;> simp [h, h']
  refine ⟨fun i => ?_, fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · have := hd i; rwa [hSD, sign_sq hε, one_mul] at this
  · rw [← habsD]; exact habs i j hij
  · have hD0 : ∀ i, D (w i) (w (finRotate ℓ i)) ≠ 0 := fun i h0 => by
      have := habs _ _ (cyc_ne hB hw i); rw [habsD, h0, abs_zero] at this
      exact hw.adj i (abs_eq_zero.1 this.symm)
    exact (parity_conj hε hSD hD0).symm.trans (hcyc ℓ w hw)

lemma rot_rot_ne {ℓ : ℕ} (h : 3 ≤ ℓ) (i : Fin ℓ) : finRotate ℓ (finRotate ℓ i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  intro he
  have := congrArg Fin.val he
  rw [rot_val' (by omega), rot_val' (by omega)] at this
  have hi := i.isLt
  split_ifs at this <;> omega

/-- **The second source game never blocks.** With the pivot form, a block at `i₀` (no positive strict ancestor,
a negative one) gives a non-oriented chordless cycle on which `Dmat` has exactly one positive edge `π → i₀`. -/
theorem game2_noblock {S B : Mat n} (hB : IsSkew B) (hadm : Admissible S B) {π : Fin n} (hD : DForm S B π)
    (r : Fin n → ℕ) (hr : ∀ a b, a ≠ π → b ≠ π → 0 < B a b → r a < r b) {i0 : Fin n} (hz : 0 < B π i0)
    (hanc : ∀ k f, IsPathIn B (fun j => j ≠ π) f k → 0 < k → f k = i0 → B π (f 0) ≤ 0)
    (hblk : ∃ k f, IsPathIn B (fun j => j ≠ π) f k ∧ f k = i0 ∧ B π (f 0) < 0) : False := by
  classical
  obtain ⟨ε, hε, hSD⟩ := hD
  have hDadm := admissible_conj hε hSD hB hadm
  obtain ⟨ℓ, w, hw, hno, -, ⟨iπ, hiπ⟩, ⟨ii, hii⟩, -, hpos⟩ :=
    block_cycle hB (H := fun j => j ≠ π) (fun h => h rfl) r hr hz hanc hblk
  have hcyc := hDadm.2.2 ℓ w hw
  rw [iff_false_intro hno, iff_false] at hcyc
  apply hcyc
  have hπi : π ≠ i0 := fun h => by rw [h] at hz; have := hB i0 i0; omega
  have hadj : ii = finRotate ℓ iπ ∨ iπ = finRotate ℓ ii := by
    by_contra hna
    push Not at hna
    have := hw.chordless iπ ii (fun h => hπi (by rw [← hiπ, ← hii, h])) hna.1 hna.2
    rw [hiπ, hii] at this; omega
  rcases hadj with h | h
  · have hF : (Finset.univ.filter fun i => 0 < Dmat B π (w i) (w (finRotate ℓ i))) = {iπ} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        rcases Dmat_pos (cyc_ne hB hw i) hp with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact hw.inj (h1.trans hiπ.symm)
        · have e1 := hw.inj ((hpos i h2).trans hii.symm)
          have e2 := hw.inj (h1.trans hiπ.symm)
          rw [e1, h] at e2; exact absurd e2 (rot_rot_ne hw.three iπ)
      · rintro rfl; rw [hiπ, ← h, hii, Dmat_left hπi]; exact hz
    rw [hF, Finset.card_singleton]; exact odd_one
  · have hF : (Finset.univ.filter fun i => 0 < Dmat B π (w i) (w (finRotate ℓ i))) = {ii} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        rcases Dmat_pos (cyc_ne hB hw i) hp with ⟨h1, h2⟩ | ⟨-, h2⟩
        · have e1 := hw.inj (h1.trans hiπ.symm)
          have e2 := hw.inj ((hpos _ h2).trans hii.symm)
          rw [e1, h] at e2; exact absurd e2 (rot_rot_ne hw.three ii)
        · exact hw.inj ((hpos i h2).trans hii.symm)
      · rintro rfl; rw [hii, ← h, hiπ, Dmat_right (Ne.symm hπi)]; exact hz
    rw [hF, Finset.card_singleton]; exact odd_one

end QuiverMutation
