import QuiverMutation.Affine.MacroF
import QuiverMutation.Affine.Correct

/-!
# Soundness of the fueled affine macro

Every state returned by `affMacroF` is reached by a legal play inside `P` (`affMacroF_reach`); the same
arguments as for `affMacro` (`Correct.lean`), with the capped flag `flagF` (a state over the cap counts as
flagged, so "not flagged" still implies `¬ Flag`).
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) {S : Finset (Fin n)} {y : Fin n}

/-- The budget part of `flagX_false`, for any raw oracle. -/
lemma flagX_false_fired (O : RawO n) {bud : ℕ} {Γ : Fin n → Vec n} {cs : List (Fin n)}
    {X : EMat (Fin cs.length)} (h : (flagX A O S y bud Γ cs X).val = false) :
    firedSum X (posV A Γ y cs) ≤ bud := by
  unfold flagX at h
  simp only [Costed.val_bind] at h
  by_contra hc
  rw [if_neg hc] at h; simp at h

lemma flagX_false {bud : ℕ} {Γ : Fin n → Vec n} {cs : List (Fin n)} {X : EMat (Fin cs.length)}
    (h : (flagX A O S y bud Γ cs X).val = false) :
    ¬ Flag A φ S y (stateOf A Γ y cs X) ∧ firedSum X (posV A Γ y cs) ≤ bud := by
  unfold flagX at h
  simp only [Costed.val_bind] at h
  by_cases hc : firedSum X (posV A Γ y cs) ≤ bud
  · rw [if_pos hc] at h
    exact ⟨fun h' => by rw [(val_flagC A O S y _).2 h'] at h; exact absurd h (by simp), hc⟩
  · rw [if_neg hc] at h; simp at h

lemma simPB_reach {P : Finset (Fin n)} :
    ∀ (f b : ℕ) (Γ : Fin n → Vec n), Reach A φ S y P Γ (simPB A O S y P f b Γ).val.1 ∧
      ((simPB A O S y P f b Γ).val.2.1 = true → EndP A φ S P y (simPB A O S y P f b Γ).val.1) := by
  intro f
  induction f with
  | zero => intro b Γ; exact ⟨.refl _, fun h => by simp [simPB] at h⟩
  | succ f ih =>
    intro b Γ
    simp only [simPB, Costed.val_bind]
    by_cases hT : TPosR A φ S y Γ
    · have ht : (tposC O A S y Γ).val = true := (val_tposC_raw A O S y Γ).2 hT
      simp only [ht, if_true, Costed.val_pure]
      exact ⟨.refl _, fun _ => Or.inl hT⟩
    · have ht : (tposC O A S y Γ).val = false := by
        rcases h : (tposC O.toRawO A S y Γ).val with _ | _
        · rfl
        · exact absurd ((val_tposC_raw A O S y Γ).1 h) hT
      simp only [ht, Bool.false_eq_true, if_false]
      rcases hs : selC A P y Γ with _ | σ
      · simp only [Costed.val_pure]
        exact ⟨.refl _, fun _ => Or.inr (selC_none' A hs)⟩
      · obtain ⟨hσ, hp⟩ := selC_some' A hs
        simp only [Costed.val_bind]
        split_ifs
        · obtain ⟨h1, h2⟩ := ih _ (fireAt A Γ y σ)
          exact ⟨.step σ hT hσ hp h1, h2⟩
        · simp only [Costed.val_pure]
          exact ⟨.refl _, fun h => by simp at h⟩

variable {cs : List (Fin n)}

theorem blockB_sound {M : Matrix (Fin cs.length) (Fin cs.length) ℤ} {δ : Fin cs.length → ℤ}
    (hA : AffData M δ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ (f : ℕ) (R : Fin cs.length → LQ) (Γc : Fin n → Vec n) (rem used : ℕ) (r : (Fin n → Vec n) × ℕ),
      Frame A φ S y Γc → compM A Γc cs = M →
      (∀ z ∈ UGFinite.S M, 0 < evG R z → 0 < evG (posV A Γc y cs) z) → ¬ Flag A φ S y Γc →
      (blockB A O S y M cs.get R Γc rem used f).val = some r → Reach A φ S y cs.toFinset Γc r.1 := by
  intro f
  induction f with
  | zero => intro R Γc rem used r _ _ _ _ h; simp [blockB] at h
  | succ f ih =>
    intro R Γc rem used r hF hM htr hfl h
    simp only [blockB] at h
    rcases hR : firstPos R with _ | a
    · rw [hR] at h; simp at h
    rw [hR] at h
    have ha := firstPos_some hR
    have hpa : 0 < posR A Γc y (cs.get a) := by
      have := htr (UGFinite.e a) (UGFinite.e_mem hA.gcm a) (by rw [evG_e]; exact ha)
      rwa [evG_e] at this
    have hT : ¬ TPosR A φ S y Γc := fun hT => hfl (Or.inl hT)
    have hmem : cs.get a ∈ cs.toFinset := List.mem_toFinset.2 (List.get_mem _ _)
    have hstep := Reach.single A hT hmem hpa
    simp only [Costed.val_bind] at h
    split_ifs at h with hb
    · simp only [Costed.val_bind] at h
      by_cases hfl' : (flagC A O S y (fireAt A Γc y (cs.get a))).val = true
      · rw [if_pos hfl'] at h
        simp only [Costed.val_pure, Option.some.injEq] at h
        subst h
        exact hstep
      · rw [if_neg hfl'] at h
        have hF' := hF.fire A (cs.get a)
        have hM' : compM A (fireAt A Γc y (cs.get a)) cs = M := by rw [compM_fire A hF hcs, hM]
        have htr' : ∀ z ∈ UGFinite.S M, 0 < evG (fireG M R a) z →
            0 < evG (posV A (fireAt A Γc y (cs.get a)) y cs) z := by
          rw [posV_fire A hF hcs, hM]
          exact transfer_fire hA htr ha
        have hfl'' : ¬ Flag A φ S y (fireAt A Γc y (cs.get a)) := fun h' =>
          hfl' ((val_flagC A O S y _).2 h')
        exact .step _ hT hmem hpa (ih _ _ _ _ _ hF' hM' htr' hfl'' h)
    · simp only [Costed.val_pure, Option.some.injEq] at h
      subst h
      exact .refl _

section RAF

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma shearPreF_word (T : Fin m → List (Fin m)) (cv : Fin (m - 1) → ℚ) (t : ℚ) :
    IsWordMat M (shearPreF M T cv t) := by
  unfold shearPreF
  have key : ∀ (l : List (Fin (m - 1))) (acc : EMat (Fin m)), IsWordMat M acc →
      IsWordMat M (l.foldl (fun acc i =>
        acc * (if 0 < round (t * cv i) then powSq (mats M (T (emb i)).reverse) (round (t * cv i)).toNat
          else powSq (mats M (T (emb i))) (-round (t * cv i)).toNat)) acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons i l ih =>
      intro acc h
      refine ih _ (h.mul ?_)
      split_ifs
      · rw [powSq_eq]; exact (IsWordMat.mats M _).pow _
      · rw [powSq_eq]; exact (IsWordMat.mats M _).pow _
  exact key _ 1 (IsWordMat.one M)

theorem raF_sound (hA : AffData M δ) {T : Fin m → List (Fin m)} {cv : Fin (m - 1) → ℚ} {fuel : ℕ}
    {t : ℚ} {Q : Fin m → LQ} (hlev : evG Q δ < 0) (hreg : Regular M Q) {X : EMat (Fin m)}
    (h : raF M T cv fuel t Q = some X) : IsAct M Q X := by
  obtain ⟨Ew, hEw⟩ := shearPreF_word (M := M) T cv t
  unfold raF at h
  obtain ⟨u, hu, rfl⟩ := tailSort_sound M fuel _ _ _ h
  rw [← hEw] at hu ⊢
  rw [actS_mats] at hu
  exact isAct_word hA hlev hreg Ew ⟨u, hu, rfl⟩

end RAF

/-- **The fueled fast path is sound.** -/
theorem fastB_sound {X bud : ℕ} {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S)
    (hpsd : ∀ x, 0 ≤ UGFinite.Q (compM A Γ cs) x x) {r : (Fin n → Vec n) × ℕ}
    (h : (fastB A O S y X bud cs Γ).val = some r) : Reach A φ S y cs.toFinset Γ r.1 := by
  unfold fastB at h
  by_cases hm : 0 < cs.length
  swap
  · rw [dif_neg hm] at h; simp at h
  rw [dif_pos hm] at h
  simp only [Costed.val_bind] at h
  by_cases hf0 : (flagC A O S y Γ).val = true
  · rw [if_pos hf0] at h; simp at h; subst h; exact .refl _
  rw [if_neg hf0] at h
  have hfl0 : ¬ Flag A φ S y Γ := fun h' => hf0 ((val_flagC A O S y Γ).2 h')
  by_cases hnp : decide (∀ a, posR A Γ y (cs.get a) ≤ 0) = true
  · rw [if_pos hnp] at h; simp at h; subst h; exact .refl _
  rw [if_neg hnp] at h
  split at h
  · simp at h
  rename_i sd hsd
  by_cases hchk : (gcmCheck (compM A Γ cs) && connCheck (compM A Γ cs) && nullCheck (compM A Γ cs) sd.δ &&
      decide (∀ i, sd.δ i ≤ 2 * (1 + 2 * (classBound cs.length : ℤ)))) = true
  swap
  · simp only [hchk, Bool.not_false, if_true] at h; simp at h
  simp only [hchk, Bool.not_true, Bool.false_eq_true, if_false] at h
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hg, hc⟩, hn⟩, -⟩ := hchk
  have hG := gcm_of_gcmCheck hg
  have hnull := of_decide_eq_true hn
  have hA : AffData (compM A Γ cs) sd.δ :=
    AffData.of_connected hG hpsd (conn_of_connCheck hG hc) hnull.1 hnull.2
  have hb := chooseB_pos (posV A Γ y cs) sd.δ
  have hbd := bdel_pos hm hb hnull.1
  by_cases hcv : (!decide (∀ i, |coeffF (compM A Γ cs) (vvec (posV A Γ y cs)
      (chooseB (posV A Γ y cs) sd.δ) sd.δ) i| ≤ cvB cs.length (bvBound (posV A Γ y cs)
      (chooseB (posV A Γ y cs) sd.δ) sd.δ))) = true
  · simp only [hcv, if_true] at h; simp at h
  simp only [hcv, Bool.false_eq_true, if_false] at h
  generalize hbdef : chooseB (posV A Γ y cs) sd.δ = b at *
  set U : ℚ := if lev (posV A Γ y cs) sd.δ < 0 then 1 / (-(lev (posV A Γ y cs) sd.δ : ℚ))
    else Uf (vvec (posV A Γ y cs) b sd.δ) (2 ^ X + 1) with hUdef
  have hU0 : 0 ≤ U := by
    rw [hUdef]; split_ifs with hl
    · have : (0 : ℚ) < -(lev (posV A Γ y cs) sd.δ : ℚ) := by exact_mod_cast neg_pos.2 hl
      exact (one_div_pos.2 this).le
    · unfold Uf
      split
      · norm_num
      · exact div_nonneg (by positivity) (abs_nonneg _)
  have hUc : 0 ≤ lev (posV A Γ y cs) sd.δ ∨ U * (-(lev (posV A Γ y cs) sd.δ : ℚ)) ≤ 1 := by
    rcases lt_or_ge (lev (posV A Γ y cs) sd.δ) 0 with hl | hl
    · right; rw [hUdef, if_pos hl]
      have : (0 : ℚ) < -(lev (posV A Γ y cs) sd.δ : ℚ) := by exact_mod_cast neg_pos.2 hl
      rw [one_div, inv_mul_cancel₀ this.ne']
    · left; exact hl
  have hra : ∀ t X, raF (compM A Γ cs) sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t (Qfam (posV A Γ y cs) b sd.δ t) = some X →
      IsAct (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ t) X := fun t X hX =>
    raF_sound hA (Qfam_level hbd t) (Qfam_regular hA hb t) hX
  simp only [Costed.val_bind] at h
  split at h
  · simp at h
  rename_i XU hXU
  simp only [Costed.val_bind] at h
  by_cases hfU : (flagX A O S y bud Γ cs XU).val = true
  swap
  · have hfU' : (flagX A O S y bud Γ cs XU).val = false := by simpa using hfU
    rw [hfU'] at h
    simp only [Bool.not_false, if_true, Costed.val_pure] at h
    split_ifs at h with hex
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨_, _, _, _, _, hr⟩ := stateOf_reach A hF hcs hA hb hbd hU0 hUc (hra U XU hXU)
      (flagX_false A O hfU').1
    exact hr
  rw [hfU] at h
  simp only [Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind] at h
  set Inv : ℚ → EMat (Fin cs.length) → ℚ → Prop := fun tL XL tR =>
    0 ≤ tL ∧ tL ≤ tR ∧ (0 ≤ lev (posV A Γ y cs) sd.δ ∨ tR * (-(lev (posV A Γ y cs) sd.δ : ℚ)) ≤ 1) ∧
      IsAct (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tL) XL ∧ ¬ Flag A φ S y (stateOf A Γ y cs XL)
    with hInv
  have hI0 : Inv 0 1 U := by
    refine ⟨le_rfl, hU0, hUc, isAct_nil fun j => Qfam_zero_nonpos hb hbd j, ?_⟩
    rw [stateOf_one]; exact hfl0
  have hcond : ∀ t t' : ℚ, 0 ≤ t → t ≤ t' →
      (0 ≤ lev (posV A Γ y cs) sd.δ ∨ t' * (-(lev (posV A Γ y cs) sd.δ : ℚ)) ≤ 1) →
      (0 ≤ lev (posV A Γ y cs) sd.δ ∨ t * (-(lev (posV A Γ y cs) sd.δ : ℚ)) ≤ 1) := by
    intro t t' ht htt' hc
    rcases hc with hc | hc
    · exact Or.inl hc
    · rcases le_or_gt 0 (lev (posV A Γ y cs) sd.δ) with hl | hl
      · exact Or.inl hl
      · right
        have : (0 : ℚ) < -(lev (posV A Γ y cs) sd.δ : ℚ) := by exact_mod_cast neg_pos.2 hl
        nlinarith
  have hbis := bisectC_inv
    (fun t : ℚ => raF (compM A Γ cs) sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t (Qfam (posV A Γ y cs) b sd.δ t))
    (raCostF sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ)) (tailFuelF cs.length (bdel b sd.δ)))
    (flagX A O S y bud Γ cs) Inv
    (fun tL XL tR Xm hI _ _ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI
      exact ⟨h1, by linarith, hcond _ _ (by linarith) (by linarith) h3, h4, h5⟩)
    (fun tL XL tR Xm hI hX hf => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI
      exact ⟨by linarith, by linarith, h3, hra _ _ hX, (flagX_false A O hf).1⟩)
  generalize hr : (bisectC _ _ _ _ _ _ _).val = r at h
  rcases r with _ | ⟨tL, XL, tR⟩
  · simp at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hbis _ _ _ _ _ hI0 hr
  simp only at h
  obtain ⟨w, hw, hwX, hst, hpp, hreach⟩ :=
    stateOf_reach A hF hcs hA hb hbd h1 (hcond _ _ h1 h2 h3) h4 h5
  refine hreach.trans A (blockB_sound A O hA hcs _ _ _ _ _ _ (Frame_runW A hF w |> fun hh => by
      rw [hst]; exact hh) ?_ ?_ h5 h)
  · rw [hst, compM_runW A hF hcs]
  · have hpp' : PosPlay (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tR) w :=
      posPlay_mono hA w (fun z hz hq => Qfam_mono hb hbd h1 h2 hz hq) hw.1
    have htr := transfer_play hA w (fun z hz hq => Qfam_actual hb hbd (h1.trans h2) h3 hz hq) hpp'
    have hwX' : XL = mats (compM A Γ cs) w := hwX.symm
    rw [hst, posV_runW A hF hcs, hwX', actS_mats]
    exact htr

lemma compRunB_reach {X bud : ℕ} {P : Finset (Fin n)} {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ)
    (hPS : P ⊆ S) (hpsd : PsdSpan A Γ P) (hcs : ∀ a, cs.get a ∈ P) :
    Reach A φ S y cs.toFinset Γ (compRunB A O S y X bud cs Γ).val.1 := by
  have hyP : y ∉ P := fun h => hF.yS (hPS h)
  have hcsS : ∀ a, cs.get a ∈ S := fun a => hPS (hcs a)
  unfold compRunB
  simp only [Costed.val_bind]
  obtain ⟨h1, -⟩ := simPB_reach A O (P := cs.toFinset) (S := S) (y := y) ((cs.length + 1) ^ 3 + 1) bud Γ
  split_ifs with hfin
  · exact h1
  · simp only [Costed.val_bind]
    set r1 := (simPB A O S y cs.toFinset ((cs.length + 1) ^ 3 + 1) bud Γ).val
    rcases ho : (fastB A O S y X r1.2.2 cs r1.1).val with _ | ⟨Γ2, used⟩
    · exact h1
    · simp only [Costed.val_pure]
      have hF1 := Frame.reach A h1 hF
      have hpsd1 := PsdSpan.reach A (h1.mono A (fun σ hσ => by
        obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a)) hyP hpsd
      exact h1.trans A (fastB_sound A O hF1 hcsS (psd_compM A hpsd1 hcs) ho)

lemma phase1B_reach {X : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n), Frame A φ S y Γ → PsdSpan A Γ P →
      Reach A φ S y P Γ (phase1B A O S y X P l bud Γ).val := by
  have hyP : ∀ {Γ : Fin n → Vec n}, Frame A φ S y Γ → y ∉ P := fun hF h => hF.yS (hPS h)
  intro l
  induction l with
  | nil => intro bud Γ _ _; exact .refl _
  | cons i l ih =>
    intro bud Γ hF hpsd
    simp only [phase1B, Costed.val_bind]
    have hcs := compOf_sub A Γ P i
    have h1 := (compRunB_reach A O (X := X) (bud := bud) hF hPS hpsd hcs).mono A (fun σ hσ => by
      obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a)
    exact h1.trans A (ih _ _ (Frame.reach A h1 hF) (PsdSpan.reach A h1 (hyP hF) hpsd))

/-- **The fueled macro returns a state reached by a legal play inside `P`.** -/
theorem affMacroF_reach {X : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ : Fin n → Vec n}
    (hF : Frame A φ S y Γ) (hpsd : PsdSpan A Γ P) :
    Reach A φ S y P Γ (affMacroF A O S y X Γ P).val := by
  unfold affMacroF
  split_ifs
  · exact .refl _
  · exact phase1B_reach A O hPS (nodesOf P) (2 ^ X) Γ hF hpsd

end Affine

end QuiverMutation
