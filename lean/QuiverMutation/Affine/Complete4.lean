import QuiverMutation.Affine.Complete3

/-!
# Completeness of the fueled fast path: the main theorem `fastB_complete`
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

section Pure

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma fireG_lexF (q β : Fin m → ℚ) (i : Fin m) :
    fireG M (lexF q β) i = lexF (fireG M q i) (fireG M β i) := by
  funext j
  simp only [fireG, lexF, LQ.mk_zsmul, LQ.mk_sub, zsmul_eq_mul]

lemma playG_lexF (q β : Fin m → ℚ) : ∀ w, playG M (lexF q β) w = lexF (playG M q w) (playG M β w) := by
  intro w
  induction w generalizing q β with
  | nil => rfl
  | cons a w ih => simp only [playG_cons, fireG_lexF, ih]

lemma playG_cast (p : Fin m → ℤ) :
    ∀ w, playG M (fun j => (p j : ℚ)) w = fun j => ((playG M p w j : ℤ) : ℚ) := by
  intro w
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    simp only [playG_cons]
    rw [← ih]
    congr 1
    funext j; simp [fireG, zsmul_eq_mul]

lemma playG_smul (c : ℚ) (q : Fin m → ℚ) : ∀ w, playG M (c • q) w = c • playG M q w := by
  intro w
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [playG_cons]
    rw [← ih]
    congr 1
    funext j; simp only [fireG, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]; ring

lemma LQ.fst_nonpos {x : LQ} (h : x ≤ 0) : x.fst ≤ 0 := by
  rw [← LQ.eta x, LQ.zero_def, LQ.mk_le_mk] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

lemma two_le_of_aff (hA : AffData M δ) (hm : 0 < m) : 2 ≤ m := by
  by_contra h
  push Not at h
  obtain rfl : m = 1 := by omega
  have := hA.null 0
  simp [hA.gcm.diag] at this
  have := hA.pos 0; omega

lemma chooseB_le_two' (p δ : Fin m → ℤ) (i : Fin m) : chooseB p δ i ≤ 2 := by
  have hc : ∀ b ∈ bCands m, b i ≤ 2 := by
    intro b hb
    simp only [bCands, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hb
    rcases hb with rfl | ⟨k, rfl⟩
    · norm_num
    · show (if i = k then (2 : ℤ) else 1) ≤ 2
      split_ifs <;> norm_num
  unfold chooseB
  rcases h : (bCands m).find? (fun b => decide (vvec p b δ ≠ 0)) with _ | b
  · simp
  · simp only [Option.getD_some]; exact hc b (List.mem_of_find?_eq_some h)

lemma firedSum_one' (p : Fin m → ℤ) : firedSum (1 : EMat (Fin m)) p = 0 := by
  simp [firedSum, actR_one]

lemma chooseB_spec (p δ : Fin m → ℤ) (h : ∃ b ∈ bCands m, vvec p b δ ≠ 0) :
    vvec p (chooseB p δ) δ ≠ 0 := by
  have hs : ((bCands m).find? fun b => decide (vvec p b δ ≠ 0)).isSome := by
    rw [List.find?_isSome]; obtain ⟨b, hb, hv⟩ := h; exact ⟨b, hb, by simpa using hv⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  have := List.find?_some hb
  unfold chooseB; rw [hb]; simpa using this

lemma chooseB_v_ne (hm2 : 2 ≤ m) {p δ : Fin m → ℤ} (hp : ∃ a, 0 < p a) :
    ∃ i, vvec p (chooseB p δ) δ i ≠ 0 := by
  by_contra hc
  push Not at hc
  have hv := chooseB_spec p δ
  obtain ⟨a, ha⟩ := hp
  -- with `b = 1`
  have h1 : vvec p (fun _ => 1) δ = 0 ∨ vvec p (fun _ => 1) δ ≠ 0 := em _
  have hz : vvec p (chooseB p δ) δ = 0 := funext hc
  rcases h1 with h1 | h1
  · -- with `b = 1 + e_a`
    set b2 : Fin m → ℤ := fun i => if i = a then 2 else 1
    have hb2 : b2 ∈ bCands m := by
      simp only [bCands, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
      exact Or.inr ⟨a, rfl⟩
    by_cases h2 : vvec p b2 δ = 0
    · obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ a := by
        by_contra hj; push Not at hj
        have : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := (hj _).trans (hj _).symm
        simp [Fin.ext_iff] at this
      have e1 := congr_fun h1 a
      have e2 := congr_fun h1 j
      have e3 := congr_fun h2 a
      have e4 := congr_fun h2 j
      simp only [vvec, Pi.zero_apply] at e1 e2 e3 e4
      have hb2a : b2 a = 2 := if_pos rfl
      have hb2j : b2 j = 1 := if_neg hj
      rw [hb2a] at e3
      rw [hb2j] at e4
      have hpa : (0 : ℚ) < p a := by exact_mod_cast ha
      push_cast at e1 e2 e3 e4
      have e5 : (lev p δ : ℚ) * 2 / (bdel b2 δ) = 2 * ((lev p δ : ℚ) * 1 / bdel b2 δ) := by ring
      have : (p a : ℚ) = p j := by linarith
      have h' : (p a : ℚ) = 2 * p j := by linarith
      linarith
    · exact hv ⟨b2, hb2, h2⟩ hz
  · exact hv ⟨fun _ => 1, by simp [bCands], h1⟩ hz

lemma bisectC_isSome (ra : ℚ → Option (EMat (Fin m))) (rc : ℚ → ℕ) (fl : EMat (Fin m) → Costed Bool)
    (hra : ∀ t, (ra t).isSome) : ∀ k tL XL tR, (bisectC ra rc fl k tL XL tR).val.isSome := by
  intro k
  induction k with
  | zero => intro tL XL tR; rfl
  | succ k ih =>
    intro tL XL tR
    simp only [bisectC, Costed.val_bind]
    obtain ⟨Xm, hXm⟩ := Option.isSome_iff_exists.1 (hra ((tL + tR) / 2))
    rw [hXm]
    simp only [Costed.val_bind]
    split_ifs
    · exact ih _ _ _
    · exact ih _ _ _

lemma qfam_at_U {p b : Fin m → ℤ} (hl : lev p δ < 0) (hbd : bdel b δ ≠ 0) :
    qfam p b δ (1 / (-(lev p δ : ℚ))) = (1 / (-(lev p δ : ℚ))) • fun j => (p j : ℚ) := by
  have hl' : (lev p δ : ℚ) ≠ 0 := by exact_mod_cast hl.ne
  have hbd' : (bdel b δ : ℚ) ≠ 0 := by exact_mod_cast hbd
  funext j
  simp only [qfam, vvec, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

end Pure

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) {S : Finset (Fin n)} {y : Fin n}

lemma Uf_le' {m : ℕ} {p b δ : Fin m → ℤ} (hbd : 0 < bdel b δ) (N : ℕ) : 0 ≤ Uf (vvec p b δ) N := by
  unfold Uf
  split
  · norm_num
  · exact div_nonneg (by positivity) (abs_nonneg _)

lemma gcmCheck_of_frame {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ∈ S) (hnd : cs.Nodup) : gcmCheck (compM A Γ cs) = true := by
  unfold gcmCheck compM
  refine decide_eq_true ⟨fun a => hF.diag _ (hcs a), fun a b hab => ?_, fun a b => hF.symm _ (hcs b) _ (hcs a)⟩
  have hne : cs.get b ≠ cs.get a := fun h => hab ((List.Nodup.get_inj_iff hnd).1 h).symm
  exact hF.off _ (hcs b) _ (hcs a) hne

/-- **Completeness of the fueled fast path** on an affine component. -/
theorem fastB_complete {X bud : ℕ} {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ∈ S) (hnd : cs.Nodup) (hm : 0 < cs.length)
    (hpsd : ∀ x, 0 ≤ Q (compM A Γ cs) x x) (hconn : Conn (compM A Γ cs))
    {δ0 : Fin cs.length → ℤ} (hA0 : AffData (compM A Γ cs) δ0)
    {hmin : ℝ} (hmpos : 0 < hmin) (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ))
    (h0 : 0 < ev φ (Γ y)) (hH : ev φ (Γ y) ≤ hmin * bud) (hbud : bud ≤ 2 ^ X) :
    ∃ r, (fastB A O S y X bud cs Γ).val = some r ∧ EndP A φ S cs.toFinset y r.1 ∧
      0 < ev φ (r.1 y) ∧ ev φ (r.1 y) ≤ hmin * ((bud - r.2 : ℕ) : ℝ) ∧ r.2 ≤ bud := by
  have hcsS : cs.toFinset ⊆ S := fun σ hσ => by
    obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a
  unfold fastB
  rw [dif_pos hm]
  simp only [Costed.val_bind]
  by_cases hf0 : (flagC A O S y Γ).val = true
  · rw [if_pos hf0]
    refine ⟨(Γ, 0), rfl, Or.inl ?_, h0, by simpa using hH, Nat.zero_le _⟩
    rcases (val_flagC A O S y Γ).1 hf0 with h | h
    · exact h
    · linarith
  rw [if_neg hf0]
  have hfl0 : ¬ Flag A φ S y Γ := fun h' => hf0 ((val_flagC A O S y Γ).2 h')
  by_cases hnp : decide (∀ a, posR A Γ y (cs.get a) ≤ 0) = true
  · rw [if_pos hnp]
    refine ⟨(Γ, 0), rfl, Or.inr ?_, h0, by simpa using hH, Nat.zero_le _⟩
    intro σ hσ
    obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ)
    exact of_decide_eq_true hnp a
  rw [if_neg hnp]
  have hppos : ∃ a, 0 < posV A Γ y cs a := by
    by_contra hc; push Not at hc
    exact hnp (decide_eq_true fun a => hc a)
  obtain ⟨sd, hsd⟩ := Option.isSome_iff_exists.1 (shearF_isSome hA0 hconn ⟨0, hm⟩)
  rw [hsd]
  simp only
  obtain ⟨hQδ, hδpos, hδcap⟩ := shearF_null hA0 hsd
  have hG := hA0.gcm
  have hnullv : ∀ a, ∑ b, compM A Γ cs a b * sd.δ b = 0 := by
    intro a
    have := Q_eq_zero_of_psd hG hpsd hQδ (UGFinite.e a)
    rw [Q_symm hG, Q_e_left] at this
    exact this
  have hchk : (gcmCheck (compM A Γ cs) && connCheck (compM A Γ cs) && nullCheck (compM A Γ cs) sd.δ &&
      decide (∀ i, sd.δ i ≤ 2 * (1 + 2 * (classBound cs.length : ℤ)))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨gcmCheck_of_frame A hF hcs hnd, connCheck_of_conn hG hconn⟩, decide_eq_true ⟨hδpos, hnullv⟩⟩,
      decide_eq_true hδcap⟩
  simp only [hchk, Bool.not_true, Bool.false_eq_true, if_false]
  have hA : AffData (compM A Γ cs) sd.δ := AffData.of_connected hG hpsd hconn hδpos hnullv
  have hb := chooseB_pos (posV A Γ y cs) sd.δ
  have hb2 := chooseB_le_two' (posV A Γ y cs) sd.δ
  have hbd := bdel_pos hm hb hδpos
  have hcv : (!decide (∀ i, |coeffF (compM A Γ cs) (vvec (posV A Γ y cs)
      (chooseB (posV A Γ y cs) sd.δ) sd.δ) i| ≤ cvB cs.length (bvBound (posV A Γ y cs)
      (chooseB (posV A Γ y cs) sd.δ) sd.δ))) = false := by
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact fun i => coeffF_bound hA hm hbd i
  simp only [hcv, Bool.false_eq_true, if_false]
  have hvne := chooseB_v_ne (two_le_of_aff hA hm) (p := posV A Γ y cs) (δ := sd.δ) hppos
  have hT := shearF_words_spec hsd hA
  generalize hbdef : chooseB (posV A Γ y cs) sd.δ = b at *
  have hbb : ∀ j, 0 < b j ∧ b j ≤ 2 := fun j => ⟨hb j, hb2 j⟩
  set U : ℚ := if lev (posV A Γ y cs) sd.δ < 0 then 1 / (-(lev (posV A Γ y cs) sd.δ : ℚ))
    else Uf (vvec (posV A Γ y cs) b sd.δ) (2 ^ X + 1) with hUdef
  have hU0 : 0 ≤ U := by
    rw [hUdef]; split_ifs with hl
    · have : (0 : ℚ) < -(lev (posV A Γ y cs) sd.δ : ℚ) := by exact_mod_cast neg_pos.2 hl
      exact (one_div_pos.2 this).le
    · exact Uf_le' hbd _
  have hUc : 0 ≤ lev (posV A Γ y cs) sd.δ ∨ U * (-(lev (posV A Γ y cs) sd.δ : ℚ)) ≤ 1 := by
    rcases lt_or_ge (lev (posV A Γ y cs) sd.δ) 0 with hl | hl
    · right; rw [hUdef, if_pos hl]
      have : (0 : ℚ) < -(lev (posV A Γ y cs) sd.δ : ℚ) := by exact_mod_cast neg_pos.2 hl
      rw [one_div, inv_mul_cancel₀ this.ne']
    · left; exact hl
  have hra : ∀ t X', raF (compM A Γ cs) sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t (Qfam (posV A Γ y cs) b sd.δ t) = some X' →
      IsAct (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ t) X' := fun t X' hX =>
    raF_sound hA (Qfam_level hbd t) (Qfam_regular hA hb t) hX
  have hras : ∀ t, (raF (compM A Γ cs) sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t (Qfam (posV A Γ y cs) b sd.δ t)).isSome := fun t =>
    raF_isSome hA hm hT hb hbd t
  simp only [Costed.val_bind]
  obtain ⟨XU, hXU⟩ := Option.isSome_iff_exists.1 (hras U)
  rw [hXU]
  simp only [Costed.val_bind]
  have hXact := hra U XU hXU
  by_cases hfU : (flagX A O S y bud Γ cs XU).val = true
  swap
  · have hfa : (flagX A O S y bud Γ cs XU).val = false := by simpa using hfU
    obtain ⟨hflU, hfsU⟩ := flagX_false A O hfa
    rw [hfa]
    simp only [Bool.not_false, if_true, Costed.val_pure]
    obtain ⟨w, hw, hwX, hst, hpp, hreach⟩ := stateOf_reach A hF hcs hA hb hbd hU0 hUc hXact hflU
    have hfsw : (firedSum XU (posV A Γ y cs) : ℤ) = ∑ a, regG (compM A Γ cs) (posV A Γ y cs) w a := by
      rw [← hwX]; exact firedSum_mats hpp
    rcases lt_or_ge (lev (posV A Γ y cs) sd.δ) 0 with hl | hl
    · -- exhaustion at `U = 1/|ℓ|`
      have hpos0 : ∀ a, posR A (stateOf A Γ y cs XU) y (cs.get a) ≤ 0 := by
        intro a
        have h1 := hw.2 a
        rw [Qfam, playG_lexF] at h1
        have h2 := LQ.fst_nonpos h1
        simp only [lexF, LQ.fst_mk] at h2
        rw [show U = 1 / (-(lev (posV A Γ y cs) sd.δ : ℚ)) by rw [hUdef, if_pos hl],
          qfam_at_U hl hbd.ne', playG_smul, playG_cast] at h2
        simp only [Pi.smul_apply, smul_eq_mul] at h2
        have hc : (0 : ℚ) < 1 / (-(lev (posV A Γ y cs) sd.δ : ℚ)) := by
          have : (0 : ℚ) < -(lev (posV A Γ y cs) sd.δ : ℚ) := by exact_mod_cast neg_pos.2 hl
          positivity
        have h3 : ((playG (compM A Γ cs) (posV A Γ y cs) w a : ℤ) : ℚ) ≤ 0 := by
          by_contra hc'; push Not at hc'; nlinarith
        have h4 : playG (compM A Γ cs) (posV A Γ y cs) w a ≤ 0 := by exact_mod_cast h3
        have := congr_fun (posV_runW A hF hcs w) a
        rw [hst]
        unfold posV at this; rw [this]; exact h4
      rw [if_pos (decide_eq_true ⟨hl, hpos0⟩)]
      refine ⟨_, rfl, Or.inr fun σ hσ => ?_, ?_, ?_, hfsU⟩
      · obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hpos0 a
      · rw [hst]; rw [hst] at hreach; exact reach_pos A hcsS hreach hF h0
      · rw [hst]
        have h1 := height_runW A hF hcs hmle hpp
        rw [← hfsw] at h1
        rw [Nat.cast_sub hfsU]
        push_cast at h1 ⊢
        nlinarith
    · -- at `ℓ ≥ 0` the state at `U` is flagged: it fires more than the budget
      exfalso
      have hUe : U = Uf (vvec (posV A Γ y cs) b sd.δ) (2 ^ X + 1) := by rw [hUdef, if_neg (not_lt.2 hl)]
      obtain ⟨hfin, hcard⟩ := hw.ncard hA
      have hge := ncard_Qfam_ge hA hbb hbd hvne (2 ^ X + 1) (by rw [← hUe]; exact hfin)
      rw [← hUe, hcard] at hge
      have hlen := (regG_pos w _ hpp).2
      have : (2 ^ X + 1 : ℤ) ≤ firedSum XU (posV A Γ y cs) := by rw [hfsw]; push_cast at hge ⊢; omega
      have : (firedSum XU (posV A Γ y cs) : ℤ) ≤ 2 ^ X := by exact_mod_cast hfsU.trans hbud
      omega
  -- the state at `U` is flagged: bisection and the final block
  rw [hfU]
  simp only [Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind]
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
  set Inv : ℚ → EMat (Fin cs.length) → ℚ → Prop := fun tL XL tR =>
    0 ≤ tL ∧ tL ≤ tR ∧ (0 ≤ lev (posV A Γ y cs) sd.δ ∨ tR * (-(lev (posV A Γ y cs) sd.δ : ℚ)) ≤ 1) ∧
      IsAct (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tL) XL ∧ ¬ Flag A φ S y (stateOf A Γ y cs XL) ∧
      firedSum XL (posV A Γ y cs) ≤ bud ∧
      ∃ XR, IsAct (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tR) XR ∧ (flagX A O S y bud Γ cs XR).val = true
    with hInv
  have hI0 : Inv 0 1 U := by
    refine ⟨le_rfl, hU0, hUc, isAct_nil fun j => Qfam_zero_nonpos hb hbd j, ?_, ?_, XU, hXact, hfU⟩
    · rw [stateOf_one]; exact hfl0
    · rw [firedSum_one']; omega
  have hbis := bisectC_inv
    (fun t : ℚ => raF (compM A Γ cs) sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t (Qfam (posV A Γ y cs) b sd.δ t))
    (raCostF sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ)) (tailFuelF cs.length (bdel b sd.δ)))
    (flagX A O S y bud Γ cs) Inv
    (fun tL XL tR Xm hI hX hf => by
      obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hI
      exact ⟨h1, by linarith, hcond _ _ (by linarith) (by linarith) h3, h4, h5, h6, Xm, hra _ _ hX, hf⟩)
    (fun tL XL tR Xm hI hX hf => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
      obtain ⟨g1, g2⟩ := flagX_false A O hf
      exact ⟨by linarith, by linarith, h3, hra _ _ hX, g1, g2, h7⟩)
  obtain ⟨⟨tL, XL, tR⟩, hr0⟩ := Option.isSome_iff_exists.1 (bisectC_isSome
    (fun t : ℚ => raF (compM A Γ cs) sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t (Qfam (posV A Γ y cs) b sd.δ t))
    (raCostF sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ)) (tailFuelF cs.length (bdel b sd.δ)))
    (flagX A O S y bud Γ cs) hras (bisectLen U (posV A Γ y cs) b sd.δ) 0 1 U)
  have hwid := bisectC_width _ _ _ _ _ _ _ _ hr0
  obtain ⟨h1, h2, h3, h4, h5, h6, XR, hXR, hfR⟩ := hbis _ _ _ _ _ hI0 hr0
  dsimp only at h1 h2 h3 h4 h5 h6 hXR hfR hwid
  rw [hr0]
  simp only
  -- the width
  have hwidth : (tR - tL) * (sepBound (posV A Γ y cs) b sd.δ : ℚ) ^ 2 < 1 := by
    rw [hwid, sub_zero]
    set H := sepBound (posV A Γ y cs) b sd.δ
    set x := ⌈U⌉₊ * H ^ 2
    have hx : x < 2 ^ (Nat.log2 x + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) x
    have hUx : U * (H : ℚ) ^ 2 ≤ x := by
      simp only [x]; push_cast
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil U) (by positivity)
    have hpow : ((x : ℕ) : ℚ) < 2 ^ (bisectLen U (posV A Γ y cs) b sd.δ) := by
      unfold bisectLen
      have : (x : ℚ) < 2 ^ (Nat.log2 x + 1) := by exact_mod_cast hx
      calc (x : ℚ) < 2 ^ (Nat.log2 x + 1) := this
        _ ≤ 2 ^ (Nat.log2 x + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : (0 : ℚ) < 2 ^ (bisectLen U (posV A Γ y cs) b sd.δ) := by positivity
    rw [div_mul_eq_mul_div, div_lt_one hp]
    linarith
  -- the prefix up to `tL`
  obtain ⟨w, hw, hwX0, hst, hpp, hreach⟩ := stateOf_reach A hF hcs hA hb hbd h1 (hcond _ _ h1 h2 h3) h4 h5
  have hwX : mats (compM A Γ cs) w = XL := hwX0
  obtain ⟨wR, hwR, rfl⟩ := hXR
  obtain ⟨hfinR, -⟩ := hwR.ncard hA
  have hpp' : PosPlay (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tR) w :=
    posPlay_mono hA w (fun z hz hq => Qfam_mono hb hbd h1 h2 hz hq) hw.1
  obtain ⟨hfin0, hcard0⟩ := hpp'.ncard hA hfinR
  obtain ⟨-, hcardL⟩ := hw.ncard hA
  have hsubN : Nset (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tL) ⊆
      Nset (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tR) :=
    fun z hz => ⟨hz.1, Qfam_mono hb hbd h1 h2 hz.1 hz.2⟩
  have hsep := sep_ncard hA hbb hbd h1 h2 hwidth hfinR
  have hdiff := Set.ncard_diff_add_ncard_of_subset hsubN hfinR
  have hfsL : (firedSum XL (posV A Γ y cs) : ℤ) = ∑ a, regG (compM A Γ cs) (posV A Γ y cs) w a := by
    rw [← hwX]; exact firedSum_mats hpp
  -- the block
  have hRw : actS XL (Qfam (posV A Γ y cs) b sd.δ tR) = playG (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tR) w := by
    rw [← hwX, actS_mats]
  have hFc : Frame A φ S y (stateOf A Γ y cs XL) := by rw [hst]; exact Frame_runW A hF w
  have hMc : compM A (stateOf A Γ y cs XL) cs = compM A Γ cs := by rw [hst, compM_runW A hF hcs]
  have hmlec : ∀ σ ∈ S, hmin ≤ ev φ (stateOf A Γ y cs XL σ) := fun σ hσ => by
    rw [hst, runW_ne A (fun e : σ = y => hF.yS (e ▸ hσ))]; exact hmle σ hσ
  have htrc : ∀ z ∈ UGFinite.S (compM A Γ cs), 0 < evG (actS XL (Qfam (posV A Γ y cs) b sd.δ tR)) z →
      0 < evG (posV A (stateOf A Γ y cs XL) y cs) z := by
    have htr := transfer_play hA w (fun z hz hq => Qfam_actual hb hbd (h1.trans h2) h3 hz hq) hpp'
    rw [hRw, hst, posV_runW A hF hcs]
    exact htr
  have hpc : 0 < ev φ (stateOf A Γ y cs XL y) := by
    rw [hst]; rw [hst] at hreach; exact reach_pos A hcsS hreach hF h0
  have hbc : ev φ (stateOf A Γ y cs XL y) ≤ hmin * ((bud - firedSum XL (posV A Γ y cs) : ℕ) : ℝ) := by
    rw [hst]
    have := height_runW A hF hcs hmle hpp
    rw [← hfsL] at this
    rw [Nat.cast_sub h6]
    push_cast at this ⊢
    nlinarith
  have hcomp : ∀ u, Sorted (compM A Γ cs) (actS XL (Qfam (posV A Γ y cs) b sd.δ tR)) u →
      PosPlay (compM A Γ cs) (posV A (stateOf A Γ y cs XL) y cs) u →
      ¬ Flag A φ S y (runW A y cs (stateOf A Γ y cs XL) u) → False := by
    intro u hu hpu hflu
    rw [hRw] at hu
    have hsortR : Sorted (compM A Γ cs) (Qfam (posV A Γ y cs) b sd.δ tR) (w ++ u) :=
      ⟨(posPlay_append _ w u).2 ⟨hpp', hu.1⟩, by rw [playG_append]; exact hu.2⟩
    have hmR : mats (compM A Γ cs) (w ++ u) = mats (compM A Γ cs) wR :=
      IsAct.unique hA (Qfam_level hbd tR) ⟨_, hsortR, rfl⟩ ⟨_, hwR, rfl⟩
    rw [hst, ← runW_append] at hflu
    rw [hst, posV_runW A hF hcs] at hpu
    have hppu : PosPlay (compM A Γ cs) (posV A Γ y cs) (w ++ u) := (posPlay_append _ w u).2 ⟨hpp, hpu⟩
    have hreachu := reach_runW A hF hcs (w ++ u) hppu hflu
    have hpu0 := reach_pos A hcsS hreachu hF h0
    have hhu := height_runW A hF hcs hmle hppu
    have hfsR : (firedSum (mats (compM A Γ cs) wR) (posV A Γ y cs) : ℤ) =
        ∑ a, regG (compM A Γ cs) (posV A Γ y cs) (w ++ u) a := by
      rw [← hmR]; exact firedSum_mats hppu
    have hlt : firedSum (mats (compM A Γ cs) wR) (posV A Γ y cs) ≤ bud := by
      have : ((firedSum (mats (compM A Γ cs) wR) (posV A Γ y cs) : ℤ) : ℝ) < bud := by
        rw [hfsR]; nlinarith
      have : ((firedSum (mats (compM A Γ cs) wR) (posV A Γ y cs) : ℕ) : ℝ) < bud := by exact_mod_cast this
      exact_mod_cast this.le
    have hst' : stateOf A Γ y cs (mats (compM A Γ cs) wR) = runW A y cs Γ (w ++ u) := by
      rw [← hmR, runW_eq_stateOf A hF hcs]
    unfold flagX at hfR
    simp only [Costed.val_bind] at hfR
    rw [if_pos hlt, hst'] at hfR
    exact hflu ((val_flagC A O S y _).1 hfR)
  have hcardR : (Nset (compM A Γ cs) (actS XL (Qfam (posV A Γ y cs) b sd.δ tR))).ncard < classBound cs.length + 1 := by
    rw [hRw]; omega
  obtain ⟨r, g1, g2, g3, g4, g5, g6⟩ := blockB_complete A O hA hcs hmpos (classBound cs.length + 1) _ _
    (bud - firedSum XL (posV A Γ y cs)) (firedSum XL (posV A Γ y cs)) hFc hMc hmlec htrc h5 hpc hbc
    (by rw [hRw]; exact hfin0) hcardR hcomp
  have e : bud - firedSum XL (posV A Γ y cs) + firedSum XL (posV A Γ y cs) = bud := by omega
  rw [e] at g4 g6
  exact ⟨r, g1, Or.inl g2, g3, g4, g6⟩

end Affine

end QuiverMutation
