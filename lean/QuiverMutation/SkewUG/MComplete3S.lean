import QuiverMutation.SkewUG.MComplete2S

/-!
# Completeness of the symmetrizable macro: the fast path (SKEWAFF2)

Template: `Affine/Complete4.lean` (`fastB_complete`). **`fastCore_complete`**: on primitive affine data, from an
unflagged state of height `≤ h_min · bud` with `bud ≤ 2^X`, the core of the fast path returns a state that is a
T-position or has nonpositive positions on the component, with the height and budget accounted.

* At `U`: if `ℓ ≥ 0` the sort at `U` has more than `2^X` letters (`ncard_QfamS_ge`), so its fired value is over
  the budget and it is flagged; if `ℓ < 0`, `Qfam U = p/|ℓ| − ε b` and an unflagged end is the end of the sort.
* Otherwise the bisection ends with an unflagged left end and a flagged right end at distance
  `(t_R − t_L) · sepBoundS < 1`; at most `(m+1)^{10}` roots separate them (`sepS`), so the block reaches a
  T-position within its fuel (`blockBS_complete`): every sort of the rest ends at the flagged right end.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

variable {n : ℕ} {G : Mat n} {φ : Fin n → ℝ} {S : Finset (Fin n)} {y : Fin n}

section Pure

variable {m : ℕ} {N : Matrix (Fin m) (Fin m) ℤ}

lemma regG_eq_of_mats {w w' : List (Fin m)} (h : mats N w = mats N w') (q : Fin m → ℤ) :
    regG N q w = regG N q w' := by rw [← actR_mats, ← actR_mats, h]

lemma playG_eq_of_mats {G' : Type*} [AddCommGroup G'] [LinearOrder G'] [IsOrderedAddMonoid G']
    {w w' : List (Fin m)} (h : mats N w = mats N w') (q : Fin m → G') :
    playG N q w = playG N q w' := by rw [← actS_mats, ← actS_mats, h]

lemma Qfam_end_eq {p b δ : Fin m → ℤ} (hbd : 0 < bdel b δ) (hl : lev p δ < 0) :
    Qfam p b δ (1 / (-(lev p δ : ℚ))) = lx (-(lev p δ : ℚ)) p (fun j => -b j) := by
  funext j
  simp only [Qfam, lexF, lx, qfam, vvec]
  have hbd' : (bdel b δ : ℚ) ≠ 0 := by exact_mod_cast hbd.ne'
  have hl' : (lev p δ : ℚ) ≠ 0 := by exact_mod_cast hl.ne
  congr 1
  field_simp
  try ring

end Pure

lemma runWS_append {cs : List (Fin n)} (Γ : Fin n → Vec n) :
    ∀ w u : List (Fin cs.length), runWS G y cs Γ (w ++ u) = runWS G y cs (runWS G y cs Γ w) u := by
  intro w
  induction w generalizing Γ with
  | nil => intro u; rfl
  | cons a w ih => intro u; exact ih _ u

lemma posPlay_append' {m : ℕ} {N : Matrix (Fin m) (Fin m) ℤ} {G' : Type*} [AddCommGroup G'] [LinearOrder G']
    [IsOrderedAddMonoid G'] : ∀ (w u : List (Fin m)) (q : Fin m → G'), PosPlay N q w →
      PosPlay N (playG N q w) u → PosPlay N q (w ++ u) := by
  intro w
  induction w with
  | nil => intro u q _ hu; exact hu
  | cons i w ih => intro u q hw hu; exact ⟨hw.1, ih u _ hw.2 hu⟩


variable (O : Oracle φ)

lemma flagXS_val {bud : ℕ} {Γ : Fin n → Vec n} {cs : List (Fin n)} {T : Fin cs.length → ℤ}
    (hb : firedSumS T ≤ bud) : (flagXS G O S y bud Γ cs T).val = (flagCS G O S y (stateOfS Γ y cs T)).val := by
  unfold flagXS; simp only [Costed.val_bind]; rw [if_pos hb]

/-- **Completeness of the core of the fast path.** -/
theorem fastCore_complete {X bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ)
    (hcs : ∀ a, cs.get a ∈ S) (hm : 0 < cs.length) {e δ0 c0 : Fin cs.length → ℤ}
    (hA : AffDataS (compRS G Γ cs) e δ0) (hc : ∑ a, c0 a * δ0 a = 1)
    {W : Fin (cs.length - 1) → List (Fin cs.length)} {kk : Fin (cs.length - 1) → ℤ}
    (hWs : ∀ a z, rrW (compRS G Γ cs) (W a) z = z - (kk a * pairC (compRS G Γ cs) z (emb a)) • δ0)
    (hk1 : ∀ a, 1 ≤ kk a) (hkK : ∀ a, kk a ≤ Kper cs.length) {b : Fin cs.length → ℤ}
    (hb : ∀ j, 0 < b j ∧ b j ≤ 2) {cvS : Fin (cs.length - 1) → ℚ}
    (hcv : ∀ j, ∑ a, cvS a * compRS G Γ cs (emb a) j =
      ((bdel b δ0 * posVS G Γ y cs j - lev (posVS G Γ y cs) δ0 * b j : ℤ) : ℚ))
    {i0 : Fin cs.length} (hDv : 0 ≤ lev (posVS G Γ y cs) δ0 → Dv (posVS G Γ y cs) b δ0 i0 ≠ 0)
    {hmin : ℝ} (hmpos : 0 < hmin) (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) (hfl0 : ¬ FlagS G φ S y Γ)
    (h0 : 0 < ev φ (Γ y)) (hH : ev φ (Γ y) ≤ hmin * bud) (hbud : bud ≤ 2 ^ X) :
    ∃ r, (fastCore G O S y bud cs Γ W kk b (posVS G Γ y cs) δ0 cvS
        ((2 * cs.length * Kper cs.length * (bdel b δ0).toNat + 1) * (cs.length + 1) ^ 10)
        (upperS X (posVS G Γ y cs) b δ0 i0)).val = some r ∧
      (TPosS G φ S y r.1 ∨ ∀ a, posS G r.1 y (cs.get a) ≤ 0) ∧ 0 < ev φ (r.1 y) ∧
      ev φ (r.1 y) ≤ hmin * ((bud - r.2 : ℕ) : ℝ) ∧ r.2 ≤ bud := by
  have h := hA.sgcm
  have hb' : ∀ j, 0 < b j := fun j => (hb j).1
  have hbd := bdel_pos hA hm hb'
  obtain ⟨fuel, hfuel⟩ : ∃ f, f = (2 * cs.length * Kper cs.length * (bdel b δ0).toNat + 1) * (cs.length + 1) ^ 10 := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U, U = upperS X (posVS G Γ y cs) b δ0 i0 := ⟨_, rfl⟩
  rw [← hfuel, ← hUdef]
  obtain ⟨hU0, hUc⟩ := upperS_spec X (posVS G Γ y cs) b δ0 i0 hbd
  rw [← hUdef] at hU0 hUc
  have hpush := pushW_eq hA hWs
  have hra : ∀ t, ∃ X, raWS (compRS G Γ cs) W kk cvS b (posVS G Γ y cs) δ0 fuel t = some X :=
    fun t => by rw [hfuel]; exact raWS_some hA hc hm hb' hWs hk1 hkK cvS hcv t
  have hcond : ∀ t, 0 ≤ t → t ≤ U → (0 ≤ lev (posVS G Γ y cs) δ0 ∨ t * (-(lev (posVS G Γ y cs) δ0 : ℚ)) ≤ 1) := by
    intro t ht htU
    rcases hUc with hc' | hc'
    · exact Or.inl hc'
    · rcases le_or_gt 0 (lev (posVS G Γ y cs) δ0) with hl | hl
      · exact Or.inl hl
      · right
        have : (0 : ℚ) < -(lev (posVS G Γ y cs) δ0 : ℚ) := by exact_mod_cast neg_pos.2 hl
        nlinarith
  -- a random-access state as a sort
  have hcw : ∀ t XX, 0 ≤ t → t ≤ U → raWS (compRS G Γ cs) W kk cvS b (posVS G Γ y cs) δ0 fuel t = some XX →
      ∃ wS, Sorted (compRS G Γ cs).transpose (Qfam (posVS G Γ y cs) b δ0 t) wS ∧ PosPlay (compRS G Γ cs).transpose (posVS G Γ y cs) wS ∧
        mats (compRS G Γ cs).transpose wS = mats (compRS G Γ cs).transpose (XX.word W) := by
    intro t XX ht htU hX
    obtain ⟨wS, hwS, hmS⟩ := raWS_isAct hA hWs hb' hbd hX
    exact ⟨wS, hwS, posPlay_monoS h wS (fun z hz hq => Qfam_actualS h hb' hbd ht (hcond t ht htU) hz hq)
      hwS.1, hmS⟩
  -- the state after a positive play
  have hstate : ∀ wS : List (Fin cs.length), stateOfS Γ y cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) wS) = runWS G y cs Γ wS :=
    fun wS => (runWS_eq_stateOfS G hF hcs wS).symm
  have hlegal : ∀ wS : List (Fin cs.length), PosPlay (compRS G Γ cs).transpose (posVS G Γ y cs) wS → ¬ FlagS G φ S y (runWS G y cs Γ wS) →
      0 < ev φ (runWS G y cs Γ wS y) ∧
        ev φ (runWS G y cs Γ wS y) ≤ ev φ (Γ y) - hmin * (firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) wS) : ℝ) := by
    intro wS hp hfl
    have hreach := reach_runWS G hF hcs wS hp hfl
    refine ⟨reach_pos (fun σ hσ => by
      obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a) hreach h0, ?_⟩
    rw [← hstate]
    exact ev_stateOfS_le hcs hmle (regG_nonneg wS (posVS G Γ y cs) hp)
  obtain ⟨XU, hXU⟩ := hra U
  unfold fastCore
  simp only [Costed.val_bind]
  rw [hXU]
  simp only [Costed.val_bind, hpush]
  obtain ⟨wU, hwU, hpU, hmU⟩ := hcw U XU hU0 le_rfl hXU
  have hTU : regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XU.word W) = regG (compRS G Γ cs).transpose (posVS G Γ y cs) wU := (regG_eq_of_mats hmU (posVS G Γ y cs)).symm
  by_cases hfU : (flagXS G O S y bud Γ cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XU.word W))).val = true
  · -- bisection and block
    rw [hfU]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind]
    set Inv : ℚ → CW cs.length → ℚ → Prop := fun tL XL tR =>
      0 ≤ tL ∧ tL ≤ tR ∧ tR ≤ U ∧
        (∃ wL, Sorted (compRS G Γ cs).transpose (Qfam (posVS G Γ y cs) b δ0 tL) wL ∧ PosPlay (compRS G Γ cs).transpose (posVS G Γ y cs) wL ∧
          mats (compRS G Γ cs).transpose wL = mats (compRS G Γ cs).transpose (XL.word W)) ∧
        (flagXS G O S y bud Γ cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W))).val = false ∧
        ∃ XR, raWS (compRS G Γ cs) W kk cvS b (posVS G Γ y cs) δ0 fuel tR = some XR ∧
          (flagXS G O S y bud Γ cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XR.word W))).val = true
      with hInv
    have hI0 : Inv 0 CW.one U := by
      refine ⟨le_rfl, hU0, le_rfl, ⟨[], ⟨trivial, fun j => Qfam_zero_nonpos hb' hbd j⟩, trivial,
        by rw [CW.word_one]⟩, ?_, XU, hXU, hfU⟩
      rw [CW.word_one]
      have e0 : regG (compRS G Γ cs).transpose (posVS G Γ y cs) [] = 0 := rfl
      rw [e0, flagXS_val O (by simp [firedSumS]), stateOfS_zero]
      rcases hv : (flagCS G O S y Γ).val with _ | _
      · rfl
      · exact absurd ((val_flagCS O S y Γ).1 hv) hfl0
    have hbis := bisectS_inv (raWS (compRS G Γ cs) W kk cvS b (posVS G Γ y cs) δ0 fuel) (rcS n)
      (fun Xc => flagXS G O S y bud Γ cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (Xc.word W))) Inv
      (fun tL XL tR Xm hI hX hf => by
        obtain ⟨h1, h2, h3, h4, h5, -⟩ := hI
        exact ⟨h1, by linarith, by linarith, h4, h5, Xm, hX, hf⟩)
      (fun tL XL tR Xm hI hX hf => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
        exact ⟨by linarith, by linarith, h3, hcw _ _ (by linarith) (by linarith) hX, hf, h6⟩)
    obtain ⟨rb, hrb⟩ := bisectS_some (raWS (compRS G Γ cs) W kk cvS b (posVS G Γ y cs) δ0 fuel) (rcS n)
      (fun Xc => flagXS G O S y bud Γ cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (Xc.word W))) hra
      (bisectLenS U (sepBoundS (posVS G Γ y cs) b δ0)) 0 CW.one U
    rw [hrb]
    obtain ⟨tL, XL, tR⟩ := rb
    obtain ⟨h1, h2, h3, ⟨wL, hwL, hpL, hmL⟩, h5, XR, hXR, hfR⟩ := hbis _ _ _ _ _ hI0 hrb
    dsimp only at h1 h2 h3 hwL hpL hmL h5 hXR hfR
    obtain ⟨hw1, -, -, -⟩ := bisectS_width _ _ _ _ _ _ _ _ hU0 hrb
    -- the data of the block
    have hmL' := hmL.symm
    have hTL : regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W) = regG (compRS G Γ cs).transpose (posVS G Γ y cs) wL := regG_eq_of_mats hmL' (posVS G Γ y cs)
    obtain ⟨-, hTLs⟩ := (show firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W)) ≤ bud ∧ True from
      ⟨(flagXS_false O h5).1, trivial⟩)
    have hfl5 := (flagXS_false O h5).2
    rw [hTL, hstate] at hfl5
    have hbudL : firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) wL) ≤ bud := by rw [← hTL]; exact (flagXS_false O h5).1
    obtain ⟨hevL0, hevL⟩ := hlegal wL hpL hfl5
    have hL : (0 : ℚ) < (famL b δ0 tR : ℚ) := by exact_mod_cast famL_pos hbd tR
    have hlxL : lx (famL b δ0 tR : ℚ) (playG (compRS G Γ cs).transpose (famP (posVS G Γ y cs) b δ0 tR) (XL.word W))
        (playG (compRS G Γ cs).transpose (fun j => -b j) (XL.word W)) = playG (compRS G Γ cs).transpose (Qfam (posVS G Γ y cs) b δ0 tR) wL := by
      rw [← playG_lx, lx_fam hbd tR, playG_eq_of_mats hmL']
    have hpLR : PosPlay (compRS G Γ cs).transpose (Qfam (posVS G Γ y cs) b δ0 tR) wL :=
      posPlay_monoS h wL (fun z hz hq => Qfam_monoS h hb' hbd h1 h2 hz hq) hwL.1
    obtain ⟨wR, hwR, -, hmR⟩ := hcw tR XR (h1.trans h2) h3 hXR
    obtain ⟨hfinR, hcardR⟩ := sorted_ncardS h hwR
    obtain ⟨hfinA, hcardA⟩ := posPlay_ncardS h hpLR hfinR
    obtain ⟨hfinL, hcardL⟩ := sorted_ncardS h hwL
    have hsub : NsetS (compRS G Γ cs) (Qfam (posVS G Γ y cs) b δ0 tL) ⊆ NsetS (compRS G Γ cs) (Qfam (posVS G Γ y cs) b δ0 tR) :=
      fun z hz => ⟨hz.1, Qfam_monoS h hb' hbd h1 h2 hz.1 hz.2⟩
    have hH1 : (1 : ℤ) ≤ sepBoundS (posVS G Γ y cs) b δ0 := by
      unfold sepBoundS
      have : (0 : ℤ) ≤ (∑ j, |Dv (posVS G Γ y cs) b δ0 j|) * (1 + 4 * (cs.length + 1) ^ 10) := by positivity
      omega
    have hw1' : tR - tL = U / 2 ^ bisectLenS U (sepBoundS (posVS G Γ y cs) b δ0) := by simpa using hw1
    have hsep := sepS hA hc hb' hbd h1 h2 (by rw [hw1']; exact width_small hU0 hH1) hfinR
    rw [Set.ncard_diff hsub hfinL] at hsep
    have hΓc : stateOfS Γ y cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W)) = runWS G y cs Γ wL := by rw [hTL, hstate]
    dsimp only
    rw [hΓc]
    have hfire : (bud - firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W))) + firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W))
        = bud := by rw [hTL]; omega
    obtain ⟨r, hr, hT, hev0, hev, hu1, hu2⟩ := blockBS_complete O h hcs hmpos hL ((cs.length + 1) ^ 10 + 1) _ _
      (runWS G y cs Γ wL) (bud - firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W)))
      (firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W)))
      (FrameS_runWS G hF wL) (compRS_runWS G hF hcs wL)
      (fun σ hσ => by rw [runWS_ne G hF hcs wL (fun (e : σ = y) => hF.yS (e ▸ hσ))]; exact hmle σ hσ)
      (fun z hz hq => by
        rw [hlxL] at hq
        rw [posVS_runWS G hF hcs]
        exact posPlay_transfer h wL (q := Qfam (posVS G Γ y cs) b δ0 tR) (q' := (posVS G Γ y cs))
          (fun z hz hq => Qfam_actualS h hb' hbd (h1.trans h2) (hcond tR (h1.trans h2) h3) hz hq) hpLR z hz hq)
      hfl5 hevL0
      (by
        rw [hTL]
        have : ev φ (runWS G y cs Γ wL y) ≤ hmin * bud - hmin * (firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) wL) : ℝ) := by
          linarith
        rw [Nat.cast_sub hbudL]; linarith)
      (by rw [hlxL]; exact hfinA)
      (by rw [hlxL]; have := hcardL; omega)
      (fun u hu hpu hfu => by
        rw [hlxL] at hu
        have hsortWu := sorted_append hpLR hu
        have heq := IsAct.uniqueS hA (Qfam_level hbd tR) ⟨_, hsortWu, rfl⟩ ⟨wR, hwR, rfl⟩
        rw [posVS_runWS G hF hcs] at hpu
        have hpWu := posPlay_append' wL u (posVS G Γ y cs) hpL hpu
        rw [← runWS_append] at hfu
        obtain ⟨hev0', hev'⟩ := hlegal (wL ++ u) hpWu hfu
        have hbud' : firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (wL ++ u)) ≤ bud := by
          have : hmin * (firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (wL ++ u)) : ℝ) < hmin * bud := by linarith
          exact_mod_cast (lt_of_mul_lt_mul_left this hmpos.le).le
        have hTR : regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XR.word W) = regG (compRS G Γ cs).transpose (posVS G Γ y cs) (wL ++ u) := by
          rw [← regG_eq_of_mats hmR (posVS G Γ y cs), regG_eq_of_mats heq.symm (posVS G Γ y cs)]
        rw [hTR, flagXS_val O hbud', hstate] at hfR
        exact hfu ((val_flagCS O S y _).1 hfR))
    refine ⟨r, hr, Or.inl hT, hev0, ?_, ?_⟩
    · rw [hfire] at hev; exact hev
    · rw [hfire] at hu2; exact hu2
  · -- the state at `U` is not flagged: `ℓ < 0` and it is the end
    have hfU' : (flagXS G O S y bud Γ cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XU.word W))).val = false := by simpa using hfU
    rw [hfU']
    simp only [Bool.not_false, if_true, Costed.val_pure]
    obtain ⟨hbU, hflU⟩ := flagXS_false O hfU'
    rw [hTU] at hbU hflU
    rw [hstate] at hflU
    have hl : lev (posVS G Γ y cs) δ0 < 0 := by
      by_contra hl; push Not at hl
      have hv := hDv hl
      have hUeq : U = (((((2 ^ X + 1 : ℕ) : ℤ) * Kper cs.length * bdel b δ0 + 3 : ℤ) : ℚ)) /
          |(Dv (posVS G Γ y cs) b δ0 i0 : ℚ)| := by
        rw [hUdef]; unfold upperS; rw [if_neg (not_lt.2 hl)]; push_cast; ring
      have hfinU := (sorted_ncardS h hwU).1
      rw [hUeq] at hwU hfinU
      have hge := ncard_QfamS_ge hA hc hb hbd hv (2 ^ X + 1) hfinU
      rw [(sorted_ncardS h hwU).2] at hge
      have hlen := length_le_regG wU (posVS G Γ y cs) hpU
      rw [← firedSumS_eq (regG_nonneg wU (posVS G Γ y cs) hpU)] at hlen
      have : (2 ^ X + 1 : ℤ) ≤ firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) wU) := by
        have : ((2 ^ X + 1 : ℕ) : ℤ) ≤ (wU.length : ℤ) := by exact_mod_cast hge
        push_cast at this; linarith
      have : (2 ^ X + 1 : ℤ) ≤ bud := by
        have : (firedSumS (regG (compRS G Γ cs).transpose (posVS G Γ y cs) wU) : ℤ) ≤ bud := by exact_mod_cast hbU
        linarith
      have : (bud : ℤ) ≤ 2 ^ X := by exact_mod_cast hbud
      linarith
    have hUl : U = 1 / (-(lev (posVS G Γ y cs) δ0 : ℚ)) := by rw [hUdef]; unfold upperS; rw [if_pos hl]
    have hend : ∀ j, playG (compRS G Γ cs).transpose (posVS G Γ y cs) wU j ≤ 0 := by
      intro j
      have h2 := hwU.2 j
      rw [hUl, Qfam_end_eq hbd hl, playG_lx, lx_apply] at h2
      by_contra hc'; push Not at hc'
      have hlpos : (0 : ℚ) < -(lev (posVS G Γ y cs) δ0 : ℚ) := by exact_mod_cast neg_pos.2 hl
      have : (0 : LQ) < LQ.mk (((playG (compRS G Γ cs).transpose (posVS G Γ y cs) wU j : ℤ) : ℚ) / -(lev (posVS G Γ y cs) δ0 : ℚ))
          ((playG (compRS G Γ cs).transpose (fun j => -b j) wU j : ℤ) : ℚ) :=
        (lex_pos_iff _ _).2 (Or.inl (div_pos (by exact_mod_cast hc') hlpos))
      exact absurd h2 (not_le.2 this)
    have hplayU : playG (compRS G Γ cs).transpose (posVS G Γ y cs) (XU.word W) = playG (compRS G Γ cs).transpose (posVS G Γ y cs) wU := (playG_eq_of_mats hmU (posVS G Γ y cs)).symm
    rw [if_pos (by rw [hplayU]; exact decide_eq_true ⟨hl, hend⟩)]
    obtain ⟨hevU0, hevU⟩ := hlegal wU hpU hflU
    refine ⟨_, rfl, Or.inr fun a => ?_, ?_, ?_, ?_⟩
    · simp only
      rw [hTU, hstate]
      have := congr_fun (posVS_runWS G hF hcs wU) a
      simp only [posVS] at this
      rw [this]; exact hend a
    · simp only; rw [hTU, hstate]; exact hevU0
    · simp only; rw [hTU, hstate, Nat.cast_sub hbU]; linarith
    · simp only; rw [hTU]; exact hbU

end SkewUG

end QuiverMutation
