import QuiverMutation.Affine.Macro

/-!
# Soundness of the affine macro

* `transfer_fire`, `transfer_play`: "every root positive for `R` is positive for `p`" propagates along
  positive plays of `R`.
* `raC_sound`: random access returns the sorting action (`isAct_word`: any shear prefix works).
* `stateOf_reach`: the state computed from the sorting action of `Qfam t` (for `t ≤ 1/|ℓ|` when `ℓ < 0`),
  if not flagged, is reached by a legal play.
* `bisectC_inv`, `blockC_sound`, **`fastC_sound`**: the fast path on a component returns a reachable state.
* `affMacro_reach`: the macro returns the end of a legal play inside `P` (generic pairing matrix `A`, under
  `Frame` and positive semidefiniteness on `P`).
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel

set_option linter.unusedSectionVars false

section Transfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {δ : ι → ℤ}
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable {G' : Type*} [AddCommGroup G'] [LinearOrder G'] [IsOrderedAddMonoid G']

lemma transfer_fire (hA : AffData M δ) {R : ι → G} {p : ι → G'}
    (h : ∀ z ∈ UGFinite.S M, 0 < evG R z → 0 < evG p z) {a : ι} (ha : 0 < R a) :
    ∀ z ∈ UGFinite.S M, 0 < evG (fireG M R a) z → 0 < evG (fireG M p a) z := by
  intro z hz hpos
  rw [evG_fire hA.gcm] at hpos ⊢
  have hza : z ≠ UGFinite.e a := by
    rintro rfl
    rw [UGFinite.refl_e hA.gcm, evG_neg, evG_e] at hpos
    exact absurd hpos (not_lt.2 (neg_nonpos.2 ha.le))
  exact h _ (refl_mem_aff hA hz hza).1 hpos

lemma transfer_play (hA : AffData M δ) :
    ∀ (w : List ι) {R : ι → G} {p : ι → G'}, (∀ z ∈ UGFinite.S M, 0 < evG R z → 0 < evG p z) →
      PosPlay M R w → ∀ z ∈ UGFinite.S M, 0 < evG (playG M R w) z → 0 < evG (playG M p w) z := by
  intro w
  induction w with
  | nil => intro R p h _; exact h
  | cons a w ih =>
    intro R p h hw
    exact ih (transfer_fire hA h hw.1) hw.2

end Transfer

/-! ### Random access -/

section RA

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma foldl_isWordMat (t : ℚ) :
    ∀ (l : List (List (Fin m) × ℚ)) (acc : EMat (Fin m)), IsWordMat M acc →
      IsWordMat M (l.foldl (fun acc wc =>
        acc * (if 0 < round (t * wc.2) then powSq (mats M wc.1.reverse) (round (t * wc.2)).toNat
          else powSq (mats M wc.1) (-round (t * wc.2)).toNat)) acc) := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons wc l ih =>
    intro acc h
    refine ih _ (h.mul ?_)
    split_ifs
    · rw [powSq_eq]; exact (IsWordMat.mats M _).pow _
    · rw [powSq_eq]; exact (IsWordMat.mats M _).pow _

lemma shearPre_word (words : List (List (Fin m))) (cv : List ℚ) (t : ℚ) :
    IsWordMat M (shearPre M words cv t) :=
  foldl_isWordMat t _ 1 (IsWordMat.one M)

/-- **Random access is sound**: it returns the sorting action. -/
theorem raC_sound (hA : AffData M δ) {words : List (List (Fin m))} {cv : List ℚ} {fuel : ℕ} {t : ℚ}
    {Q : Fin m → LQ} (hlev : evG Q δ < 0) (hreg : Regular M Q) {X : EMat (Fin m)}
    (h : raC M words cv fuel t Q = some X) : IsAct M Q X := by
  obtain ⟨Ew, hEw⟩ := shearPre_word (M := M) words cv t
  unfold raC at h
  obtain ⟨u, hu, rfl⟩ := tailSort_sound M fuel _ _ _ h
  rw [← hEw] at hu ⊢
  rw [actS_mats] at hu
  exact isAct_word hA hlev hreg Ew ⟨u, hu, rfl⟩

end RA

/-! ### The component layer -/

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) {S : Finset (Fin n)} {y : Fin n}

lemma stateOf_one (Γ : Fin n → Vec n) (cs : List (Fin n)) : stateOf A Γ y cs 1 = Γ := by
  unfold stateOf
  rw [actR_one]
  simp

/-- Positive semidefiniteness on the span of the vectors of `P`. -/
def PsdSpan (Γ : Fin n → Vec n) (P : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → ℤ, (∀ i, i ∉ P → x i = 0) → 0 ≤ bil A (∑ i, x i • Γ i) (∑ i, x i • Γ i)

lemma bil_sum_left {m : ℕ} (v : Fin m → Vec n) (c : Fin m → ℤ) (w : Vec n) :
    bil A (∑ a, c a • v a) w = ∑ a, c a * bil A (v a) w := by
  simp only [bil, sum_dotProduct, smul_dotProduct, smul_eq_mul]

lemma bil_sum_right {m : ℕ} (v : Fin m → Vec n) (c : Fin m → ℤ) (w : Vec n) :
    bil A w (∑ a, c a • v a) = ∑ a, c a * bil A w (v a) := by
  simp only [bil, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The component matrix is positive semidefinite. -/
lemma psd_compM {Γ : Fin n → Vec n} {P : Finset (Fin n)} (h : PsdSpan A Γ P) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ∈ P) : ∀ x, 0 ≤ UGFinite.Q (compM A Γ cs) x x := by
  intro x
  set x' : Fin n → ℤ := fun i => ∑ a, if cs.get a = i then x a else 0 with hx'
  have hsupp : ∀ i, i ∉ P → x' i = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg]; rintro rfl; exact hi (hcs a)
  have hv : ∑ i, x' i • Γ i = ∑ a, x a • Γ (cs.get a) := by
    simp only [hx', Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_ite_eq]; simp
  have := h x' hsupp
  rw [hv] at this
  have hQ : UGFinite.Q (compM A Γ cs) x x =
      bil A (∑ a, x a • Γ (cs.get a)) (∑ a, x a • Γ (cs.get a)) := by
    rw [bil_sum_left]
    unfold UGFinite.Q compM
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bil_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hQ]; exact this

lemma Frame.reach {P : Finset (Fin n)} {Γ Γ' : Fin n → Vec n} (h : Reach A φ S y P Γ Γ')
    (hF : Frame A φ S y Γ) : Frame A φ S y Γ' := by
  induction h with
  | refl => exact hF
  | step σ _ _ _ _ ih => exact ih (hF.fire A σ)

lemma reach_ne {P : Finset (Fin n)} {Γ Γ' : Fin n → Vec n} (h : Reach A φ S y P Γ Γ') {τ : Fin n}
    (hτ : τ ≠ y) : Γ' τ = Γ τ := by
  induction h with
  | refl => rfl
  | step σ _ _ _ _ ih => rw [ih, fireAt_ne A hτ]

lemma reach_pos {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ Γ' : Fin n → Vec n} (h : Reach A φ S y P Γ Γ')
    (hF : Frame A φ S y Γ) (h0 : 0 < ev φ (Γ y)) : 0 < ev φ (Γ' y) := by
  induction h with
  | refl => exact h0
  | @step Γ Γ' σ hT hσ hp _ ih =>
    refine ih (hF.fire A σ) ?_
    have hlt : (posR A Γ y σ : ℝ) * ev φ (Γ σ) < ev φ (Γ y) := by
      by_contra hc; push Not at hc
      exact hT (Or.inr ⟨σ, hPS hσ, hp, hc⟩)
    rw [ev_fireAt]; linarith

lemma PsdSpan.reach {P : Finset (Fin n)} {Γ Γ' : Fin n → Vec n} (h : Reach A φ S y P Γ Γ')
    (hyP : y ∉ P) (hp : PsdSpan A Γ P) : PsdSpan A Γ' P := by
  intro x hx
  have e : ∑ i, x i • Γ' i = ∑ i, x i • Γ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ P
    · rw [reach_ne A h (fun e => hyP (e ▸ hi))]
    · rw [hx i hi, zero_smul, zero_smul]
  rw [e]; exact hp x hx

/-! ### The state of a sorting action -/

variable {cs : List (Fin n)}

/-- **The state computed from the sorting action of `Qfam t`** (for `t ≤ 1/|ℓ|` if `ℓ < 0`), if not flagged,
is reached by a legal play along a sort. -/
theorem stateOf_reach {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S)
    {δ b : Fin cs.length → ℤ} (hA : AffData (compM A Γ cs) δ) (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ)
    {t : ℚ} (ht : 0 ≤ t) (hU : 0 ≤ lev (posV A Γ y cs) δ ∨ t * (-(lev (posV A Γ y cs) δ : ℚ)) ≤ 1)
    {X : EMat (Fin cs.length)} (hX : IsAct (compM A Γ cs) (Qfam (posV A Γ y cs) b δ t) X)
    (hfl : ¬ Flag A φ S y (stateOf A Γ y cs X)) :
    ∃ w, Sorted (compM A Γ cs) (Qfam (posV A Γ y cs) b δ t) w ∧ mats (compM A Γ cs) w = X ∧
      stateOf A Γ y cs X = runW A y cs Γ w ∧ PosPlay (compM A Γ cs) (posV A Γ y cs) w ∧
      Reach A φ S y cs.toFinset Γ (stateOf A Γ y cs X) := by
  obtain ⟨w, hw, rfl⟩ := hX
  have hpp : PosPlay (compM A Γ cs) (posV A Γ y cs) w :=
    posPlay_mono hA w (fun z hz h => Qfam_actual hb hbd ht hU hz h) hw.1
  have he := (runW_eq_stateOf A hF hcs w).symm
  refine ⟨w, hw, rfl, he, hpp, ?_⟩
  rw [he] at hfl ⊢
  exact reach_runW A hF hcs w hpp hfl

/-- **The final block is a legal play.** -/
theorem blockC_sound {M : Matrix (Fin cs.length) (Fin cs.length) ℤ} {δ : Fin cs.length → ℤ}
    (hA : AffData M δ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ (f : ℕ) (R : Fin cs.length → LQ) (Γc Γ' : Fin n → Vec n), Frame A φ S y Γc → compM A Γc cs = M →
      (∀ z ∈ UGFinite.S M, 0 < evG R z → 0 < evG (posV A Γc y cs) z) → ¬ Flag A φ S y Γc →
      (blockC A O S y M cs.get R Γc f).val = some Γ' → Reach A φ S y cs.toFinset Γc Γ' := by
  intro f
  induction f with
  | zero => intro R Γc Γ' _ _ _ _ h; simp [blockC] at h
  | succ f ih =>
    intro R Γc Γ' hF hM htr hfl h
    simp only [blockC] at h
    rcases hR : firstPos R with _ | a
    · rw [hR] at h; simp at h
    rw [hR] at h
    have ha := firstPos_some hR
    have hpa : 0 < posR A Γc y (cs.get a) := by
      have := htr (UGFinite.e a) (UGFinite.e_mem hA.gcm a) (by rw [evG_e]; exact ha)
      rwa [evG_e] at this
    have hT : ¬ TPosR A φ S y Γc := fun hT => hfl (Or.inl hT)
    have hmem : cs.get a ∈ cs.toFinset := List.mem_toFinset.2 (List.get_mem _ _)
    simp only [Costed.val_bind] at h
    by_cases hfl' : (flagC A O S y (fireAt A Γc y (cs.get a))).val = true
    · rw [if_pos hfl'] at h
      simp only [Costed.val_pure, Option.some.injEq] at h
      subst h
      exact Reach.single A hT hmem hpa
    · rw [if_neg hfl'] at h
      have hF' := hF.fire A (cs.get a)
      have hM' : compM A (fireAt A Γc y (cs.get a)) cs = M := by rw [compM_fire A hF hcs, hM]
      have htr' : ∀ z ∈ UGFinite.S M, 0 < evG (fireG M R a) z →
          0 < evG (posV A (fireAt A Γc y (cs.get a)) y cs) z := by
        rw [posV_fire A hF hcs, hM]
        exact transfer_fire hA htr ha
      have hfl'' : ¬ Flag A φ S y (fireAt A Γc y (cs.get a)) := fun h' =>
        hfl' ((val_flagC A O S y _).2 h')
      exact .step _ hT hmem hpa (ih _ _ _ hF' hM' htr' hfl'' h)

/-- **Invariants of the bisection.** -/
theorem bisectC_inv {m : ℕ} (ra : ℚ → Option (EMat (Fin m))) (rc : ℚ → ℕ)
    (flagOf : EMat (Fin m) → Costed Bool) (Inv : ℚ → EMat (Fin m) → ℚ → Prop)
    (h1 : ∀ tL XL tR Xm, Inv tL XL tR → ra ((tL + tR) / 2) = some Xm → (flagOf Xm).val = true →
      Inv tL XL ((tL + tR) / 2))
    (h2 : ∀ tL XL tR Xm, Inv tL XL tR → ra ((tL + tR) / 2) = some Xm → (flagOf Xm).val = false →
      Inv ((tL + tR) / 2) Xm tR) :
    ∀ k tL XL tR r, Inv tL XL tR → (bisectC ra rc flagOf k tL XL tR).val = some r →
      Inv r.1 r.2.1 r.2.2 := by
  intro k
  induction k with
  | zero =>
    intro tL XL tR r hI h
    simp only [bisectC, Costed.val_pure, Option.some.injEq] at h
    subst h; exact hI
  | succ k ih =>
    intro tL XL tR r hI h
    simp only [bisectC, Costed.val_bind] at h
    rcases hra : ra ((tL + tR) / 2) with _ | Xm
    · rw [hra] at h; simp at h
    rw [hra] at h
    simp only [Costed.val_bind] at h
    by_cases hf : (flagOf Xm).val = true
    · rw [if_pos hf] at h; exact ih _ _ _ _ (h1 _ _ _ _ hI hra hf) h
    · rw [if_neg hf] at h
      exact ih _ _ _ _ (h2 _ _ _ _ hI hra (by simpa using hf)) h

lemma bdel_pos {m : ℕ} {b δ : Fin m → ℤ} (hm : 0 < m) (hb : ∀ j, 0 < b j) (hδ : ∀ j, 0 < δ j) :
    0 < bdel b δ := by
  unfold bdel
  exact Finset.sum_pos (fun j _ => mul_pos (hb j) (hδ j)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- **The fast path on a component is sound**: when it returns a state, that state is reached from `Γ` by a
legal play inside the component. -/
theorem fastC_sound {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hcs : ∀ a, cs.get a ∈ S)
    (hpsd : ∀ x, 0 ≤ UGFinite.Q (compM A Γ cs) x x) {Γ' : Fin n → Vec n}
    (h : (fastC A O S y cs Γ).val = some Γ') : Reach A φ S y cs.toFinset Γ Γ' := by
  unfold fastC at h
  by_cases hm : 0 < cs.length
  swap
  · rw [dif_neg hm] at h; simp at h
  rw [dif_pos hm] at h
  by_cases hchk : (gcmCheck (compM A Γ cs) && connCheck (compM A Γ cs) &&
      nullCheck (compM A Γ cs) (kernelVec cs.length (compM A Γ cs))) = true
  swap
  · rw [if_neg hchk] at h; simp at h
  rw [if_pos hchk] at h
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hg, hc⟩, hn⟩ := hchk
  have hG := gcm_of_gcmCheck hg
  have hnull := of_decide_eq_true hn
  have hA : AffData (compM A Γ cs) (kernelVec cs.length (compM A Γ cs)) :=
    AffData.of_connected hG hpsd (conn_of_connCheck hG hc) hnull.1 hnull.2
  simp only [Costed.val_bind] at h
  by_cases hf0 : (flagC A O S y Γ).val = true
  · rw [if_pos hf0] at h; simp at h; subst h; exact .refl _
  rw [if_neg hf0] at h
  have hfl0 : ¬ Flag A φ S y Γ := fun h' => hf0 ((val_flagC A O S y Γ).2 h')
  have hb := chooseB_pos (posV A Γ y cs) (kernelVec cs.length (compM A Γ cs))
  have hbd := bdel_pos hm hb hnull.1
  generalize hMd : compM A Γ cs = M at *
  generalize hδd : kernelVec cs.length M = δ at *
  generalize hpd : posV A Γ y cs = p at *
  generalize hbdef : chooseB p δ = b at *
  split at h
  · simp at h
  rename_i sd hsd
  simp only [Costed.val_bind] at h
  generalize (heightExpC O y cs Γ).val = K at h
  -- the upper end
  set U : ℚ := if lev p δ < 0 then 1 / (-(lev p δ : ℚ)) else max 0 (Ubig (vvec p b δ) sd.d (2 ^ K + 1))
    with hUdef
  have hU0 : 0 ≤ U := by
    rw [hUdef]; split_ifs with hl
    · have : (0 : ℚ) < -(lev p δ : ℚ) := by exact_mod_cast neg_pos.2 hl
      exact (one_div_pos.2 this).le
    · exact le_max_left _ _
  have hUc : 0 ≤ lev p δ ∨ U * (-(lev p δ : ℚ)) ≤ 1 := by
    rcases lt_or_ge (lev p δ) 0 with hl | hl
    · right; rw [hUdef, if_pos hl]
      have : (0 : ℚ) < -(lev p δ : ℚ) := by exact_mod_cast neg_pos.2 hl
      rw [one_div, inv_mul_cancel₀ this.ne']
    · left; exact hl
  -- random access is sound
  have hra : ∀ t X, raC M sd.words (basisCoeffs sd.d (vvec p b δ)) (tailFuel cs.length sd.k) t
      (Qfam p b δ t) = some X → IsAct M (Qfam p b δ t) X := fun t X hX =>
    raC_sound hA (Qfam_level hbd t) (Qfam_regular hA hb t) hX
  have hMd' := hMd
  subst hMd hpd
  split at h
  · simp at h
  rename_i XU hXU
  simp only [Costed.val_bind] at h
  by_cases hfU : (flagC A O S y (stateOf A Γ y cs XU)).val = true
  swap
  · -- the state at `U` is not flagged
    have hfU' : (flagC A O S y (stateOf A Γ y cs XU)).val = false := by simpa using hfU
    rw [hfU'] at h
    simp only [Bool.not_false, if_true, Costed.val_pure] at h
    split_ifs at h with hex
    simp only [Option.some.injEq] at h
    subst h
    have hfl : ¬ Flag A φ S y (stateOf A Γ y cs XU) := fun h' => hfU ((val_flagC A O S y _).2 h')
    obtain ⟨_, _, _, _, _, hr⟩ := stateOf_reach A hF hcs hA hb hbd hU0 hUc (hra U XU hXU) hfl
    exact hr
  rw [hfU] at h
  simp only [Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind] at h
  -- the bisection
  set Inv : ℚ → EMat (Fin cs.length) → ℚ → Prop := fun tL XL tR =>
    0 ≤ tL ∧ tL ≤ tR ∧ (0 ≤ lev (posV A Γ y cs) δ ∨ tR * (-(lev (posV A Γ y cs) δ : ℚ)) ≤ 1) ∧
      IsAct (compM A Γ cs) (Qfam (posV A Γ y cs) b δ tL) XL ∧ ¬ Flag A φ S y (stateOf A Γ y cs XL)
    with hInv
  have hI0 : Inv 0 1 U := by
    refine ⟨le_rfl, hU0, hUc, isAct_nil fun j => Qfam_zero_nonpos hb hbd j, ?_⟩
    rw [stateOf_one]; exact hfl0
  have hmid : ∀ tL tR : ℚ, tL ≤ tR → tL ≤ (tL + tR) / 2 ∧ (tL + tR) / 2 ≤ tR := fun tL tR h =>
    ⟨by linarith, by linarith⟩
  have hcond : ∀ t t' : ℚ, 0 ≤ t → t ≤ t' →
      (0 ≤ lev (posV A Γ y cs) δ ∨ t' * (-(lev (posV A Γ y cs) δ : ℚ)) ≤ 1) →
      (0 ≤ lev (posV A Γ y cs) δ ∨ t * (-(lev (posV A Γ y cs) δ : ℚ)) ≤ 1) := by
    intro t t' ht htt' hc
    rcases hc with hc | hc
    · exact Or.inl hc
    · rcases le_or_gt 0 (lev (posV A Γ y cs) δ) with hl | hl
      · exact Or.inl hl
      · right
        have : (0 : ℚ) < -(lev (posV A Γ y cs) δ : ℚ) := by exact_mod_cast neg_pos.2 hl
        nlinarith
  have hbis := bisectC_inv
    (fun t : ℚ => raC (compM A Γ cs) sd.words (basisCoeffs sd.d (vvec (posV A Γ y cs) b δ))
      (tailFuel cs.length sd.k) t (Qfam (posV A Γ y cs) b δ t))
    (raCost sd.words (basisCoeffs sd.d (vvec (posV A Γ y cs) b δ)) (tailFuel cs.length sd.k))
    (fun X => flagC A O S y (stateOf A Γ y cs X)) Inv
    (fun tL XL tR Xm hI _ _ => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI
      obtain ⟨m1, m2⟩ := hmid tL tR h2
      exact ⟨h1, m1, hcond _ _ (by linarith) m2 h3, h4, h5⟩)
    (fun tL XL tR Xm hI hX hf => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hI
      obtain ⟨m1, m2⟩ := hmid tL tR h2
      exact ⟨by linarith, m2, h3, hra _ _ hX, fun h' => by
        have := (val_flagC A O S y _).2 h'; rw [hf] at this; exact absurd this (by simp)⟩)
  generalize hr : (bisectC _ _ _ _ _ _ _).val = r at h
  rcases r with _ | ⟨tL, XL, tR⟩
  · simp at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hbis _ _ _ _ _ hI0 hr
  simp only at h
  -- the prefix up to `tL` and the final block
  obtain ⟨w, hw, hwX, hst, hpp, hreach⟩ :=
    stateOf_reach A hF hcs hA hb hbd h1 (hcond _ _ h1 h2 h3) h4 h5
  refine hreach.trans A (blockC_sound A O hA hcs _ _ _ _ (Frame_runW A hF w |> fun hh => by
      rw [hst]; exact hh) ?_ ?_ h5 h)
  · rw [hst, compM_runW A hF hcs]
  · -- transfer along the prefix
    have hpp' : PosPlay (compM A Γ cs) (Qfam (posV A Γ y cs) b δ tR) w :=
      posPlay_mono hA w (fun z hz hq => Qfam_mono hb hbd h1 h2 hz hq) hw.1
    have htr := transfer_play hA w (fun z hz hq => Qfam_actual hb hbd (h1.trans h2) h3 hz hq) hpp'
    have hwX' : XL = mats (compM A Γ cs) w := hwX.symm
    rw [hst, posV_runW A hF hcs, hwX', actS_mats]
    exact htr

/-! ### Components, phase 1, the fallback -/

lemma compRun_reach {P : Finset (Fin n)} {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) (hPS : P ⊆ S)
    (hpsd : PsdSpan A Γ P) (hcs : ∀ a, cs.get a ∈ P) :
    Reach A φ S y cs.toFinset Γ (compRun A O S y cs Γ).val := by
  have hyP : y ∉ P := fun h => hF.yS (hPS h)
  have hcsS : ∀ a, cs.get a ∈ S := fun a => hPS (hcs a)
  unfold compRun
  simp only [Costed.val_bind]
  obtain ⟨h1, -⟩ := simP_reach A (S := S) (P := cs.toFinset) (y := y) O ((cs.length + 1) ^ 3 + 1) Γ
  split_ifs with hfin
  · exact h1
  · simp only [Costed.val_bind, Costed.val_pure]
    set Γ1 := (simP A O S cs.toFinset y ((cs.length + 1) ^ 3 + 1) Γ).val.1
    rcases ho : (fastC A O S y cs Γ1).val with _ | Γ2
    · exact h1
    · simp only [Option.getD_some]
      have hF1 := Frame.reach A h1 hF
      have hpsd1 := PsdSpan.reach A (h1.mono A (fun σ hσ => by
        obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a)) hyP hpsd
      exact h1.trans A (fastC_sound A O hF1 hcsS (psd_compM A hpsd1 hcs) ho)

lemma mem_nodesOf {P : Finset (Fin n)} {σ : Fin n} : σ ∈ nodesOf P ↔ σ ∈ P := by
  simp [nodesOf]

lemma compOf_sub (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) :
    ∀ a, (compOf A Γ P i).get a ∈ P := by
  have hstep : ∀ k, (fun C : Finset (Fin n) => C ∪ P.filter fun τ => ∃ σ ∈ C, bil A (Γ σ) (Γ τ) ≠ 0)^[k]
      (if i ∈ P then {i} else ∅) ⊆ P := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id]
      split_ifs with hi
      · exact Finset.singleton_subset_iff.2 hi
      · exact Finset.empty_subset _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.union_subset ih (Finset.filter_subset _ _)
  intro a
  exact hstep n (mem_nodesOf.1 (List.get_mem _ _))

lemma phase1_reach {P : Finset (Fin n)} (hPS : P ⊆ S) :
    ∀ (l : List (Fin n)) (Γ : Fin n → Vec n), Frame A φ S y Γ → PsdSpan A Γ P →
      Reach A φ S y P Γ (phase1 A O S y P l Γ).val := by
  have hyP : ∀ {Γ : Fin n → Vec n}, Frame A φ S y Γ → y ∉ P := fun hF h => hF.yS (hPS h)
  intro l
  induction l with
  | nil => intro Γ _ _; exact .refl _
  | cons i l ih =>
    intro Γ hF hpsd
    simp only [phase1, Costed.val_bind]
    have hcs := compOf_sub A Γ P i
    have h1 := (compRun_reach A O hF hPS hpsd hcs).mono A (fun σ hσ => by
      obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a)
    exact h1.trans A (ih _ (Frame.reach A h1 hF) (PsdSpan.reach A h1 (hyP hF) hpsd))

lemma heightExpC_spec {cs : List (Fin n)} {Γ : Fin n → Vec n}
    (h : ∀ a : Fin cs.length, (O.lin (Γ (cs.get a))).val = SignType.pos) :
    ExpOK O y cs Γ (heightExpC O y cs Γ).val := by
  unfold heightExpC
  rw [dif_pos h]
  exact Nat.find_spec (exists_expOK O y cs Γ h)

/-- **The fallback reaches the end.** -/
lemma naiveFinish_spec {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ)
    (h0 : 0 < ev φ (Γ y)) :
    Reach A φ S y P Γ (naiveFinish A O S y P Γ).val ∧ EndP A φ S P y (naiveFinish A O S y P Γ).val := by
  unfold naiveFinish endC
  simp only [Costed.val_bind, Costed.val_pure]
  by_cases he : ((tposC O A S y Γ).val || decide (∀ σ ∈ P, posR A Γ y σ ≤ 0)) = true
  · rw [if_pos he]
    refine ⟨.refl _, ?_⟩
    rcases Bool.or_eq_true_iff.1 he with h | h
    · exact Or.inl ((val_tposC_raw A O S y Γ).1 h)
    · exact Or.inr (of_decide_eq_true h)
  rw [if_neg he]
  simp only [Costed.val_bind, Costed.val_pure]
  have hne : P.Nonempty := by
    by_contra hP
    rw [Finset.not_nonempty_iff_eq_empty] at hP
    subst hP
    exact he (by simp)
  set K := (heightExpC O y (nodesOf P) Γ).val
  have hpos : ∀ a : Fin (nodesOf P).length, (O.lin (Γ ((nodesOf P).get a))).val = SignType.pos := by
    intro a
    rw [O.lin_spec, sign_eq_pos_iff']
    exact hF.hpos _ (hPS (mem_nodesOf.1 (List.get_mem _ _)))
  have hK := heightExpC_spec O (y := y) hpos
  have hlt : ∀ σ ∈ P, ev φ (Γ y) < 2 ^ K * ev φ (Γ σ) := by
    intro σ hσ
    obtain ⟨a, ha⟩ := List.get_of_mem (mem_nodesOf.2 hσ)
    have := hK a
    rw [O.lin_spec, sign_eq_pos_iff', ev_sub', ev_smul, sub_pos, ha] at this
    exact_mod_cast this
  obtain ⟨σ0, hσ0, hmin⟩ := Finset.exists_mem_eq_inf' hne fun σ => ev φ (Γ σ)
  set hm := P.inf' hne fun σ => ev φ (Γ σ)
  have hmpos : 0 < hm := by rw [hmin]; exact hF.hpos σ0 (hPS hσ0)
  have hmle : ∀ σ ∈ P, hm ≤ ev φ (Γ σ) := fun σ hσ => Finset.inf'_le _ hσ
  obtain ⟨h1, h2⟩ := simP_reach A (S := S) (P := P) (y := y) O (2 ^ K + 1) Γ
  refine ⟨h1, h2 ?_⟩
  refine simP_complete A O hmpos hPS (2 ^ K + 1) Γ hF hmle h0 ?_
  have := hlt σ0 hσ0
  rw [← hmin] at this
  push_cast
  nlinarith

/-- **The affine macro returns the end of a legal play inside `P`** (generic pairing matrix). -/
theorem affMacro_spec {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ)
    (hpsd : PsdSpan A Γ P) (h0 : 0 < ev φ (Γ y)) :
    Reach A φ S y P Γ (affMacro A O S y Γ P).val ∧ EndP A φ S P y (affMacro A O S y Γ P).val := by
  unfold affMacro
  simp only [Costed.val_bind]
  have h1 := phase1_reach A O hPS (nodesOf P) Γ hF hpsd
  obtain ⟨h2, h3⟩ := naiveFinish_spec A O hPS (Frame.reach A h1 hF) (reach_pos A hPS h1 hF h0)
  exact ⟨h1.trans A h2, h3⟩

end Affine

end QuiverMutation
