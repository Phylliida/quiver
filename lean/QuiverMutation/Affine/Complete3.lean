import QuiverMutation.Affine.Complete2

/-!
# Completeness of the fueled fast path: the checks, the bisection, the block
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

section Pure

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma bisectC_width (ra : ℚ → Option (EMat (Fin m))) (rc : ℚ → ℕ) (fl : EMat (Fin m) → Costed Bool) :
    ∀ k tL XL tR r, (bisectC ra rc fl k tL XL tR).val = some r → r.2.2 - r.1 = (tR - tL) / 2 ^ k := by
  intro k
  induction k with
  | zero => intro tL XL tR r h; simp only [bisectC, Costed.val_pure, Option.some.injEq] at h; subst h; simp
  | succ k ih =>
    intro tL XL tR r h
    simp only [bisectC, Costed.val_bind] at h
    rcases hra : ra ((tL + tR) / 2) with _ | Xm
    · rw [hra] at h; simp at h
    rw [hra] at h
    simp only [Costed.val_bind] at h
    split_ifs at h
    · rw [ih _ _ _ _ h, pow_succ]; field_simp; ring
    · rw [ih _ _ _ _ h, pow_succ]; field_simp; ring

lemma connCheck_of_conn (hG : GCM M) (h : Conn M) : connCheck M = true := by
  match m, M, hG, h with
  | 0, _, _, _ => rfl
  | k + 1, M, hG, h =>
    simp only [connCheck, decide_eq_true_eq]
    set R : ℕ → Finset (Fin (k + 1)) := fun j => (reachStep M)^[j] {0} with hR
    have hsucc : ∀ j, R (j + 1) = reachStep M (R j) := fun j => by
      simp only [hR]; rw [Function.iterate_succ_apply']
    have hmono : ∀ j, R j ⊆ R (j + 1) := fun j => by rw [hsucc]; exact Finset.subset_union_left
    have h0 : ∀ j, (0 : Fin (k + 1)) ∈ R j := by
      intro j; induction j with
      | zero => simp [hR]
      | succ j ih => exact hmono j ih
    have hclosed : ∀ j, R (j + 1) = R j → R j = Finset.univ := by
      intro j hj
      apply Finset.eq_univ_of_forall
      intro c
      have hp := h 0 c
      induction hp with
      | refl => exact h0 j
      | tail _ hbc ih =>
        rw [← hj, hsucc]
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, ih, hbc⟩)
    have hclaim : ∀ j, R j = Finset.univ ∨ j + 1 ≤ (R j).card := by
      intro j
      induction j with
      | zero => right; exact Finset.card_pos.2 ⟨0, h0 0⟩
      | succ j ih =>
        rcases ih with h' | h'
        · left; exact Finset.eq_univ_of_forall fun c => hmono j (h' ▸ Finset.mem_univ c)
        · by_cases he : R (j + 1) = R j
          · left; rw [he]; exact hclosed j he
          · right
            have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hmono j, Ne.symm he⟩)
            omega
    rcases hclaim (k + 1) with h' | h'
    · exact h'
    · have := Finset.card_le_univ (R (k + 1)); simp at this; omega

lemma length_playList' (M : Matrix (Fin m) (Fin m) ℤ) :
    ∀ (s : ℕ) (q : Fin m → ℤ), (playList M q s).length ≤ s := by
  intro s
  induction s with
  | zero => intro q; simp [playList]
  | succ s ih =>
    intro q
    simp only [playList]
    split
    · simp
    · rename_i a _
      simp only [List.length_cons]; have := ih (fireG M q a); omega

lemma discF_null (hA : AffData M δ) {a0 : Fin m} {δ' : Fin m → ℤ} {wu wu' : List (Fin m)} {au au' : Fin m}
    (h : discF M a0 = some (δ', wu, au, wu', au')) :
    Q M δ' δ' = 0 ∧ ∀ i, δ' i ≤ 2 * (1 + 2 * (classBound m : ℤ)) := by
  unfold discF at h
  simp only at h
  split at h
  · simp at h
  rename_i j j' hpair
  obtain ⟨hjj, hj', hq⟩ := findPair_mem hpair
  have hl := length_playList' M (classBound m + 1) (fun _ => 1)
  have hcoord : ∀ k, k < (playList M (fun _ => 1) (classBound m + 1)).length → ∀ i,
      |invRoot M (playList M (fun _ => 1) (classBound m + 1)) a0 k i| ≤ 1 + 2 * classBound m := by
    intro k hk i
    unfold invRoot
    refine (abs_rootW_le hA _ _ i).trans ?_
    have : ((playList M (fun _ => 1) (classBound m + 1)).take k).length ≤ classBound m := by
      rw [List.length_take]; omega
    push_cast; linarith [show (((playList M (fun _ => 1) (classBound m + 1)).take k).length : ℤ) ≤ classBound m
      by exact_mod_cast this]
  have h1 := hcoord j (by omega)
  have h2 := hcoord j' hj'
  split_ifs at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨?_, fun i => ?_⟩
    · rw [show invRoot M (playList M (fun _ => 1) (classBound m + 1)) a0 j' -
          invRoot M (playList M (fun _ => 1) (classBound m + 1)) a0 j =
          -(invRoot M (playList M (fun _ => 1) (classBound m + 1)) a0 j -
          invRoot M (playList M (fun _ => 1) (classBound m + 1)) a0 j') by abel,
        Q_neg_left, Q_neg_right, neg_neg, hq]
    · have := h1 i; have := h2 i
      simp only [Pi.sub_apply]
      rw [abs_le] at *; linarith
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨hq, fun i => ?_⟩
    have := h1 i; have := h2 i
    simp only [Pi.sub_apply]
    rw [abs_le] at *; linarith

lemma shearF_null (hA : AffData M δ) {a0 : Fin m} {sd : ShearF m} (h : shearF M a0 = some sd) :
    Q M sd.δ sd.δ = 0 ∧ (∀ i, 0 < sd.δ i) ∧ ∀ i, sd.δ i ≤ 2 * (1 + 2 * (classBound m : ℤ)) := by
  unfold shearF at h
  split at h
  · simp at h
  rename_i δ' wu au wu' au' hd
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨h1, h2⟩ := discF_null hA hd
  exact ⟨h1, (discF_spec hd).2, h2⟩

end Pure

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) {S : Finset (Fin n)} {y : Fin n}

lemma ev_sub_sum {k : ℕ} (x : Vec n) (F : Fin k → ℤ) (v : Fin k → Vec n) :
    ev φ (x - ∑ a, F a • v a) = ev φ x - ∑ a, (F a : ℝ) * ev φ (v a) := by
  simp only [ev, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- **The height drops by at least `h_min` per unit fired.** -/
lemma height_runW {cs : List (Fin n)} {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ)
    (hcs : ∀ a, cs.get a ∈ S) {hmin : ℝ} (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) {w : List (Fin cs.length)}
    (hw : PosPlay (compM A Γ cs) (posV A Γ y cs) w) :
    ev φ (runW A y cs Γ w y) ≤
      ev φ (Γ y) - hmin * ((∑ a, regG (compM A Γ cs) (posV A Γ y cs) w a : ℤ) : ℝ) := by
  rw [runW_y A hF hcs w, ev_sub_sum]
  have hpos := (regG_pos w _ hw).1
  have : hmin * ((∑ a, regG (compM A Γ cs) (posV A Γ y cs) w a : ℤ) : ℝ) ≤
      ∑ a, ((regG (compM A Γ cs) (posV A Γ y cs) w a : ℤ) : ℝ) * ev φ (Γ (cs.get a)) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by
      have h1 : (0 : ℝ) ≤ regG (compM A Γ cs) (posV A Γ y cs) w a := by exact_mod_cast hpos a
      have h2 := hmle _ (hcs a)
      nlinarith
  linarith

/-- **The final block finds the first flagged state.** -/
theorem blockB_complete {cs : List (Fin n)} {M : Matrix (Fin cs.length) (Fin cs.length) ℤ}
    {δ : Fin cs.length → ℤ} (hA : AffData M δ) (hcs : ∀ a, cs.get a ∈ S) {hmin : ℝ} (hmpos : 0 < hmin) :
    ∀ (f : ℕ) (R : Fin cs.length → LQ) (Γc : Fin n → Vec n) (rem used : ℕ),
      Frame A φ S y Γc → compM A Γc cs = M → (∀ σ ∈ S, hmin ≤ ev φ (Γc σ)) →
      (∀ z ∈ UGFinite.S M, 0 < evG R z → 0 < evG (posV A Γc y cs) z) →
      ¬ Flag A φ S y Γc → 0 < ev φ (Γc y) → ev φ (Γc y) ≤ hmin * rem →
      (Nset M R).Finite → (Nset M R).ncard < f →
      (∀ u, Sorted M R u → PosPlay M (posV A Γc y cs) u → ¬ Flag A φ S y (runW A y cs Γc u) → False) →
      ∃ r, (blockB A O S y M cs.get R Γc rem used f).val = some r ∧ TPosR A φ S y r.1 ∧
        0 < ev φ (r.1 y) ∧ ev φ (r.1 y) ≤ hmin * ((rem + used - r.2 : ℕ) : ℝ) ∧ used ≤ r.2 ∧
        r.2 ≤ rem + used := by
  intro f
  induction f with
  | zero => intro R Γc rem used _ _ _ _ _ _ _ _ h; omega
  | succ f ih =>
    intro R Γc rem used hF hM hmle htr hfl hpos hbud hfin hcard hcomp
    simp only [blockB]
    rcases hR : firstPos R with _ | a
    · exfalso
      exact hcomp [] ⟨trivial, firstPos_none hR⟩ trivial hfl
    have ha := firstPos_some hR
    have hpa : 0 < posR A Γc y (cs.get a) := by
      have := htr (UGFinite.e a) (UGFinite.e_mem hA.gcm a) (by rw [evG_e]; exact ha)
      rwa [evG_e] at this
    have hT : ¬ TPosR A φ S y Γc := fun hT => hfl (Or.inl hT)
    have hha := hmle _ (hcs a)
    have hlt : (posR A Γc y (cs.get a) : ℝ) * ev φ (Γc (cs.get a)) < ev φ (Γc y) := by
      by_contra hc; push Not at hc
      exact hT (Or.inr ⟨_, hcs a, hpa, hc⟩)
    have hev := ev_fireAt (φ := φ) A Γc (cs.get a) (y := y)
    have hpR : (1 : ℝ) ≤ posR A Γc y (cs.get a) := by exact_mod_cast hpa
    set pk := (posR A Γc y (cs.get a)).toNat with hpk
    have hpkz : (pk : ℤ) = posR A Γc y (cs.get a) := Int.toNat_of_nonneg hpa.le
    have hpkr : (pk : ℝ) = posR A Γc y (cs.get a) := by exact_mod_cast hpkz
    have hh' : 0 < ev φ (fireAt A Γc y (cs.get a) y) := by rw [hev]; linarith
    have hle : pk ≤ rem := by
      have h1 : (pk : ℝ) * hmin ≤ (posR A Γc y (cs.get a) : ℝ) * ev φ (Γc (cs.get a)) := by
        rw [hpkr]; exact mul_le_mul_of_nonneg_left hha (by linarith)
      have h2 : (pk : ℝ) * hmin < hmin * rem := by linarith
      have h3 : (pk : ℝ) < rem := by nlinarith
      exact_mod_cast h3.le
    have hbud' : ev φ (fireAt A Γc y (cs.get a) y) ≤ hmin * ((rem - pk : ℕ) : ℝ) := by
      rw [hev, Nat.cast_sub hle]
      have h1 : (pk : ℝ) * hmin ≤ (posR A Γc y (cs.get a) : ℝ) * ev φ (Γc (cs.get a)) := by
        rw [hpkr]; exact mul_le_mul_of_nonneg_left hha (by linarith)
      nlinarith
    simp only [Costed.val_bind]
    rw [if_pos ⟨hpa, hle⟩]
    simp only [Costed.val_bind]
    by_cases hfl' : (flagC A O S y (fireAt A Γc y (cs.get a))).val = true
    · rw [if_pos hfl']
      refine ⟨_, rfl, ?_, hh', ?_, Nat.le_add_right _ _, show used + pk ≤ rem + used by omega⟩
      · rcases (val_flagC A O S y _).1 hfl' with h | h
        · exact h
        · linarith
      · simp only
        have e : rem + used - (used + pk) = rem - pk := by omega
        rw [e]; exact hbud'
    · rw [if_neg hfl']
      have hF' := hF.fire A (cs.get a)
      have hM' : compM A (fireAt A Γc y (cs.get a)) cs = M := by rw [compM_fire A hF hcs, hM]
      have hmle' : ∀ σ ∈ S, hmin ≤ ev φ (fireAt A Γc y (cs.get a) σ) := fun σ hσ => by
        rw [fireAt_ne A (fun e : σ = y => hF.yS (e ▸ hσ))]; exact hmle σ hσ
      have htr' : ∀ z ∈ UGFinite.S M, 0 < evG (fireG M R a) z →
          0 < evG (posV A (fireAt A Γc y (cs.get a)) y cs) z := by
        rw [posV_fire A hF hcs, hM]
        exact transfer_fire hA htr ha
      have hfl'' : ¬ Flag A φ S y (fireAt A Γc y (cs.get a)) := fun h' => hfl' ((val_flagC A O S y _).2 h')
      have hfin' := (Nset_fire_finite_iff hA ha).2 hfin
      have hcard' := Nset_fire_ncard hA ha hfin
      have hcomp' : ∀ u, Sorted M (fireG M R a) u →
          PosPlay M (posV A (fireAt A Γc y (cs.get a)) y cs) u →
          ¬ Flag A φ S y (runW A y cs (fireAt A Γc y (cs.get a)) u) → False := by
        intro u hu hpu hflu
        refine hcomp (a :: u) ⟨⟨ha, hu.1⟩, hu.2⟩ ⟨by simpa [posV] using hpa, ?_⟩ hflu
        show PosPlay M (fireG M (posV A Γc y cs) a) u
        rw [← hM, ← posV_fire A hF hcs a, hM]; exact hpu
      obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := ih (fireG M R a) _ (rem - pk) (used + pk) hF' hM' hmle' htr' hfl''
        hh' hbud' hfin' (by omega) hcomp'
      have e : rem - pk + (used + pk) = rem + used := by omega
      rw [e] at h4 h6
      exact ⟨r, h1, h2, h3, h4, by omega, h6⟩

end Affine

end QuiverMutation
