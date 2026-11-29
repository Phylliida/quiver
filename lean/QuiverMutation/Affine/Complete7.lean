import QuiverMutation.Affine.Complete6

/-!
# Completeness of the fueled macro

* **`compRunB_complete`**: one component run ends at the end of a play inside the component, within budget;
* `posR_reach_out`: plays inside a component do not move the charges on nodes that pair to zero with it;
* **`phase1B_complete`**, **`affMacroF_spec`**: the fueled macro returns the end of a legal play inside `P`
  when `ev φ (Γ y) ≤ h_min · 2^X`.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) {S : Finset (Fin n)} {y : Fin n}

lemma gcm_compM_frame {Γ : Fin n → Vec n} (hF : Frame A φ S y Γ) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ∈ S) (hnd : cs.Nodup) : GCM (compM A Γ cs) :=
  ⟨fun a => hF.diag _ (hcs a),
    fun a b hab => hF.off _ (hcs b) _ (hcs a) (fun h => hab ((List.Nodup.get_inj_iff hnd).1 h).symm),
    fun a b => hF.symm _ (hcs b) _ (hcs a)⟩

lemma mem_compOf_self {Γ : Fin n → Vec n} {P : Finset (Fin n)} {i : Fin n} (hi : i ∈ P) :
    i ∈ compOf A Γ P i := (mem_compOf_iff A hi).2 .refl

lemma compM_reach {P : Finset (Fin n)} {Γ Γ' : Fin n → Vec n} (h : Reach A φ S y P Γ Γ')
    (hF : Frame A φ S y Γ) {cs : List (Fin n)} (hcs : ∀ a, cs.get a ∈ S) :
    compM A Γ' cs = compM A Γ cs := by
  funext a b
  simp only [compM, reach_ne A h (cs_ne_y A hF hcs a), reach_ne A h (cs_ne_y A hF hcs b)]

/-- **One component run is complete.** -/
theorem compRunB_complete {X bud : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ : Fin n → Vec n}
    (hF : Frame A φ S y Γ) (hpsd : PsdSpan A Γ P) {i : Fin n} (hi : i ∈ P) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) (h0 : 0 < ev φ (Γ y)) (hH : ev φ (Γ y) ≤ hmin * bud)
    (hbud : bud ≤ 2 ^ X) :
    EndP A φ S (compOf A Γ P i).toFinset y (compRunB A O S y X bud (compOf A Γ P i) Γ).val.1 ∧
      ev φ ((compRunB A O S y X bud (compOf A Γ P i) Γ).val.1 y) ≤
        hmin * (compRunB A O S y X bud (compOf A Γ P i) Γ).val.2 ∧
      (compRunB A O S y X bud (compOf A Γ P i) Γ).val.2 ≤ bud := by
  set cs := compOf A Γ P i with hcsdef
  have hcs : ∀ a, cs.get a ∈ P := compOf_sub A Γ P i
  have hcsS : ∀ a, cs.get a ∈ S := fun a => hPS (hcs a)
  have hcsS' : cs.toFinset ⊆ S := fun σ hσ => by
    obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcsS a
  have hnd : cs.Nodup := nodup_compOf A Γ P i
  have hm0 : 0 < cs.length := List.length_pos_of_mem (mem_compOf_self A hi)
  have hG := gcm_compM_frame A hF hcsS hnd
  have hpsdM : ∀ x, 0 ≤ Q (compM A Γ cs) x x := psd_compM A hpsd hcs
  have hconn : Conn (compM A Γ cs) := conn_compM A (fun σ hσ τ hτ => hF.symm σ (hPS hσ) τ (hPS hτ)) hi
  unfold compRunB
  simp only [Costed.val_bind]
  set f := (cs.length + 1) ^ 3 + 1
  obtain ⟨hreach1, hend1⟩ := simPB_reach A O (S := S) (P := cs.toFinset) (y := y) f bud Γ
  obtain ⟨hp1, hb1, hle1⟩ := simPB_inv A O hcsS' hm f bud Γ hF hmle h0 hH
  set r := (simPB A O S y cs.toFinset f bud Γ).val with hr
  by_cases hfin : r.2.1 = true
  · rw [if_pos hfin]
    exact ⟨hend1 hfin, hb1, hle1⟩
  rw [if_neg hfin]
  simp only [Costed.val_bind]
  have hF1 := Frame.reach A hreach1 hF
  have hM1 : compM A r.1 cs = compM A Γ cs := compM_reach A hreach1 hF hcsS
  have hmle1 : ∀ σ ∈ S, hmin ≤ ev φ (r.1 σ) := fun σ hσ => by
    rw [reach_ne A hreach1 (fun e : σ = y => hF.yS (e ▸ hσ))]; exact hmle σ hσ
  by_cases hPD : PosDefZ (compM A Γ cs)
  · exfalso
    apply hfin
    refine simPB_PD A O hG hPD hcsS hm f bud Γ hF rfl hmle h0 hH ?_
    have := N_le hG hPD (posV A Γ y cs)
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨δ0, hA0⟩ := affData_of_not_pd hG hpsdM hconn hPD
  rw [← hM1] at hA0 hpsdM hconn
  obtain ⟨⟨Γ', used⟩, hr', hend', -, hle', hused⟩ := fastB_complete A O hF1 hcsS hnd hm0 hpsdM hconn hA0 hm
    hmle1 hp1 hb1 (hle1.trans hbud)
  rw [hr']
  exact ⟨hend', hle', show r.2.2 - used ≤ bud by omega⟩

/-- **Non-interaction.** A play inside `C` does not change the charge of a node pairing to zero with `C`. -/
lemma posR_reach_out {C : Finset (Fin n)} (hCS : C ⊆ S) {Γ Γ' : Fin n → Vec n}
    (h : Reach A φ S y C Γ Γ') (hF : Frame A φ S y Γ) {σ : Fin n} (hσ : σ ∈ S)
    (h0 : ∀ τ ∈ C, bil A (Γ τ) (Γ σ) = 0) : posR A Γ' y σ = posR A Γ y σ := by
  induction h with
  | refl => rfl
  | @step Γ1 Γ2 τ _ hτ _ _ ih =>
    have hF' := hF.fire A τ
    have hne : ∀ τ' ∈ S, τ' ≠ y := fun τ' h' e => hF.yS (e ▸ h')
    have h1 : ∀ τ' ∈ C, bil A (fireAt A Γ1 y τ τ') (fireAt A Γ1 y τ σ) = 0 := by
      intro τ' hτ'
      rw [fireAt_ne A (hne τ' (hCS hτ')), fireAt_ne A (hne σ hσ)]; exact h0 τ' hτ'
    rw [ih hF' h1, posR_fireAt A hF (hCS hτ) hσ, h0 τ hτ, mul_zero, sub_zero]

lemma reach_of_tpos {P : Finset (Fin n)} {Γ Γ' : Fin n → Vec n} (h : Reach A φ S y P Γ Γ')
    (hT : TPosR A φ S y Γ) : Γ' = Γ := by
  cases h with
  | refl => rfl
  | step σ hT' _ _ _ => exact absurd hT hT'

/-- The invariant of the first phase is preserved by a play on a closed component. -/
lemma inv_step {P C D : Finset (Fin n)} (hPS : P ⊆ S) (hCP : C ⊆ P) {Γ Γ' : Fin n → Vec n}
    (hF : Frame A φ S y Γ) (hclosed : ∀ τ ∈ C, ∀ σ ∈ P, σ ∉ C → bil A (Γ τ) (Γ σ) = 0)
    (hDP : D ⊆ P) (hinv : TPosR A φ S y Γ ∨ ∀ σ ∈ D, posR A Γ y σ ≤ 0)
    (hreach : Reach A φ S y C Γ Γ') (hend : EndP A φ S C y Γ') :
    TPosR A φ S y Γ' ∨ ∀ σ ∈ D ∪ C, posR A Γ' y σ ≤ 0 := by
  rcases hinv with hT | hD
  · left; rw [reach_of_tpos A hreach hT]; exact hT
  rcases hend with hT' | hC
  · exact Or.inl hT'
  right
  intro σ hσ
  by_cases hσC : σ ∈ C
  · exact hC σ hσC
  · have hσD : σ ∈ D := by
      rcases Finset.mem_union.1 hσ with h | h
      · exact h
      · exact absurd h hσC
    rw [posR_reach_out A (hCP.trans hPS) hreach hF (hPS (hDP hσD))
      (fun τ hτ => hclosed τ hτ σ (hDP hσD) hσC)]
    exact hD σ hσD

lemma compOf_closed {Γ : Fin n → Vec n} {P : Finset (Fin n)} {i : Fin n} (hi : i ∈ P) :
    ∀ τ ∈ (compOf A Γ P i).toFinset, ∀ σ ∈ P, σ ∉ (compOf A Γ P i).toFinset → bil A (Γ τ) (Γ σ) = 0 := by
  intro τ hτ σ hσ hσC
  by_contra hne
  apply hσC
  rw [List.mem_toFinset] at hτ ⊢
  rw [mem_compOf A hi] at hτ ⊢
  exact iter_closed A Γ P i hi τ hτ σ hσ hne

/-- **The first phase is complete.** -/
theorem phase1B_complete {X : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) {hmin : ℝ} (hm : 0 < hmin) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n) (D : Finset (Fin n)), (∀ i ∈ l, i ∈ P) →
      Frame A φ S y Γ → PsdSpan A Γ P → (∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) → 0 < ev φ (Γ y) →
      ev φ (Γ y) ≤ hmin * bud → bud ≤ 2 ^ X → D ⊆ P →
      (TPosR A φ S y Γ ∨ ∀ σ ∈ D, posR A Γ y σ ≤ 0) →
      TPosR A φ S y (phase1B A O S y X P l bud Γ).val ∨
        ∀ σ ∈ D ∪ l.toFinset, posR A (phase1B A O S y X P l bud Γ).val y σ ≤ 0 := by
  have hyP : ∀ {Γ : Fin n → Vec n}, Frame A φ S y Γ → y ∉ P := fun hF h => hF.yS (hPS h)
  intro l
  induction l with
  | nil => intro bud Γ D _ _ _ _ _ _ _ _ hinv; simpa using hinv
  | cons i l ih =>
    intro bud Γ D hl hF hpsd hmle h0 hH hbud hDP hinv
    have hi : i ∈ P := hl i (List.mem_cons_self ..)
    simp only [phase1B, Costed.val_bind]
    set C := compOf A Γ P i
    have hcs := compOf_sub A Γ P i
    have hCP : C.toFinset ⊆ P := fun σ hσ => by
      obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a
    have hreach := compRunB_reach A O (X := X) (bud := bud) hF hPS hpsd hcs
    obtain ⟨hend, hle, hbud'⟩ := compRunB_complete A O (X := X) hPS hF hpsd hi hm hmle h0 hH hbud
    set r := (compRunB A O S y X bud C Γ).val
    have hreachP := hreach.mono A hCP
    have hF1 := Frame.reach A hreachP hF
    have hinv1 := inv_step A hPS hCP hF (compOf_closed A hi) hDP hinv hreach hend
    have hmle1 : ∀ σ ∈ S, hmin ≤ ev φ (r.1 σ) := fun σ hσ => by
      rw [reach_ne A hreachP (fun e : σ = y => hF.yS (e ▸ hσ))]; exact hmle σ hσ
    have h := ih r.2 r.1 (D ∪ C.toFinset) (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hF1
      (PsdSpan.reach A hreachP (hyP hF) hpsd) hmle1 (reach_pos A hPS hreachP hF h0) hle
      (hbud'.trans hbud) (Finset.union_subset hDP hCP) hinv1
    rcases h with h | h
    · exact Or.inl h
    · right
      intro σ hσ
      apply h
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hσ ⊢
      rcases hσ with hσ | rfl | hσ
      · exact Or.inl (Or.inl hσ)
      · exact Or.inl (Or.inr (mem_compOf_self A hi))
      · exact Or.inr hσ

/-- **The fueled affine macro returns the end of a legal play inside `P`**, when the height of `y` is at most
`h_min · 2^X` (generic pairing matrix). -/
theorem affMacroF_spec {X : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ : Fin n → Vec n}
    (hF : Frame A φ S y Γ) (hpsd : PsdSpan A Γ P) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) (h0 : 0 < ev φ (Γ y)) (hH : ev φ (Γ y) ≤ hmin * 2 ^ X) :
    Reach A φ S y P Γ (affMacroF A O S y X Γ P).val ∧ EndP A φ S P y (affMacroF A O S y X Γ P).val := by
  refine ⟨affMacroF_reach A O hPS hF hpsd, ?_⟩
  have hyP : y ∉ P := fun h => hF.yS (hPS h)
  unfold affMacroF
  rw [if_neg hyP]
  have h := phase1B_complete A O (X := X) hPS hm (nodesOf P) (2 ^ X) Γ ∅
    (fun i hi => mem_nodesOf.1 hi) hF hpsd hmle h0 (by exact_mod_cast hH) le_rfl (Finset.empty_subset _)
    (Or.inr fun σ hσ => absurd hσ (Finset.notMem_empty σ))
  rcases h with h | h
  · exact Or.inl h
  · right
    intro σ hσ
    exact h σ (by simp [mem_nodesOf, hσ])

end Affine

end QuiverMutation
