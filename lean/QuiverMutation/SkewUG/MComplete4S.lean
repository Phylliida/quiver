import QuiverMutation.SkewUG.MComplete3S

/-!
# Completeness of the symmetrizable macro: components and the macro (SKEWAFF2)

Template: `Affine/Complete7.lean`.

* `Dv_firstD_ne`: with the weights `chooseBS`, some `D_i ≠ 0` (unless all positions vanish);
* `simPBS_complete`: the simulation never exceeds the budget; unless it finishes, it plays `F` positive letters;
* `fastBS_complete`: on a non-positive-definite component the fast path reaches the end;
* `compRunBS_complete`, `clSet_closed`, `phase1BS_complete`;
* **`affMacroFS_spec`**: below the height `h_min · 2^X`, the macro returns the end of a legal play inside `P`.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

variable {n : ℕ} {G : Mat n} {φ : Fin n → ℝ} {S : Finset (Fin n)} {y : Fin n}

/-! ### The weights -/

section Weights

variable {m : ℕ}

lemma two_le_of_affS {R : Matrix (Fin m) (Fin m) ℤ} {e δ : Fin m → ℤ} (hA : AffDataS R e δ) (hm : 0 < m) :
    2 ≤ m := by
  by_contra h1
  have hm1 : m = 1 := by omega
  subst hm1
  have := hA.null 0
  rw [Fin.sum_univ_one] at this
  have hd : R 0 0 = 2 := hA.sgcm.diag _
  have hp := hA.pos 0
  rw [hd] at this
  omega

lemma Dv_exists_ne {p δ : Fin m → ℤ} (hm2 : 2 ≤ m) (hpos : ∃ a, 0 < p a) (hbd : 0 < bdel (chooseBS p) δ) :
    ∃ i, Dv p (chooseBS p) δ i ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨a, ha⟩ := hpos
  unfold Dv at hall
  by_cases hc : ∀ a b, p a = p b
  · have hb : chooseBS p = fun a => if a.val = 0 then 2 else 1 := by unfold chooseBS; rw [if_pos hc]
    rw [hb] at hall hbd
    have h0 := hall ⟨0, by omega⟩
    have h1 := hall ⟨1, by omega⟩
    simp only [if_true, show ¬ ((1 : ℕ) = 0) from by omega, if_false] at h0 h1
    rw [hc ⟨0, by omega⟩ ⟨1, by omega⟩] at h0
    have hl : lev p δ = 0 := by linarith
    rw [hl] at h1
    have : p ⟨1, by omega⟩ = 0 := by
      rcases mul_eq_zero.1 (by linarith : bdel (fun a : Fin m => if a.val = 0 then (2 : ℤ) else 1) δ *
        p ⟨1, by omega⟩ = 0) with h' | h'
      · exact absurd h' hbd.ne'
      · exact h'
    rw [hc a ⟨1, by omega⟩, this] at ha
    exact lt_irrefl _ ha
  · have hb : chooseBS p = fun _ => 1 := by unfold chooseBS; rw [if_neg hc]
    rw [hb] at hall hbd
    apply hc
    intro a b
    have h1 := hall a
    have h2 := hall b
    simp only [mul_one] at h1 h2
    have : bdel (fun _ : Fin m => (1 : ℤ)) δ * (p a - p b) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hbd.ne'
    · linarith

lemma Dv_firstD_ne {p b δ : Fin m → ℤ} (a0 : Fin m) (h : ∃ i, Dv p b δ i ≠ 0) :
    Dv p b δ (firstD p b δ a0) ≠ 0 := by
  unfold firstD
  obtain ⟨i, hi⟩ := h
  rcases hf : (List.finRange m).find? (fun i => decide (Dv p b δ i ≠ 0)) with _ | j
  · exact absurd (List.find?_eq_none.1 hf i (List.mem_finRange i)) (by simpa using hi)
  · have := List.find?_some hf
    simpa using this

end Weights

variable (O : Oracle φ)

/-! ### The simulation -/

lemma simPBS_complete {cs : List (Fin n)} (hcs : ∀ a, cs.get a ∈ S) {hmin : ℝ} (hmpos : 0 < hmin) :
    ∀ (F bud : ℕ) (Γ : Fin n → Vec n), FrameS G φ S y Γ → (∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) →
      0 < ev φ (Γ y) → ev φ (Γ y) ≤ hmin * bud →
      ((simPBS G O S y cs.toFinset F bud Γ).val.2.1 = true →
        TPosS G φ S y (simPBS G O S y cs.toFinset F bud Γ).val.1 ∨
          ∀ a, posS G (simPBS G O S y cs.toFinset F bud Γ).val.1 y (cs.get a) ≤ 0) ∧
      0 < ev φ ((simPBS G O S y cs.toFinset F bud Γ).val.1 y) ∧
      ev φ ((simPBS G O S y cs.toFinset F bud Γ).val.1 y) ≤
        hmin * (simPBS G O S y cs.toFinset F bud Γ).val.2.2 ∧
      (simPBS G O S y cs.toFinset F bud Γ).val.2.2 ≤ bud ∧
      ((simPBS G O S y cs.toFinset F bud Γ).val.2.1 = false →
        ∃ w, PosPlay (compRS G Γ cs).transpose (posVS G Γ y cs) w ∧ w.length = F ∧
          (simPBS G O S y cs.toFinset F bud Γ).val.1 = runWS G y cs Γ w) := by
  intro F
  induction F with
  | zero =>
    intro bud Γ _ _ h0 hH
    simp only [simPBS, Costed.val_pure]
    exact ⟨fun h => absurd h (by simp), h0, hH, le_rfl, fun _ => ⟨[], trivial, rfl, rfl⟩⟩
  | succ F ih =>
    intro bud Γ hF hmle h0 hH
    by_cases hT : TPosS G φ S y Γ
    · have ht : (tposCS G O S y Γ).val = true := (val_tposCS O S y Γ).2 hT
      have hv : (simPBS G O S y cs.toFinset (F + 1) bud Γ).val = (Γ, true, bud) := by
        simp [simPBS, Costed.val_bind, ht]
      rw [hv]
      exact ⟨fun _ => Or.inl hT, h0, hH, le_rfl, fun h => absurd h (by simp)⟩
    · have ht := tposCS_false O hT
      rcases hs : selCS G y cs.toFinset Γ with _ | σ
      · have hv : (simPBS G O S y cs.toFinset (F + 1) bud Γ).val = (Γ, true, bud) := by
          simp [simPBS, Costed.val_bind, ht, hs]
        rw [hv]
        refine ⟨fun _ => Or.inr fun a => selCS_none hs _ (List.mem_toFinset.2 (List.get_mem _ _)), h0, hH,
          le_rfl, fun h => absurd h (by simp)⟩
      · obtain ⟨hσ, hp⟩ := selCS_some hs
        obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ)
        have hσS := hcs a
        have hlt : (posS G Γ y (cs.get a) : ℝ) * ev φ (Γ (cs.get a)) < ev φ (Γ y) := by
          by_contra hc; push Not at hc
          exact hT (Or.inr ⟨_, hσS, hp, hc⟩)
        have hmσ := hmle _ hσS
        have hpR : (0 : ℝ) < posS G Γ y (cs.get a) := by exact_mod_cast hp
        have hpn : (((posS G Γ y (cs.get a)).toNat : ℕ) : ℝ) = (posS G Γ y (cs.get a) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hp.le
        have hle : (posS G Γ y (cs.get a)).toNat ≤ bud := by
          have h1 : hmin * (posS G Γ y (cs.get a) : ℝ) < hmin * bud := by nlinarith
          have h2 := lt_of_mul_lt_mul_left h1 hmpos.le
          have : (((posS G Γ y (cs.get a)).toNat : ℕ) : ℝ) < bud := by rw [hpn]; exact h2
          exact_mod_cast this.le
        have hv : (simPBS G O S y cs.toFinset (F + 1) bud Γ).val =
            (simPBS G O S y cs.toFinset F (bud - (posS G Γ y (cs.get a)).toNat)
              (fireAtS G Γ y (cs.get a))).val := by
          simp only [simPBS, Costed.val_bind, ht, hs, Bool.false_eq_true, if_false]
          rw [if_pos hle]
        rw [hv]
        have hev' := ev_fireAtS (G := G) (φ := φ) (y := y) Γ (cs.get a)
        obtain ⟨i1, i2, i3, i4, i5⟩ := ih (bud - (posS G Γ y (cs.get a)).toNat) (fireAtS G Γ y (cs.get a))
          (hF.fire _) (fun τ hτ => by rw [fireAtS_ne (fun (e : τ = y) => hF.yS (e ▸ hτ))]; exact hmle τ hτ)
          (by rw [hev']; linarith)
          (by rw [hev', Nat.cast_sub hle, hpn]; nlinarith)
        refine ⟨i1, i2, i3, by omega, fun hf => ?_⟩
        obtain ⟨w, hw, hlen, heq⟩ := i5 hf
        refine ⟨a :: w, ⟨hp, ?_⟩, by simp [hlen], heq⟩
        rw [← posVS_fire G hF hcs, ← compRS_fire G hF hcs (cs.get a)]
        exact hw

/-! ### The fast path on a non-positive-definite component -/

lemma fastBS_complete {X bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ)
    (hcs : ∀ a, cs.get a ∈ S) (hnd : cs.Nodup) (hpsd : PsdSpanS G Γ cs) (hconn : ConnS (compRS G Γ cs))
    (hnpd : ¬ PosDefZ (DA (compRS G Γ cs) (symC G Γ cs))) {hmin : ℝ} (hmpos : 0 < hmin)
    (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) (h0 : 0 < ev φ (Γ y)) (hH : ev φ (Γ y) ≤ hmin * bud)
    (hbud : bud ≤ 2 ^ X) :
    ∃ r, (fastBS G O S y X bud cs Γ).val = some r ∧
      (TPosS G φ S y r.1 ∨ ∀ a, posS G r.1 y (cs.get a) ≤ 0) ∧ 0 < ev φ (r.1 y) ∧
      ev φ (r.1 y) ≤ hmin * ((bud - r.2 : ℕ) : ℝ) ∧ r.2 ≤ bud := by
  have hR := sgcm_compRS G hF hcs hnd
  have hpsdR := psd_compRS G hF hcs hpsd
  obtain ⟨z, hz0, hzQ⟩ : ∃ z, z ≠ 0 ∧ Q (DA (compRS G Γ cs) (symC G Γ cs)) z z = 0 := by
    unfold PosDefZ at hnpd; push Not at hnpd
    obtain ⟨z, hz, hle⟩ := hnpd
    exact ⟨z, hz, le_antisymm hle (hpsdR z)⟩
  have hm : 0 < cs.length := by
    by_contra h'
    apply hz0; funext a; exact absurd a.isLt (by omega)
  obtain ⟨δ, hδpos, hδnull⟩ := exists_null hR hpsdR hconn hz0 hzQ
  have hAff := AffDataS.of_connected hR hpsdR hconn hδpos hδnull
  obtain ⟨δ0, c0, hA0, hc0⟩ := hAff.primitive ⟨0, hm⟩
  have hδ := nullV_eq hA0 hc0 hm
  have hok := nullOK_eq hA0 hc0 hm
  subst hδ
  unfold fastBS
  rw [dif_pos hm]
  simp only [Costed.val_bind]
  by_cases hf0 : (flagCS G O S y Γ).val = true
  · rw [if_pos hf0]
    refine ⟨_, rfl, ?_, h0, by simpa using hH, by simp⟩
    rcases (val_flagCS O S y Γ).1 hf0 with h' | h'
    · exact Or.inl h'
    · exact absurd h' (not_le.2 h0)
  rw [if_neg hf0]
  have hfl0 : ¬ FlagS G φ S y Γ := fun h' => hf0 ((val_flagCS O S y Γ).2 h')
  by_cases hnp : decide (∀ a, posS G Γ y (cs.get a) ≤ 0) = true
  · rw [if_pos hnp]
    exact ⟨_, rfl, Or.inr (of_decide_eq_true hnp), h0, by simpa using hH, by simp⟩
  rw [if_neg hnp]
  rw [if_neg (by rw [hok]; simp)]
  have hsh : ∀ a : Fin (cs.length - 1), (shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).isSome :=
    fun a => shearOf_isSome hA0 hc0 (emb a)
  rw [dif_pos hsh]
  have hspec : ∀ a, 1 ≤ ((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).1 ∧
      ((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).1 ≤ Kper cs.length ∧
      ∀ z, rrW (compRS G Γ cs) ((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).2 z =
        z - ((((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).1 : ℤ) *
          pairC (compRS G Γ cs) z (emb a)) • nullV (compRS G Γ cs) := fun a =>
    shearOf_spec hA0 (show shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a) =
      some (((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).1,
        ((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).2) by
      rw [Prod.mk.eta]; exact (Option.some_get _).symm)
  have hb : ∀ j, 0 < chooseBS (posVS G Γ y cs) j ∧ chooseBS (posVS G Γ y cs) j ≤ 2 :=
    fun j => ⟨chooseBS_pos _ j, chooseBS_le _ j⟩
  have hbd := bdel_pos hA0 hm (fun j => (hb j).1)
  have hpos : ∃ a, 0 < posVS G Γ y cs a := by
    by_contra hc; push Not at hc
    exact hnp (decide_eq_true fun a => hc a)
  have hDv := Dv_firstD_ne (b := chooseBS (posVS G Γ y cs)) (δ := nullV (compRS G Γ cs)) ⟨0, hm⟩
    (Dv_exists_ne (two_le_of_affS hA0 hm) hpos hbd)
  refine fastCore_complete O hF hcs hm hA0 hc0 (fun a z => (hspec a).2.2 z)
    (fun a => by have := (hspec a).1; exact_mod_cast this)
    (fun a => by have := (hspec a).2.1; exact_mod_cast this) hb ?_ (fun _ => hDv) hmpos hmle hfl0
    h0 hH hbud
  exact cv_identityG hA0 hm (lev_Dv_zero (posVS G Γ y cs) (chooseBS (posVS G Γ y cs)) (nullV (compRS G Γ cs))) _
    (gsolve_spec _ _ _ (inj_subAT hA0 hm))


/-! ### One component -/

lemma symC_congr {cs : List (Fin n)} {Γ Γ' : Fin n → Vec n} (h : ∀ a, Γ' (cs.get a) = Γ (cs.get a)) :
    symC G Γ' cs = symC G Γ cs := by
  unfold symC normC; simp only [h]

lemma compRunBS_tpos {X bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hT : TPosS G φ S y Γ) :
    (compRunBS G O S y X bud cs Γ).val = (Γ, bud) := by
  have ht : (tposCS G O S y Γ).val = true := (val_tposCS O S y Γ).2 hT
  simp [compRunBS, simPBS, Costed.val_bind, ht]

lemma compRunBS_complete {X bud : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ : Fin n → Vec n}
    (hF : FrameS G φ S y Γ) (hpsd : PsdSpanP G Γ P) (i : Fin n) {hmin : ℝ} (hmpos : 0 < hmin)
    (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) (h0 : 0 < ev φ (Γ y)) (hH : ev φ (Γ y) ≤ hmin * bud)
    (hbud : bud ≤ 2 ^ X) :
    (TPosS G φ S y (compRunBS G O S y X bud (compOfS G Γ P i) Γ).val.1 ∨
        ∀ a, posS G (compRunBS G O S y X bud (compOfS G Γ P i) Γ).val.1 y ((compOfS G Γ P i).get a) ≤ 0) ∧
      0 < ev φ ((compRunBS G O S y X bud (compOfS G Γ P i) Γ).val.1 y) ∧
      ev φ ((compRunBS G O S y X bud (compOfS G Γ P i) Γ).val.1 y) ≤
        hmin * (compRunBS G O S y X bud (compOfS G Γ P i) Γ).val.2 ∧
      (compRunBS G O S y X bud (compOfS G Γ P i) Γ).val.2 ≤ bud := by
  have hcsP := compOfS_sub (G := G) Γ P i
  have hcs : ∀ a, (compOfS G Γ P i).get a ∈ S := fun a => hPS (hcsP a)
  have hnd := compOfS_nodup (G := G) Γ P i
  have hpsdS := psdSpan_comp hpsd hcsP hnd
  have hconn := connS_compOfS hF hPS i
  generalize compOfS G Γ P i = cs at hcs hnd hpsdS hconn ⊢
  obtain ⟨i1, i2, i3, i4, i5⟩ := simPBS_complete O hcs hmpos ((cs.length + 1) ^ 8 + 1) bud Γ hF hmle h0 hH
  unfold compRunBS
  simp only [Costed.val_bind]
  by_cases hfin : (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.2.1 = true
  · rw [if_pos hfin]
    exact ⟨i1 hfin, i2, i3, i4⟩
  rw [if_neg hfin]
  obtain ⟨w, hw, hlen, heq⟩ := i5 (by simpa using hfin)
  have hR := sgcm_compRS G hF hcs hnd
  have hnpd : ¬ PosDefZ (DA (compRS G Γ cs) (symC G Γ cs)) := by
    intro hpd
    have := posPlay_len_PD hR hpd hw
    omega
  simp only [Costed.val_bind]
  set Γ1 := (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val.1 with hΓ1
  have hag : ∀ a, Γ1 (cs.get a) = Γ (cs.get a) := fun a => by
    rw [heq]; exact runWS_ne G hF hcs w (fun h' => hF.yS (h' ▸ hcs a))
  have hF1 : FrameS G φ S y Γ1 := by rw [heq]; exact FrameS_runWS G hF w
  have hpsd1 : PsdSpanS G Γ1 cs := by intro x; simp only [hag]; exact hpsdS x
  have hconn1 : ConnS (compRS G Γ1 cs) := by rw [connS_congr hag]; exact hconn
  have hnpd1 : ¬ PosDefZ (DA (compRS G Γ1 cs) (symC G Γ1 cs)) := by
    rw [connS_congr hag, symC_congr hag]; exact hnpd
  have hmle1 : ∀ σ ∈ S, hmin ≤ ev φ (Γ1 σ) := fun σ hσ => by
    rw [heq, runWS_ne G hF hcs w (fun (e : σ = y) => hF.yS (e ▸ hσ))]; exact hmle σ hσ
  obtain ⟨⟨Γ2, used⟩, hr, hend, hev0, hev, hle⟩ := fastBS_complete O hF1 hcs hnd hpsd1 hconn1 hnpd1 hmpos hmle1
    i2 i3 (i4.trans hbud)
  rw [hr]
  dsimp only at hend hev0 hev hle ⊢
  simp only [Costed.val_pure]
  exact ⟨hend, hev0, hev, by omega⟩

/-! ### Closed components -/

section Closed

lemma clStep_mono {Γ : Fin n → Vec n} {P C : Finset (Fin n)} : C ⊆ clStep G Γ P C := Finset.subset_union_left

lemma clSet_closed (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) :
    clStep G Γ P (clSet G Γ P i) = clSet G Γ P i := by
  set C : ℕ → Finset (Fin n) := fun k => (clStep G Γ P)^[k] (if i ∈ P then {i} else ∅) with hC
  have hsucc : ∀ k, C (k + 1) = clStep G Γ P (C k) := fun k => Function.iterate_succ_apply' _ _ _
  have hstab : ∀ k, C k = C (k + 1) → ∀ j, k ≤ j → C j = C k := by
    intro k hk j hj
    induction j with
    | zero => have : k = 0 := by omega
              subst this; rfl
    | succ j ih =>
      rcases Nat.lt_or_ge k (j + 1) with h | h
      · rw [hsucc j, ih (by omega), ← hsucc k, ← hk]
      · have : k = j + 1 := by omega
        subst this; rfl
  by_cases hi : i ∈ P
  · by_contra hne
    have hstrict : ∀ k, k ≤ n → C k ≠ C (k + 1) := by
      intro k hk heq
      apply hne
      show clStep G Γ P (C n) = C n
      rw [← hsucc n, hstab k heq (n + 1) (by omega), hstab k heq n hk]
    have hcard : ∀ k, k ≤ n → k + 1 ≤ (C k).card := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [hC, Function.iterate_zero, id, if_pos hi, Finset.card_singleton]
        exact le_rfl
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hsub : C k ⊆ C (k + 1) := by rw [hsucc k]; exact clStep_mono
        have hlt : (C k).card < (C (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hstrict k (by omega)⟩)
        omega
    have := hcard n le_rfl
    have : (C n).card ≤ n := by
      have := Finset.card_le_univ (C n); simpa using this
    omega
  · have h0 : C 0 = ∅ := by simp [hC, hi]
    have hz : ∀ k, C k = ∅ := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [hsucc k, ih]
        unfold clStep
        simp
    show clStep G Γ P (C n) = C n
    rw [hz n]; unfold clStep; simp

lemma bil_zero_of_not_mem {Γ : Fin n → Vec n} {P : Finset (Fin n)} {i σ c : Fin n} (hσ : σ ∈ P)
    (hσC : σ ∉ clSet G Γ P i) (hc : c ∈ clSet G Γ P i) : bil G (Γ c) (Γ σ) = 0 := by
  by_contra hne
  apply hσC
  rw [← clSet_closed Γ P i]
  exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hσ, c, hc, hne⟩)

lemma posS_reach_off {P' : Finset (Fin n)} (hyP : y ∉ P') {Γ Γ' : Fin n → Vec n} (h : ReachS G φ S y P' Γ Γ')
    (hF : FrameS G φ S y Γ) {σ : Fin n} (hσ : σ ∈ S) (hnadj : ∀ c ∈ P', bil G (Γ σ) (Γ c) = 0) :
    posS G Γ' y σ = posS G Γ y σ := by
  induction h with
  | refl => rfl
  | @step Γ0 Γ1 c hT hc hp _ ih =>
    have hσy : σ ≠ y := fun e => hF.yS (e ▸ hσ)
    rw [ih (hF.fire c) (fun c' hc' => by
      have hcy : c' ≠ y := fun e => hyP (e ▸ hc')
      rw [fireAtS_ne hσy, fireAtS_ne hcy]; exact hnadj c' hc')]
    rw [posS_fireAtS hF hσ]
    have h0 : copG G (Γ0 σ) (Γ0 c) = 0 := by unfold copG; rw [hnadj c hc]; simp
    rw [h0, mul_zero, sub_zero]

end Closed


/-! ### All components and the macro -/

lemma phase1BS_complete {X : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) {hmin : ℝ} (hmpos : 0 < hmin) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n) (D : Finset (Fin n)), (∀ i ∈ l, i ∈ P) →
      FrameS G φ S y Γ → PsdSpanP G Γ P → (∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) → 0 < ev φ (Γ y) →
      ev φ (Γ y) ≤ hmin * bud → bud ≤ 2 ^ X → D ⊆ P →
      (TPosS G φ S y Γ ∨ ∀ σ ∈ D, posS G Γ y σ ≤ 0) →
      TPosS G φ S y (phase1BS G O S y X P l bud Γ).val ∨
        ∀ σ ∈ D ∪ l.toFinset, posS G (phase1BS G O S y X P l bud Γ).val y σ ≤ 0 := by
  intro l
  induction l with
  | nil => intro bud Γ D _ _ _ _ _ _ _ _ hinv; simpa using hinv
  | cons i l ih =>
    intro bud Γ D hl hF hpsd hmle h0 hH hbud hDP hinv
    have hi : i ∈ P := hl i (List.mem_cons_self ..)
    have hyP : y ∉ P := fun h => hF.yS (hPS h)
    simp only [phase1BS, Costed.val_bind]
    have hcsP := compOfS_sub (G := G) Γ P i
    have hcs : ∀ a, (compOfS G Γ P i).get a ∈ S := fun a => hPS (hcsP a)
    have hCP : (compOfS G Γ P i).toFinset ⊆ P := fun σ hσ => by
      obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcsP a
    have hreach := compRunBS_reach O (X := X) (bud := bud) hF hcs (compOfS_nodup Γ P i)
      (psdSpan_comp hpsd hcsP (compOfS_nodup Γ P i)) (connS_compOfS hF hPS i)
    obtain ⟨hend, hev0, hev, hle⟩ := compRunBS_complete O (X := X) hPS hF hpsd i hmpos hmle h0 hH hbud
    set r := (compRunBS G O S y X bud (compOfS G Γ P i) Γ).val with hr
    have hreachP := hreach.mono hCP
    have hF1 := FrameS.reach hreachP hF
    have hoff := ReachS_off hreachP
    -- the invariant after the component
    have hinv1 : TPosS G φ S y r.1 ∨ ∀ σ ∈ D ∪ (compOfS G Γ P i).toFinset, posS G r.1 y σ ≤ 0 := by
      rcases hend with hT | hC
      · exact Or.inl hT
      rcases hinv with hT0 | hD
      · left
        have : r.1 = Γ := by rw [hr, compRunBS_tpos O hT0]
        rw [this]; exact hT0
      right
      intro σ hσ
      rcases Finset.mem_union.1 hσ with hσD | hσC
      · by_cases hσC' : σ ∈ (compOfS G Γ P i).toFinset
        · obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσC'); exact hC a
        · have hσP := hDP hσD
          have hσS := hPS hσP
          have hnot : σ ∉ clSet G Γ P i := fun h' => hσC' (List.mem_toFinset.2 (mem_compOfS.2 h'))
          rw [posS_reach_off (fun h' => hyP (hCP h')) hreach hF hσS (fun c hc => by
            rw [hF.symm]
            exact bil_zero_of_not_mem hσP hnot (mem_compOfS.1 (List.mem_toFinset.1 hc)))]
          exact hD σ hσD
      · obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσC); exact hC a
    have hmle1 : ∀ σ ∈ S, hmin ≤ ev φ (r.1 σ) := fun σ hσ => by
      rw [hoff σ (fun e => hF.yS (e ▸ hσ))]; exact hmle σ hσ
    have hpsd1 : PsdSpanP G r.1 P := by
      intro x hx
      have : ∑ j, x j • r.1 j = ∑ j, x j • Γ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ P
        · rw [hoff j (fun h => hyP (h ▸ hj))]
        · rw [hx j hj, zero_smul, zero_smul]
      rw [this]; exact hpsd x hx
    have h := ih r.2 r.1 (D ∪ (compOfS G Γ P i).toFinset) (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hF1
      hpsd1 hmle1 hev0 hev (hle.trans hbud) (Finset.union_subset hDP hCP) hinv1
    rcases h with h | h
    · exact Or.inl h
    · right
      intro σ hσ
      apply h
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hσ ⊢
      rcases hσ with hσ | rfl | hσ
      · exact Or.inl (Or.inl hσ)
      · exact Or.inl (Or.inr (mem_compOfS.2 (mem_clSet_self hi)))
      · exact Or.inr hσ

/-- **The fueled symmetrizable affine macro returns the end of a legal play inside `P`**, when the height of `y`
is at most `h_min · 2^X` (`h_min` a lower bound on the heights of the vectors of `S`). -/
theorem affMacroFS_spec {X : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ : Fin n → Vec n}
    (hF : FrameS G φ S y Γ) (hpsd : PsdSpanP G Γ P) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) (h0 : 0 < ev φ (Γ y)) (hH : ev φ (Γ y) ≤ hmin * 2 ^ X) :
    ReachS G φ S y P Γ (affMacroFS G O S y X Γ P).val ∧ EndPS G φ S P y (affMacroFS G O S y X Γ P).val := by
  refine ⟨affMacroFS_reach O hPS hF hpsd, ?_⟩
  have hyP : y ∉ P := fun h => hF.yS (hPS h)
  unfold affMacroFS
  rw [if_neg hyP]
  have h := phase1BS_complete O (X := X) hPS hm (nodesOf P) (2 ^ X) Γ ∅
    (fun i hi => by simpa [nodesOf] using hi) hF hpsd hmle h0 (by exact_mod_cast hH) le_rfl
    (Finset.empty_subset _) (Or.inr fun σ hσ => absurd hσ (Finset.notMem_empty σ))
  rcases h with h | h
  · exact Or.inl h
  · right
    intro σ hσ
    exact h σ (by simp [nodesOf, hσ])

end SkewUG

end QuiverMutation
