import QuiverMutation.PAIndep.InfDer

/-!
# Cut elimination below `ε₀`

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 6 (continued).

* `Der.reduce`: a cut of `∀x A(x)` (derivation of height `ω^μ`) against `∃x ¬A(x)` (height `β ≤ ω^μ`) is
  replaced by cuts on the instances `A(m)` (`m ≤ k` is the witness), at height `ω^μ ⊕ β`;
* `Der.lower`: `⊢^α_{r+1,k} Γ` gives `⊢^{ω^α}_{r,k} Γ` (for `k ≥ 3`);
* `Der.cutElim`: `⊢^α_{r,k} Γ` gives a cut-free `⊢^{ω_r(α)}_{0,k} Γ`.
The strategy (asymmetric reduction, one rank at a time) is the standard one, as in the proof skeleton of
Mira-Cult/math (`CutElim/InfProof.lean`); the code is ours.
-/

namespace PAIndep

open IF E0

namespace E0

theorem opow_lt_omul_one (μ : E0) : opow μ < omul μ 1 := Or.inr ⟨rfl, Or.inl Nat.zero_lt_one⟩

theorem omul_lt_omul {μ : E0} {n m : ℕ} (h : n < m) : omul μ n < omul μ m := Or.inr ⟨rfl, Or.inl h⟩

theorem omul_lt_opow {μ ν : E0} (h : μ < ν) (n : ℕ) : omul μ n < opow ν := Or.inl h

/-- The height `ω^μ ⊕ β` of a reduction (`β ≤ ω^μ`). -/
def Hred (μ β : E0) : E0 := if h : β < opow μ then oterm μ 0 β h else omul μ 1

theorem Hred_of_lt {μ β : E0} (h : β < opow μ) : Hred μ β = oterm μ 0 β h := dif_pos h

theorem Hred_opow (μ : E0) : Hred μ (opow μ) = omul μ 1 := dif_neg (lt_irrefl _)

theorem Hred_lt {μ β' β : E0} (hβ : β ≤ opow μ) (h : β' < β) : Hred μ β' < Hred μ β := by
  have h' : β' < opow μ := lt_of_lt_of_le h hβ
  rw [Hred_of_lt h']
  rcases lt_or_eq_of_le hβ with hβ | rfl
  · rw [Hred_of_lt hβ]; exact oterm_lt_oterm_right μ 0 h' hβ h
  · rw [Hred_opow]; exact oterm_lt_oterm_coeff μ β' 0 h' (opow_pos μ) Nat.zero_lt_one

theorem opow_lt_Hred {μ β : E0} (hβ : β ≤ opow μ) (h0 : 0 < β) : opow μ < Hred μ β := by
  rcases lt_or_eq_of_le hβ with hβ | rfl
  · rw [Hred_of_lt hβ]
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, h0⟩⟩
  · rw [Hred_opow]; exact opow_lt_omul_one μ

theorem N_Hred_le {μ β : E0} {k : ℕ} (h : β < opow μ) (hk : 1 ≤ k) (hμ : N μ ≤ k) (hn : N β ≤ k) :
    N (Hred μ β) ≤ k := by
  rw [Hred_of_lt h, N_oterm]; omega

theorem N_opow_le {μ : E0} {k : ℕ} (hk : 1 ≤ k) (hμ : N μ ≤ k) : N (opow μ) ≤ k := by
  rw [N_opow]; omega

theorem N_omul_le {μ : E0} {k n : ℕ} (hk : n + 1 ≤ k) (hμ : N μ ≤ k) : N (omul μ n) ≤ k := by
  rw [N_omul]; omega

end E0

namespace Der

variable {r : ℕ}

/-- **Reduction** of a cut on `∀x A(x)` of rank `r₀ + 1 ≤ r`. -/
theorem reduce {μ : E0} {r₀ : ℕ} {f : ℕ → IF} (hr : r₀ < r) (hf : ∀ n, RankLe r₀ (f n))
    {β : E0} {k : ℕ} {Δ : List IF} (d2 : Der r β k Δ) :
    ∀ {Γ : List IF}, Δ ⊆ IF.ex (fun n => (f n).neg) :: Γ → Der r (opow μ) k (IF.all f :: Γ) →
      1 ≤ k → N μ ≤ k → β ≤ opow μ → Der r (Hred μ β) k Γ := by
  induction d2 with
  | ax hm =>
    intro Γ hΓ _ _ _ _
    exact .ax (mem_of_ne (hΓ hm) (by simp))
  | and hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro Γ hΓ d1 hk hμ hβ
    have hβ1 := lt_of_lt_of_le h1 hβ
    have hβ2 := lt_of_lt_of_le h2 hβ
    exact .and (mem_of_ne (hΓ hm) (by simp)) (Hred_lt hβ h1) (N_Hred_le hβ1 hk hμ hn1)
      (Hred_lt hβ h2) (N_Hred_le hβ2 hk hμ hn2)
      (ih1 (sub_cons hΓ) (d1.weakenCtx (by subs)) hk hμ hβ1.le)
      (ih2 (sub_cons hΓ) (d1.weakenCtx (by subs)) hk hμ hβ2.le)
  | or hm h1 hn1 _ ih =>
    intro Γ hΓ d1 hk hμ hβ
    have hβ1 := lt_of_lt_of_le h1 hβ
    exact .or (mem_of_ne (hΓ hm) (by simp)) (Hred_lt hβ h1) (N_Hred_le hβ1 hk hμ hn1)
      (ih (sub_cons2 hΓ) (d1.weakenCtx (by subs)) hk hμ hβ1.le)
  | all hm hb hn _ ih =>
    intro Γ hΓ d1 hk hμ hβ
    have hβn := fun n => lt_of_lt_of_le (hb n) hβ
    exact .all (mem_of_ne (hΓ hm) (by simp)) (fun n => Hred_lt hβ (hb n))
      (fun n => N_Hred_le (hβn n) (hk.trans (le_max_left _ _)) (hμ.trans (le_max_left _ _)) (hn n))
      (fun n => ih n (sub_cons hΓ) ((d1.weakenCtx (by subs)).weakenParam (le_max_left _ n))
        (hk.trans (le_max_left _ _)) (hμ.trans (le_max_left _ _)) (hβn n).le)
  | @ex α β' k m Δ g hm hmk h1 hn1 _ ih =>
    intro Γ hΓ d1 hk hμ hβ
    have hβ1 := lt_of_lt_of_le h1 hβ
    by_cases hc : IF.ex g = IF.ex (fun n => (f n).neg)
    · cases hc
      have e1 : Der r (opow μ) k (f m :: Γ) := by
        have := d1.inv_all (List.Subset.refl _) m
        rwa [max_eq_left hmk] at this
      have e2 := ih (sub_cons hΓ) (d1.weakenCtx (by subs)) hk hμ hβ1.le
      have hpos : 0 < α := lt_of_le_of_lt (zero_le' β') h1
      exact .cut hr (hf m) (opow_lt_Hred hβ hpos) (N_opow_le hk hμ) (Hred_lt hβ h1)
        (N_Hred_le hβ1 hk hμ hn1) e1 e2
    · exact .ex (mem_of_ne (hΓ hm) hc) hmk (Hred_lt hβ h1) (N_Hred_le hβ1 hk hμ hn1)
        (ih (sub_cons hΓ) (d1.weakenCtx (by subs)) hk hμ hβ1.le)
  | cut hr0 hrk h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro Γ hΓ d1 hk hμ hβ
    have hβ1 := lt_of_lt_of_le h1 hβ
    have hβ2 := lt_of_lt_of_le h2 hβ
    exact .cut hr0 hrk (Hred_lt hβ h1) (N_Hred_le hβ1 hk hμ hn1) (Hred_lt hβ h2)
      (N_Hred_le hβ2 hk hμ hn2)
      (ih1 (sub_cons hΓ) (d1.weakenCtx (by subs)) hk hμ hβ1.le)
      (ih2 (sub_cons hΓ) (d1.weakenCtx (by subs)) hk hμ hβ2.le)
  | bump hk1 hb0 h1 hn1 _ ih =>
    intro Γ hΓ d1 hk hμ hβ
    have hβ1 := lt_of_lt_of_le h1 hβ
    refine .bump hk1 (lt_of_le_of_lt (zero_le' _) (opow_lt_Hred hβ1.le hb0)) (Hred_lt hβ h1)
      (N_Hred_le hβ1 hk hμ hn1) ?_
    exact ih hΓ (d1.weakenParam (le_stepParam _)) (hk.trans (le_stepParam _))
      (hμ.trans (le_stepParam _)) hβ1.le

/-- A cut of rank exactly `r` between derivations of height `ω^μ`, at height `< ω^α` (for `μ < α`). -/
theorem cut_top {μ α : E0} {k : ℕ} {Γ : List IF} {A : IF} (hk : 3 ≤ k) (hμ : N μ ≤ k) (hμα : μ < α)
    (hA : RankLe r A) (e1 : Der r (opow μ) k (A :: Γ)) (e2 : Der r (opow μ) k (A.neg :: Γ)) :
    Der r (opow α) k Γ := by
  have hk1 : 1 ≤ k := by omega
  have hO1 : N (opow μ) ≤ k := N_opow_le hk1 hμ
  have hO2 : N (omul μ 1) ≤ k := N_omul_le (by omega) hμ
  -- the three-step heights `ω^μ < ω^μ·2 < ω^μ·3 < ω^α`
  have l1 := opow_lt_omul_one μ
  have l2 : omul μ 1 < omul μ 2 := omul_lt_omul (by omega)
  have l3 : omul μ 2 < opow α := omul_lt_opow hμα 2
  cases A with
  | lit b =>
    cases b
    · exact (e1.elim_false (List.Subset.refl _)).weakenOrd (opow_lt_opow hμα).le
    · exact (e2.elim_false (List.Subset.refl _)).weakenOrd (opow_lt_opow hμα).le
  | and B C =>
    cases r with
    | zero => exact (not_rankLe_zero_and _ _ hA).elim
    | succ r =>
      obtain ⟨hB, hC⟩ := hA
      obtain ⟨eB, eC⟩ := e1.inv_and (List.Subset.refl _)
      have eBC := e2.inv_or (List.Subset.refl _)
      have s1 : Der (r + 1) (omul μ 1) k (C.neg :: Γ) :=
        .cut (Nat.lt_succ_self r) hB l1 hO1 l1 hO1 (eB.weakenCtx (by subs)) eBC
      exact (Der.cut (Nat.lt_succ_self r) hC (l1.trans l2) hO1 l2 hO2 eC s1).weakenOrd l3.le
  | or B C =>
    cases r with
    | zero => exact (not_rankLe_zero_or _ _ hA).elim
    | succ r =>
      obtain ⟨hB, hC⟩ := hA
      obtain ⟨eB, eC⟩ := e2.inv_and (List.Subset.refl _)
      have eBC := e1.inv_or (List.Subset.refl _)
      have s1 : Der (r + 1) (omul μ 1) k (C :: Γ) :=
        .cut (Nat.lt_succ_self r) hB l1 hO1 l1 hO1 eBC (eB.weakenCtx (by subs))
      exact (Der.cut (Nat.lt_succ_self r) hC l2 hO2 (l1.trans l2) hO1 s1 eC).weakenOrd l3.le
  | all f =>
    cases r with
    | zero => exact (not_rankLe_zero_all _ hA).elim
    | succ r =>
      have := reduce (Nat.lt_succ_self r) hA e2 (List.Subset.refl _) e1 hk1 hμ le_rfl
      rw [Hred_opow] at this
      exact this.weakenOrd (omul_lt_opow hμα 1).le
  | ex f =>
    cases r with
    | zero => exact (not_rankLe_zero_ex _ hA).elim
    | succ r =>
      have hf : ∀ n, RankLe r (f n).neg := fun n => RankLe.neg (hA n)
      have e1' : Der (r + 1) (opow μ) k (IF.ex (fun n => (f n).neg.neg) :: Γ) := by simpa using e1
      have := reduce (Nat.lt_succ_self r) hf e1' (List.Subset.refl _) e2 hk1 hμ le_rfl
      rw [Hred_opow] at this
      exact this.weakenOrd (omul_lt_opow hμα 1).le

/-- **One step of cut elimination**: `⊢^α_{r+1,k} Γ` gives `⊢^{ω^α}_{r,k} Γ` (`k ≥ 3`). -/
theorem lower {α : E0} {k : ℕ} {Γ : List IF} (d : Der (r + 1) α k Γ) (hk : 3 ≤ k) :
    Der r (opow α) k Γ := by
  induction d with
  | ax hm => exact .ax hm
  | and hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    exact .and hm (opow_lt_opow h1) (N_opow_le (by omega) hn1) (opow_lt_opow h2)
      (N_opow_le (by omega) hn2) (ih1 hk) (ih2 hk)
  | or hm h1 hn1 _ ih => exact .or hm (opow_lt_opow h1) (N_opow_le (by omega) hn1) (ih hk)
  | all hm hb hn _ ih =>
    exact .all hm (fun n => opow_lt_opow (hb n)) (fun n => N_opow_le (by omega) (hn n))
      (fun n => ih n (hk.trans (le_max_left _ _)))
  | ex hm hmk h1 hn1 _ ih => exact .ex hm hmk (opow_lt_opow h1) (N_opow_le (by omega) hn1) (ih hk)
  | @cut α β₁ β₂ k r' Γ A hr0 hrk h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr0 with hlt | rfl
    · exact .cut hlt hrk (opow_lt_opow h1) (N_opow_le (by omega) hn1) (opow_lt_opow h2)
        (N_opow_le (by omega) hn2) (ih1 hk) (ih2 hk)
    · have hμ : N (max β₁ β₂) ≤ k := N_max_le hn1 hn2
      exact cut_top hk hμ (max_lt h1 h2) hrk
        ((ih1 hk).weakenOrd (opow_le_opow (le_max_left _ _)))
        ((ih2 hk).weakenOrd (opow_le_opow (le_max_right _ _)))
  | bump hk1 hb0 h1 hn1 _ ih =>
    exact .bump hk1 (opow_pos _) (opow_lt_opow h1) (N_opow_le hk1 hn1)
      (ih (hk.trans (le_stepParam _)))

/-- **Cut elimination**: a derivation with cuts of rank `< r` becomes cut-free at height `ω_r(α)`. -/
theorem cutElim : ∀ (r : ℕ) {α : E0} {k : ℕ} {Γ : List IF}, Der r α k Γ → 3 ≤ k →
    Der 0 (iterOpow r α) k Γ
  | 0, _, _, _, d, _ => d
  | r + 1, _, _, _, d, hk => cutElim r (d.lower hk) hk


end Der

end PAIndep
