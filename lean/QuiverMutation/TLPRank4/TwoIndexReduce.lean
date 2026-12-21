import QuiverMutation.TLPRank4.TwoIndexPairs

/-!
# Two-index words in arbitrary rank, IV: reduction to a window (TLP5, M1)

[P10-PROOF, "Replace any finite such interval … by four steps", "Use period P = 4 or 10"]. If far
out on the line every source is the translate of a source `ρ` positions closer (slots `+ρ`, bounds
`+v`, `0 ≤ 2v ≤ ρ`), then the pair conditions in a window `[-N, N]`, `N ≥ T + 2ρ`, imply all pair
conditions: a pair with a far source is implied by the pair with that source moved `ρ` closer
(`pairOK_shift_*`), or with both sources moved (`pairOK_shift_both`).

* `Translate Lo Lo' d v`: `Lo'` is `Lo` with slots `+d` and values `+v`.
* **`cond_of_window`**: the abstract reduction.
-/

namespace QuiverMutation.TLP

/-- `Lo'` is the translate of `Lo` by `d` slots and `v` in value. -/
def Translate (Lo Lo' : List (ℤ × ℤ)) (d v : ℤ) : Prop := ∀ x, x ∈ Lo' ↔ (x.1 - d, x.2 - v) ∈ Lo

lemma dch_nonneg (j i : ℤ) : 0 ≤ dch j i := by unfold dch; split_ifs <;> omega

lemma pairOK_shift_both {Lo Up Lo' Up' : List (ℤ × ℤ)} {d v : ℤ} (hL : Translate Lo Lo' d v)
    (hU : Translate Up Up' d v) (h : PairOK Lo Up) : PairOK Lo' Up' := by
  intro x hx y hy
  have := h _ ((hL x).1 hx) _ ((hU y).1 hy)
  simp only at this
  have e : dch (y.1 - d) (x.1 - d) = dch y.1 x.1 := by unfold dch; split_ifs <;> omega
  rw [e] at this; linarith

/-- Moving the upper bounds away to the right weakens the condition. -/
lemma pairOK_right_up {Lo Up Up' : List (ℤ × ℤ)} {d v m : ℤ} (hU : Translate Up Up' d v)
    (hv : 0 ≤ v) (hlo : ∀ x ∈ Lo, x.1 ≤ m) (hup : ∀ y ∈ Up, m ≤ y.1) (h : PairOK Lo Up) :
    PairOK Lo Up' := by
  intro x hx y hy
  have hy' := (hU y).1 hy
  have := h x hx _ hy'
  have e : dch (y.1 - d) x.1 = 0 := by
    have := hlo x hx; have := hup _ hy'; unfold dch; simp only at *; split_ifs <;> omega
  simp only at this; rw [e] at this
  have := dch_nonneg y.1 x.1; linarith

/-- Moving the lower bounds away to the right weakens the condition (`2v ≤ d`). -/
lemma pairOK_right_lo {Lo Up Lo' : List (ℤ × ℤ)} {d v m : ℤ} (hL : Translate Lo Lo' d v)
    (hd : 1 ≤ d) (hv : 2 * v ≤ d) (hlo : ∀ x ∈ Lo, m ≤ x.1) (hup : ∀ y ∈ Up, y.1 ≤ m)
    (h : PairOK Lo Up) : PairOK Lo' Up := by
  intro x hx y hy
  have hx' := (hL x).1 hx
  have := h _ hx' y hy
  have a1 := hlo _ hx'; have a2 := hup y hy
  simp only at this a1
  have e : dch y.1 (x.1 - d) + v ≤ dch y.1 x.1 := by unfold dch; split_ifs <;> omega
  linarith

/-- Moving the upper bounds away to the left weakens the condition (`2v ≤ d`). -/
lemma pairOK_left_up {Lo Up Up' : List (ℤ × ℤ)} {d v m : ℤ} (hU : Translate Up Up' (-d) (-v))
    (hd : 1 ≤ d) (hv : 2 * v ≤ d) (hlo : ∀ x ∈ Lo, m ≤ x.1) (hup : ∀ y ∈ Up, y.1 ≤ m)
    (h : PairOK Lo Up) : PairOK Lo Up' := by
  intro x hx y hy
  have hy' := (hU y).1 hy
  have := h x hx _ hy'
  have a1 := hlo x hx; have a2 := hup _ hy'
  simp only [sub_neg_eq_add] at this a2
  have e : dch (y.1 + d) x.1 + v ≤ dch y.1 x.1 := by unfold dch; split_ifs <;> omega
  linarith

/-- Moving the lower bounds away to the left weakens the condition. -/
lemma pairOK_left_lo {Lo Up Lo' : List (ℤ × ℤ)} {d v m : ℤ} (hL : Translate Lo Lo' (-d) (-v))
    (hv : 0 ≤ v) (hlo : ∀ x ∈ Lo, x.1 ≤ m) (hup : ∀ y ∈ Up, m ≤ y.1) (h : PairOK Lo Up) :
    PairOK Lo' Up := by
  intro x hx y hy
  have hx' := (hL x).1 hx
  have := h _ hx' y hy
  have a1 := hlo _ hx'; have a2 := hup y hy
  simp only [sub_neg_eq_add] at this a1
  have e : dch y.1 (x.1 + d) = 0 := by unfold dch; split_ifs <;> omega
  rw [e] at this
  have := dch_nonneg y.1 x.1; linarith

/-- Shift the position of a source (pins stay). -/
def Src.sh : Src → ℤ → Src
  | .pin, _ => .pin
  | .edge t, d => .edge (t + d)
  | .fin q, d => .fin (q + d)

lemma Src.sh_pos {σ : Src} (hσ : σ ≠ .pin) (d : ℤ) : (σ.sh d).pos = σ.pos + d := by
  cases σ with
  | pin => exact absurd rfl hσ
  | edge t => rfl
  | fin q => rfl

lemma Src.sh_sh {σ : Src} (d e : ℤ) : (σ.sh d).sh e = σ.sh (d + e) := by
  cases σ <;> simp [Src.sh, add_assoc]

lemma Src.sh_zero (σ : Src) : σ.sh 0 = σ := by cases σ <;> simp [Src.sh]

lemma Src.sh_ne_pin {σ : Src} (hσ : σ ≠ .pin) (d : ℤ) : σ.sh d ≠ .pin := by
  cases σ with
  | pin => exact absurd rfl hσ
  | edge t => simp [Src.sh]
  | fin q => simp [Src.sh]

lemma Src.adm_sh {σ τ : Src} (h : σ.Adm τ) (d : ℤ) : (σ.sh d).Adm (τ.sh d) := by
  cases σ <;> cases τ <;> simp_all [Src.Adm, Src.sh]

lemma Src.adm_of_ne {σ τ : Src} (adm : σ.Adm τ) (h : σ.pos ≠ τ.pos) (σ' τ' : Src)
    (h' : σ'.pos ≠ τ'.pos) (e1 : σ' = .pin ∨ ∃ d, σ' = σ.sh d) (e2 : τ' = .pin ∨ ∃ d, τ' = τ.sh d) :
    σ'.Adm τ' := by
  rcases e1 with rfl | ⟨d, rfl⟩ <;> rcases e2 with rfl | ⟨d', rfl⟩ <;>
    cases σ <;> cases τ <;> simp_all [Src.Adm, Src.pos, Src.sh]

section Reduce

variable (lo up : Src → List (ℤ × ℤ)) (K : ℤ → Prop) {ρ v T N : ℤ}

/-- **Reduction of the pair conditions to a window.** -/
theorem cond_of_window (hρ : 1 ≤ ρ) (hv : 0 ≤ v) (hv2 : 2 * v ≤ ρ) (hT : 0 ≤ T)
    (hN : T + 2 * ρ ≤ N)
    (hsl : ∀ σ x, x ∈ lo σ ∨ x ∈ up σ → σ.pos ≤ x.1 ∧ x.1 ≤ σ.pos + 1)
    (hTr : ∀ σ : Src, σ ≠ .pin → T ≤ σ.pos →
      Translate (lo σ) (lo (σ.sh ρ)) ρ v ∧ Translate (up σ) (up (σ.sh ρ)) ρ v)
    (hTr' : ∀ σ : Src, σ ≠ .pin → σ.pos ≤ -T →
      Translate (lo σ) (lo (σ.sh (-ρ))) (-ρ) (-v) ∧ Translate (up σ) (up (σ.sh (-ρ))) (-ρ) (-v))
    (hK : ∀ t, T ≤ t → (K (t + ρ) ↔ K t)) (hK' : ∀ t, t ≤ -T → (K (t - ρ) ↔ K t))
    (hWK : ∀ t, |t| ≤ N → K t)
    (hW : ∀ σ τ : Src, |σ.pos| ≤ N → |τ.pos| ≤ N → σ.Adm τ → PairOK (lo σ) (up τ)) :
    (∀ t, K t) ∧ ∀ σ τ : Src, σ.Adm τ → PairOK (lo σ) (up τ) := by
  have pin_pos : Src.pin.pos = 0 := rfl
  -- the constants
  have hKall : ∀ (M : ℕ) (t : ℤ), |t| ≤ M → K t := by
    intro M
    induction M with
    | zero => intro t ht; exact hWK t (by push_cast at ht; omega)
    | succ M ih =>
      intro t ht
      by_cases h0 : |t| ≤ N
      · exact hWK t h0
      rcases le_or_gt 0 t with h1 | h1
      · rw [abs_of_nonneg h1] at h0
        have := (hK (t - ρ) (by omega)).2
        rw [sub_add_cancel] at this
        exact this (ih (t - ρ) (by rw [abs_le]; push_cast at ht; rw [abs_le] at ht; constructor <;> omega))
      · rw [abs_of_neg h1] at h0
        have := (hK' (t + ρ) (by omega)).2
        rw [add_sub_cancel_right] at this
        exact this (ih (t + ρ) (by rw [abs_le]; push_cast at ht; rw [abs_le] at ht; constructor <;> omega))
  refine ⟨fun t => hKall (|t|).toNat t (by omega), ?_⟩
  -- the pairs, by induction on `|pos σ| + |pos τ|`
  have shL : ∀ σ : Src, σ ≠ .pin → T + ρ ≤ σ.pos →
      Translate (lo (σ.sh (-ρ))) (lo σ) ρ v ∧ Translate (up (σ.sh (-ρ))) (up σ) ρ v := by
    intro σ hσ h
    have := hTr (σ.sh (-ρ)) (Src.sh_ne_pin hσ _) (by rw [Src.sh_pos hσ]; omega)
    rwa [Src.sh_sh, neg_add_cancel, Src.sh_zero] at this
  have shR : ∀ σ : Src, σ ≠ .pin → σ.pos ≤ -(T + ρ) →
      Translate (lo (σ.sh ρ)) (lo σ) (-ρ) (-v) ∧ Translate (up (σ.sh ρ)) (up σ) (-ρ) (-v) := by
    intro σ hσ h
    have := hTr' (σ.sh ρ) (Src.sh_ne_pin hσ _) (by rw [Src.sh_pos hσ]; omega)
    rwa [Src.sh_sh, add_neg_cancel, Src.sh_zero] at this
  have lo_le : ∀ σ, ∀ x ∈ lo σ, x.1 ≤ σ.pos + 1 := fun σ x hx => (hsl σ x (Or.inl hx)).2
  have lo_ge : ∀ σ, ∀ x ∈ lo σ, σ.pos ≤ x.1 := fun σ x hx => (hsl σ x (Or.inl hx)).1
  have up_le : ∀ σ, ∀ y ∈ up σ, y.1 ≤ σ.pos + 1 := fun σ y hy => (hsl σ y (Or.inr hy)).2
  have up_ge : ∀ σ, ∀ y ∈ up σ, σ.pos ≤ y.1 := fun σ y hy => (hsl σ y (Or.inr hy)).1
  have key : ∀ (M : ℕ) (σ τ : Src), |σ.pos| + |τ.pos| ≤ M → σ.Adm τ →
      PairOK (lo σ) (up τ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      intro σ τ hM adm
      by_cases hin : |σ.pos| ≤ N ∧ |τ.pos| ≤ N
      · exact hW σ τ hin.1 hin.2 adm
      have a1 := abs_nonneg σ.pos
      have a2 := abs_nonneg τ.pos
      have hσp : σ = .pin → |σ.pos| ≤ N := fun e => by
        subst e; show |(0 : ℤ)| ≤ N; rw [abs_zero]; omega
      have hτp : τ = .pin → |τ.pos| ≤ N := fun e => by
        subst e; show |(0 : ℤ)| ≤ N; rw [abs_zero]; omega
      -- both far on the right: move both
      by_cases hboth : (σ ≠ .pin ∧ T + ρ ≤ σ.pos) ∧ (τ ≠ .pin ∧ T + ρ ≤ τ.pos)
      · obtain ⟨⟨hσ, h1⟩, ⟨hτ, h2⟩⟩ := hboth
        have := ih (|(σ.sh (-ρ)).pos| + |(τ.sh (-ρ)).pos|).toNat
          (by rw [Src.sh_pos hσ, Src.sh_pos hτ, abs_of_nonneg (by omega : (0 : ℤ) ≤ σ.pos + -ρ),
            abs_of_nonneg (by omega : (0 : ℤ) ≤ τ.pos + -ρ)]
              rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ σ.pos),
                abs_of_nonneg (by omega : (0 : ℤ) ≤ τ.pos)] at hM; omega)
          (σ.sh (-ρ)) (τ.sh (-ρ)) (Int.self_le_toNat _) (Src.adm_sh adm _)
        exact pairOK_shift_both (shL σ hσ h1).1 (shL τ hτ h2).2 this
      by_cases hboth' : (σ ≠ .pin ∧ σ.pos ≤ -(T + ρ)) ∧ (τ ≠ .pin ∧ τ.pos ≤ -(T + ρ))
      · obtain ⟨⟨hσ, h1⟩, ⟨hτ, h2⟩⟩ := hboth'
        have := ih (|(σ.sh ρ).pos| + |(τ.sh ρ).pos|).toNat
          (by rw [Src.sh_pos hσ, Src.sh_pos hτ, abs_of_nonpos (by omega : σ.pos + ρ ≤ 0),
            abs_of_nonpos (by omega : τ.pos + ρ ≤ 0)]
              rw [abs_of_nonpos (by omega : σ.pos ≤ 0), abs_of_nonpos (by omega : τ.pos ≤ 0)] at hM
              omega)
          (σ.sh ρ) (τ.sh ρ) (Int.self_le_toNat _) (Src.adm_sh adm _)
        exact pairOK_shift_both (shR σ hσ h1).1 (shR τ hτ h2).2 this
      -- one source far, the other strictly on its near side
      rw [not_and_or] at hin
      rcases hin with hfar | hfar
      · -- `σ` far
        have hσ : σ ≠ .pin := fun e => hfar (hσp e)
        rcases le_or_gt 0 σ.pos with hs | hs
        · rw [abs_of_nonneg hs] at hfar
          have hτn : τ = .pin ∨ τ.pos < T + ρ := by
            by_contra hc; push Not at hc
            exact hboth ⟨⟨hσ, by omega⟩, hc.1, hc.2⟩
          have hτ' : τ.pos < T + ρ := by
            rcases hτn with e | e
            · subst e; simp [Src.pos]; omega
            · exact e
          have adm' : (σ.sh (-ρ)).Adm τ := Src.adm_of_ne adm (by omega) _ _
            (by rw [Src.sh_pos hσ]; omega) (Or.inr ⟨_, rfl⟩) (Or.inr ⟨0, (Src.sh_zero τ).symm⟩)
          have := ih (|(σ.sh (-ρ)).pos| + |τ.pos|).toNat
            (by rw [Src.sh_pos hσ, abs_of_nonneg (by omega : (0 : ℤ) ≤ σ.pos + -ρ)]
                rw [abs_of_nonneg hs] at hM; omega)
            (σ.sh (-ρ)) τ (Int.self_le_toNat _) adm'
          refine pairOK_right_lo (shL σ hσ (by omega)).1 hρ hv2 (m := τ.pos + 1)
            (fun x hx => ?_) (up_le τ) this
          have := lo_ge _ x hx; rw [Src.sh_pos hσ] at this; omega
        · rw [abs_of_neg hs] at hfar
          have hτ' : -(T + ρ) < τ.pos := by
            by_contra hc; push Not at hc
            have hτ : τ ≠ .pin := fun e => by subst e; simp [Src.pos] at hc; omega
            exact hboth' ⟨⟨hσ, by omega⟩, hτ, hc⟩
          have adm' : (σ.sh ρ).Adm τ := Src.adm_of_ne adm (by omega) _ _
            (by rw [Src.sh_pos hσ]; omega) (Or.inr ⟨_, rfl⟩) (Or.inr ⟨0, (Src.sh_zero τ).symm⟩)
          have := ih (|(σ.sh ρ).pos| + |τ.pos|).toNat
            (by rw [Src.sh_pos hσ, abs_of_nonpos (by omega : σ.pos + ρ ≤ 0)]
                rw [abs_of_neg hs] at hM; omega)
            (σ.sh ρ) τ (Int.self_le_toNat _) adm'
          refine pairOK_left_lo (shR σ hσ (by omega)).1 hv (m := τ.pos)
            (fun x hx => ?_) (up_ge τ) this
          have := lo_le _ x hx; rw [Src.sh_pos hσ] at this; omega
      · -- `τ` far
        have hτ : τ ≠ .pin := fun e => hfar (hτp e)
        rcases le_or_gt 0 τ.pos with hs | hs
        · rw [abs_of_nonneg hs] at hfar
          have hσ' : σ.pos < T + ρ := by
            by_contra hc; push Not at hc
            have hσ : σ ≠ .pin := fun e => by subst e; simp [Src.pos] at hc; omega
            exact hboth ⟨⟨hσ, hc⟩, hτ, by omega⟩
          have adm' : σ.Adm (τ.sh (-ρ)) := Src.adm_of_ne adm (by omega) _ _
            (by rw [Src.sh_pos hτ]; omega) (Or.inr ⟨0, (Src.sh_zero σ).symm⟩) (Or.inr ⟨_, rfl⟩)
          have := ih (|σ.pos| + |(τ.sh (-ρ)).pos|).toNat
            (by rw [Src.sh_pos hτ, abs_of_nonneg (by omega : (0 : ℤ) ≤ τ.pos + -ρ)]
                rw [abs_of_nonneg hs] at hM; omega)
            σ (τ.sh (-ρ)) (Int.self_le_toNat _) adm'
          refine pairOK_right_up (shL τ hτ (by omega)).2 hv (m := σ.pos + 1) (lo_le σ)
            (fun y hy => ?_) this
          have := up_ge _ y hy; rw [Src.sh_pos hτ] at this; omega
        · rw [abs_of_neg hs] at hfar
          have hσ' : -(T + ρ) < σ.pos := by
            by_contra hc; push Not at hc
            have hσ : σ ≠ .pin := fun e => by subst e; simp [Src.pos] at hc; omega
            exact hboth' ⟨⟨hσ, hc⟩, hτ, by omega⟩
          have adm' : σ.Adm (τ.sh ρ) := Src.adm_of_ne adm (by omega) _ _
            (by rw [Src.sh_pos hτ]; omega) (Or.inr ⟨0, (Src.sh_zero σ).symm⟩) (Or.inr ⟨_, rfl⟩)
          have := ih (|σ.pos| + |(τ.sh ρ).pos|).toNat
            (by rw [Src.sh_pos hτ, abs_of_nonpos (by omega : τ.pos + ρ ≤ 0)]
                rw [abs_of_neg hs] at hM; omega)
            σ (τ.sh ρ) (Int.self_le_toNat _) adm'
          refine pairOK_left_up (shR τ hτ (by omega)).2 hρ hv2 (m := σ.pos) (lo_ge σ)
            (fun y hy => ?_) this
          have := up_le _ y hy; rw [Src.sh_pos hτ] at this; omega
  exact fun σ τ adm => key (|σ.pos| + |τ.pos|).toNat σ τ (by omega) adm

end Reduce

end QuiverMutation.TLP
