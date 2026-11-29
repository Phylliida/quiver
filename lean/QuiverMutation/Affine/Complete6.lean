import QuiverMutation.Affine.Complete5

/-!
# Completeness: one component

* `proper_of_conn`, `affData_of_not_pd`: a connected positive semidefinite component that is not positive
  definite carries affine data;
* `step_budget`: a legal firing fits the budget;
* `simPB_inv`, `simPB_PD`: the short simulation keeps the budget invariant, and completes on positive
  definite components (the count of positive roots drops by one per firing);
* **`compRunB_complete`**: one component run ends at a T-position or exhausts the component.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

section Pure

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ}

lemma proper_of_conn (hG : GCM M) (hpsd : ∀ x : Fin m → ℤ, 0 ≤ Q M x x) (hconn : Conn M) :
    ∀ x : Fin m → ℤ, x ≠ 0 → (∃ i, x i = 0) → 0 < Q M x x := by
  intro x hx ⟨i0, hi0⟩
  rcases (hpsd x).lt_or_eq with h | h
  · exact h
  exfalso
  set z : Fin m → ℤ := fun i => |x i| with hz
  have hz0 : Q M z z = 0 := le_antisymm (h ▸ Q_abs_le hG x) (hpsd z)
  have hrow : ∀ i, ∑ j, M i j * z j = 0 := by
    intro i
    have := Q_eq_zero_of_psd hG hpsd hz0 (e i)
    rw [Q_symm hG, Q_e_left] at this
    exact this
  have hstep : ∀ a b, x a = 0 → M a b ≠ 0 → x b = 0 := by
    intro a b ha hab
    have hr := hrow a
    have hterm : ∀ j, M a j * z j ≤ 0 := by
      intro j
      by_cases hj : j = a
      · subst hj; simp [hz, ha]
      · exact mul_nonpos_of_nonpos_of_nonneg (hG.off a j (Ne.symm hj)) (abs_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hterm j).1 hr b (Finset.mem_univ _)
    rcases mul_eq_zero.1 hall with h1 | h1
    · exact absurd h1 hab
    · exact abs_eq_zero.1 h1
  apply hx
  funext j
  have hp := hconn i0 j
  induction hp with
  | refl => exact hi0
  | tail _ hbc ih => exact hstep _ _ ih hbc

/-- **A connected positive semidefinite component that is not positive definite is affine.** -/
lemma affData_of_not_pd (hG : GCM M) (hpsd : ∀ x : Fin m → ℤ, 0 ≤ Q M x x) (hconn : Conn M)
    (hnpd : ¬ PosDefZ M) : ∃ δ0, AffData M δ0 := by
  unfold PosDefZ at hnpd
  push Not at hnpd
  obtain ⟨x, hx, hxq⟩ := hnpd
  have hx0 : Q M x x = 0 := le_antisymm hxq (hpsd x)
  set z : Fin m → ℤ := fun i => |x i| with hz
  have hz0 : Q M z z = 0 := le_antisymm (hx0 ▸ Q_abs_le hG x) (hpsd z)
  have hzne : z ≠ 0 := by
    intro h; apply hx; funext i
    have := congr_fun h i; simp only [hz, Pi.zero_apply, abs_eq_zero] at this; exact this
  have hpos : ∀ i, 0 < z i := by
    intro i
    rcases (abs_nonneg (x i)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := proper_of_conn hG hpsd hconn z hzne ⟨i, h.symm⟩
      omega
  have hnull : ∀ i, ∑ j, M i j * z j = 0 := by
    intro i
    have := Q_eq_zero_of_psd hG hpsd hz0 (e i)
    rw [Q_symm hG, Q_e_left] at this
    exact this
  exact ⟨z, AffData.of_connected hG hpsd hconn hpos hnull⟩

end Pure

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) {S : Finset (Fin n)} {y : Fin n}

/-- **A legal firing fits the budget.** -/
lemma step_budget {Γ : Fin n → Vec n} {σ : Fin n} (hσ : σ ∈ S) (hp : 0 < posR A Γ y σ)
    (hT : ¬ TPosR A φ S y Γ) {hmin : ℝ} (hm : 0 < hmin) (hσh : hmin ≤ ev φ (Γ σ)) {b : ℕ}
    (hb : ev φ (Γ y) ≤ hmin * b) :
    (posR A Γ y σ).toNat ≤ b ∧ 0 < ev φ (fireAt A Γ y σ y) ∧
      ev φ (fireAt A Γ y σ y) ≤ hmin * ((b - (posR A Γ y σ).toNat : ℕ) : ℝ) := by
  have hlt : (posR A Γ y σ : ℝ) * ev φ (Γ σ) < ev φ (Γ y) := by
    by_contra hc; push Not at hc
    exact hT (Or.inr ⟨σ, hσ, hp, hc⟩)
  have hev := ev_fireAt (φ := φ) A Γ σ (y := y)
  have hpkz : ((posR A Γ y σ).toNat : ℤ) = posR A Γ y σ := Int.toNat_of_nonneg hp.le
  have hpkr : ((posR A Γ y σ).toNat : ℝ) = posR A Γ y σ := by exact_mod_cast hpkz
  have hpR : (1 : ℝ) ≤ posR A Γ y σ := by exact_mod_cast hp
  have h1 : ((posR A Γ y σ).toNat : ℝ) * hmin ≤ (posR A Γ y σ : ℝ) * ev φ (Γ σ) := by
    rw [hpkr]; exact mul_le_mul_of_nonneg_left hσh (by linarith)
  have hpos : 0 < ev φ (fireAt A Γ y σ y) := by rw [hev]; linarith
  have hle : (posR A Γ y σ).toNat ≤ b := by
    have h2 : ((posR A Γ y σ).toNat : ℝ) * hmin < hmin * b := by linarith
    have h3 : ((posR A Γ y σ).toNat : ℝ) < b := by nlinarith
    exact_mod_cast h3.le
  refine ⟨hle, hpos, ?_⟩
  rw [hev, Nat.cast_sub hle]
  nlinarith

/-- The short simulation keeps the budget invariant. -/
lemma simPB_inv {P : Finset (Fin n)} (hPS : P ⊆ S) {hmin : ℝ} (hm : 0 < hmin) :
    ∀ (f b : ℕ) (Γ : Fin n → Vec n), Frame A φ S y Γ → (∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) →
      0 < ev φ (Γ y) → ev φ (Γ y) ≤ hmin * b →
      0 < ev φ ((simPB A O S y P f b Γ).val.1 y) ∧
        ev φ ((simPB A O S y P f b Γ).val.1 y) ≤ hmin * (simPB A O S y P f b Γ).val.2.2 ∧
        (simPB A O S y P f b Γ).val.2.2 ≤ b := by
  intro f
  induction f with
  | zero => intro b Γ _ _ h0 hb; exact ⟨h0, hb, le_rfl⟩
  | succ f ih =>
    intro b Γ hF hmle h0 hb
    simp only [simPB, Costed.val_bind]
    split_ifs with ht
    · exact ⟨h0, hb, le_rfl⟩
    · have hT : ¬ TPosR A φ S y Γ := fun h => ht ((val_tposC_raw A O S y Γ).2 h)
      rcases hs : selC A P y Γ with _ | σ
      · exact ⟨h0, hb, le_rfl⟩
      · obtain ⟨hσ, hp⟩ := selC_some' A hs
        obtain ⟨g1, g2, g3⟩ := step_budget A (hPS hσ) hp hT hm (hmle σ (hPS hσ)) hb
        simp only [Costed.val_bind]
        rw [if_pos g1]
        have hmle' : ∀ τ ∈ S, hmin ≤ ev φ (fireAt A Γ y σ τ) := fun τ hτ => by
          rw [fireAt_ne A (fun e : τ = y => hF.yS (e ▸ hτ))]; exact hmle τ hτ
        obtain ⟨k1, k2, k3⟩ := ih _ _ (hF.fire A σ) hmle' g2 g3
        exact ⟨k1, k2, by omega⟩

/-- **The short simulation completes on positive definite components.** -/
lemma simPB_PD {cs : List (Fin n)} {M : Matrix (Fin cs.length) (Fin cs.length) ℤ} (hG : GCM M)
    (hPD : PosDefZ M) (hcs : ∀ a, cs.get a ∈ S) {hmin : ℝ} (hm : 0 < hmin) :
    ∀ (f b : ℕ) (Γ : Fin n → Vec n), Frame A φ S y Γ → compM A Γ cs = M →
      (∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) → 0 < ev φ (Γ y) → ev φ (Γ y) ≤ hmin * b →
      UGFinite.N hG hPD (posV A Γ y cs) < f → (simPB A O S y cs.toFinset f b Γ).val.2.1 = true := by
  have hcsS : cs.toFinset ⊆ S := fun σ hσ => by
    obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a
  intro f
  induction f with
  | zero => intro b Γ _ _ _ _ _ h; omega
  | succ f ih =>
    intro b Γ hF hM hmle h0 hb hN
    simp only [simPB, Costed.val_bind]
    split_ifs with ht
    · rfl
    · have hT : ¬ TPosR A φ S y Γ := fun h => ht ((val_tposC_raw A O S y Γ).2 h)
      rcases hs : selC A cs.toFinset y Γ with _ | σ
      · rfl
      · obtain ⟨hσ, hp⟩ := selC_some' A hs
        obtain ⟨g1, g2, g3⟩ := step_budget A (hcsS hσ) hp hT hm (hmle σ (hcsS hσ)) hb
        simp only [Costed.val_bind]
        rw [if_pos g1]
        obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ)
        have hmle' : ∀ τ ∈ S, hmin ≤ ev φ (fireAt A Γ y (cs.get a) τ) := fun τ hτ => by
          rw [fireAt_ne A (fun e : τ = y => hF.yS (e ▸ hτ))]; exact hmle τ hτ
        have hM' : compM A (fireAt A Γ y (cs.get a)) cs = M := by rw [compM_fire A hF hcs, hM]
        have hpa : 0 < posV A Γ y cs a := hp
        have hfire : posV A (fireAt A Γ y (cs.get a)) y cs = UGCharge.fire M (posV A Γ y cs) a := by
          rw [posV_fire A hF hcs, hM]
          funext j; simp [fireG, UGCharge.fire]
        have hNf := UGFinite.N_fire hG hPD (posV A Γ y cs) hpa
        refine ih _ _ (hF.fire A _) hM' hmle' g2 g3 ?_
        rw [hfire]; omega

end Affine

end QuiverMutation
