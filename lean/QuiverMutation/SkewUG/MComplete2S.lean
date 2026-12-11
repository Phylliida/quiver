import QuiverMutation.SkewUG.MComplete1S

/-!
# Completeness of the symmetrizable macro: the block (SKEWAFF2)

Template: `Affine/Complete3.lean` (`blockB_complete`).

* `reach_pos`: legal plays keep the height of `y` positive;
* `ev_stateOfS`: the height after fired totals;
* **`blockBS_complete`**: from an unflagged state, if every sort of the lexicographic functional that is a positive
  play of the actual positions ends flagged, the block reaches a T-position within its fuel and budget.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

variable {n : ℕ} {G : Mat n} {φ : Fin n → ℝ} {S : Finset (Fin n)} {y : Fin n}

lemma reach_pos {P : Finset (Fin n)} (hPS : P ⊆ S) {Γ Γ' : Fin n → Vec n} (h : ReachS G φ S y P Γ Γ') :
    0 < ev φ (Γ y) → 0 < ev φ (Γ' y) := by
  induction h with
  | refl => exact id
  | @step Γ0 Γ1 σ hT hσ hp _ ih =>
    intro h0
    apply ih
    rw [ev_fireAtS]
    have : ¬ (ev φ (Γ0 y) ≤ (posS G Γ0 y σ : ℝ) * ev φ (Γ0 σ)) := fun h' => hT (Or.inr ⟨σ, hPS hσ, hp, h'⟩)
    push Not at this
    linarith

lemma ev_stateOfS (Γ : Fin n → Vec n) (cs : List (Fin n)) (T : Fin cs.length → ℤ) :
    ev φ (stateOfS Γ y cs T y) = ev φ (Γ y) - ∑ a, (T a : ℝ) * ev φ (Γ (cs.get a)) := by
  simp only [stateOfS, Function.update_self]
  rw [ev_sub'', show ev φ (∑ a, T a • Γ (cs.get a)) = ∑ a, (T a : ℝ) * ev φ (Γ (cs.get a)) by
    unfold ev; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring]

lemma ev_stateOfS_le {Γ : Fin n → Vec n} {cs : List (Fin n)} (hcs : ∀ a, cs.get a ∈ S) {hmin : ℝ}
    (hmle : ∀ σ ∈ S, hmin ≤ ev φ (Γ σ)) {T : Fin cs.length → ℤ} (hT : ∀ a, 0 ≤ T a) :
    ev φ (stateOfS Γ y cs T y) ≤ ev φ (Γ y) - hmin * (firedSumS T : ℝ) := by
  rw [ev_stateOfS]
  have h1 : ((firedSumS T : ℤ) : ℝ) = ∑ a, (T a : ℝ) := by rw [firedSumS_eq hT]; push_cast; rfl
  have : hmin * (firedSumS T : ℝ) ≤ ∑ a, (T a : ℝ) * ev φ (Γ (cs.get a)) := by
    have e : (firedSumS T : ℝ) = ((firedSumS T : ℤ) : ℝ) := by push_cast; rfl
    rw [e, h1, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => by
      have h' : (0 : ℝ) ≤ T a := by exact_mod_cast hT a
      nlinarith [hmle _ (hcs a)]
  linarith

section Block

variable (O : Oracle φ) {cs : List (Fin n)} {R : Matrix (Fin cs.length) (Fin cs.length) ℤ}

/-- **The final block finds the first flagged state.** -/
theorem blockBS_complete {e : Fin cs.length → ℤ} (hR : SGCM R e) (hcs : ∀ a, cs.get a ∈ S) {hmin : ℝ}
    (hmpos : 0 < hmin) {L : ℚ} (hL : 0 < L) :
    ∀ (f : ℕ) (ph βh : Fin cs.length → ℤ) (Γc : Fin n → Vec n) (rem used : ℕ),
      FrameS G φ S y Γc → compRS G Γc cs = R → (∀ σ ∈ S, hmin ≤ ev φ (Γc σ)) →
      (∀ z ∈ Spos R, 0 < evG (lx L ph βh) z → 0 < evG (posVS G Γc y cs) z) →
      ¬ FlagS G φ S y Γc → 0 < ev φ (Γc y) → ev φ (Γc y) ≤ hmin * rem →
      (NsetS R (lx L ph βh)).Finite → (NsetS R (lx L ph βh)).ncard < f →
      (∀ u, Sorted R.transpose (lx L ph βh) u → PosPlay R.transpose (posVS G Γc y cs) u →
        ¬ FlagS G φ S y (runWS G y cs Γc u) → False) →
      ∃ r, (blockBS G O S y R.transpose cs.get ph βh Γc rem used f).val = some r ∧ TPosS G φ S y r.1 ∧
        0 < ev φ (r.1 y) ∧ ev φ (r.1 y) ≤ hmin * ((rem + used - r.2 : ℕ) : ℝ) ∧ used ≤ r.2 ∧
        r.2 ≤ rem + used := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; omega
  | succ f ih =>
    intro ph βh Γc rem used hF hRc hmle hN hfl h0 hH hfin hcard hsort
    simp only [blockBS]
    split
    · rename_i hnone
      exfalso
      refine hsort [] ⟨trivial, fun j => ?_⟩ trivial hfl
      by_contra hj; push Not at hj
      have := List.find?_eq_none.1 hnone j (List.mem_finRange j)
      exact this ((lexPos_iff hL _ _).2 hj)
    · rename_i a ha
      have hlex : lexPos (ph a) (βh a) = true := by simpa using List.find?_some ha
      have hpos : 0 < lx L ph βh a := (lexPos_iff hL _ _).1 hlex
      have hpa : 0 < posS G Γc y (cs.get a) := by
        have := hN (UGFinite.e a) (e_mem_Spos a) (by rw [evG_e]; exact hpos)
        rwa [evG_e] at this
      have hσS := hcs a
      have hT : ¬ TPosS G φ S y Γc := fun hT => hfl (Or.inl hT)
      have hlt : (posS G Γc y (cs.get a) : ℝ) * ev φ (Γc (cs.get a)) < ev φ (Γc y) := by
        by_contra hc; push Not at hc
        exact hT (Or.inr ⟨_, hσS, hpa, hc⟩)
      have hmσ := hmle _ hσS
      have hpR : (0 : ℝ) < posS G Γc y (cs.get a) := by exact_mod_cast hpa
      have hle : (posS G Γc y (cs.get a)).toNat ≤ rem := by
        have h1 : hmin * (posS G Γc y (cs.get a) : ℝ) < hmin * rem := by nlinarith
        have h2 := lt_of_mul_lt_mul_left h1 hmpos.le
        have e : ((posS G Γc y (cs.get a)).toNat : ℝ) = (posS G Γc y (cs.get a) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hpa.le
        have : ((posS G Γc y (cs.get a)).toNat : ℝ) < rem := by rw [e]; exact h2
        exact_mod_cast this.le
      set p := posS G Γc y (cs.get a) with hpdef
      have hpn : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hpa.le
      have hev' : ev φ (fireAtS G Γc y (cs.get a) y) = ev φ (Γc y) - p * ev φ (Γc (cs.get a)) :=
        ev_fireAtS Γc _
      have h0' : 0 < ev φ (fireAtS G Γc y (cs.get a) y) := by rw [hev']; linarith
      have hH' : ev φ (fireAtS G Γc y (cs.get a) y) ≤ hmin * ((rem - p.toNat : ℕ) : ℝ) := by
        rw [hev', Nat.cast_sub hle, hpn]; nlinarith
      simp only [Costed.val_bind]
      rw [if_pos ⟨hpa, hle⟩]
      simp only [Costed.val_bind]
      by_cases hf : (flagCS G O S y (fireAtS G Γc y (cs.get a))).val = true
      · rw [if_pos hf]
        refine ⟨_, rfl, ?_, h0', ?_, by omega, by omega⟩
        · rcases (val_flagCS O S y _).1 hf with h' | h'
          · exact h'
          · exact absurd h' (not_le.2 h0')
        · have e : rem + used - (used + p.toNat) = rem - p.toNat := by omega
          rw [e]; exact hH'
      · rw [if_neg hf]
        have hfl' : ¬ FlagS G φ S y (fireAtS G Γc y (cs.get a)) := fun h' => hf ((val_flagCS O S y _).2 h')
        have hfin' := (NsetS_fire_finite_iff hR hpos).2 hfin
        have hcard' := NsetS_fire_ncard hR hpos hfin
        rw [fireG_lx] at hfin' hcard'
        have hR' : compRS G (fireAtS G Γc y (cs.get a)) cs = R := by rw [compRS_fire G hF hcs]; exact hRc
        have hpos' : posVS G (fireAtS G Γc y (cs.get a)) y cs = fireG R.transpose (posVS G Γc y cs) a := by
          rw [posVS_fire G hF hcs, hRc]
        obtain ⟨r, hr, h1, h2, h3, h4, h5⟩ := ih (fireG R.transpose ph a) (fireG R.transpose βh a)
          (fireAtS G Γc y (cs.get a)) (rem - p.toNat) (used + p.toNat) (hF.fire _) hR'
          (fun σ hσ => by rw [fireAtS_ne (fun (h' : σ = y) => hF.yS (h' ▸ hσ))]; exact hmle σ hσ)
          (fun z hz hq => by
            rw [hpos']
            rw [← fireG_lx] at hq
            exact posPlay_transfer hR [a] (q := lx L ph βh) hN ⟨hpos, trivial⟩ z hz hq)
          hfl' h0' hH' hfin' (by omega)
          (fun u hu hpu hfu => by
            refine hsort (a :: u) ⟨⟨hpos, ?_⟩, ?_⟩ ⟨hpa, ?_⟩ ?_
            · rw [fireG_lx]; exact hu.1
            · simp only [playG_cons]; rw [fireG_lx]; exact hu.2
            · rw [← hpos']; exact hpu
            · simp only [runWS]; exact hfu)
        refine ⟨r, hr, h1, h2, ?_, by omega, by omega⟩
        have e : rem - p.toNat + (used + p.toNat) - r.2 = rem + used - r.2 := by omega
        rw [e] at h3; exact h3

end Block

end SkewUG

end QuiverMutation
