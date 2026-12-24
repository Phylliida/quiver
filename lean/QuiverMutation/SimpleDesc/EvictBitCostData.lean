import QuiverMutation.SimpleDesc.EvictBitCostRep

/-!
# Local eviction with bit costs: magnitudes of a call's data and of the step-5 results

* `opX_le_VbE5`: a tick bound `opX b` with `b ≤ 8·lamE^5000` is `≤ VbE`.
* `p_nat_le`, `dMag_of_DI`: the arrays of a call (`β = p_{W−R}`, `R`, lengths) at a total and residence totals with
  entries `≤ 3·bitV` have `dMag ≤ lamE^5000`.
* `bulkJ_tot`, `sortJ_tot`: the results of step 5 from a state are bounded totals (LBITS' `evBits_state`,
  `evBits_fold`, `evBits_fallback`, `evBits_pdBulk`, `evBits_replay`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

lemma val_eq_of_toC {α : Type} {x : BC α} {y : QuiverMutation.Costed α} (h : x.toC = y) : x.val = y.val := by
  rw [← h]; rfl

section Mag

variable {s Z : ℕ} {c : Ctx n} (hc : CBE s Z c)
include hc

lemma opX_le_VbE5 {b : ℕ} (hb : (b : ℤ) ≤ 8 * lamE s n Z ^ 5000) : opX b ≤ VbE s n Z := by
  refine opX_le_VbE hc.n1 hc.Z1 (le_trans hb ?_)
  have hL := lam_two (s := s) hc.n1 hc.Z1
  have h0 : (0 : ℤ) ≤ lamE s n Z ^ 5000 := le_of_lt (pow_pos (lamE_pos hc.n1 hc.Z1) _)
  have h8 : (8 : ℤ) ≤ lamE s n Z ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hL 3; norm_num at this; linarith
  calc 8 * lamE s n Z ^ 5000 ≤ lamE s n Z ^ 3 * lamE s n Z ^ 5000 := by gcongr
    _ = lamE s n Z ^ 5003 := by ring
    _ ≤ lamE s n Z ^ 16000 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)

lemma L4_le_L5 {x : ℤ} (h : x ≤ lamE s n Z ^ 2004) : x ≤ lamE s n Z ^ 5000 :=
  le_trans h (lam_pow_mono hc.n1 hc.Z1 (by norm_num))

/-- A pairing at a vector with entries `≤ 4·bitV`. -/
lemma p_abs_le {V : Vec n} (hV : ∀ l, |V l| ≤ 4 * bitV s n Z) (j : Fin n) :
    |c.p V j| ≤ lamE s n Z ^ 4004 := by
  have hb0 : (0 : ℤ) ≤ bitV s n Z := bitV_nonneg
  have h1 : |c.p V j| ≤ |c.G c.y j| + ∑ l, |V l| * |c.G l j| := by
    unfold Ctx.p
    refine le_trans (abs_sub _ _) (add_le_add le_rfl ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
    exact Finset.sum_congr rfl fun l _ => abs_mul _ _
  have h2 : ∑ l, |V l| * |c.G l j| ≤ ∑ _l : Fin n, 4 * bitV s n Z * bitV s n Z :=
    Finset.sum_le_sum fun l _ => mul_le_mul (hV l) (hc.G l j) (abs_nonneg _) (by linarith)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have hL := lam_two (s := s) hc.n1 hc.Z1
  have hnl := n_le_lam (s := s) (n := n) hc.Z1
  have hBV : bitV s n Z = lamE s n Z ^ 2000 := bitV_eq
  have h4 : (4 : ℤ) ≤ lamE s n Z ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hL 2; norm_num at this; linarith
  have hG := hc.G c.y j
  have h0 : (0 : ℤ) ≤ lamE s n Z ^ 2000 := le_of_lt (pow_pos (lamE_pos hc.n1 hc.Z1) _)
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have h5 : (n : ℤ) * (4 * bitV s n Z * bitV s n Z) ≤ lamE s n Z ^ 4003 := by
    rw [hBV]
    calc (n : ℤ) * (4 * lamE s n Z ^ 2000 * lamE s n Z ^ 2000) ≤
          lamE s n Z * (lamE s n Z ^ 2 * lamE s n Z ^ 2000 * lamE s n Z ^ 2000) := by gcongr
      _ = lamE s n Z ^ 4003 := by ring
  have h6 : bitV s n Z ≤ lamE s n Z ^ 4003 := by rw [hBV]; exact lam_pow_mono hc.n1 hc.Z1 (by norm_num)
  have h7 : lamE s n Z ^ 4003 + lamE s n Z ^ 4003 ≤ lamE s n Z ^ 4004 := by
    have := add_le_L hc.n1 hc.Z1 (le_refl (lamE s n Z ^ 4003)) (le_refl _); simpa using this
  linarith

lemma lenMag_le {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (hD : DI c W A D) : lenMag D ≤ n * n := by
  unfold lenMag
  calc ∑ j, D.len j ≤ ∑ _j : Fin n, n := Finset.sum_le_sum fun j _ => by
        rw [← rl_length D j]
        simpa using (rl_nodup hD.pk j).length_le_card
    _ = n * n := by simp

/-- **The arrays of a call are bounded**: `DI` at a total and residence totals with entries `≤ 3·bitV`. -/
lemma dMag_of_DI {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (hD : DI c W A D)
    (hW : ∀ l, |W l| ≤ bitV s n Z) (hR : ∀ l, |D.R l| ≤ 3 * bitV s n Z) :
    (dMag D : ℤ) ≤ lamE s n Z ^ 5000 := by
  have hb0 : (0 : ℤ) ≤ bitV s n Z := bitV_nonneg
  have hL := lam_two (s := s) hc.n1 hc.Z1
  have hnl := n_le_lam (s := s) (n := n) hc.Z1
  have hBV : bitV s n Z = lamE s n Z ^ 2000 := bitV_eq
  have hp : ∀ j, |D.β j| ≤ lamE s n Z ^ 4004 := fun j => by
    rw [hD.β j]
    refine p_abs_le hc (fun l => ?_) j
    have := abs_sub (W l) (D.R l)
    simp only [Pi.sub_apply]; linarith [hW l, hR l]
  have h1 : (nrmZ D.β : ℤ) ≤ n * lamE s n Z ^ 4004 := nrmZ_le hp
  have h2 : (nrmZ D.R : ℤ) ≤ n * (3 * bitV s n Z) := nrmZ_le hR
  have h3 : (lenMag D : ℤ) ≤ n * n := by exact_mod_cast lenMag_le hc hD
  have h0 : (0 : ℤ) ≤ lamE s n Z ^ 2000 := le_of_lt (pow_pos (lamE_pos hc.n1 hc.Z1) _)
  have h0' : (0 : ℤ) ≤ lamE s n Z ^ 4004 := le_of_lt (pow_pos (lamE_pos hc.n1 hc.Z1) _)
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have h3' : (3 : ℤ) ≤ lamE s n Z ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hL 2; norm_num at this; linarith
  have e1 : (n : ℤ) * lamE s n Z ^ 4004 ≤ lamE s n Z ^ 4005 := by
    calc (n : ℤ) * lamE s n Z ^ 4004 ≤ lamE s n Z * lamE s n Z ^ 4004 := by gcongr
      _ = lamE s n Z ^ 4005 := by ring
  have e2 : (n : ℤ) * (3 * bitV s n Z) ≤ lamE s n Z ^ 4005 := by
    rw [hBV]
    calc (n : ℤ) * (3 * lamE s n Z ^ 2000) ≤ lamE s n Z * (lamE s n Z ^ 2 * lamE s n Z ^ 2000) := by gcongr
      _ = lamE s n Z ^ 2003 := by ring
      _ ≤ lamE s n Z ^ 4005 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)
  have e3 : (n : ℤ) * n ≤ lamE s n Z ^ 4005 := by
    calc (n : ℤ) * n ≤ lamE s n Z * lamE s n Z := by gcongr
      _ = lamE s n Z ^ 2 := by ring
      _ ≤ lamE s n Z ^ 4005 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)
  have e4 : lamE s n Z ^ 4005 + lamE s n Z ^ 4005 ≤ lamE s n Z ^ 4006 := by
    have := add_le_L hc.n1 hc.Z1 (le_refl (lamE s n Z ^ 4005)) (le_refl _); simpa using this
  have e5 : lamE s n Z ^ 4006 + lamE s n Z ^ 4006 ≤ lamE s n Z ^ 4007 := by
    have := add_le_L hc.n1 hc.Z1 (le_refl (lamE s n Z ^ 4006)) (le_refl _); simpa using this
  have e6 : lamE s n Z ^ 4007 ≤ lamE s n Z ^ 5000 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)
  have e7 : (0 : ℤ) ≤ lamE s n Z ^ 4005 := le_of_lt (pow_pos (lamE_pos hc.n1 hc.Z1) _)
  unfold dMag; push_cast; linarith

end Mag

/-! ### Results of step 5 -/

section Res

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

/-- **The bulk value of step 5 from a state is a bounded total.** -/
lemma bulkJ_tot (hFc : F.corr ≤ 96 * n ^ 2 + 1) {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x₀ : Fin n}
    (hcp : choosePair c.E c.h = some (x₀, c.y)) {W₀ W : Vec n} {A₀ A : Finset (Fin n)} {b : Vec n} {j : Fin n}
    (hP : StP c W₀ A₀ W) (hgi : GI c A b) (hj : j ∈ A) {W2 : Vec n}
    (hW2 : EvictSort5.bulkJ c F (Phase.comp c.G A j) b W = some W2) : TotB c (bitV s n Z) W2 := by
  unfold EvictSort5.bulkJ at hW2
  by_cases h1 : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0
  · rw [if_pos h1] at hW2
    by_cases h2 : ∀ l ∈ Phase.comp c.G A j, c.p W l ≤ 0
    · rw [if_pos h2] at hW2
      simp only [Option.some.injEq] at hW2; subst hW2
      obtain ⟨b1, b2, b3, -⟩ := evBits_state hU hs hZ hR hcp hP
      exact ⟨b1, b2, b3⟩
    · rw [if_neg h2] at hW2
      by_cases h3 : 0 < c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W
      · rw [if_pos h3] at hW2
        have := evBits_fold hU hs hZ hFc hR hcp hP hgi hj h1 rfl rfl h3
        exact this.2.2.2.2.2.2.2.2.2.2.2.2 W2 hW2
      · rw [if_neg h3] at hW2
        simp only [Option.some.injEq] at hW2; subst hW2
        unfold Ctx.reflW
        obtain ⟨-, -, -, -, -, f6, f7, f8⟩ := evBits_fallback hU hs hZ hR hcp hP
          (marks_range hgi.range (Phase.comp c.G A j))
          (((List.finRange n).find? (fun l => decide (l ∈ Phase.comp c.G A j) && decide (0 < c.p W l))).getD c.y)
          rfl rfl rfl rfl
        exact ⟨f6, f7, f8⟩
  · rw [if_neg h1] at hW2
    exact (evBits_pdBulk hU hs hZ hR hcp hP hgi hj h1).2 _ _ hW2

/-- **A continuing step 5 from a state ends at a bounded total** (worklist replay). -/
lemma sortJ_tot (hFc : F.corr ≤ 96 * n ^ 2 + 1) (hrep : F.rep = Rep.work) {τ : ℕ} {c : Ctx n}
    (hR : ReachEv F U h₀ τ c.E c.h) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y)) {W : Vec n}
    {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hP : ∀ (V : Vec n) (B : Finset (Fin n)), StP c V B W)
    (hgi : GI c A b) (hj : j ∈ A) {W' : Vec n}
    (hW' : sortJ c F (Phase.comp c.G A j) b W = .cont W') : TotB c (bitV s n Z) W' := by
  rw [EvictSort5.sortJ_eq_bulk] at hW'
  have hbk := fun W2 h => bulkJ_tot hU hs hZ hFc hR hcp (hP 0 ∅) hgi hj (W2 := W2) h
  by_cases h1 : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0
  · rw [if_pos h1] at hW'
    by_cases h2 : ∀ l ∈ Phase.comp c.G A j, c.p W l ≤ 0
    · rw [if_pos h2] at hW'
      simp only [PO.cont.injEq] at hW'; subst hW'
      obtain ⟨b1, b2, b3, -⟩ := evBits_state hU hs hZ hR hcp (hP 0 ∅)
      exact ⟨b1, b2, b3⟩
    · rw [if_neg h2] at hW'
      rcases hb : EvictSort5.bulkJ c F (Phase.comp c.G A j) b W with _ | W2 <;> rw [hb] at hW'
      · cases hW'
      · obtain ⟨rfl, -⟩ := chk_cont hW'
        exact hbk _ hb
  · rw [if_neg h1] at hW'
    rcases hb : EvictSort5.bulkJ c F (Phase.comp c.G A j) b W with _ | W2 <;> rw [hb] at hW'
    · cases hW'
    · simp only at hW'
      rcases hh : hcheck c.H (c.ht W2) with _ | ε | _ <;> rw [hh] at hW'
      · simp only [PO.cont.injEq] at hW'; subst hW'; exact hbk W2 hb
      all_goals
        rw [hrep] at hW'
        exact (evBits_replay hU hs hZ hR hcp (hP 0 ∅) (Phase.comp c.G A j)).2 F.pd W' (Or.inl hW')

end Res

end QuiverMutation.SimpleDesc.Evict
