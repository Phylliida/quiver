import QuiverMutation.SimpleDesc.EvictBitCostCall
import QuiverMutation.SimpleDesc.EvictCostWMain

/-!
# Local eviction with bit costs: the outer loop and the headline (for any instrumented oracle)

* `stepEvL3B_bnd`, `loopEvL3B_bnd`: from a reachable outer state (LBITS' `ReachEv`), every operand bound of an
  outer iteration (pair choice, close test, the call `callCWB_bnd`, its column: the call's result is bounded by
  `evBits_callEnd`) and of the frame write (`M` bounded by `evBits_outer`) is `≤ VbE`; the next state is reachable.
* `descendEvWKBO_mx`: on every input with `|U i j| ≤ s`, `|h₀ j| < 2^Z` (no unit-diagonal hypothesis: the rule checks
  it first), at budgets `≤ lamE^5000` and fuels with `AdmGood`, `corr ≤ 96n²+1`, `prune ≤ n+1`: `mx ≤ VbE`.
* **`descendEvWKBO_bitCost_le`**: for every instrumented version `OB` of LEVB2's oracle (`OrcB orcW`), at the
  standard fuels and budgets, `bitCost ≤ 2^90 · n⁴ · Z · (size s + n²Z²)²` (operation count `descendEvWKC_cost_le`
  through `toC_descendEvWKBO`), and the value is `descendEvWK` (`descendEvWKBO_val`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

section Outer

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) {F : EvFuel}
  (hFc : F.corr ≤ 96 * n ^ 2 + 1) (hAG : AdmGood F n) (hFp : F.prune ≤ n + 1) (hrep : F.rep = Rep.work)
  {O : Orc} (OB : OrcB O) {Ne₀ Na₀ Ni₀ : ℕ} (hNe : (Ne₀ : ℤ) ≤ lamE s n Z ^ 5000)
  (hNa : (Na₀ : ℤ) ≤ lamE s n Z ^ 5000) (hNi : (Ni₀ : ℤ) ≤ lamE s n Z ^ 5000)
include hU hs hZ hn hZ1 hFc hAG hFp hrep hNe hNa hNi

/-- The outer data of a reachable state: `‖E‖₁, ‖h‖₁ ≤ lamE^2004`. -/
lemma outer_nrm {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) :
    (nrmM E : ℤ) ≤ lamE s n Z ^ 2004 ∧ (nrmZ h : ℤ) ≤ lamE s n Z ^ 2004 := by
  obtain ⟨-, hh, hE, -⟩ := evBits_outer hU hs hZ hR
  have h2 := twoZ_le_lam (s := s) (Z := Z) hn
  have h3 : lamE s n Z ≤ bitV s n Z := le_bitV hn hZ1 (k := 1) (by norm_num) (by simp)
  exact ⟨nrmM_le_V hn hZ1 fun a b => (hE a b).1,
    nrmZ_le_V hn hZ1 fun j => by rw [abs_of_pos (hh j).1]; linarith [(hh j).2]⟩

lemma opX_le_VbE5' {b : ℕ} (hb : (b : ℤ) ≤ 8 * lamE s n Z ^ 5000) : opX b ≤ VbE s n Z := by
  refine opX_le_VbE hn hZ1 (le_trans hb ?_)
  have hL := lam_two (s := s) hn hZ1
  have h0 : (0 : ℤ) ≤ lamE s n Z ^ 5000 := le_of_lt (pow_pos (lamE_pos hn hZ1) _)
  have h8 : (8 : ℤ) ≤ lamE s n Z ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hL 3; norm_num at this; linarith
  calc 8 * lamE s n Z ^ 5000 ≤ lamE s n Z ^ 3 * lamE s n Z ^ 5000 := by gcongr
    _ = lamE s n Z ^ 5003 := by ring
    _ ≤ lamE s n Z ^ 16000 := lam_pow_mono hn hZ1 (by norm_num)

/-- **Operand bound of an outer iteration** from a reachable state. -/
theorem stepEvL3B_bnd {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) {Ne Na Ni : ℕ}
    (h1 : Ne ≤ Ne₀) (h2 : Na ≤ Na₀) (h3 : Ni ≤ Ni₀) : (stepEvL3B OB F E h Ne Na Ni).mx ≤ VbE s n Z := by
  obtain ⟨hEn, hhn⟩ := outer_nrm hU hs hZ hn hZ1 hFc hAG hFp hrep hNe hNa hNi hR
  obtain ⟨⟨Mt, hFi⟩, -⟩ := hR.bounds hU hZ hs
  have hl4 : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 5000 := lam_pow_mono hn hZ1 (by norm_num)
  have hnn := n_le_L4 (s := s) hn hZ1
  have hX : xO E h ≤ VbE s n Z :=
    opX_le_VbE5' hU hs hZ hn hZ1 hFc hAG hFp hrep hNe hNa hNi (by simp only [Nat.cast_add]; linarith)
  simp only [stepEvL3B, BC.mx_bind, mx_btick]
  refine max_le hX ?_
  rcases hc : choosePair E h with _ | ⟨x, y⟩
  · exact Nat.zero_le _
  · simp only
    by_cases hxy : h x = h y
    · rw [if_pos hxy]; exact Nat.zero_le _
    · rw [if_neg hxy]
      simp only [BC.mx_bind, mx_btick]
      refine max_le hX ?_
      by_cases hS : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · rw [if_pos hS]; split_ifs <;> exact Nat.zero_le _
      · rw [if_neg hS]
        have hcall := call_pos hS
        have c1 : (Ne : ℤ) ≤ lamE s n Z ^ 5000 := le_trans (by exact_mod_cast h1) hNe
        have c2 : (Na : ℤ) ≤ lamE s n Z ^ 5000 := le_trans (by exact_mod_cast h2) hNa
        have c3 : (Ni : ℤ) ≤ lamE s n Z ^ 5000 := le_trans (by exact_mod_cast h3) hNi
        have hcl := callCWB_bnd hU hs hZ hn hZ1 hFc hAG hFp hrep (c := ⟨E, h, y⟩) hR hc OB hcall c1 c2 c3
        have hcv : (callCWB OB ⟨E, h, y⟩ F Ne Na Ni).val = (callCW O ⟨E, h, y⟩ F Ne Na Ni).val :=
          val_eq_of_toC (toC_callCWB OB _ _ _ _ _)
        have hcv2 := callCW_val hU (c := ⟨E, h, y⟩) hFi hc O hAG hrep hcall Ne Na Ni
        have hco : (coMag (callCWB OB ⟨E, h, y⟩ F Ne Na Ni).val.1 : ℤ) ≤ lamE s n Z ^ 2004 + 1 := by
          rw [hcv, hcv2]
          rcases hl : (evLoopL3 (⟨E, h, y⟩ : Ctx n) F F.adm Ne Na Ni St.init).1 with ⟨W, ε⟩ | _ | _
          · have hev : evCall (⟨E, h, y⟩ : Ctx n) F = .ok W ε := evLoopL3_ok _ F _ _ _ _ _ _ _ hl
            obtain ⟨e1, e2⟩ := evBits_callEnd hU hs hZ hR hc hcall hev
            have := nrmZ_le_V hn hZ1 e2
            have he : ((ε.natAbs : ℕ) : ℤ) ≤ 1 := by rw [Int.natCast_natAbs]; exact e1
            simp only [coMag, Nat.cast_add]; linarith
          · simp only [coMag, Nat.cast_zero]; linarith [pow_pos (lamE_pos (s := s) hn hZ1) 2004]
          · simp only [coMag, Nat.cast_zero]; linarith [pow_pos (lamE_pos (s := s) hn hZ1) 2004]
        simp only [BC.mx_bind, mx_btick, BC.mx_pure]
        refine max_le hcl (max_le (opX_le_VbE5' hU hs hZ hn hZ1 hFc hAG hFp hrep hNe hNa hNi ?_) (Nat.zero_le _))
        have h1' : (1 : ℤ) ≤ lamE s n Z ^ 5000 := one_le_pow₀ (by linarith [lam_two (s := s) hn hZ1])
        simp only [Nat.cast_add]; linarith

/-- **Operand bound of the outer loop** from a reachable state. -/
theorem loopEvL3B_bnd : ∀ (f τ : ℕ) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ), ReachEv F U h₀ τ E h →
    Ne ≤ Ne₀ → Na ≤ Na₀ → Ni ≤ Ni₀ → (loopEvL3B OB F f E h Ne Na Ni).mx ≤ VbE s n Z
  | 0, _, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | f + 1, τ, E, h, Ne, Na, Ni, hR, h1, h2, h3 => by
    obtain ⟨hEn, hhn⟩ := outer_nrm hU hs hZ hn hZ1 hFc hAG hFp hrep hNe hNa hNi hR
    obtain ⟨⟨Mt, hFi⟩, -⟩ := hR.bounds hU hZ hs
    obtain ⟨-, -, -, hM⟩ := evBits_outer hU hs hZ hR
    have hst := stepEvL3B_bnd hU hs hZ hn hZ1 hFc hAG hFp hrep OB hNe hNa hNi hR h1 h2 h3
    obtain ⟨v1, v2⟩ := stepEvL3C_val hU O hAG hrep hFi Ne Na Ni
    have hsv : (stepEvL3B OB F E h Ne Na Ni).val = (stepEvL3C O F E h Ne Na Ni).val :=
      val_eq_of_toC (toC_stepEvL3B OB _ _ _ _ _ _)
    simp only [loopEvL3B, BC.mx_bind, BC.val_bind]
    refine max_le hst ?_
    rw [hsv]
    rcases hr : (stepEvL3C O F E h Ne Na Ni).val with ⟨o, m, T⟩
    rw [hr] at v1 v2
    simp only at v1 v2 ⊢
    rcases o with _ | _ | M | _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · have hT := v2 M rfl
      have hstep : stepEv F E h = .next M := stepEvL3_next (by rw [← v1])
      have hMb : (nrmM M : ℤ) ≤ lamE s n Z ^ 2004 := nrmM_le_V hn hZ1 fun a b => (hM M hstep a b).1
      have hl4 : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 5000 := lam_pow_mono hn hZ1 (by norm_num)
      have hnn := n_le_L4 (s := s) hn hZ1
      simp only [BC.mx_bind, mx_btick, BC.mx_pure]
      refine max_le (opX_le_VbE5' hU hs hZ hn hZ1 hFc hAG hFp hrep hNe hNa hNi
        (by simp only [Nat.cast_add]; linarith)) (max_le ?_ (Nat.zero_le _))
      rw [conjM_eq E M T hT, vecM_eq h M T hT]
      exact loopEvL3B_bnd f (τ + 1) _ _ _ _ _ (hR.step hstep) (by omega) (by omega) (by omega)
    · exact Nat.zero_le _

end Outer

/-- **Operand bound of the budgeted worklist rule** on every input with `|U i j| ≤ s`, `|h₀ j| < 2^Z`. -/
theorem descendEvWKBO_mx {s Z : ℕ} {U : Mat n} (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) {F : EvFuel} (hFc : F.corr ≤ 96 * n ^ 2 + 1)
    (hAG : AdmGood F n) (hFp : F.prune ≤ n + 1) {O : Orc} (OB : OrcB O) (fuel : ℕ) {Ne Na Ni : ℕ}
    (hNe : (Ne : ℤ) ≤ lamE s n Z ^ 5000) (hNa : (Na : ℤ) ≤ lamE s n Z ^ 5000)
    (hNi : (Ni : ℤ) ≤ lamE s n Z ^ 5000) : (descendEvWKBO OB F U h₀ fuel Ne Na Ni).mx ≤ VbE s n Z := by
  have hl4 : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 5000 := lam_pow_mono hn hZ1 (by norm_num)
  have hnn := n_le_L4 (s := s) hn hZ1
  have hbv : lamE s n Z ≤ bitV s n Z := le_bitV hn hZ1 (k := 1) (by norm_num) (by simp)
  have hUn : (nrmM U : ℤ) ≤ lamE s n Z ^ 2004 :=
    nrmM_le_V hn hZ1 fun i j => le_trans (hs i j) (le_trans (s_le_lam (n := n) (Z := Z)) hbv)
  have hhn : (nrmZ h₀ : ℤ) ≤ lamE s n Z ^ 2004 := nrmZ_le_V hn hZ1 fun j =>
    le_trans (le_of_lt (hZ j)) (le_trans (twoZ_le_lam (s := s) (Z := Z) hn) hbv)
  have hX : opX (n + nrmM U + nrmZ h₀) ≤ VbE s n Z := by
    refine opX_le_VbE hn hZ1 ?_
    have h8 : (n : ℤ) + nrmM U + nrmZ h₀ ≤ lamE s n Z ^ 5000 + lamE s n Z ^ 5000 + lamE s n Z ^ 5000 := by
      linarith
    have hL := lam_two (s := s) hn hZ1
    have h0 : (0 : ℤ) ≤ lamE s n Z ^ 5000 := le_of_lt (pow_pos (lamE_pos hn hZ1) _)
    have h3 : (3 : ℤ) ≤ lamE s n Z ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hL 2; norm_num at this; linarith
    have h9 : 3 * lamE s n Z ^ 5000 ≤ lamE s n Z ^ 16000 := by
      calc 3 * lamE s n Z ^ 5000 ≤ lamE s n Z ^ 2 * lamE s n Z ^ 5000 := by gcongr
        _ = lamE s n Z ^ 5002 := by ring
        _ ≤ lamE s n Z ^ 16000 := lam_pow_mono hn hZ1 (by norm_num)
    simp only [Nat.cast_add]; linarith
  simp only [descendEvWKBO, descendEvWKRunBO, BC.mx_bind, mx_btick, BC.mx_pure, BC.val_bind]
  refine max_le (max_le hX ?_) (Nat.zero_le _)
  by_cases hu : unitDiag U = true
  · rw [if_pos hu]
    have hU := (unitDiag_iff U).1 hu
    simp only [BC.mx_bind, mx_btick]
    refine max_le hX ?_
    by_cases h0 : ((List.finRange n).any fun j => decide (h₀ j = 0)) = true
    · rw [if_pos h0]; exact Nat.zero_le _
    · rw [if_neg h0]
      simp only [BC.mx_bind, mx_btick]
      refine max_le hX ?_
      have h0' : ∀ j, h₀ j ≠ 0 := fun j hj => h0 (by simp only [List.any_eq_true]; exact ⟨j, by simp, by simp [hj]⟩)
      exact loopEvL3B_bnd hU hs hZ hn hZ1 (F := F.work) hFc (admGood_withRep Rep.work hAG) hFp rfl OB hNe hNa hNi
        fuel 0 _ _ Ne Na Ni (ReachEv.start h0') le_rfl le_rfl le_rfl
  · rw [if_neg hu]; exact Nat.zero_le _

/-- **Same value**: the instrumented rule computes `descendEvWK` (every input, `AdmGood`). -/
theorem descendEvWKBO_val {O : Orc} (OB : OrcB O) {F : EvFuel} (hF : AdmGood F n) (U : Mat n) (h₀ : Vec n)
    (fuel Ne Na Ni : ℕ) : (descendEvWKBO OB F U h₀ fuel Ne Na Ni).val = descendEvWK F U h₀ fuel Ne Na Ni := by
  rw [val_eq_of_toC (toC_descendEvWKBO OB F U h₀ fuel Ne Na Ni)]; exact descendEvWKC_valO O hF U h₀ fuel Ne Na Ni

/-- **Bit cost of the budgeted worklist rule, for any instrumented version of LEVB2's oracle**: on every input with
`|U i j| ≤ s`, `|h₀ j| < 2^Z`, `1 ≤ n`, `1 ≤ Z`, at the standard fuels and budgets, with schoolbook arithmetic,
at most `2^90 · n⁴ · Z · (size s + n²Z²)²` bit operations. -/
theorem descendEvWKBO_bitCost_le (OB : OrcB orcW) {s Z : ℕ} {U : Mat n} (hs : ∀ i j, |U i j| ≤ (s : ℤ))
    {h₀ : Vec n} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) :
    bitCost (descendEvWKBO OB (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
      (4096 * incB n ^ 2 * n ^ 3 * Z)) ≤ 2 ^ 90 * n ^ 4 * Z * (Nat.size s + n ^ 2 * Z ^ 2) ^ 2 := by
  have hc : (descendEvWKBO OB (evFuel n Z) U h₀ (outerFuel n Z) (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z)
      (4096 * incB n ^ 2 * n ^ 3 * Z)).cost ≤ 2 ^ 52 * n ^ 4 * Z := by
    rw [← BC.toC_cost, toC_descendEvWKBO]; exact descendEvWKC_cost_le hn hZ1 U h₀
  obtain ⟨b1, b2, b3, -⟩ := evBits_budget (s := s) hn hZ1
  have hbv : bitV s n Z ≤ lamE s n Z ^ 5000 := by rw [bitV_eq]; exact lam_pow_mono hn hZ1 (by norm_num)
  have hm := descendEvWKBO_mx hs hZ hn hZ1 (F := evFuel n Z) (by simp [evFuel]) (admGood_evFuel n Z)
    (by simp [evFuel]) OB (outerFuel n Z) (le_trans b1 hbv) (le_trans b2 hbv) (le_trans b3 hbv)
  exact bitCost_le_of hn hZ1 hc hm

end QuiverMutation.SimpleDesc.Evict
