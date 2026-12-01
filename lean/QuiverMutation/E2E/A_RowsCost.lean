import QuiverMutation.E2E.A_RowsDecide
import QuiverMutation.E2E.A_TwoCost

/-!
# E2E (A4): the cost of `decidePolyN3`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A4). At a candidate order, `runSeedN3` costs what `runSeedN2` costs with the
grid factor `4n²(2n+1)` replaced by `4(2n+1)` (`choicesR`), plus the row search `rowsC`:

* `cost_rowsC_le`: `rowsC ≤ cRows n s = rowTick n + 2n²(adjTick n + sigP n s) + 2n²` (`2n²` exact signs at `t = ρ`,
  each charged as in `SelC.perronSignC`); `cRows_le`: `≤ 262156 Z²¹`;
* `cost_runSeedN3_le`: `≤ cSeedR n β s (cXTwo n β s)` (`cSeedR` = `A_Sharp.cSeedG` with `4(2n+1)` runs and `cRows`);
* `PH.cSeedRC`: `cSeedR ≤ 94057·10¹⁵ Z⁵⁴ + 8 Z·Cc` (one run `≤ 11757·10¹⁵ Z⁵³ + Cc` by `A_SharpC.PH.cRunDC`, times
  `4(2n+1) ≤ 8Z`);
* **`cost_decidePWN3_sharp`**: `(decidePWN3 B').cost ≤ 9406·10¹⁶ Z⁵⁴` for `n ≥ 3` (`A_TwoCost.PH.cXTwoB` for the
  validity checks and the certificate, `Z⁴⁶` per run);
* `cost_decideConnN3_le`, `cost_decideCompN3_le`: the connected case and the components, as `A_TwoCost`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The row search -/

/-- The steps of the row search: `rowS Φ`, `2n²` coefficient lists (`adjTick n`) and exact signs (`≤ sigP n s`
each), and the two scans. -/
def cRows (n s : ℕ) : ℕ := SelC.rowTick n + 2 * (n * (n * (SelC.adjTick n + SelC.sigP n s))) + 2 * (n * n)

/-- **The cost of the row search** at a candidate order. -/
theorem cost_rowsC_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (rowsC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).cost ≤
      cRows n (Nat.size (maxAbs B')) := by
  set s := Nat.size (maxAbs B')
  set β := betaW B'
  have hβ : β ≤ 2 ^ s := SelC.betaW_le_two_pow B'
  have hU := abs_companionAt_le B' σ
  set Φ := reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple with hΦ
  have hS1 : (1 : ℚ) ≤ (rowS Φ : ℚ) := by
    exact_mod_cast (show 1 ≤ rowS Φ by unfold rowS; omega)
  have hS0 : (0 : ℚ) ≤ (rowS Φ : ℚ) := by linarith
  have hSb : rowS Φ ≤ 2 ^ SelC.aS n s := (rowS_Phi_le hU).trans (SelC.Sb_le_two_pow hβ)
  have hlen := SelC.length_adjC Φ
  have hBs : ∀ k r a, |((LinAlg.adjC n Φ).val.getD k 0) r a| ≤ (betaB n β : ℤ) :=
    fun k r a => abs_adjC_le hU k r a
  have hsig : ∀ G : List ℤ, G.length ≤ n → Exact.lnorm G ≤ ((2 ^ SelC.cZ n s : ℕ) : ℤ) →
      Exact.signCost n 1 (rowS Φ : ℚ) 0 (rowS Φ : ℚ) (1 * n - 1) G ≤ SelC.sigP n s := by
    intro G hl hlam
    refine (Exact.signCost_le n 1 (1 * n - 1) G hS1 hS0 hl hlam).trans ?_
    exact SelC.signCostB_le_sigB n n (1 * n - 1) hSb le_rfl
  have hlam : ((n * betaB n β : ℕ) : ℤ) ≤ ((2 ^ SelC.cZ n s : ℕ) : ℤ) := by
    exact_mod_cast SelC.lamA_le_two_pow hβ
  have hP : ∀ r a, (tick (SelC.adjTick n) >>= fun _ =>
      SelC.sgnC B' σ (LinAlg.berk n Φ) (Sel.adjEntry (LinAlg.adjC n Φ).val r a)).cost ≤
      SelC.adjTick n + SelC.sigP n s := fun r a => by
    simp only [cost_bind, cost_tick, SelC.sgnC, SelC.signOfC]
    refine Nat.add_le_add_left (hsig _ ((SelC.adjEntry_length _ r a).trans hlen.le) ?_) _
    refine (SelC.adjEntry_lnorm _ r a (fun k => hBs k r a)).trans ?_
    rw [hlen]; exact hlam
  have hM : ∀ r a, (tick (SelC.adjTick n) >>= fun _ =>
      SelC.sgnC B' σ (LinAlg.berk n Φ) (adjEntryM (LinAlg.adjC n Φ).val r a)).cost ≤
      SelC.adjTick n + SelC.sigP n s := fun r a => by
    simp only [cost_bind, cost_tick, SelC.sgnC, SelC.signOfC]
    refine Nat.add_le_add_left (hsig _ ((adjEntryM_length _ r a).trans hlen.le) ?_) _
    refine (adjEntryM_lnorm _ r a (fun k => hBs k r a)).trans ?_
    rw [hlen]; exact hlam
  have h1 := SelC.cost_tupG_le _ fun r => SelC.cost_tupG_le _ fun a => hP r a
  have h2 := SelC.cost_tupG_le _ fun r => SelC.cost_tupG_le _ fun a => hM r a
  simp only [rowsC, cost_bind, cost_tick, cost_pure]
  unfold cRows
  omega

/-! ### The structured cost -/

/-- At the candidate order, with run extras `Cc`: `A_Sharp.cSeedG` with `4(2n+1)` runs and the row search. -/
def cSeedR (n β s Cc : ℕ) : ℕ :=
  cPre n + cParam n β + cParamN n β s + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + cRows n s + 2 * (2 * (2 * n + 1)) * (cRunD n β s + Cc)

/-- **At the candidate order**: `cSeedR … cXTwo`. -/
theorem cost_runSeedN3_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (runSeedN3 B' σ).cost ≤ cSeedR n (betaW B') (Nat.size (maxAbs B'))
      (cXTwo n (betaW B') (Nat.size (maxAbs B'))) := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeedN3, Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_rowsC_le B' σ
  have h4 : ∀ rows : Option (Fin n × Fin n), (runRows (companionAt B' σ)
      (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B')) rows).cost ≤ 2 * (2 * (2 * n + 1)) *
        (cRunD n (betaW B') (Nat.size (maxAbs B')) + cXTwo n (betaW B') (Nat.size (maxAbs B'))) := by
    intro rows
    cases rows with
    | none => simp [runRows]
    | some rr =>
      have h := cost_anyL_le (choicesR n rr.1 rr.2) (runOneN2 (companionAt B' σ)
        (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
          (Nat.size (maxAbs B')))
        (cRunD n (betaW B') (Nat.size (maxAbs B')) + cXTwo n (betaW B') (Nat.size (maxAbs B')))
        (fun ch hch => cost_runOneN2_le hU _ (choicesR_sub hch))
      rw [length_choicesR] at h
      exact h
  have h5 := h4 (rowsC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
    (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val
  unfold cSeedR; omega

/-- **The wild branch, structured**: SELECT plus `cSeedR … cXTwo`. -/
theorem cost_decidePWN3_le (B' : Mat n) :
    (decidePWN3 B').cost ≤ SelC.SelP n (Nat.size (maxAbs B')) +
      cSeedR n (betaW B') (Nat.size (maxAbs B')) (cXTwo n (betaW B') (Nat.size (maxAbs B'))) := by
  simp only [decidePWN3, cost_bind, SelC.val_candidatesC]
  refine Nat.add_le_add (SelC.cost_candidatesC_le B') ?_
  have h := cost_anyL_le (candidates B') (runSeedN3 B')
    (cSeedR n (betaW B') (Nat.size (maxAbs B')) (cXTwo n (betaW B') (Nat.size (maxAbs B'))))
    (fun σ _ => cost_runSeedN3_le B' σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length *
        cSeedR n (betaW B') (Nat.size (maxAbs B')) (cXTwo n (betaW B') (Nat.size (maxAbs B'))) := h
    _ ≤ 1 * cSeedR n (betaW B') (Nat.size (maxAbs B')) (cXTwo n (betaW B') (Nat.size (maxAbs B'))) :=
        Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

/-! ### Powers of `Z` -/

/-- **The row search as a power**: `cRows ≤ 262156 Z²¹` (`sigP ≤ 2¹⁷ (n+1)¹⁶ (s+1)³`). -/
lemma cRows_le {n s Z : ℕ} (hs : n + s + 3 ≤ Z) : cRows n s ≤ 262156 * Z ^ 21 := by
  have hZ1 : 1 ≤ Z := by omega
  have hn : n ≤ Z := by omega
  have hsig : SelC.sigP n s ≤ 131072 * Z ^ 19 := by
    refine (SelC.sigP_le n s).trans ?_
    calc 2 ^ 17 * (n + 1) ^ 16 * (s + 1) ^ 3 ≤ 2 ^ 17 * Z ^ 16 * Z ^ 3 := by
          gcongr
          · omega
          · omega
      _ = 131072 * Z ^ 19 := by ring
  have hnn : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn hn
  have hadj : SelC.adjTick n ≤ 3 * Z ^ 2 := by
    unfold SelC.adjTick
    calc n * (2 * n + 1) ≤ Z * (3 * Z) := Nat.mul_le_mul hn (by omega)
      _ = 3 * Z ^ 2 := by ring
  have hrow : SelC.rowTick n ≤ 4 * Z ^ 2 := by
    unfold SelC.rowTick
    have : 2 * n * n = 2 * (n * n) := by ring
    have : n ≤ Z ^ 2 := hn.trans (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num))
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have e1 : n * (n * (SelC.adjTick n + SelC.sigP n s)) ≤ Z ^ 2 * (3 * Z ^ 2 + 131072 * Z ^ 19) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul hnn (by omega)
  have g1 : Z ^ 2 * (3 * Z ^ 2 + 131072 * Z ^ 19) = 3 * Z ^ 4 + 131072 * Z ^ 21 := by ring
  have g2 : Z ^ 2 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : Z ^ 4 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  unfold cRows
  omega

/-- **At the candidate order, as a power**: `cSeedR ≤ 94057·10¹⁵ Z⁵⁴ + 8 Z Cc` (`4(2n+1) ≤ 8Z` runs of
`≤ 11757·10¹⁵ Z⁵³ + Cc`). -/
theorem PH.cSeedRC {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) (Cc : ℕ) :
    cSeedR n β s Cc ≤ 94057 * 10 ^ 15 * Z ^ 54 + 8 * (Z * Cc) := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.cRunDC hs
  have hch : 2 * (2 * (2 * n + 1)) ≤ 8 * Z := by omega
  have hmain : 2 * (2 * (2 * n + 1)) * (cRunD n β s + Cc) ≤ 94056 * 10 ^ 15 * Z ^ 54 + 8 * (Z * Cc) := by
    calc _ ≤ (8 * Z) * (11757 * 10 ^ 15 * Z ^ 53 + Cc) := Nat.mul_le_mul hch (by omega)
      _ = 94056 * 10 ^ 15 * Z ^ 54 + 8 * (Z * Cc) := by ring
  have hE : (DecideW.ePhi n β).size + 1 ≤ 2 * Z ^ 2 := by
    have h1 := size_le_t2 h.ePhi_lt
    have h2 := h.nbn
    have : 2 ≤ Z * Z := by nlinarith
    rw [sq]; omega
  have hn1 := h.n1Z
  have hE2 : 384 * (n + 1) ^ 8 * ((DecideW.ePhi n β).size + 1) ^ 2 +
      576 * (n + 1) ^ 8 * ((DecideW.ePhi n β).size + 1) ^ 2 ≤ 3840 * Z ^ 12 := by
    calc _ ≤ 384 * Z ^ 8 * (2 * Z ^ 2) ^ 2 + 576 * Z ^ 8 * (2 * Z ^ 2) ^ 2 := by gcongr
      _ = 3840 * Z ^ 12 := by ring
  have hpre : cPre n ≤ 7 * Z ^ 4 := by
    unfold cPre
    calc 3 * n * n + n * (2 * n * n + 2 * n * n * n) ≤ 3 * Z * Z + Z * (2 * Z * Z + 2 * Z * Z * Z) := by gcongr
      _ = 3 * Z ^ 2 + 2 * Z ^ 3 + 2 * Z ^ 4 := by ring
      _ ≤ 7 * Z ^ 4 := by
          have : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          omega
  have hpar : cParam n β ≤ 500 * Z ^ 6 := by
    unfold cParam xW bnW
    have h1 := h.bs; have h2 := h.fuel
    have h3 : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have g1 : Z ^ 2 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g3 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
    omega
  have hparN : cParamN n β s ≤ 500 * Z ^ 6 := by
    unfold cParamN
    have h1 := h.xw'
    have g3 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
    have g4 : 46656 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 0) (k := 6) (by norm_num)
    omega
  have hrows := cRows_le hs
  unfold cSeedR
  have g1 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 6 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2' : Z ^ 12 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : 1679616 * Z ^ 21 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 21) (k := 29) (by norm_num)
  have g4 : Z ^ 29 ≤ Z ^ 54 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at hmain ⊢
  omega

/-- **The wild branch with the rows computed once is polynomial**: for `n ≥ 3`,
`(decidePWN3 B').cost ≤ 9406·10¹⁶ Z⁵⁴`, `Z = n + size (maxAbs B') + 3` (vs `10584·10¹⁶ Z⁵⁶` for `decidePWN2`). -/
theorem cost_decidePWN3_sharp (B' : Mat n) (hn : 3 ≤ n) :
    (decidePWN3 B').cost ≤ 9406 * 10 ^ 16 * (n + Nat.size (maxAbs B') + 3) ^ 54 := by
  have h1 := cost_decidePWN3_le B'
  have hb := size_betaW_le B'
  set s := Nat.size (maxAbs B') with hsdef
  set Z := n + s + 3 with hZdef
  clear_value Z s
  have hβ1 : 1 ≤ betaW B' := le_max_left _ _
  have h : PH n (betaW B') Z := ⟨hn, hβ1, by omega⟩
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have h2 := h.cSeedRC (s := s) hZdef.ge (cXTwo n (betaW B') s)
  have hX := h.cXTwoB (s := s) hZdef.ge
  have hX3 : 8 * (Z * cXTwo n (betaW B') s) ≤ 1283000000000 * Z ^ 54 := by
    have hp : 279936 * Z ^ 47 ≤ Z ^ 54 := by simpa using pw6 hZ6 (i := 47) (k := 54) (by norm_num)
    calc 8 * (Z * cXTwo n (betaW B') s) ≤ 8 * (Z * (44880000000000000 * Z ^ 46)) := by
          have : cXTwo n (betaW B') s ≤ 44880000000000000 * Z ^ 46 := by norm_num at hX; exact hX
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = 359040000000000000 * Z ^ 47 := by ring
      _ ≤ 1283000000000 * (279936 * Z ^ 47) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 1283000000000 * Z ^ 54 := Nat.mul_le_mul_left _ hp
  have h3 : SelC.SelP n s ≤ 524288 * Z ^ 21 := by
    refine (SelC.SelP_le n s).trans ?_
    calc 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
          gcongr
          · omega
          · omega
      _ = 524288 * Z ^ 21 := by ring
  have g1 : 1679616 * Z ^ 21 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 21) (k := 29) (by norm_num)
  have g2 : Z ^ 29 ≤ Z ^ 54 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at h2 ⊢
  omega

/-! ### The connected case and the components -/

theorem cost_decideConnN3_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN3 B).cost ≤ PW m (Nat.size (maxAbs B))) (B : Mat n) :
    (decideConnN3 B).cost ≤ PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B)) := by
  unfold decideConnN3
  split_ifs with hn
  · simp
  · rw [cost_bind]
    have h1 := cost_decideUnitC_le B
    have h2 := hPW B (by omega)
    split_ifs <;> simp <;> omega

theorem cost_decideCompN3_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN3 B).cost ≤ PW m (Nat.size (maxAbs B)))
    (hmono : ∀ {m m' s s' : ℕ}, m ≤ m' → s ≤ s' → PW m s ≤ PW m' s') :
    ∀ (n : ℕ) (B : Mat n), (decideCompN3 n B).cost ≤
      n * ((n + 1) ^ 4 + PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B
  cases n with
  | zero => rw [decideCompN3, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [decideCompN3]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hsC := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0))
    have hsD := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0)ᶜ)
    have hmC : (Comp.vlist (Comp.closure B 0)).length ≤ n + 1 := by
      rw [Comp.length_vlist]; simpa using Finset.card_le_univ (Comp.closure B 0)
    have hmD := Comp.length_compl_lt B
    have hconn : (decideConnN3 (Comp.subM B (Comp.closure B 0))).cost ≤
        PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B)) := by
      have h1 := cost_decideConnN3_le PW hPW (Comp.subM B (Comp.closure B 0))
      have e1 := PU_mono hmC hsC
      have e2 := hmono hmC hsC
      omega
    have hrec : (decideCompN3 _ (Comp.subM B (Comp.closure B 0)ᶜ)).cost ≤ n * ((n + 1 + 1) ^ 4 +
        PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) := by
      refine (ih _ hmD _).trans ?_
      have : (Comp.vlist (Comp.closure B 0)ᶜ).length ≤ n := by omega
      gcongr
      · exact PU_mono (by omega) hsD
      · exact hmono (by omega) hsD
    have hK : (n + 1) * ((n + 1 + 1) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) =
        (n + 2) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B)) +
          n * ((n + 1 + 1) ^ 4 + PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B))) := by
      ring
    rw [hK]
    omega

end QuiverMutation.E2E.A
