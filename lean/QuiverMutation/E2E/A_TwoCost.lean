import QuiverMutation.E2E.A_TwoDecide
import QuiverMutation.E2E.A_SharpC

/-!
# E2E (A2): the cost of `decidePolyN2`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A2). One run of `runOneN2` costs the descent part `cRunD n β s` of
`decidePolyN` (start, `NN n s + 2` macro-steps with the entry check) plus the extras `cXTwo n β s`: the sign query
`ψ(w) > 0`, the validity check before every macro-step (`cValid n CoN`: `2n + 3n²` sign queries and `O(n⁴)` steps)
and the two-test certificate (`cCertTwo`: `tri_order`, the reordered Gram matrix, `n` closures, the PSD test, `n`
sign queries). So the seed cost is `A_Sharp`'s `cSeedG n β s (cXTwo n β s)` and `A_SharpC`'s constants apply:

* `PH.cXTwo`: `cXTwo ≤ 4488·10¹³ Z⁴⁶` (dominant: `(NN + 2) · 5 n² CoN ≤ 140197561 Z¹¹ · 320055001 Z³⁵`);
* **`cost_decidePWN2_sharp`**: `(decidePWN2 B').cost ≤ 10584·10¹⁶ Z⁵⁶` for `n ≥ 3`, `Z = n + size (maxAbs B') + 3`
  (`PH.cSeedGC`: `105814·10¹⁵ Z⁵⁶ + 9 Z³ cXTwo`);
* `cost_decideConnN2_le`, `cost_decideCompN2_le`: the connected case and the components, as `A_DecideCost`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The structured cost -/

/-- The steps of the two-test certificate with `Co` per sign query. -/
def cCertTwo (n Co : ℕ) : ℕ := cTri n + (cTwoX n + n * Co)

theorem cost_certTwoC_le (U : Mat n) (Ol : RawO n) {Co : ℕ} (hO : ∀ k, (Ol.lin (simple k)).cost ≤ Co)
    (Γ : Fin n → Vec n) : (certTwoC U Ol Γ).cost ≤ cCertTwo n Co := by
  unfold certTwoC cCertTwo
  simp only [cost_bind, cost_tick]
  split
  · simp
  · simp only [cost_bind, cost_tick]
    split_ifs
    · simp only [cost_bind, cost_pure, tupC]
      have : ∑ k, (Ol.lin (simple k)).cost ≤ n * Co := by
        calc ∑ k, (Ol.lin (simple k)).cost ≤ ∑ _k : Fin n, Co := Finset.sum_le_sum fun k _ => hO k
          _ = n * Co := by simp
      omega
    · simp

/-- **The extras of one run**: the start check, the validity checks of `NN n s + 2` macro-steps, the
certificate. -/
def cXTwo (n β s : ℕ) : ℕ := CoN n β + ((NN n s + 2) * cValid n (CoN n β) + cCertTwo n (CoN n β))

lemma small_simple_VN (β : ℕ) (k : Fin n) : Small (VN n β) (simple k) := fun i => by
  have := one_le_VN n β
  simp only [simple, Pi.single_apply]; split_ifs <;> (simp; try omega)

/-- **One run**: `cRunD n β s + cXTwo n β s`. -/
theorem cost_runOneN2_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (s : ℕ)
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOneN2 U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β s
      ch).cost ≤ cRunD n β s + cXTwo n β s := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 with hO
  have hlin : ∀ v : Vec n, Small (VN n β) v → (O.lin v).cost ≤ CoN n β :=
    fun v hv => cost_rawO_lin_V hU hε' hj v hv
  have hquad : ∀ x y a b : Vec n, Small (VN n β) x → Small (VN n β) y → Small (VN n β) a →
      Small (VN n β) b → (O.quad x y a b).cost ≤ CoN n β :=
    fun x y a b hx hy ha hb => cost_rawO_quad_V hU hε' hj x y a b hx hy ha hb
  have hstart : (tupC fun a => normPosC O (simple a)).cost ≤ n * (CoN n β + n) := by
    simp only [tupC]
    calc ∑ a, (normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoN n β + n) :=
          Finset.sum_le_sum fun a _ => cost_normPosC O hlin (small_simple_VN β a)
      _ = n * (CoN n β + n) := by simp
  have hA := abs_add_transpose_le hU
  set Γ0 := (tupC fun a => normPosC O (simple a)).val with hΓ0
  have hw : Small 1 (fun a => Γ0 a a) := fun a => by
    simp only [hΓ0, tupC]; exact small_normPosC O a
  have hsw : (O.lin fun a => Γ0 a a).cost ≤ CoN n β := hlin _ (hw.mono (one_le_VN n β))
  have hV1 : DW n β * EW n β + 2 ^ XW n β * 1 ≤ VN n β := by
    have h1 := bin_le_VJ n (aW β) (EW n β) (XW n β) (DW n β) 1
    have h2 : EW n β ≤ E2 n (aW β) (EW n β) (XW n β) :=
      (E_le_E1 _ _ _).trans ((E1_le_Ee _ _ _ _).trans (Ee_le_E2 _ _ _ _))
    have h3 : DW n β * EW n β ≤ DW n β * E2 n (aW β) (EW n β) (XW n β) := Nat.mul_le_mul_left _ h2
    unfold VN; omega
  have hV2 : qV n 0 (EW n β) ≤ VN n β := by
    refine le_trans ?_ (qV_le_VJ n (aW β) (EW n β) (XW n β) (DW n β) 1)
    unfold qV; exact Nat.mul_le_mul_right _ (by simp)
  have hlam : ∀ k, ((lamO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      β ch.1).lin (simple k)).cost ≤ CoN n β := fun k => by
    unfold lamO
    exact cost_rawO_lin_V hU (by norm_num) (Nat.zero_le _) _ (small_simple_VN β k)
  have hrun := cost_runWildC2_le (A := U + Uᵀ) (O := O) (D := DW n β) (w := fun a => Γ0 a a) (X := XW n β)
    (E := EW n β) (cert := certTwoC U (lamO (LinAlg.berk n (reflProd (U + Uᵀ) simple))
      (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β ch.1))
    (fun c hc => cost_validC_le O hw hV1 hV2 hlin hc)
    (fun c hc => cost_jumpC_leS O hlin hquad hA hw le_rfl hc)
    (fun Γ => cost_certTwoC_le U _ hlam Γ) (fuelN n s) (ginit Γ0)
  rw [fuelN_def] at hrun
  have e : (NN n s + 2) * (n * n + cValid n (CoN n β) + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β)) =
      (NN n s + 2) * (n * n + cJumpS n (aW β) (EW n β) (XW n β) (CoN n β)) +
        (NN n s + 2) * cValid n (CoN n β) := by ring
  rw [e] at hrun
  simp only [runOneN2, Costed.cost_bind, ← hO]
  rw [← hΓ0]
  unfold cRunD cXTwo
  split_ifs
  · rw [fuelN_def] at *
    omega
  · simp only [cost_pure]; omega

/-- At the candidate order: `A_Sharp`'s `cSeedG` with the extras `cXTwo` in place of the certificate. -/
theorem cost_runSeedN2_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (runSeedN2 B' σ).cost ≤ cSeedG n (betaW B') (Nat.size (maxAbs B'))
      (cXTwo n (betaW B') (Nat.size (maxAbs B'))) := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeedN2, Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_anyL_le (choices n) (runOneN2 (companionAt B' σ)
    (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
    (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B')))
    (cRunD n (betaW B') (Nat.size (maxAbs B')) + cXTwo n (betaW B') (Nat.size (maxAbs B')))
    (fun ch hch => cost_runOneN2_le hU _ hch)
  rw [length_choices] at h3
  unfold cSeedG; omega

/-- **The wild branch, structured**: SELECT plus `cSeedG … cXTwo`. -/
theorem cost_decidePWN2_le (B' : Mat n) :
    (decidePWN2 B').cost ≤ SelC.SelP n (Nat.size (maxAbs B')) +
      cSeedG n (betaW B') (Nat.size (maxAbs B')) (cXTwo n (betaW B') (Nat.size (maxAbs B'))) := by
  simp only [decidePWN2, cost_bind, SelC.val_candidatesC]
  refine Nat.add_le_add (SelC.cost_candidatesC_le B') ?_
  have h := cost_anyL_le (candidates B') (runSeedN2 B')
    (cSeedG n (betaW B') (Nat.size (maxAbs B')) (cXTwo n (betaW B') (Nat.size (maxAbs B'))))
    (fun σ _ => cost_runSeedN2_le B' σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length *
        cSeedG n (betaW B') (Nat.size (maxAbs B')) (cXTwo n (betaW B') (Nat.size (maxAbs B'))) := h
    _ ≤ 1 * cSeedG n (betaW B') (Nat.size (maxAbs B')) (cXTwo n (betaW B') (Nat.size (maxAbs B'))) :=
        Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

/-! ### Powers of `Z` -/

section Bounds

variable {β Z : ℕ} (h : PH n β Z)
include h

/-- The validity check: `n² + cValid ≤ 320055017 Z³⁵`… in the form `cValid ≤ 320055001 Z³⁵`. -/
lemma PH.cValidTwo : cValid n (CoN n β) ≤ 320055001 * Z ^ 35 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hCo := h.CoNC
  have h1 : cValid n (CoN n β) ≤ 16 * Z ^ 4 + 5 * (Z ^ 2 * CoN n β) := by
    unfold cValid
    have hZZ : n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
    calc n * (2 * n * n + 4 * n + 2 * CoN n β) + n * (n * (4 * n * n + 6 * n + 3 * CoN n β)) ≤
        Z * (2 * Z * Z + 4 * Z + 2 * CoN n β) + Z * (Z * (4 * Z * Z + 6 * Z + 3 * CoN n β)) := by gcongr
      _ = 2 * Z ^ 3 + 4 * Z ^ 2 + 2 * (Z * CoN n β) + 4 * Z ^ 4 + 6 * Z ^ 3 + 3 * (Z ^ 2 * CoN n β) := by ring
      _ ≤ 16 * Z ^ 4 + 5 * (Z ^ 2 * CoN n β) := by
          have g1 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g2 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have g3 : Z * CoN n β ≤ Z ^ 2 * CoN n β :=
            Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right hZ1 (show 1 ≤ 2 by norm_num))
          omega
  have h2 : Z ^ 2 * CoN n β ≤ 64011000 * Z ^ 35 := by
    calc Z ^ 2 * CoN n β ≤ Z ^ 2 * (64011000 * Z ^ 33) := Nat.mul_le_mul_left _ hCo
      _ = 64011000 * Z ^ 35 := by ring
  have g4 : Z ^ 4 ≤ Z ^ 35 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g5 : 16 * Z ^ 4 ≤ Z ^ 35 := by
    have := pw6 hZ6 (i := 4) (k := 35) (by norm_num); norm_num at this ⊢; omega
  omega

/-- The certificate: `cCertTwo ≤ 131308960 Z³⁴` (the PSD test `(n+1)¹² 231¹⁰ ≤ 3286944 Z³⁴` and `n` queries). -/
lemma PH.certTwoB : cCertTwo n (CoN n β) ≤ 131308960 * Z ^ 34 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hn2 : n + 2 ≤ Z := by have := h.n3Z; omega
  have hn1 := h.n1Z
  have hCo := h.CoNC
  have hpsd : psdCost n ≤ 3286944 * Z ^ 34 := by
    unfold psdCost
    have h1 : (n + 1) ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left hn1 12
    have h2 : 6 ^ 22 * Z ^ 12 ≤ Z ^ 34 := pw6 hZ6 (i := 12) (k := 34) (by norm_num)
    calc (n + 1) ^ 12 * 231 ^ 10 ≤ Z ^ 12 * 231 ^ 10 := Nat.mul_le_mul_right _ h1
      _ ≤ Z ^ 12 * (3286944 * 6 ^ 22) := Nat.mul_le_mul_left _ (by norm_num)
      _ = 3286944 * (6 ^ 22 * Z ^ 12) := by ring
      _ ≤ 3286944 * Z ^ 34 := Nat.mul_le_mul_left _ h2
  have hq : n * CoN n β ≤ 64011000 * Z ^ 34 := by
    calc n * CoN n β ≤ Z * (64011000 * Z ^ 33) := Nat.mul_le_mul hnZ hCo
      _ = 64011000 * Z ^ 34 := by ring
  have hsmall : cTri n + 4 * n * n * n + n * (n + 2) ^ 4 + 2 * n * n ≤ 20 * Z ^ 5 := by
    unfold cTri
    calc 4 * n * n * n + n * (n * n + n) + 2 * n * n + 4 * n * n * n + n * (n + 2) ^ 4 + 2 * n * n ≤
        4 * Z * Z * Z + Z * (Z * Z + Z) + 2 * Z * Z + 4 * Z * Z * Z + Z * Z ^ 4 + 2 * Z * Z := by gcongr
      _ = 9 * Z ^ 3 + 5 * Z ^ 2 + Z ^ 5 := by ring
      _ ≤ 20 * Z ^ 5 := by
          have : Z ^ 2 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have : Z ^ 3 ≤ Z ^ 5 := Nat.pow_le_pow_right hZ1 (by norm_num)
          omega
  have g1 : 20 * Z ^ 5 ≤ 960 * Z ^ 34 := by
    have : Z ^ 5 ≤ Z ^ 34 := Nat.pow_le_pow_right hZ1 (by norm_num)
    omega
  unfold cCertTwo cTwoX
  omega

/-- **The extras of one run**: `cXTwo ≤ 4488·10¹³ Z⁴⁶`. -/
theorem PH.cXTwoB {s : ℕ} (hs : n + s + 3 ≤ Z) : cXTwo n β s ≤ 4488 * 10 ^ 13 * Z ^ 46 := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hNN := NN_le_C hs hZ6
  have hV := h.cValidTwo
  have hC := h.certTwoB
  have hCo := h.CoNC
  have hM : (NN n s + 2) * cValid n (CoN n β) ≤ 44870930526052561 * Z ^ 46 := by
    calc _ ≤ (140197561 * Z ^ 11) * (320055001 * Z ^ 35) := Nat.mul_le_mul hNN hV
      _ = 44870930526052561 * Z ^ 46 := by ring
  have g1 : Z ^ 33 ≤ Z ^ 34 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : 6 ^ 12 * Z ^ 34 ≤ Z ^ 46 := pw6 hZ6 (i := 34) (k := 46) (by norm_num)
  unfold cXTwo
  norm_num at g2 ⊢
  omega

end Bounds

/-- **The wild branch with the two-test certificate is polynomial**: for `n ≥ 3`,
`(decidePWN2 B').cost ≤ 10584·10¹⁶ Z⁵⁶`, `Z = n + size (maxAbs B') + 3`. -/
theorem cost_decidePWN2_sharp (B' : Mat n) (hn : 3 ≤ n) :
    (decidePWN2 B').cost ≤ 10584 * 10 ^ 16 * (n + Nat.size (maxAbs B') + 3) ^ 56 := by
  have h1 := cost_decidePWN2_le B'
  have hb := size_betaW_le B'
  set s := Nat.size (maxAbs B') with hsdef
  set Z := n + s + 3 with hZdef
  clear_value Z s
  have hβ1 : 1 ≤ betaW B' := le_max_left _ _
  have h : PH n (betaW B') Z := ⟨hn, hβ1, by omega⟩
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have h2 := h.cSeedGC (s := s) hZdef.ge (cXTwo n (betaW B') s)
  have hX := h.cXTwoB (s := s) hZdef.ge
  have hX3 : 9 * (Z ^ 3 * cXTwo n (betaW B') s) ≤ 1443000000000000 * Z ^ 56 := by
    have hp : 279936 * Z ^ 49 ≤ Z ^ 56 := by simpa using pw6 hZ6 (i := 49) (k := 56) (by norm_num)
    calc 9 * (Z ^ 3 * cXTwo n (betaW B') s) ≤ 9 * (Z ^ 3 * (44880000000000000 * Z ^ 46)) := by
          have : cXTwo n (betaW B') s ≤ 44880000000000000 * Z ^ 46 := by norm_num at hX; exact hX
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = 403920000000000000 * Z ^ 49 := by ring
      _ ≤ 1443000000000000 * (279936 * Z ^ 49) := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 1443000000000000 * Z ^ 56 := Nat.mul_le_mul_left _ hp
  have h3 : SelC.SelP n s ≤ 524288 * Z ^ 21 := by
    refine (SelC.SelP_le n s).trans ?_
    calc 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
          gcongr
          · omega
          · omega
      _ = 524288 * Z ^ 21 := by ring
  have g1 : 1679616 * Z ^ 21 ≤ Z ^ 29 := by simpa using pw6 hZ6 (i := 21) (k := 29) (by norm_num)
  have g2 : Z ^ 29 ≤ Z ^ 56 := Nat.pow_le_pow_right hZ1 (by norm_num)
  norm_num at h2 ⊢
  omega

/-! ### The connected case and the components -/

theorem cost_decideConnN2_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN2 B).cost ≤ PW m (Nat.size (maxAbs B))) (B : Mat n) :
    (decideConnN2 B).cost ≤ PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B)) := by
  unfold decideConnN2
  split_ifs with hn
  · simp
  · rw [cost_bind]
    have h1 := cost_decideUnitC_le B
    have h2 := hPW B (by omega)
    split_ifs <;> simp <;> omega

theorem cost_decideCompN2_le (PW : ℕ → ℕ → ℕ)
    (hPW : ∀ {m : ℕ} (B : Mat m), 3 ≤ m → (decidePWN2 B).cost ≤ PW m (Nat.size (maxAbs B)))
    (hmono : ∀ {m m' s s' : ℕ}, m ≤ m' → s ≤ s' → PW m s ≤ PW m' s') :
    ∀ (n : ℕ) (B : Mat n), (decideCompN2 n B).cost ≤
      n * ((n + 1) ^ 4 + PU n (Nat.size (maxAbs B)) + PW n (Nat.size (maxAbs B))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B
  cases n with
  | zero => rw [decideCompN2, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [decideCompN2]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hsC := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0))
    have hsD := Nat.size_le_size (Comp.maxAbs_subM_le B (Comp.closure B 0)ᶜ)
    have hmC : (Comp.vlist (Comp.closure B 0)).length ≤ n + 1 := by
      rw [Comp.length_vlist]; simpa using Finset.card_le_univ (Comp.closure B 0)
    have hmD := Comp.length_compl_lt B
    have hconn : (decideConnN2 (Comp.subM B (Comp.closure B 0))).cost ≤
        PU (n + 1) (Nat.size (maxAbs B)) + PW (n + 1) (Nat.size (maxAbs B)) := by
      have h1 := cost_decideConnN2_le PW hPW (Comp.subM B (Comp.closure B 0))
      have e1 := PU_mono hmC hsC
      have e2 := hmono hmC hsC
      omega
    have hrec : (decideCompN2 _ (Comp.subM B (Comp.closure B 0)ᶜ)).cost ≤ n * ((n + 1 + 1) ^ 4 +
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
