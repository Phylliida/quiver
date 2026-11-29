import QuiverMutation.CheckRoot
import QuiverMutation.RootTestPoly
import QuiverMutation.SelectCost

/-!
# `decidePW` with the fast root test: a polynomial cost

`decidePW' B'` is `SelC.decidePWS B'` (that is `DecideW.decidePW` with the SELECT stage charged) with the checker
`checkC'` (`CheckRoot.lean`, the fast root test `RootTest.rootTestC`) in place of `checkC`. The layers `tryG'`,
`searchC'`, `certStageC'`, `runOne'`, `runSeed'` are those of `DecideWild.lean` with the new checker.

* `val_decidePW'`: `(decidePW' B').val = (decidePW B').val`, so `decidePW_sound` / `decidePW_complete` transfer
  (`decidePW'_sound`, `decidePW'_complete`);
* `cost_decidePW'_le`: `(decidePW' B').cost ≤ SelP n s + costW' n β` (structured), and
  `costW'_split : costW' n β = costP n β + rootW' n β · RP n (size (capW n β))`;
* **`cost_decidePW'_poly`**: `(decidePW' B').cost ≤ PolW' n s`,
  `PolW' n s = 2^19 (n+1)^18 (s+1)^3 + (n+s+3)^269 + (n+s+3)^122`, `s = size (maxAbs B')`.
-/

namespace QuiverMutation

open Matrix Costed

variable {n : ℕ}

namespace DecideW

/-! ### The layers with the fast checker -/

/-- `tryG` with `checkC'`. -/
def tryG' (U B0 R : Mat n) (g : ℤ) : Costed Bool := do
  tick (2 * n * n)
  let r : Fin n → Vec n := fun k => g • fun i => R i k
  checkC' ⟨B0, r ∘ partPerm (fun k => Nonneg (r k)), partPerm (fun k => Nonneg (r k))⟩ (Uᵀ - U)

/-- `searchC` with `tryG'`. -/
def searchC' (U B0 Pinv : Mat n) (Xc : ℕ) : ℕ → Mat n → Costed Bool
  | f, M => do
    tick (2 * n * n * n + n * n)
    if ∀ i j, |(Pinv * M) i j| ≤ (Xc : ℤ) then do
      let b1 ← tryG' U B0 (Pinv * M) 1
      let b2 ← tryG' U B0 (Pinv * M) (-1)
      if b1 || b2 then pure true
      else match f with
        | 0 => pure false
        | f + 1 => do
          tick (2 * n * n * n)
          searchC' U B0 Pinv Xc f (M * M)
    else pure false

/-- `certStageC` with `searchC'`. -/
def certStageC' (U Φ : Mat n) (Xc fuel : ℕ) (Γ : Fin n → Vec n) : Costed Bool := do
  tick (cTri n)
  match UserImpl.tri_order (Matrix.of Γ * U * (Matrix.of Γ)ᵀ) with
  | none => pure false
  | some l => do
    tick (4 * n * n * n)
    let P := colMat fun a => Γ (l.getD a.val a)
    let Ginv ← neumannC (Pᵀ * U * P)
    tick (4 * n * n * n + n * n)
    searchC' U (quiverOfGram (Pᵀ * U * P)) (Ginv * (Pᵀ * U)) Xc fuel Φ

/-- `runOne` with `certStageC'`. -/
def runOne' (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed Bool := do
  let O := rawO fch (Sb n β) Bs ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2
  let Γ0 ← tupC fun a => Accel.normPosC O (simple a)
  let res ← Accel.accelC O (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O S y (xW n β))
    (Accel.capOK (eW n β)) (eW n β) (ubW n β) (budW n β) Finset.univ Γ0
  match res with
  | none => pure false
  | some p => certStageC' U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) p.1.1

/-- `runSeed` with `runOne'`. -/
def runSeed' (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed Bool := do
  tick (cPre n + cParam n (betaW B'))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  anyL (choices n) (runOne' U fch Bs (betaW B'))

end DecideW

/-- **The decision procedure on connected wild inputs with the fast root test** (SELECT charged). -/
def decidePW' (B' : Mat n) : Costed Bool :=
  SelC.candidatesC B' >>= fun cs => DecideW.anyL cs (DecideW.runSeed' B')

namespace DecideW

/-! ### Same answers -/

lemma val_anyL_congr {α : Type} (l : List α) {p q : α → Costed Bool} (h : ∀ a, (p a).val = (q a).val) :
    (anyL l p).val = (anyL l q).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [anyL, val_bind, h a]
    split_ifs
    · rfl
    · exact ih

lemma val_tryG' (U B0 R : Mat n) (g : ℤ) : (tryG' U B0 R g).val = (tryG U B0 R g).val := by
  simp only [tryG', tryG, val_bind, val_checkC']

lemma val_searchC' (U B0 Pinv : Mat n) (Xc : ℕ) :
    ∀ f M, (searchC' U B0 Pinv Xc f M).val = (searchC U B0 Pinv Xc f M).val := by
  intro f
  induction f with
  | zero =>
    intro M
    simp only [searchC', searchC, val_bind]
    split_ifs with h1
    · simp only [val_bind, val_tryG']
    · rfl
  | succ f ih =>
    intro M
    simp only [searchC', searchC, val_bind]
    split_ifs with h1
    · simp only [val_bind, val_tryG']
      split_ifs
      · rfl
      · simp only [val_bind, ih]
    · rfl

lemma val_certStageC' (U Φ : Mat n) (Xc fuel : ℕ) (Γ : Fin n → Vec n) :
    (certStageC' U Φ Xc fuel Γ).val = (certStageC U Φ Xc fuel Γ).val := by
  simp only [certStageC', certStageC, val_bind]
  split
  · rename_i h; simp only [h]
  · rename_i l h; simp only [h, val_bind, val_searchC']

lemma val_runOne' (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : (runOne' U fch Bs β ch).val = (runOne U fch Bs β ch).val := by
  simp only [runOne', runOne, val_bind]
  split
  · rename_i h; simp only [h]
  · rename_i p h; simp only [h]; exact val_certStageC' _ _ _ _ _

lemma val_runSeed' (B' : Mat n) (σ : Equiv.Perm (Fin n)) : (runSeed' B' σ).val = (runSeed B' σ).val := by
  simp only [runSeed', runSeed, val_bind]
  exact val_anyL_congr _ fun ch => val_runOne' _ _ _ _ ch

end DecideW

/-- **`decidePW'` answers like `decidePW`.** -/
theorem val_decidePW' (B' : Mat n) : (decidePW' B').val = (DecideW.decidePW B').val := by
  simp only [decidePW', val_bind, SelC.val_candidatesC, DecideW.decidePW]
  exact DecideW.val_anyL_congr _ fun σ => DecideW.val_runSeed' B' σ

/-- **Soundness** (transferred from `decidePW_sound`). -/
theorem decidePW'_sound {B' : Mat n} (hB' : IsSkew B') (h : (decidePW' B').val = true) :
    MutationAcyclic B' :=
  DecideW.decidePW_sound hB' (by rwa [← val_decidePW'])

/-- **Completeness** (transferred from `decidePW_complete`). -/
theorem decidePW'_complete {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B') : (decidePW' B').val = true := by
  rw [val_decidePW']
  exact DecideW.decidePW_complete hB' hconn' hskew hup hconn hwild sd hks

namespace DecideW

/-! ### The cost, structured -/

/-- One sign with the fast checker. -/
def cTry' (n Xc : ℕ) : ℕ := cTry n 0 + n * RootTest.RP n (Nat.size Xc)

lemma cost_tryG'_le {U B0 R : Mat n} {Xc : ℕ} (hR : ∀ i j, |R i j| ≤ (Xc : ℤ)) {g : ℤ}
    (hg : g = 1 ∨ g = -1) : (tryG' U B0 R g).cost ≤ cTry' n Xc := by
  simp only [tryG', Costed.cost_bind, cost_tick]
  have hr : ((fun k => g • fun i => R i k) ∘ partPerm (fun k => Nonneg (g • fun i => R i k))) ∈
      matBox n Xc := by
    rw [mem_matBox]; intro a i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rcases hg with rfl | rfl
    · simpa using hR _ _
    · simpa using hR _ _
  have := cost_checkC'_le (⟨B0, (fun k => g • fun i => R i k) ∘
    partPerm (fun k => Nonneg (g • fun i => R i k)), partPerm fun k => Nonneg (g • fun i => R i k)⟩ :
      Certificate n) (Uᵀ - U) hr
  unfold cTry' cTry; simp only [mul_zero, zero_mul, add_zero]; omega

/-- The doubling search with `f` doublings. -/
def cSearch' (n Xc f : ℕ) : ℕ := (f + 1) * (2 * n * n * n + n * n + 2 * cTry' n Xc + 2 * n * n * n)

lemma cost_searchC'_le {U B0 Pinv : Mat n} {Xc : ℕ} :
    ∀ (f : ℕ) (M : Mat n), (searchC' U B0 Pinv Xc f M).cost ≤ cSearch' n Xc f := by
  intro f
  induction f with
  | zero =>
    intro M
    simp only [searchC', Costed.cost_bind, cost_tick]
    split_ifs with h1
    · simp only [Costed.cost_bind]
      have e1 := cost_tryG'_le (U := U) (B0 := B0) h1 (Or.inl rfl)
      have e2 := cost_tryG'_le (U := U) (B0 := B0) h1 (Or.inr rfl)
      split_ifs <;> simp only [Costed.cost_pure] <;> unfold cSearch' <;> omega
    · simp only [Costed.cost_pure]; unfold cSearch'; omega
  | succ f ih =>
    intro M
    simp only [searchC', Costed.cost_bind, cost_tick]
    split_ifs with h1
    · simp only [Costed.cost_bind]
      have e1 := cost_tryG'_le (U := U) (B0 := B0) h1 (Or.inl rfl)
      have e2 := cost_tryG'_le (U := U) (B0 := B0) h1 (Or.inr rfl)
      have e3 := ih (M * M)
      split_ifs
      · simp only [Costed.cost_pure]; unfold cSearch' at *; nlinarith
      · simp only [Costed.cost_bind, cost_tick]; unfold cSearch' at *; nlinarith
    · simp only [Costed.cost_pure]; unfold cSearch'
      have h2 := Nat.le_mul_of_pos_left (2 * n * n * n + n * n + 2 * cTry' n Xc + 2 * n * n * n)
        (show 0 < f + 1 + 1 by omega)
      omega

/-- The certificate stage. -/
def cCert' (n Xc f : ℕ) : ℕ :=
  cTri n + 4 * n * n * n + (n * (2 * n * n * n + 2 * n * n) + n * n) + (4 * n * n * n + n * n) +
    cSearch' n Xc f

lemma cost_certStageC'_le (U Φ : Mat n) (Xc f : ℕ) (Γ : Fin n → Vec n) :
    (certStageC' U Φ Xc f Γ).cost ≤ cCert' n Xc f := by
  simp only [certStageC', Costed.cost_bind, cost_tick]
  split
  · simp only [Costed.cost_pure]; unfold cCert'; omega
  · simp only [Costed.cost_bind, cost_tick, neumannC, Costed.cost_pure, Costed.val_bind, Costed.val_pure]
    rename_i l _
    have := cost_searchC'_le (U := U)
      (B0 := quiverOfGram ((colMat fun a => Γ (l.getD a.val a))ᵀ * U * colMat fun a => Γ (l.getD a.val a)))
      (Pinv := geomS (1 - (colMat fun a => Γ (l.getD a.val a))ᵀ * U * colMat fun a => Γ (l.getD a.val a)) n *
        ((colMat fun a => Γ (l.getD a.val a))ᵀ * U)) (Xc := Xc) f Φ
    unfold cCert'; omega

/-- One run. -/
def cRun' (n β : ℕ) : ℕ :=
  n * (CoW n β + n) +
    Accel.cIter n (CoW n β) (eW n β) (Affine.CFPS n (Nat.size (aW β)) (Nat.size (eW n β)) (xW n β) (CoW n β))
      (ubW n β) * ((budW n β + 1) * (n + 1) + n) +
    cCert' n (capW n β) (fuelW n β)

lemma cost_runOne'_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ))
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOne' U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β
      ch).cost ≤ cRun' n β := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 with hO
  have hlin : ∀ v : Vec n, Accel.Small (VW n β) v → (O.lin v).cost ≤ CoW n β :=
    fun v hv => cost_rawO_lin hU hε' hj v hv
  have hquad : ∀ x y a b : Vec n, Accel.Small (VW n β) x → Accel.Small (VW n β) y → Accel.Small (VW n β) a →
      Accel.Small (VW n β) b → (O.quad x y a b).cost ≤ CoW n β :=
    fun x y a b hx hy ha hb => cost_rawO_quad hU hε' hj x y a b hx hy ha hb
  have hstart : (tupC fun a => Accel.normPosC O (simple a)).cost ≤ n * (CoW n β + n) := by
    simp only [tupC]
    calc ∑ a, (Accel.normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoW n β + n) :=
          Finset.sum_le_sum fun a _ => Accel.cost_normPosC O hlin (fun i => by
            have := one_le_VW n β
            simp only [simple, Pi.single_apply]; split_ifs <;> (simp; try omega))
      _ = n * (CoW n β + n) := by simp
  have hacc := Accel.cost_accelC_affFS O (A := U + Uᵀ) (a := aW β) (E := eW n β) (X := xW n β)
    (abs_add_transpose_le hU) hlin hquad (by unfold VW; omega) (by unfold VW; omega) (ubW n β) (budW n β)
    Finset.univ (tupC fun a => Accel.normPosC O (simple a)).val
  rw [Finset.card_univ, Fintype.card_fin] at hacc
  have hcert := fun Γ => cost_certStageC'_le U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) Γ
  simp only [runOne', Costed.cost_bind, ← hO]
  split
  · simp only [Costed.cost_pure]; unfold cRun'; omega
  · rename_i p _
    have := hcert p.1.1
    unfold cRun'; omega

/-- At the candidate order. -/
def cSeed' (n β : ℕ) : ℕ :=
  cPre n + cParam n β + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + 576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    n * (n * (2 * (2 * (2 * n + 1)))) * cRun' n β

lemma cost_runSeed'_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) : (runSeed' B' σ).cost ≤ cSeed' n (betaW B') := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeed', Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_anyL_le (choices n) (runOne' (companionAt B' σ)
    (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
    (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B'))
    (cRun' n (betaW B')) (fun ch hch => cost_runOne'_le hU hch)
  rw [length_choices] at h3
  unfold cSeed'; omega

/-- The structured bound of everything after SELECT. -/
def costW' (n β : ℕ) : ℕ := cSeed' n β

/-- The multiplier of the root tests: the number of certificate checks times `n`. -/
def rootW' (n β : ℕ) : ℕ := n * (n * (2 * (2 * (2 * n + 1)))) * ((fuelW n β + 1) * (2 * n))

/-- **`costW' = costP + rootW' · RP`**: the polynomial part of `DecideWildPoly` plus the root tests. -/
lemma costW'_split (n β : ℕ) :
    costW' n β = costP n β + rootW' n β * RootTest.RP n (Nat.size (capW n β)) := by
  unfold costW' cSeed' costP rootW' cRun' cRunP cCert' cCert cSearch' cSearch cTry'
  ring

end DecideW

/-- **The cost of `decidePW'`, structured**: SELECT plus `costW'`. -/
theorem cost_decidePW'_le (B' : Mat n) :
    (decidePW' B').cost ≤ SelC.SelP n (Nat.size (maxAbs B')) + DecideW.costW' n (DecideW.betaW B') := by
  simp only [decidePW', cost_bind, SelC.val_candidatesC]
  refine Nat.add_le_add (SelC.cost_candidatesC_le B') ?_
  have h := DecideW.cost_anyL_le (candidates B') (DecideW.runSeed' B') (DecideW.cSeed' n (DecideW.betaW B'))
    (fun σ _ => DecideW.cost_runSeed'_le B' σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length * DecideW.cSeed' n (DecideW.betaW B') := h
    _ ≤ 1 * DecideW.cSeed' n (DecideW.betaW B') := Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

/-! ### The closed form -/

namespace DecideW

section Bounds

variable {n β Z : ℕ} (hZ : 2 ≤ Z) (hZ3 : 3 ≤ Z) (hnZ : n + 2 ≤ Z) (hsb : Nat.size β + 1 ≤ Z)
include hZ hZ3 hnZ hsb

/-- `rootW' n β ≤ Z^17`. -/
theorem rootW'_le : rootW' n β ≤ Z ^ 17 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hfuel, -⟩ := param_bounds hZ hZ3 hnZ hsb
  have en : n ≤ Z ^ 1 := by rw [pow_one]; omega
  have e2 : 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have e1 : 1 ≤ Z ^ 0 := by simp
  have g1 : 2 * n + 1 ≤ Z ^ 2 := hq_aux hnZ
  have hNch : n * (n * (2 * (2 * (2 * n + 1)))) ≤ Z ^ 6 :=
    Pw hZ (Pm hZ en (Pm hZ en (Pm hZ e2 (Pm hZ e2 g1))))
  unfold rootW'
  exact Pw hZ (Pm hZ hNch (Pm hZ (Pa hZ hfuel e1) (Pm hZ e2 en)))

omit hZ3 in
/-- The root tests on rows capped by `capW`: `RP n (size capW) ≤ Z^105`. -/
theorem RP_capW_le : RootTest.RP n (Nat.size (capW n β)) ≤ Z ^ 105 := by
  have hS : Nat.size (capW n β) ≤ Z ^ 15 := size_of_L hZ (capW_le hZ hnZ hsb)
  have en2 : n + 2 ≤ Z ^ 1 := by rw [pow_one]; omega
  have hY : n + Nat.size (capW n β) + 2 ≤ Z ^ 16 := by
    have := Pa hZ en2 hS
    calc n + Nat.size (capW n β) + 2 = (n + 2) + Nat.size (capW n β) := by ring
      _ ≤ Z ^ (max 1 15 + 1) := this
      _ = Z ^ 16 := by norm_num
  have h1 : (n + 2) ^ 57 ≤ Z ^ 57 := Nat.pow_le_pow_left hnZ 57
  have h2 : (n + Nat.size (capW n β) + 2) ^ 3 ≤ Z ^ 48 := Pw hZ (Ppow hZ 3 hY)
  calc RootTest.RP n (Nat.size (capW n β)) ≤ (n + 2) ^ 57 * (n + Nat.size (capW n β) + 2) ^ 3 :=
        RootTest.RP_le _ _
    _ ≤ Z ^ 57 * Z ^ 48 := Nat.mul_le_mul h1 h2
    _ = Z ^ 105 := by rw [← pow_add]

end Bounds

end DecideW

/-- **The explicit polynomial**: `2^19 (n+1)^18 (s+1)^3` for SELECT, `(n+s+3)^269` for everything else except the
root tests, `(n+s+3)^122` for the root tests (`s` the bit size of the input). -/
def PolW' (n s : ℕ) : ℕ := 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 + (n + s + 3) ^ 269 + (n + s + 3) ^ 122

set_option exponentiation.threshold 300 in
/-- **The cost of `decidePW'` is polynomial in `n` and the bit size of the input.** -/
theorem cost_decidePW'_poly (B' : Mat n) : (decidePW' B').cost ≤ PolW' n (Nat.size (maxAbs B')) := by
  have h1 := DecideW.size_betaW_le B'
  have h2 := DecideW.one_le_size_betaW B'
  set Z := n + Nat.size (DecideW.betaW B') + 2 with hZdef
  set Z' := n + Nat.size (maxAbs B') + 3 with hZ'def
  have hZZ : Z ≤ Z' := by omega
  have hZ : 2 ≤ Z := by omega
  have hZ3 : 3 ≤ Z := by omega
  have hnZ : n + 2 ≤ Z := by omega
  have hsb : Nat.size (DecideW.betaW B') + 1 ≤ Z := by omega
  have hP := DecideW.costP_decidePW_le B'
  rw [← hZ'def] at hP
  have hR := DecideW.rootW'_le hZ hZ3 hnZ hsb (n := n)
  have hRP := DecideW.RP_capW_le hZ hnZ hsb (n := n)
  have hSel := SelC.SelP_le n (Nat.size (maxAbs B'))
  refine (cost_decidePW'_le B').trans ?_
  rw [DecideW.costW'_split]
  unfold PolW'
  rw [← hZ'def]
  have e1 : DecideW.rootW' n (DecideW.betaW B') * RootTest.RP n (Nat.size (DecideW.capW n (DecideW.betaW B'))) ≤
      Z' ^ 122 :=
    calc _ ≤ Z ^ 17 * Z ^ 105 := Nat.mul_le_mul hR hRP
      _ = Z ^ 122 := by rw [← pow_add]
      _ ≤ Z' ^ 122 := Nat.pow_le_pow_left hZZ 122
  omega

end QuiverMutation
