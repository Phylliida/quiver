import QuiverMutation.DecideWildCert
import QuiverMutation.SelectStage
import QuiverMutation.OracleData
import QuiverMutation.ExactCost
import QuiverMutation.AccelCostF
import QuiverMutation.LinAlg.CharpolyCost

/-!
# The decision procedure on connected wild inputs

`decidePW B' : Costed Bool` (computable). For the candidate order `σ` of SELECT (`candidates`, at most one):
1. `U = U(B', σ)`, `Φ = reflProd (U + Uᵀ)`, `fch = charpoly Φ` (Berkowitz, `LinAlg.berkC`) and the adjugate data
   `Bs` of `adj(XI − Φ)` (`LinAlg.adjC`);
2. for each of the `4 n² (2n+1)` choices of rows `r₊, r₋`, signs `σ, ε` and grid index `j ≤ 2n`: the exact
   oracle of `σ ψ_j` (`Exact.rawOracle`, or its negation) with the bracket `[0, S]`, `S = Sb n β`;
3. the computable ACCEL-R (`Accel.accelC` with the fueled affine macro) from `normPos ψ (e_a)`, with the
   closed-form fuel `X`, cap `E`, reduction bound `Ub` and budget;
4. on the output `Γ''`: the triangular order of `UserImpl.tri_order`, `P = colMat (Γ'' ∘ π)`, the Gram matrix
   `G = Pᵀ U P`, its inverse by the Neumann series, `P⁻¹ = G⁻¹ Pᵀ U`;
5. the capped doubling search `m = 1, 2, 4, …, 2^{size mStar}`: `c^m` by squaring, the rows
   `g P⁻¹ c^m e_k` (`g = ±1`), aborting when an entry exceeds `capW = (Λ² cCⁿ)² BnC`; the certificate
   `⟨quiverOfGram G, rows ∘ τ, τ⟩` with `τ` the stable partition by sign; the checker `checkC` against
   `Uᵀ − U = relabel σ B'`.

`β = max 1 (maxAbs B')` bounds the companion `U`.

Main results (standard axioms only):
* `decidePW_sound`: for skew `B'`, a `true` answer means `MutationAcyclic B'` (the checker validates the
  certificate against `Uᵀ − U = relabel σ B'`);
* `decidePW_complete`: for skew connected `B'` with `mutateSeq ks B⁰ = relabel π B'`, `B⁰` connected wild acyclic
  upper labelled skew with spectral data, the answer is `true` (`select_stage`, `cert_stage_alg`,
  `check_reorder`, the doubling search reaching some `m = 2^i ≤ 2 m₀`).
* The cost: `DecideWildCost.cost_decidePW_le` (structured) and `DecideWildPoly.cost_decidePW_poly` (closed form,
  polynomial except for the root descents inside `checkC`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace DecideW

/-! ### Costed helpers -/

/-- The first element of `l` passing the costed test (`true` if some does). -/
def anyL {α : Type} : List α → (α → Costed Bool) → Costed Bool
  | [], _ => pure false
  | a :: l, p => do
    let b ← p a
    if b then pure true else anyL l p

lemma val_anyL {α : Type} (l : List α) (p : α → Costed Bool) :
    (anyL l p).val = true ↔ ∃ a ∈ l, (p a).val = true := by
  induction l with
  | nil => simp [anyL]
  | cons a l ih =>
    simp only [anyL, Costed.val_bind]
    by_cases ha : (p a).val = true
    · simp [ha]
    · simp only [ha, Bool.false_eq_true, if_false, ih, List.mem_cons]
      constructor
      · rintro ⟨b, hb, h⟩; exact ⟨b, Or.inr hb, h⟩
      · rintro ⟨b, rfl | hb, h⟩
        · exact absurd h ha
        · exact ⟨b, hb, h⟩

lemma cost_anyL_le {α : Type} (l : List α) (p : α → Costed Bool) (c : ℕ)
    (h : ∀ a ∈ l, (p a).cost ≤ c) : (anyL l p).cost ≤ l.length * c := by
  induction l with
  | nil => simp [anyL]
  | cons a l ih =>
    simp only [anyL, Costed.cost_bind, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    split_ifs
    · simp only [Costed.cost_pure]; nlinarith
    · nlinarith

/-- A tuple of costed values, all computed. -/
def tupC {α : Type} (f : Fin n → Costed α) : Costed (Fin n → α) :=
  ⟨fun a => (f a).val, ∑ a, (f a).cost⟩

/-! ### Parameters (functions of `n` and `β = max 1 (maxAbs B')`) -/

/-- The bound `β ≥ |U|` of the companion. -/
def betaW (B' : Mat n) : ℕ := max 1 (maxAbs B')

/-- The entry bound of the pairing `U + Uᵀ`. -/
def aW (β : ℕ) : ℕ := 2 * β

/-- The entry bound of `Φ = reflProd (U + Uᵀ)`. -/
def ePhi (n β : ℕ) : ℕ := (n * (1 + aW β)) ^ n

/-- The oracle's bracket bound `S ≥ rowS Φ`. -/
def Sb (n β : ℕ) : ℕ := n * ePhi n β + 1

/-- The entry bound of the adjugate data. -/
def betaB (n β : ℕ) : ℕ := (2 * (n + 1) * (ePhi n β + 1)) ^ n

/-- The closed-form cap `BnC`. -/
def bnW (n β : ℕ) : ℕ := Caps.BnC n β

/-- The fuel of the affine macro (`BnC ≤ 2^X`). -/
def xW (n β : ℕ) : ℕ := Nat.size (bnW n β)

/-- The entry cap of ACCEL-R. -/
def eW (n β : ℕ) : ℕ := bnW n β * (n.factorial * (max 1 (bnW n β)) ^ n)

/-- The bound on PSD macros per reduction. -/
def ubW (n β : ℕ) : ℕ := Accel.ubd n (bnW n β)

/-- The budget of macro-steps. -/
def budW (n β : ℕ) : ℕ := n * xW n β + n * (ubW n β + 1) * (n * xW n β + 1)

/-- The entry cap of the certificate rows, `(Λ² cCⁿ)² BnC`. -/
def capW (n β : ℕ) : ℕ := (Caps.LamN n β ^ 2 * cCN n β ^ n) ^ 2 * bnW n β

/-- The number of doublings: `m` runs through `1, 2, …, 2^{size mStar}`. -/
def fuelW (n β : ℕ) : ℕ := Nat.size (CertStage.mStar n β)

/-- The exponent `q = 2n + 1` of the grid. -/
def qW (n : ℕ) : ℕ := 2 * n + 1

/-! ### The certificate stage -/

/-- One sign `g`: the rows `g · R e_k`, the stable partition `τ` by sign, and the checker. -/
def tryG (U B0 R : Mat n) (g : ℤ) : Costed Bool := do
  tick (2 * n * n)
  let r : Fin n → Vec n := fun k => g • fun i => R i k
  checkC ⟨B0, r ∘ partPerm (fun k => Nonneg (r k)), partPerm (fun k => Nonneg (r k))⟩ (Uᵀ - U)

/-- **The capped doubling search.** At `M = c^m`: the rows `R = P⁻¹ M` (`2n³`), the cap test (`n²`), both signs,
and, if neither passes and fuel is left, `M ↦ M²` (`2n³`). -/
def searchC (U B0 Pinv : Mat n) (Xc : ℕ) : ℕ → Mat n → Costed Bool
  | f, M => do
    tick (2 * n * n * n + n * n)
    if ∀ i j, |(Pinv * M) i j| ≤ (Xc : ℤ) then do
      let b1 ← tryG U B0 (Pinv * M) 1
      let b2 ← tryG U B0 (Pinv * M) (-1)
      if b1 || b2 then pure true
      else match f with
        | 0 => pure false
        | f + 1 => do
          tick (2 * n * n * n)
          searchC U B0 Pinv Xc f (M * M)
    else pure false

/-- `Σ_{k<m} N^k` by Horner's rule. -/
def geomS (N : Mat n) : ℕ → Mat n
  | 0 => 0
  | m + 1 => 1 + N * geomS N m

/-- The inverse of an upper unitriangular `G` by the Neumann series `Σ_{k<n} (1 − G)^k` (`n` products). -/
def neumannC (G : Mat n) : Costed (Mat n) := do
  tick (n * (2 * n * n * n + 2 * n * n) + n * n)
  pure (geomS (1 - G) n)

/-- The steps of the Gram matrix `Γ U Γᵀ` (`4n³`) and of `tri_order` (`n` rounds of `n²` candidate tests and
a minimum, then the final `n²` test). -/
def cTri (n : ℕ) : ℕ := 4 * n * n * n + n * (n * n + n) + 2 * n * n

/-- **The certificate stage** on the output `Γ` of ACCEL-R. -/
def certStageC (U Φ : Mat n) (Xc fuel : ℕ) (Γ : Fin n → Vec n) : Costed Bool := do
  tick (cTri n)
  match UserImpl.tri_order (Matrix.of Γ * U * (Matrix.of Γ)ᵀ) with
  | none => pure false
  | some l => do
    tick (4 * n * n * n)
    let P := colMat fun a => Γ (l.getD a.val a)
    let Ginv ← neumannC (Pᵀ * U * P)
    tick (4 * n * n * n + n * n)
    searchC U (quiverOfGram (Pᵀ * U * P)) (Ginv * (Pᵀ * U)) Xc fuel Φ

/-! ### One run of ACCEL-R -/

/-- The raw exact oracle of `σ ψ_j` (`σ = sg`), bracket `[0, S]`. -/
def rawO (fch : List ℤ) (S : ℕ) (Bs : List (Mat n)) (rp rm : Fin n) (sg ε : ℤ) (j : ℕ) : Accel.RawO n :=
  if sg = 1 then Exact.rawOracle fch n (qW n) (S : ℚ) 0 (S : ℚ) Bs rp rm ε j
  else Accel.RawO.neg (Exact.rawOracle fch n (qW n) (S : ℚ) 0 (S : ℚ) Bs rp rm ε j)

/-- The choices `(r₊, r₋, σ, ε, j)`. -/
def choices (n : ℕ) : List (Fin n × Fin n × ℤ × ℤ × ℕ) :=
  (List.finRange n).flatMap fun rp => (List.finRange n).flatMap fun rm =>
    [(1 : ℤ), -1].flatMap fun sg => [(1 : ℤ), -1].flatMap fun ε =>
      (List.range (2 * n + 1)).map fun j => (rp, rm, sg, ε, j)

/-- **One run**: the oracle, the normalized start `normPos ψ e_a`, ACCEL-R, and the certificate stage. -/
def runOne (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed Bool := do
  let O := rawO fch (Sb n β) Bs ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2
  let Γ0 ← tupC fun a => Accel.normPosC O (simple a)
  let res ← Accel.accelC O (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O S y (xW n β))
    (Accel.capOK (eW n β)) (eW n β) (ubW n β) (budW n β) Finset.univ Γ0
  match res with
  | none => pure false
  | some p => certStageC U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) p.1.1

/-- The steps of `U`, `U + Uᵀ` and `Φ` (`n` reflections of `n²` entries each, multiplied in at `2n³`). -/
def cPre (n : ℕ) : ℕ := 3 * n * n + n * (2 * n * n + 2 * n * n * n)

/-- The steps of the parameters: `maxAbs B'` (`n²`); the closed forms `BnC`, `mStar`, `capW`, `ePhi`, `Sb`,
`betaB`, `eW`, `budW` (a bounded number of factorials and powers with exponents `≤ n + 1`, by repeated
multiplication: `200 (n + 1)`); `Nat.size` and `Nat.log 2` of `BnC`, `231 BnC` and `mStar` by halving
(`4 xW + 4 fuelW`). -/
def cParam (n β : ℕ) : ℕ := n * n + 200 * (n + 1) + 4 * xW n β + 4 * fuelW n β

/-- **At the candidate order `σ`.** -/
def runSeed (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed Bool := do
  tick (cPre n + cParam n (betaW B'))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  anyL (choices n) (runOne U fch Bs (betaW B'))

/-- **The decision procedure for connected wild inputs.** -/
def decidePW (B' : Mat n) : Costed Bool :=
  anyL (candidates B') (runSeed B')

/-! ### Soundness -/

/-- Some certificate for `Uᵀ − U` passes the checker. -/
def Accepts (U : Mat n) : Prop := ∃ c : Certificate n, c.check (Uᵀ - U) = true

lemma tryG_sound {U B0 R : Mat n} {g : ℤ} (h : (tryG U B0 R g).val = true) : Accepts U := by
  simp only [tryG, Costed.val_bind, val_checkC] at h
  exact ⟨_, h⟩

lemma searchC_sound {U B0 Pinv : Mat n} {Xc : ℕ} :
    ∀ (f : ℕ) (M : Mat n), (searchC U B0 Pinv Xc f M).val = true → Accepts U := by
  intro f
  induction f with
  | zero =>
    intro M h
    simp only [searchC, Costed.val_bind] at h
    by_cases h1 : ∀ i j, |(Pinv * M) i j| ≤ (Xc : ℤ)
    · rw [if_pos h1] at h
      simp only [Costed.val_bind] at h
      by_cases h2 : ((tryG U B0 (Pinv * M) 1).val || (tryG U B0 (Pinv * M) (-1)).val) = true
      · rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
        · exact tryG_sound h3
        · exact tryG_sound h3
      · rw [if_neg h2] at h; simp at h
    · rw [if_neg h1] at h; simp at h
  | succ f ih =>
    intro M h
    simp only [searchC, Costed.val_bind] at h
    by_cases h1 : ∀ i j, |(Pinv * M) i j| ≤ (Xc : ℤ)
    · rw [if_pos h1] at h
      simp only [Costed.val_bind] at h
      by_cases h2 : ((tryG U B0 (Pinv * M) 1).val || (tryG U B0 (Pinv * M) (-1)).val) = true
      · rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
        · exact tryG_sound h3
        · exact tryG_sound h3
      · rw [if_neg h2] at h; simp only [Costed.val_bind] at h; exact ih _ h
    · rw [if_neg h1] at h; simp at h

lemma certStageC_sound {U Φ : Mat n} {Xc fuel : ℕ} {Γ : Fin n → Vec n}
    (h : (certStageC U Φ Xc fuel Γ).val = true) : Accepts U := by
  simp only [certStageC, Costed.val_bind] at h
  split at h
  · simp at h
  · simp only [Costed.val_bind] at h
    exact searchC_sound _ _ h

lemma runOne_sound {U : Mat n} {fch : List ℤ} {Bs : List (Mat n)} {β : ℕ}
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (h : (runOne U fch Bs β ch).val = true) : Accepts U := by
  simp only [runOne, Costed.val_bind] at h
  split at h
  · simp at h
  · exact certStageC_sound h

lemma runSeed_sound {B' : Mat n} {σ : Equiv.Perm (Fin n)} (h : (runSeed B' σ).val = true) :
    Accepts (companionAt B' σ) := by
  simp only [runSeed, Costed.val_bind] at h
  obtain ⟨ch, -, hch⟩ := (val_anyL _ _).1 h
  exact runOne_sound hch

/-- `Uᵀ − U = relabel σ B'` for `U = U(B', σ)`. -/
lemma transpose_sub_companionAt {B' : Mat n} (hB' : IsSkew B') (σ : Equiv.Perm (Fin n)) :
    (companionAt B' σ)ᵀ - companionAt B' σ = relabel σ B' :=
  UserImpl.transpose_sub_companion (fun i j => by simp only [relabel_apply]; exact hB' _ _)

/-- **Soundness.** A `true` answer is correct (for skew `B'`). -/
theorem decidePW_sound {B' : Mat n} (hB' : IsSkew B') (h : (decidePW B').val = true) :
    MutationAcyclic B' := by
  obtain ⟨σ, -, hσ⟩ := (val_anyL _ _).1 h
  obtain ⟨c, hc⟩ := runSeed_sound hσ
  rw [transpose_sub_companionAt hB'] at hc
  have h1 := Certificate.mutationAcyclic_of_check hc
  have h2 := mutationAcyclic_relabel h1 σ.symm
  have e : relabel σ.symm (relabel σ B') = B' := by
    ext i j; simp [relabel_apply]
  rwa [e] at h2

/-! ### The inverse of the Gram matrix -/

lemma geomS_eq (N : Mat n) : ∀ m, geomS N m = ∑ k ∈ Finset.range m, N ^ k
  | 0 => by simp [geomS]
  | m + 1 => by
    rw [geomS, geomS_eq N m, Finset.mul_sum, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']

/-- Powers of a strictly upper triangular matrix. -/
lemma pow_strictUpper_apply {N : Mat n} (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), j.val < i.val + k → (N ^ k) i j = 0
  | 0, i, j, h => by
    rw [pow_zero, one_apply_ne]
    intro e; subst e; omega
  | k + 1, i, j, h => by
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.val < i.val + k
    · rw [pow_strictUpper_apply hN k i l hl, zero_mul]
    · rw [hN l j (by rw [Fin.le_def]; omega), mul_zero]

lemma one_sub_pow_eq_zero {G : Mat n} (hG : IsUnitri G) : (1 - G) ^ n = 0 := by
  have hN : ∀ i j : Fin n, j ≤ i → (1 - G) i j = 0 := by
    intro i j hji
    rcases eq_or_lt_of_le hji with e | hlt
    · subst e; simp [hG.diag]
    · rw [sub_apply, one_apply_ne (ne_of_gt hlt), hG.lower i j hlt, sub_zero]
  ext i j
  rw [pow_strictUpper_apply hN n i j (by omega), zero_apply]

/-- **The Neumann series inverts an upper unitriangular matrix.** -/
lemma geomS_mul {G : Mat n} (hG : IsUnitri G) : geomS (1 - G) n * G = 1 := by
  have h := geom_sum_mul_neg (1 - G) n
  rw [one_sub_pow_eq_zero hG, sub_zero, sub_sub_cancel] at h
  rw [geomS_eq]; exact h

/-- **`G⁻¹ Pᵀ U = P⁻¹`** for `G = Pᵀ U P` upper unitriangular. -/
lemma neumann_inv {U P : Mat n} (hG : IsUnitri (Pᵀ * U * P)) :
    geomS (1 - Pᵀ * U * P) n * (Pᵀ * U) = P⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [Matrix.mul_assoc]
  exact geomS_mul hG

/-! ### The doubling search, completeness -/

lemma mul_apply_eq_mulVec_simple (A C : Mat n) (i k : Fin n) :
    (A * C) i k = (A *ᵥ (C *ᵥ simple k)) i := by
  rw [mulVec_mulVec]; simp [mulVec, dotProduct, simple, Pi.single_apply]

lemma coxPow_one {U : Mat n} (hU : IsUnitri U) : coxPow hU 1 = reflProd (U + Uᵀ) simple := by
  simp [coxPow, coxUnit]

lemma coxPow_two_mul {U : Mat n} (hU : IsUnitri U) (m : ℕ) :
    coxPow hU ((2 * m : ℕ) : ℤ) = coxPow hU (m : ℤ) * coxPow hU (m : ℤ) := by
  simp only [coxPow]
  rw [← Units.val_mul, ← _root_.zpow_add]
  congr 2; push_cast; ring

/-- **The value of `tryG`** at `R = P⁻¹ c^m`: the checker on `cert U P hU g m (certTau …)`. -/
lemma tryG_val {U P : Mat n} (hU : IsUnitri U) (m : ℕ) (g : ℤ) :
    (tryG U (quiverOfGram (Pᵀ * U * P)) (P⁻¹ * coxPow hU (m : ℤ)) g).val =
      (CertStage.cert U P hU g m (certTau U P hU g m)).check (Uᵀ - U) := by
  have hr : (fun k => g • fun i => (P⁻¹ * coxPow hU (m : ℤ)) i k) =
      fun k => g • (P⁻¹ *ᵥ (coxPow hU (m : ℤ) *ᵥ simple k)) := by
    funext k; congr 1; funext i; exact mul_apply_eq_mulVec_simple _ _ i k
  simp only [tryG, Costed.val_bind, val_checkC]
  have key : ∀ r : Fin n → Vec n, r = (fun k => g • (P⁻¹ *ᵥ (coxPow hU (m : ℤ) *ᵥ simple k))) →
      (Certificate.mk (quiverOfGram (Pᵀ * U * P)) (r ∘ partPerm (fun k => Nonneg (r k)))
        (partPerm (fun k => Nonneg (r k)))).check (Uᵀ - U) =
      (CertStage.cert U P hU g m (certTau U P hU g m)).check (Uᵀ - U) := by
    rintro r rfl; rfl
  exact key _ hr

/-- **Completeness of the doubling search**: if at some level `i ≤ f` (exponent `2^{e+i}`) one of the signs
passes, and the cap test passes at all levels up to `i`, the search returns `true`. -/
lemma searchC_complete {U B0 Pinv : Mat n} (hU : IsUnitri U) {Xc : ℕ} :
    ∀ (f e : ℕ), (∃ i ≤ f, (∀ i' ≤ i, ∀ a b,
        |(Pinv * coxPow hU ((2 ^ (e + i') : ℕ) : ℤ)) a b| ≤ (Xc : ℤ)) ∧
      ((tryG U B0 (Pinv * coxPow hU ((2 ^ (e + i) : ℕ) : ℤ)) 1).val = true ∨
        (tryG U B0 (Pinv * coxPow hU ((2 ^ (e + i) : ℕ) : ℤ)) (-1)).val = true)) →
      (searchC U B0 Pinv Xc f (coxPow hU ((2 ^ e : ℕ) : ℤ))).val = true := by
  intro f
  induction f with
  | zero =>
    rintro e ⟨i, hi, hcap, hpass⟩
    obtain rfl : i = 0 := by omega
    have hc0 := hcap 0 le_rfl
    simp only [add_zero] at hc0 hpass
    simp only [searchC, Costed.val_bind]
    rw [if_pos hc0]
    simp only [Costed.val_bind]
    have : ((tryG U B0 (Pinv * coxPow hU ((2 ^ e : ℕ) : ℤ)) 1).val ||
        (tryG U B0 (Pinv * coxPow hU ((2 ^ e : ℕ) : ℤ)) (-1)).val) = true := by
      rcases hpass with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
    rw [if_pos this]; rfl
  | succ f ih =>
    rintro e ⟨i, hi, hcap, hpass⟩
    simp only [searchC, Costed.val_bind]
    have hc0 := hcap 0 (Nat.zero_le _)
    simp only [add_zero] at hc0
    rw [if_pos hc0]
    simp only [Costed.val_bind]
    by_cases h2 : ((tryG U B0 (Pinv * coxPow hU ((2 ^ e : ℕ) : ℤ)) 1).val ||
        (tryG U B0 (Pinv * coxPow hU ((2 ^ e : ℕ) : ℤ)) (-1)).val) = true
    · rw [if_pos h2]; rfl
    · rw [if_neg h2]
      simp only [Costed.val_bind]
      have hsq : coxPow hU ((2 ^ e : ℕ) : ℤ) * coxPow hU ((2 ^ e : ℕ) : ℤ) =
          coxPow hU ((2 ^ (e + 1) : ℕ) : ℤ) := by
        rw [← coxPow_two_mul, pow_succ, mul_comm]
      rw [hsq]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exfalso; apply h2
        simp only [add_zero] at hpass
        rcases hpass with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        refine ih (e + 1) ⟨i', by omega, fun i'' hi'' => ?_, ?_⟩
        · have := hcap (i'' + 1) (by omega)
          rwa [show e + (i'' + 1) = e + 1 + i'' by ring] at this
        · rwa [show e + (i' + 1) = e + 1 + i' by ring] at hpass

/-! ### The certificate stage, completeness -/

lemma getD_ofFn_perm (π : Equiv.Perm (Fin n)) (a : Fin n) : (List.ofFn π).getD a.val a = π a := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

/-- **Completeness of the certificate stage.** If an order `π'` of `Γ` has an upper unitriangular obtuse Gram
matrix, `P'⁻¹` maps real roots to real roots, and at the level `i ≤ fuel` of the doubling search the facts of
`check_of_signs` hold for a sign `g`, with the cap test passing at all levels up to `i`, then the certificate
stage returns `true`. -/
theorem certStageC_complete {U : Mat n} (hU : IsUnitri U) {Xc fuel : ℕ} {Γ : Fin n → Vec n}
    {π' : Equiv.Perm (Fin n)}
    (hG1' : IsUnitri ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')))
    (hG2' : ∀ a b, a < b → ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')) a b ≤ 0)
    (hRR' : ∀ v, IsRealRoot (U + Uᵀ) v →
      IsRealRoot (cartan (quiverOfGram ((colMat (Γ ∘ π'))ᵀ * U * colMat (Γ ∘ π')))) ((colMat (Γ ∘ π'))⁻¹ *ᵥ v))
    {i : ℕ} (hi : i ≤ fuel)
    (hcap : ∀ i' ≤ i, ∀ a b, |((colMat (Γ ∘ π'))⁻¹ * coxPow hU ((2 ^ i' : ℕ) : ℤ)) a b| ≤ (Xc : ℤ))
    {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hne' : ∀ k, (colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU ((2 ^ i : ℕ) : ℤ) *ᵥ simple k) ≠ 0)
    (hsc' : ∀ k, Nonneg ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU ((2 ^ i : ℕ) : ℤ) *ᵥ simple k)) ∨
      Nonpos ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPow hU ((2 ^ i : ℕ) : ℤ) *ᵥ simple k)))
    (hst' : StOk U (fun k => if Nonneg (g • ((colMat (Γ ∘ π'))⁻¹ *ᵥ
      (coxPow hU ((2 ^ i : ℕ) : ℤ) *ᵥ simple k))) then 1 else -1)) :
    (certStageC U (reflProd (U + Uᵀ) simple) Xc fuel Γ).val = true := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (UserImpl.tri_order_complete_gram ⟨π', hG1', hG2'⟩)
  obtain ⟨π, hπl, hG1, hG2⟩ := UserImpl.tri_order_sound_gram hl
  have hP : (colMat fun a => Γ (l.getD a.val a)) = colMat (Γ ∘ π) := by
    congr 1; funext a; rw [← hπl, getD_ofFn_perm]; rfl
  simp only [certStageC, Costed.val_bind, hl, hP, neumannC, Costed.val_pure]
  rw [neumann_inv hG1, ← coxPow_one hU, show (1 : ℤ) = ((2 ^ 0 : ℕ) : ℤ) by norm_num]
  refine searchC_complete hU fuel 0 ⟨i, hi, fun i' hi' a b => ?_, ?_⟩
  · rw [zero_add, mul_apply_eq_mulVec_simple, inv_reorder hU hG1' hG1, Function.comp_apply,
      ← mul_apply_eq_mulVec_simple]
    exact hcap i' hi' _ _
  · rw [zero_add]
    rcases hg with rfl | rfl
    · left
      rw [tryG_val]
      exact check_reorder hU hG1' hRR' _ 1 (Or.inl rfl) hne' hsc' hst' hG1 hG2
    · right
      rw [tryG_val]
      exact check_reorder hU hG1' hRR' _ (-1) (Or.inr rfl) hne' hsc' hst' hG1 hG2

/-! ### Entry bounds of the data -/

lemma abs_companionAt_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) (i k : Fin n) :
    |companionAt B' σ i k| ≤ (betaW B' : ℤ) := by
  have hm := abs_le_maxAbs B' (σ i) (σ k)
  have h1 : (maxAbs B' : ℤ) ≤ betaW B' := by unfold betaW; push_cast; exact le_max_right _ _
  have h2 : (1 : ℤ) ≤ betaW B' := by unfold betaW; push_cast; exact le_max_left _ _
  simp only [companionAt, companion, relabel_apply]
  split_ifs
  · simpa using h2
  · rw [abs_neg]; exact hm.trans h1
  · simp only [abs_zero]; omega

lemma abs_add_transpose_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (i j : Fin n) :
    |(U + Uᵀ) i j| ≤ (aW β : ℤ) := by
  simp only [add_apply, transpose_apply, aW]; push_cast
  exact (abs_add_le _ _).trans (by linarith [hU i j, hU j i])

lemma abs_reflMat_simple_le {A : Mat n} {a : ℕ} (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (k i j : Fin n) :
    |reflMat A (simple k) i j| ≤ ((1 + a : ℕ) : ℤ) := by
  have e : reflMat A (simple k) i j = (1 : Mat n) i j - (if i = k then A k j else 0) := by
    simp only [reflMat, sub_apply, vecMulVec_apply, simple, vecMul, dotProduct, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  rw [e]
  refine (abs_sub _ _).trans ?_
  have h1 : |(1 : Mat n) i j| ≤ 1 := by
    rw [one_apply]; split_ifs <;> simp
  have h2 : |(if i = k then A k j else 0)| ≤ (a : ℤ) := by
    split_ifs
    · exact hA k j
    · simp
  push_cast; linarith

lemma abs_list_prod_le {R : ℕ} : ∀ (l : List (Mat n)), (∀ M ∈ l, ∀ i j, |M i j| ≤ (R : ℤ)) →
    ∀ i j, |l.prod i j| ≤ (((n * R) ^ l.length : ℕ) : ℤ)
  | [], _, i, j => by
    simp only [List.prod_nil, List.length_nil, pow_zero, Nat.cast_one]
    rw [one_apply]; split_ifs <;> simp
  | M :: l, h, i, j => by
    have ih := abs_list_prod_le l (fun M' hM' => h M' (by simp [hM']))
    have hM := h M (by simp)
    rw [List.prod_cons, mul_apply, List.length_cons]
    calc |∑ k, M i k * l.prod k j| ≤ ∑ k, |M i k * l.prod k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, (R : ℤ) * (((n * R) ^ l.length : ℕ) : ℤ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul (hM i k) (ih k j) (abs_nonneg _) (by positivity)
      _ = (((n * R) ^ (l.length + 1) : ℕ) : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

/-- **Entry bound of the Coxeter matrix** `Φ = reflProd A simple`: `|Φ_ij| ≤ (n (1 + a))ⁿ`. -/
lemma abs_reflProd_le {A : Mat n} {a : ℕ} (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (i j : Fin n) :
    |reflProd A simple i j| ≤ (((n * (1 + a)) ^ n : ℕ) : ℤ) := by
  have := abs_list_prod_le ((List.finRange n).map fun k => reflMat A (simple k)) (R := 1 + a)
    (fun M hM i j => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hM
      exact abs_reflMat_simple_le hA k i j) i j
  simpa [reflProd] using this

lemma abs_Phi_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (i j : Fin n) :
    |reflProd (U + Uᵀ) simple i j| ≤ (ePhi n β : ℤ) :=
  abs_reflProd_le (abs_add_transpose_le hU) i j

lemma rowsum_Phi_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (k : Fin n) :
    ∑ l, (|reflProd (U + Uᵀ) simple k l| : ℝ) ≤ (n * ePhi n β : ℕ) := by
  calc ∑ l, (|reflProd (U + Uᵀ) simple k l| : ℝ) ≤ ∑ _l : Fin n, (ePhi n β : ℝ) :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast abs_Phi_le hU k l
    _ = (n * ePhi n β : ℕ) := by simp

lemma rowS_Phi_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) :
    rowS (reflProd (U + Uᵀ) simple) ≤ Sb n β := by
  unfold rowS Sb
  have : (Finset.univ.sup fun k => ∑ l, (reflProd (U + Uᵀ) simple k l).natAbs) ≤ n * ePhi n β := by
    refine Finset.sup_le fun k _ => ?_
    have h := rowsum_Phi_le hU k
    have e : ∑ l, (|reflProd (U + Uᵀ) simple k l| : ℝ) =
        ((∑ l, (reflProd (U + Uᵀ) simple k l).natAbs : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e] at h; exact_mod_cast h
  omega

/-- The entries of the adjugate data are at most `betaB n β`. -/
lemma abs_adjC_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) (k : ℕ) (r a : Fin n) :
    |((LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val.getD k 0) r a| ≤ (betaB n β : ℤ) := by
  rw [LinAlg.val_adjC]
  by_cases hk : k < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range]
    have := LinAlg.abs_adjCoeff_le_nat (A := reflProd (U + Uᵀ) simple) (E := ePhi n β)
      (fun i j => abs_Phi_le hU i j) k r a
    simpa [Fintype.card_fin, betaB] using this
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    simp

/-! ### The oracle of `σ ψ_j` -/

/-- From an exact oracle of `ψ` whose raw part is `Exact.rawOracle`, an exact oracle of `σ ψ` whose raw part is
`rawO` (the oracle itself for `σ = 1`, its negation for `σ = −1`). -/
lemma exists_oracle {fch : List ℤ} {S : ℕ} {Bs : List (Mat n)} {rp rm : Fin n} {ε : ℤ} {j : ℕ} {t : ℝ}
    (O : Accel.Oracle (Exact.psiF Bs rp rm ε (qW n) j t))
    (hO : O.toRawO = Exact.rawOracle fch n (qW n) (S : ℚ) 0 (S : ℚ) Bs rp rm ε j)
    {sg : ℤ} (hsg : sg = 1 ∨ sg = -1) :
    ∃ O' : Accel.Oracle ((sg : ℝ) • Exact.psiF Bs rp rm ε (qW n) j t),
      O'.toRawO = rawO fch S Bs rp rm sg ε j := by
  rcases hsg with rfl | rfl
  · refine ⟨⟨O.toRawO, fun v => ?_, fun x y a b => ?_⟩, ?_⟩
    · simp only [Int.cast_one, one_smul]; exact O.lin_spec v
    · simp only [Int.cast_one, one_smul]; exact O.quad_spec x y a b
    · simp only [rawO]; exact hO
  · refine ⟨⟨(Accel.Oracle.neg O).toRawO, fun v => ?_, fun x y a b => ?_⟩, ?_⟩
    · simp only [Int.cast_neg, Int.cast_one, neg_one_smul]; exact (Accel.Oracle.neg O).lin_spec v
    · simp only [Int.cast_neg, Int.cast_one, neg_one_smul]; exact (Accel.Oracle.neg O).quad_spec x y a b
    · simp only [rawO, if_neg (show (-1 : ℤ) ≠ 1 by decide), Accel.Oracle.neg_toRawO, hO]

/-! ### One run, completeness -/

lemma ubd_mono {r r' Bn : ℕ} (h : r ≤ r') : Accel.ubd r Bn ≤ Accel.ubd r' Bn := by
  unfold Accel.ubd; gcongr

lemma logb_le_size (x : ℕ) : Real.logb 2 x ≤ Nat.size x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hx), Real.rpow_natCast]
    exact_mod_cast (Nat.lt_size_self x).le

lemma le_budW {β c : ℕ} (hc : (c : ℝ) ≤ n * Real.logb 2 (bnW n β) +
    n * (Accel.ubd n (bnW n β) + 1) * (n * Real.logb 2 (bnW n β) + 1)) : c ≤ budW n β := by
  have hl := logb_le_size (bnW n β)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) * Real.logb 2 (bnW n β) ≤ n * xW n β := mul_le_mul_of_nonneg_left hl hn
  have h2 : (n : ℝ) * (Accel.ubd n (bnW n β) + 1) * (n * Real.logb 2 (bnW n β) + 1) ≤
      n * (Accel.ubd n (bnW n β) + 1) * (n * xW n β + 1) := by
    apply mul_le_mul_of_nonneg_left (by linarith); positivity
  have : (c : ℝ) ≤ budW n β := by
    unfold budW ubW; push_cast; linarith
  exact_mod_cast this

/-- **Completeness of one run**: if the computable ACCEL-R, driven by an exact oracle `O'` of `σψ` whose raw
part is `rawO`, returns `Γ''` within the budget and the certificate stage accepts `Γ''`, the run accepts. -/
theorem runOne_complete {U : Mat n} {fch : List ℤ} {Bs : List (Mat n)} {β : ℕ} {rp rm : Fin n}
    {sg ε : ℤ} {j : ℕ} {t : ℝ}
    (O' : Accel.Oracle ((sg : ℝ) • Exact.psiF Bs rp rm ε (qW n) j t))
    (hO' : O'.toRawO = rawO fch (Sb n β) Bs rp rm sg ε j) {Γ'' : Fin n → Vec n} {c : ℕ}
    (hrun : (Accel.accelC O' (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O' S y (xW n β))
      (Accel.capOK (eW n β)) (eW n β) (ubW n β) (budW n β) Finset.univ
      (fun a => normPos ((sg : ℝ) • Exact.psiF Bs rp rm ε (qW n) j t) (simple a))).val.map Subtype.val =
        some (Γ'', budW n β - c))
    (hcert : (certStageC U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) Γ'').val = true) :
    (runOne U fch Bs β (rp, rm, sg, ε, j)).val = true := by
  have hΓ0 : (tupC fun a => Accel.normPosC (rawO fch (Sb n β) Bs rp rm sg ε j) (simple a)).val =
      fun a => normPos ((sg : ℝ) • Exact.psiF Bs rp rm ε (qW n) j t) (simple a) := by
    funext a; simp only [tupC]; rw [← hO']; exact Accel.val_normPosC O' (simple a)
  obtain ⟨p, hp, hp1⟩ := Option.map_eq_some_iff.1 hrun
  simp only [runOne, Costed.val_bind]
  rw [hΓ0, ← hO', hp]
  have : p.1.1 = Γ'' := by rw [hp1]
  simp only [this]; exact hcert

/-! ### Completeness -/

lemma mem_choices {rp rm : Fin n} {sg ε : ℤ} {j : ℕ} (hsg : sg = 1 ∨ sg = -1) (hε : ε = 1 ∨ ε = -1)
    (hj : j ≤ 2 * n) : (rp, rm, sg, ε, j) ∈ choices n := by
  simp only [choices, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨rp, rm, sg, hsg, ε, hε, j, by omega, rfl⟩

/-- **Completeness for connected wild type.** Let `B'` be skew and connected, and `mutateSeq ks B⁰ = relabel π B'`
for a connected wild acyclic upper labelled skew `B⁰` with spectral data `sd`. Then `decidePW B'` answers `true`. -/
theorem decidePW_complete {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (sd : SpectralData B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B') : (decidePW B').val = true := by
  obtain ⟨σ, hσmem, L, ⟨hgram, hU, hcox, hroots, hgen⟩, -, -, hpass⟩ :=
    select_stage hB' hconn' hskew hup hconn hwild sd hks
  set U := companionAt B' σ with hUdef
  set β := betaW B' with hβdef
  have hβ : ∀ i k, |U i k| ≤ (β : ℤ) := abs_companionAt_le B' σ
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  -- `t = ρ^{1/(2n+1)}`
  set t : ℝ := sd.ρ ^ ((1 : ℝ) / (2 * n + 1 : ℕ)) with htdef
  have ht : 0 < t := Real.rpow_pos_of_pos hρ0 _
  have htq : t ^ (2 * n + 1) = sd.ρ := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    have : (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) = 1 := by
      field_simp
    rw [this, Real.rpow_one]
  obtain ⟨⟨m0, hm0le, hm0thr, hm0bd⟩, rp, rm, sg, ε, j, hsg, hε, hj, hp0, hrun⟩ :=
    cert_stage_alg hskew hup hconn hwild sd ⟨0, hn⟩ hgram hU hcox hroots hgen ht htq hβ
  -- the oracle
  set Φ := reflProd (U + Uᵀ) simple with hΦ
  obtain ⟨hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, -, -, htS⟩ :=
    seed_oracle_inputs sd hgram hU hcox (q := 2 * n + 1) (by omega) htq
  have hSb1 : (1 : ℚ) ≤ (Sb n β : ℚ) := by
    have : 1 ≤ Sb n β := by unfold Sb; omega
    exact_mod_cast this
  have hrowS := rowS_Phi_le hβ
  have hc : ∀ k, ∑ l, (|Φ k l| : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ) := fun k => by
    have := rowsum_Phi_le hβ k
    push_cast at this ⊢
    unfold Sb; push_cast; linarith
  have hhi : t < (((Sb n β : ℕ) : ℚ) : ℝ) := by
    have : ((rowS Φ : ℚ) : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ) := by exact_mod_cast hrowS
    linarith
  set O0 := Exact.mkOracle (LinAlg.berk n Φ) n (qW n) ((Sb n β : ℕ) : ℚ) 0 ((Sb n β : ℕ) : ℚ)
    (LinAlg.adjC n Φ).val rp rm ε j (t := t) (by unfold qW; omega) hmon hdeg hroot hdom ht htq Φ hw0 hw hSb1 hc
    le_rfl (by simp [ht.le]) hhi le_rfl with hO0
  obtain ⟨O', hO'⟩ := exists_oracle O0 rfl hsg
  -- the run
  obtain ⟨Γ'', c, hcb, hrunc, π', hG1', hG2', hRR', hEnt, hplus⟩ :=
    hrun O' (X := xW n β) (E := eW n β) (Ub := ubW n β) (Nat.lt_size_self _).le le_rfl
      (fun r hr => ubd_mono hr.le)
  have hcbud : c ≤ budW n β := le_budW hcb
  -- the λ₊ test
  obtain ⟨g, hg, hst⟩ := hpass rp hp0
  -- the level of the doubling search
  have hC1 : (1 : ℝ) ≤ cC n β := by
    rw [cC_eq]
    have : 1 ≤ cCN n β := by
      unfold cCN cBN
      exact Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have hm0pos : 1 ≤ m0 := by
    by_contra h0
    have h0' : m0 = 0 := by omega
    rw [h0', mul_zero, pow_zero] at hm0thr
    have h1 : (1 : ℝ) ≤ cC n β ^ n := one_le_pow₀ hC1
    have h2 : (1 : ℝ) < sd.ρ ^ 2 := one_lt_pow₀ hρ1 (by norm_num)
    nlinarith
  have hex : ∃ i, m0 ≤ 2 ^ i := ⟨m0, (Nat.lt_two_pow_self).le⟩
  set i := Nat.find hex with hidef
  have hi1 : m0 ≤ 2 ^ i := Nat.find_spec hex
  have hile : i ≤ fuelW n β :=
    Nat.find_min' hex (hm0le.trans (Nat.lt_size_self _).le)
  have hi2 : 2 ^ i ≤ 2 * m0 := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; omega
    · have hmin : ¬ m0 ≤ 2 ^ (i - 1) := Nat.find_min hex (by omega)
      have e : 2 ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  have hthr : cC n β ^ n * sd.ρ ^ 2 < sd.ρ ^ (2 * 2 ^ i) :=
    lt_of_lt_of_le hm0thr (pow_le_pow_right₀ hρ1.le (by omega))
  obtain ⟨g', hg', hne, hsc, hst'⟩ := hplus ⟨g, hg, hst⟩ (2 ^ i) hthr
  -- the cap test passes up to level `i`
  have hρm0 : sd.ρ ^ (2 * m0) ≤ ((Caps.LamN n β : ℝ) ^ 2 * (cCN n β : ℝ) ^ n) ^ 2 := by
    rw [pow_mul', sq]
    have h0 : 0 ≤ sd.ρ ^ m0 := by positivity
    nlinarith [hm0bd]
  have hcaps : ∀ i' ≤ i, ∀ a b, |((colMat (Γ'' ∘ π'))⁻¹ * coxPow hU ((2 ^ i' : ℕ) : ℤ)) a b| ≤
      (capW n β : ℤ) := by
    intro i' hi' a b
    rw [mul_apply_eq_mulVec_simple]
    have h := hEnt ((2 ^ i' : ℕ) : ℤ) b a
    rw [Int.natAbs_natCast] at h
    have hpow : sd.ρ ^ (2 ^ i') ≤ sd.ρ ^ (2 * m0) :=
      pow_le_pow_right₀ hρ1.le ((Nat.pow_le_pow_right (by norm_num) hi').trans hi2)
    have hB0 : (0 : ℝ) ≤ Caps.BnC n β := Nat.cast_nonneg _
    have : |((((colMat (Γ'' ∘ π'))⁻¹ *ᵥ (coxPow hU ((2 ^ i' : ℕ) : ℤ) *ᵥ simple b)) a : ℤ) : ℝ)| ≤
        (capW n β : ℝ) := by
      unfold capW bnW; push_cast
      calc _ ≤ sd.ρ ^ 2 ^ i' * (Caps.BnC n β : ℝ) := h
        _ ≤ ((Caps.LamN n β : ℝ) ^ 2 * (cCN n β : ℝ) ^ n) ^ 2 * Caps.BnC n β := by
            gcongr; exact hpow.trans hρm0
    exact_mod_cast this
  have hcert := certStageC_complete hU hG1' hG2' hRR' hile hcaps hg' hne hsc hst'
  have hone := runOne_complete (U := U) (fch := LinAlg.berk n Φ) (Bs := (LinAlg.adjC n Φ).val)
    (β := β) (t := t) O' hO' (c := c) (hrunc (budW n β) hcbud) hcert
  -- assemble
  refine (val_anyL _ _).2 ⟨σ, hσmem, ?_⟩
  simp only [runSeed, Costed.val_bind, LinAlg.val_berkC]
  exact (val_anyL _ _).2 ⟨_, mem_choices hsg hε hj, hone⟩

end DecideW

end QuiverMutation
