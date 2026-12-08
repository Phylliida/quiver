import QuiverMutation.DecideFinal
import QuiverMutation.CK.Full
import QuiverMutation.Inv.Subdivision

/-!
# The connected-case decider, returning an acyclic quiver of the class

`connRepO B : Costed (Option (Mat n))` is the connected-case decider `decideConnC unitDecider.D` of `decidePoly`,
run unchanged, but returning the acyclic quiver it found instead of `true`:
* the finite/affine branch (`decideUnitO`, mirroring `decideUnitC`): the matrix `M'` that passed the final
  acyclicity check of the one-vertex extension algorithm (`M' = mutateSeq ms B`);
* the wild branch (`decidePWO`, mirroring `decidePW'`): the quiver `B⁰ = quiverOfGram (Pᵀ U P)` of the certificate
  that passed the checker (Theorem A, `Certificate.Valid.exists_seed`).

Each layer performs the same steps as the original (`cost_connRepO`: equal costs), so `connRepO` is polynomial
(`cost_connRepO_le`). Results: an answer exists iff the input (connected, skew) is mutation-acyclic
(`connRepO_isSome`); the answer is skew, acyclic and mutation equivalent to the input (`connRepO_sound`).

**Size of the answer** (`abs_le_of_acyclic_rep`, PAPER-DRAFT "points to check" 3): every acyclic quiver in the
class of a connected skew `B` with entries `≤ β` has entries `≤ max (n + n (1 + β)^n) 2`, by the small seed bound
(`smallSeed_connected`) and Caldero–Keller (acyclic quivers in a class are reflections of each other, which keep
absolute values).
-/

namespace QuiverMutation

namespace GIUp

open Matrix Costed

variable {n : ℕ}

/-! ### Generic list combinators -/

/-- The first `some` answer (tests run in order until one answers), mirroring `DecideW.anyL`. -/
def firstL {α γ : Type} : List α → (α → Costed (Option γ)) → Costed (Option γ)
  | [], _ => pure none
  | a :: l, p => p a >>= fun o => if o.isSome then pure o else firstL l p

lemma firstL_mirror {α γ : Type} (q : α → Costed (Option γ)) (p : α → Costed Bool)
    (hv : ∀ a, (q a).val.isSome = (p a).val) (hc : ∀ a, (q a).cost = (p a).cost) :
    ∀ l, (firstL l q).val.isSome = (DecideW.anyL l p).val ∧ (firstL l q).cost = (DecideW.anyL l p).cost
  | [] => ⟨rfl, rfl⟩
  | a :: l => by
    simp only [firstL, DecideW.anyL, val_bind, cost_bind, hc a, ← hv a]
    by_cases h : (q a).val.isSome
    · simp [h]
    · simp only [h, Bool.false_eq_true, if_false]
      exact ⟨(firstL_mirror q p hv hc l).1, by rw [(firstL_mirror q p hv hc l).2]⟩

lemma firstL_sound {α γ : Type} (q : α → Costed (Option γ)) :
    ∀ l x, (firstL l q).val = some x → ∃ a ∈ l, (q a).val = some x
  | [], x, h => by simp [firstL] at h
  | a :: l, x, h => by
    simp only [firstL, val_bind] at h
    by_cases ha : (q a).val.isSome
    · rw [if_pos ha, val_pure] at h; exact ⟨a, List.mem_cons_self, h⟩
    · rw [if_neg ha] at h
      obtain ⟨b, hb, h'⟩ := firstL_sound q l x h
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- All tests run, the first `some` answer kept, mirroring `UnitAlgo.anyL`. -/
def anyLO {α γ : Type} : List α → (α → Costed (Option γ)) → Costed (Option γ)
  | [], _ => pure none
  | a :: l, p => p a >>= fun o => anyLO l p >>= fun o' => pure (if o.isSome then o else o')

lemma anyLO_mirror {α γ : Type} (q : α → Costed (Option γ)) (p : α → Costed Bool)
    (hv : ∀ a, (q a).val.isSome = (p a).val) (hc : ∀ a, (q a).cost = (p a).cost) :
    ∀ l, (anyLO l q).val.isSome = (UnitAlgo.anyL l p).val ∧ (anyLO l q).cost = (UnitAlgo.anyL l p).cost
  | [] => ⟨rfl, rfl⟩
  | a :: l => by
    obtain ⟨ih1, ih2⟩ := anyLO_mirror q p hv hc l
    simp only [anyLO, UnitAlgo.anyL, val_bind, cost_bind, val_pure, cost_pure, hc a, ih2, ← hv a, ← ih1]
    refine ⟨?_, trivial⟩
    by_cases h : (q a).val.isSome <;> simp [h]

lemma anyLO_sound {α γ : Type} (q : α → Costed (Option γ)) :
    ∀ l x, (anyLO l q).val = some x → ∃ a ∈ l, (q a).val = some x
  | [], x, h => by simp [anyLO] at h
  | a :: l, x, h => by
    simp only [anyLO, val_bind, val_pure] at h
    by_cases ha : (q a).val.isSome
    · rw [if_pos ha] at h; exact ⟨a, List.mem_cons_self, h⟩
    · rw [if_neg ha] at h
      obtain ⟨b, hb, h'⟩ := anyLO_sound q l x h
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-! ### The wild branch -/

/-- `searchC` accepts only with a certificate whose quiver is the given `B0`. -/
lemma searchC_sound' {U B0 Pinv : Mat n} {Xc : ℕ} :
    ∀ (f : ℕ) (M : Mat n), (DecideW.searchC U B0 Pinv Xc f M).val = true →
      ∃ c : Certificate n, c.B0 = B0 ∧ c.check (Uᵀ - U) = true := by
  have htry : ∀ (R : Mat n) (g : ℤ), (DecideW.tryG U B0 R g).val = true →
      ∃ c : Certificate n, c.B0 = B0 ∧ c.check (Uᵀ - U) = true := by
    intro R g h
    simp only [DecideW.tryG, Costed.val_bind, val_checkC] at h
    exact ⟨_, rfl, h⟩
  intro f
  induction f with
  | zero =>
    intro M h
    simp only [DecideW.searchC, Costed.val_bind] at h
    by_cases h1 : ∀ i j, |(Pinv * M) i j| ≤ (Xc : ℤ)
    · rw [if_pos h1] at h
      simp only [Costed.val_bind] at h
      by_cases h2 : ((DecideW.tryG U B0 (Pinv * M) 1).val || (DecideW.tryG U B0 (Pinv * M) (-1)).val) = true
      · rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
        · exact htry _ _ h3
        · exact htry _ _ h3
      · rw [if_neg h2] at h; simp at h
    · rw [if_neg h1] at h; simp at h
  | succ f ih =>
    intro M h
    simp only [DecideW.searchC, Costed.val_bind] at h
    by_cases h1 : ∀ i j, |(Pinv * M) i j| ≤ (Xc : ℤ)
    · rw [if_pos h1] at h
      simp only [Costed.val_bind] at h
      by_cases h2 : ((DecideW.tryG U B0 (Pinv * M) 1).val || (DecideW.tryG U B0 (Pinv * M) (-1)).val) = true
      · rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
        · exact htry _ _ h3
        · exact htry _ _ h3
      · rw [if_neg h2] at h; simp only [Costed.val_bind] at h; exact ih _ h
    · rw [if_neg h1] at h; simp at h

/-- `certStageC'`, returning the certificate's quiver. -/
def certStageO (U Φ : Mat n) (Xc fuel : ℕ) (Γ : Fin n → Vec n) : Costed (Option (Mat n)) := do
  tick (DecideW.cTri n)
  match UserImpl.tri_order (Matrix.of Γ * U * (Matrix.of Γ)ᵀ) with
  | none => pure none
  | some l => do
    tick (4 * n * n * n)
    let P := colMat fun a => Γ (l.getD a.val a)
    let Ginv ← DecideW.neumannC (Pᵀ * U * P)
    tick (4 * n * n * n + n * n)
    let b ← DecideW.searchC' U (quiverOfGram (Pᵀ * U * P)) (Ginv * (Pᵀ * U)) Xc fuel Φ
    pure (if b then some (quiverOfGram (Pᵀ * U * P)) else none)

lemma certStageO_mirror (U Φ : Mat n) (Xc fuel : ℕ) (Γ : Fin n → Vec n) :
    (certStageO U Φ Xc fuel Γ).val.isSome = (DecideW.certStageC' U Φ Xc fuel Γ).val ∧
      (certStageO U Φ Xc fuel Γ).cost = (DecideW.certStageC' U Φ Xc fuel Γ).cost := by
  simp only [certStageO, DecideW.certStageC', val_bind, cost_bind]
  cases h : UserImpl.tri_order (Matrix.of Γ * U * (Matrix.of Γ)ᵀ) with
  | none => simp
  | some l =>
    simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
    refine ⟨?_, trivial⟩
    split_ifs <;> simp_all

lemma certStageO_sound {U Φ : Mat n} {Xc fuel : ℕ} {Γ : Fin n → Vec n} {Q : Mat n}
    (h : (certStageO U Φ Xc fuel Γ).val = some Q) :
    ∃ c : Certificate n, c.B0 = Q ∧ c.check (Uᵀ - U) = true := by
  simp only [certStageO, val_bind] at h
  split at h
  · simp at h
  · simp only [val_bind, val_pure] at h
    split_ifs at h with hb
    · simp only [Option.some.injEq] at h
      rw [DecideW.val_searchC'] at hb
      rw [← h]
      exact searchC_sound' _ _ hb

/-- `runOne'`, returning the certificate's quiver. -/
def runOneO (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed (Option (Mat n)) := do
  let O := DecideW.rawO fch (DecideW.Sb n β) Bs ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2
  let Γ0 ← DecideW.tupC fun a => Accel.normPosC O (simple a)
  let res ← Accel.accelC O (U + Uᵀ) (fun S y => Affine.affMacroF (U + Uᵀ) O S y (DecideW.xW n β))
    (Accel.capOK (DecideW.eW n β)) (DecideW.eW n β) (DecideW.ubW n β) (DecideW.budW n β) Finset.univ Γ0
  match res with
  | none => pure none
  | some p => certStageO U (reflProd (U + Uᵀ) simple) (DecideW.capW n β) (DecideW.fuelW n β) p.1.1

lemma runOneO_mirror (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β : ℕ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) :
    (runOneO U fch Bs β ch).val.isSome = (DecideW.runOne' U fch Bs β ch).val ∧
      (runOneO U fch Bs β ch).cost = (DecideW.runOne' U fch Bs β ch).cost := by
  simp only [runOneO, DecideW.runOne', val_bind, cost_bind]
  split <;> rename_i heq <;> simp only [heq]
  · simp
  · exact ⟨(certStageO_mirror _ _ _ _ _).1, by rw [(certStageO_mirror _ _ _ _ _).2]⟩

lemma runOneO_sound {U : Mat n} {fch : List ℤ} {Bs : List (Mat n)} {β : ℕ}
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} {Q : Mat n} (h : (runOneO U fch Bs β ch).val = some Q) :
    ∃ c : Certificate n, c.B0 = Q ∧ c.check (Uᵀ - U) = true := by
  simp only [runOneO, val_bind] at h
  split at h
  · simp at h
  · exact certStageO_sound h

/-- `runSeed'`, returning the certificate's quiver. -/
def runSeedO (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed (Option (Mat n)) := do
  tick (DecideW.cPre n + DecideW.cParam n (DecideW.betaW B'))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  firstL (DecideW.choices n) (runOneO U fch Bs (DecideW.betaW B'))

lemma runSeedO_mirror (B' : Mat n) (σ : Equiv.Perm (Fin n)) :
    (runSeedO B' σ).val.isSome = (DecideW.runSeed' B' σ).val ∧
      (runSeedO B' σ).cost = (DecideW.runSeed' B' σ).cost := by
  simp only [runSeedO, DecideW.runSeed', val_bind, cost_bind]
  set U := companionAt B' σ
  set fch := (LinAlg.berkC n (reflProd (U + Uᵀ) simple)).val
  set Bs := (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
  have := firstL_mirror _ _ (fun ch => (runOneO_mirror U fch Bs (DecideW.betaW B') ch).1)
    (fun ch => (runOneO_mirror U fch Bs (DecideW.betaW B') ch).2) (DecideW.choices n)
  exact ⟨this.1, by rw [this.2]⟩

/-- **The wild decider, returning the certificate's quiver.** -/
def decidePWO (B' : Mat n) : Costed (Option (Mat n)) :=
  SelC.candidatesC B' >>= fun cs => firstL cs (runSeedO B')

lemma decidePWO_mirror (B' : Mat n) :
    (decidePWO B').val.isSome = (decidePW' B').val ∧ (decidePWO B').cost = (decidePW' B').cost := by
  simp only [decidePWO, decidePW', val_bind, cost_bind]
  have := firstL_mirror _ _ (fun σ => (runSeedO_mirror B' σ).1) (fun σ => (runSeedO_mirror B' σ).2)
    (SelC.candidatesC B').val
  exact ⟨this.1, by rw [this.2]⟩

/-- **Soundness of the wild branch**: the answer is an upper labelled skew quiver mutation equivalent to the
input (Theorem A, direct form). -/
theorem decidePWO_sound {B' : Mat n} (hB' : IsSkew B') {Q : Mat n} (h : (decidePWO B').val = some Q) :
    IsSkew Q ∧ UpperLabelled Q ∧ MutEquiv B' Q := by
  simp only [decidePWO, val_bind] at h
  obtain ⟨σ, -, hσ⟩ := firstL_sound _ _ _ h
  simp only [runSeedO, val_bind] at hσ
  obtain ⟨ch, -, hch⟩ := firstL_sound _ _ _ hσ
  obtain ⟨c, rfl, hc⟩ := runOneO_sound hch
  rw [DecideW.transpose_sub_companionAt hB'] at hc
  have hv := Certificate.check_sound hc
  obtain ⟨ks, π, hks⟩ := hv.exists_seed
  refine ⟨hv.skew, hv.upper, ?_⟩
  have h1 : MutEquiv c.B0 (relabel σ B') := ⟨ks, π, hks⟩
  have h2 : MutEquiv (relabel σ B') B' := ⟨[], σ, rfl⟩
  exact (h1.trans h2).symm

/-! ### The finite/affine branch -/

/-- `pivotC`, returning the matrix that passed the check. -/
def pivotO (M : Mat n) (ms : List (Fin n)) (v : Fin n) : Costed (Option (Mat n)) :=
  tick (2 * n) >>= fun _ =>
  match (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => pure none
  | some p => UnitAlgo.gameC (Finset.univ.erase p) p (UnitAlgo.fuel n) M ms >>= fun g =>
    match g with
    | .done M' _ => UnitAlgo.checkC M' >>= fun b => pure (if b then some M' else none)
    | _ => pure none

/-- `extC`, returning the matrix that passed the check. -/
def extO (B : Mat n) (v : Fin n) : Costed (Option (Mat n)) :=
  UnitAlgo.insLoop v (List.finRange n) ∅ B [] >>= fun r =>
  match r with
  | none => pure none
  | some (M, ms) => UnitAlgo.gameC (Finset.univ.erase v) v (UnitAlgo.fuel n) M ms >>= fun g =>
    match g with
    | .done M' _ => UnitAlgo.checkC M' >>= fun b => pure (if b then some M' else none)
    | .blocked M' ms' => pivotO M' ms' v
    | .failed => pure none

/-- **The finite/affine decider, returning an acyclic quiver of the class.** -/
def decideUnitO (B : Mat n) : Costed (Option (Mat n)) :=
  tick (n * n * (Nat.size (maxAbs B) + 1)) >>= fun _ =>
  if UnitAlgo.guardOK B then anyLO (List.finRange n) (extO B) else pure none

lemma checkO_mirror (M' : Mat n) :
    (UnitAlgo.checkC M' >>= fun b => pure (if b then some M' else none)).val.isSome = (UnitAlgo.checkC M').val ∧
      (UnitAlgo.checkC M' >>= fun b => pure (if b then some M' else none)).cost = (UnitAlgo.checkC M').cost := by
  simp only [val_bind, cost_bind, val_pure, cost_pure, add_zero]
  refine ⟨?_, trivial⟩
  cases (UnitAlgo.checkC M').val <;> rfl

lemma pivotO_mirror (M : Mat n) (ms : List (Fin n)) (v : Fin n) :
    (pivotO M ms v).val.isSome = (UnitAlgo.pivotC M ms v).val ∧
      (pivotO M ms v).cost = (UnitAlgo.pivotC M ms v).cost := by
  simp only [pivotO, UnitAlgo.pivotC, val_bind, cost_bind]
  cases hf : (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => simp
  | some p =>
    simp only [val_bind, cost_bind]
    cases hg : (UnitAlgo.gameC (Finset.univ.erase p) p (UnitAlgo.fuel n) M ms).val with
    | done M' ms' => exact ⟨(checkO_mirror _).1, by rw [(checkO_mirror _).2]⟩
    | blocked M' ms' => simp
    | failed => simp

lemma extO_mirror (B : Mat n) (v : Fin n) :
    (extO B v).val.isSome = (UnitAlgo.extC B v).val ∧ (extO B v).cost = (UnitAlgo.extC B v).cost := by
  simp only [extO, UnitAlgo.extC, val_bind, cost_bind]
  cases hi : (UnitAlgo.insLoop v (List.finRange n) ∅ B []).val with
  | none => simp
  | some r =>
    obtain ⟨M, ms⟩ := r
    simp only [val_bind, cost_bind]
    cases hg : (UnitAlgo.gameC (Finset.univ.erase v) v (UnitAlgo.fuel n) M ms).val with
    | done M' ms' => exact ⟨(checkO_mirror _).1, by rw [(checkO_mirror _).2]⟩
    | blocked M' ms' => exact ⟨(pivotO_mirror _ _ _).1, by rw [(pivotO_mirror _ _ _).2]⟩
    | failed => simp

lemma decideUnitO_mirror (B : Mat n) :
    (decideUnitO B).val.isSome = (decideUnitC B).val ∧ (decideUnitO B).cost = (decideUnitC B).cost := by
  simp only [decideUnitO, decideUnitC, val_bind, cost_bind]
  split_ifs
  · have := anyLO_mirror _ _ (fun v => (extO_mirror B v).1) (fun v => (extO_mirror B v).2) (List.finRange n)
    exact ⟨this.1, by rw [this.2]⟩
  · simp

lemma checkO_sound {B M' : Mat n} {ms : List (Fin n)} (hM : M' = mutateSeq ms B) {Q : Mat n}
    (h : (UnitAlgo.checkC M' >>= fun b => pure (if b then some M' else none)).val = some Q) :
    ∃ ms : List (Fin n), Q = mutateSeq ms B ∧ (UnitAlgo.checkC Q).val = true := by
  simp only [val_bind, val_pure] at h
  split_ifs at h with hb
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨ms, hM, hb⟩

lemma pivotO_sound {B M : Mat n} {ms : List (Fin n)} (h : M = mutateSeq ms B) {v : Fin n} {Q : Mat n}
    (hv : (pivotO M ms v).val = some Q) :
    ∃ ms : List (Fin n), Q = mutateSeq ms B ∧ (UnitAlgo.checkC Q).val = true := by
  cases hf : (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
  | none => simp only [pivotO, val_bind, hf] at hv; simp at hv
  | some p =>
    have hrel := UnitAlgo.gameC_rel (B := B) (Finset.univ.erase p) p (UnitAlgo.fuel n) M ms h
    cases hg : (UnitAlgo.gameC (Finset.univ.erase p) p (UnitAlgo.fuel n) M ms).val with
    | done M1 ms1 =>
      simp only [pivotO, val_bind, hf, hg] at hv
      rw [hg] at hrel
      exact checkO_sound hrel hv
    | blocked M1 ms1 => simp only [pivotO, val_bind, hf, hg] at hv; simp at hv
    | failed => simp only [pivotO, val_bind, hf, hg] at hv; simp at hv

lemma extO_sound {B : Mat n} {v : Fin n} {Q : Mat n} (hv : (extO B v).val = some Q) :
    ∃ ms : List (Fin n), Q = mutateSeq ms B ∧ (UnitAlgo.checkC Q).val = true := by
  cases hi : (UnitAlgo.insLoop v (List.finRange n) ∅ B []).val with
  | none => simp only [extO, val_bind, hi] at hv; simp at hv
  | some p =>
    obtain ⟨M, ms⟩ := p
    have h := UnitAlgo.insLoop_rel v _ _ B [] rfl M ms hi
    have hrel := UnitAlgo.gameC_rel (B := B) (Finset.univ.erase v) v (UnitAlgo.fuel n) M ms h
    cases hg : (UnitAlgo.gameC (Finset.univ.erase v) v (UnitAlgo.fuel n) M ms).val with
    | done M1 ms1 =>
      simp only [extO, val_bind, hi, hg] at hv
      rw [hg] at hrel
      exact checkO_sound hrel hv
    | blocked M1 ms1 =>
      simp only [extO, val_bind, hi, hg] at hv
      rw [hg] at hrel
      exact pivotO_sound hrel hv
    | failed => simp only [extO, val_bind, hi, hg] at hv; simp at hv

/-- **Soundness of the finite/affine branch.** -/
theorem decideUnitO_sound {B : Mat n} (hB : IsSkew B) {Q : Mat n} (h : (decideUnitO B).val = some Q) :
    IsSkew Q ∧ IsAcyclic Q ∧ MutEquiv B Q := by
  simp only [decideUnitO, val_bind] at h
  by_cases hg : UnitAlgo.guardOK B = true
  · rw [if_pos hg] at h
    obtain ⟨v, -, hv⟩ := anyLO_sound _ _ _ h
    obtain ⟨ms, rfl, hc⟩ := extO_sound hv
    exact ⟨mutateSeq_isSkew ms hB, UnitAlgo.isAcyclic_of_checkC (mutateSeq_isSkew ms hB) hc,
      ⟨ms, 1, rfl⟩⟩
  · rw [if_neg hg] at h; simp at h

/-! ### The connected case -/

/-- **The connected-case decider, returning an acyclic quiver of the class.** -/
def connRepO {n : ℕ} (B : Mat n) : Costed (Option (Mat n)) :=
  if n = 0 then pure (some B) else
    decideUnitO B >>= fun o => if o.isSome then pure o else decidePWO B

lemma connRepO_mirror (B : Mat n) :
    (connRepO B).val.isSome = (decideConnC unitDecider.D B).val ∧
      (connRepO B).cost = (decideConnC unitDecider.D B).cost := by
  unfold connRepO decideConnC
  split_ifs
  · simp
  · simp only [val_bind, cost_bind]
    have hD : unitDecider.D B = decideUnitC B := rfl
    rw [hD, ← (decideUnitO_mirror B).1, ← (decideUnitO_mirror B).2]
    by_cases h : (decideUnitO B).val.isSome
    · simp [h]
    · simp only [h, Bool.false_eq_true, if_false]
      exact ⟨(decidePWO_mirror B).1, by rw [(decidePWO_mirror B).2]⟩

/-- **The answer is an acyclic quiver of the class.** -/
theorem connRepO_sound {B : Mat n} (hB : IsSkew B) {Q : Mat n} (h : (connRepO B).val = some Q) :
    IsSkew Q ∧ IsAcyclic Q ∧ MutEquiv B Q := by
  unfold connRepO at h
  split_ifs at h with hn
  · simp only [val_pure, Option.some.injEq] at h
    subst h hn
    exact ⟨hB, ⟨1, fun i => i.elim0⟩, ⟨[], 1, rfl⟩⟩
  · simp only [val_bind] at h
    split_ifs at h with hs
    · simp only [val_pure] at h
      exact decideUnitO_sound hB h
    · obtain ⟨h1, h2, h3⟩ := decidePWO_sound hB h
      exact ⟨h1, h2.isAcyclic, h3⟩

/-- **An answer exists for every connected mutation-acyclic input.** -/
theorem connRepO_isSome {B : Mat n} (hB : IsSkew B) (hc : IsConnected B) (hma : MutationAcyclic B) :
    (connRepO B).val.isSome = true := by
  rw [(connRepO_mirror B).1]
  exact (decideConnC_iff unitDecider.D unitDecider.sound unitDecider.complete hB hc).2 hma

/-- **The cost of the connected-case decider.** -/
theorem cost_connRepO_le (B : Mat n) :
    (connRepO B).cost ≤ PU n (Nat.size (maxAbs B)) + PolW' n (Nat.size (maxAbs B)) := by
  rw [(connRepO_mirror B).2]
  exact le_trans (cost_decideConnC_le _ B) (Nat.add_le_add (cost_decideUnitC_le B) (cost_decidePW'_poly B))

/-! ### The size of acyclic representatives -/

/-- **Entry bound for acyclic quivers in the class of a connected quiver.** -/
theorem abs_le_of_acyclic_rep {B : Mat n} (hB : IsSkew B) (hc : IsConnected B) {β : ℕ}
    (hβ : ∀ i j, |B i j| ≤ β) {Q : Mat n} (hQa : IsAcyclic Q) (hBQ : MutEquiv B Q) :
    ∀ i j, |Q i j| ≤ (max (wT n β) 2 : ℕ) := by
  have hma : MutationAcyclic B := by
    obtain ⟨ks, π, hks⟩ := hBQ
    refine ⟨ks, ?_⟩
    rw [hks]; exact (isAcyclic_relabel_iff π Q).2 hQa
  obtain ⟨B0, ks, π, hs0, hup0, hb0, hks0, -⟩ := smallSeed_connected hB hc hma hβ
  have h1 : MutEquiv B0 B := ⟨ks, π, hks0⟩
  have hre : ReflEquiv B0 Q := CK.calderoKeller n hs0 hup0.isAcyclic hQa (h1.trans hBQ)
  obtain ⟨σ, hσ⟩ := Inv.reflEquiv_abs hs0 hre
  intro i j
  have e := hσ (σ.symm i) (σ.symm j)
  simp only [Equiv.apply_symm_apply] at e
  rw [e]
  have hb := hb0 (σ.symm i) (σ.symm j)
  have : ((|B0 (σ.symm i) (σ.symm j)| : ℤ) : ℝ) ≤ ((max (wT n β) 2 : ℕ) : ℝ) := by
    push_cast; exact hb
  exact_mod_cast this

end GIUp

end QuiverMutation
