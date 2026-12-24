import QuiverMutation.SimpleDesc.EvictCostCall

/-!
# LEVICT costs: the outer loop of `descendEvK`

* `conjM`, `vecM`: a frame write `E ↦ MᵀEM`, `h ↦ hM` for a matrix `M` whose columns outside `T = {x, y}` are unit
  columns (column operations `colOp y v`, pair divisions `pdivMat x y j`): only rows and columns in `T` change, so
  `16n² + 2n` steps (`conjM_eq`, `vecM_eq`). (PCOST ticked the naive product `4n³`, too much here.)
* `stepEvLC`, `loopEvLC`, `descendEvKRunC`: costed versions of LEVICT3's `stepEvL`, `loopEvL` and of `descendEvKRun`
  (the pair choice is ticked as in PCOST's `stepPhGC`, `9n² + 1`; the initial sign normalization naively,
  `4n³ + 2n²`, once).
* `descendEvKRunC_val`: **on every input** the value is `descendEvKRun F U h₀ fuel Ne Na` (fuels with
  `AdmGood F n`): on a non-unit diagonal both reject; otherwise every call of the run has the frame invariant
  (`finv_init`, `stepEv_frame`), so `callC_val` applies.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-! ### Frame writes -/

/-- `MᵀEM` computed on the rows and columns in `T`. -/
def conjM (E M : Mat n) (T : Finset (Fin n)) : Mat n := fun i j =>
  if i ∈ T then (if j ∈ T then ∑ a, ∑ b, M a i * E a b * M b j else ∑ a, M a i * E a j)
  else (if j ∈ T then ∑ b, E i b * M b j else E i j)

/-- `hM` computed on the columns in `T`. -/
def vecM (h : Vec n) (M : Mat n) (T : Finset (Fin n)) : Vec n := fun j => if j ∈ T then ∑ a, h a * M a j else h j

/-- Columns outside `T` are unit columns. -/
def UnitOff (M : Mat n) (T : Finset (Fin n)) : Prop := ∀ j, j ∉ T → ∀ a, M a j = if a = j then 1 else 0

lemma conjM_eq (E M : Mat n) (T : Finset (Fin n)) (hM : UnitOff M T) : conjM E M T = Mᵀ * E * M := by
  ext i j
  have hcol : ∀ k, k ∉ T → ∀ f : Fin n → ℤ, ∑ a, f a * M a k = f k := fun k hk f => by
    rw [Finset.sum_eq_single k]
    · rw [hM k hk k, if_pos rfl, mul_one]
    · intro a _ ha; rw [hM k hk a, if_neg ha, mul_zero]
    · simp
  have hcol' : ∀ k, k ∉ T → ∀ f : Fin n → ℤ, ∑ a, M a k * f a = f k := fun k hk f => by
    rw [← hcol k hk f]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  simp only [conjM, Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp only [hi, hj, if_true, if_false]
  · simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  · exact (hcol j hj (fun b => ∑ a, M a i * E a b)).symm
  · exact Finset.sum_congr rfl fun b _ => by rw [hcol' i hi (fun a => E a b)]
  · rw [hcol j hj (fun b => ∑ a, M a i * E a b), hcol' i hi (fun a => E a j)]

lemma vecM_eq (h : Vec n) (M : Mat n) (T : Finset (Fin n)) (hM : UnitOff M T) : vecM h M T = h ᵥ* M := by
  funext j
  simp only [vecM, vecMul, dotProduct]
  split_ifs with hj
  · rfl
  · rw [Finset.sum_eq_single j]
    · rw [hM j hj j, if_pos rfl, mul_one]
    · intro a _ ha; rw [hM j hj a, if_neg ha, mul_zero]
    · simp

lemma unitOff_colOp (y : Fin n) (v : Vec n) {T : Finset (Fin n)} (hy : y ∈ T) : UnitOff (colOp y v) T := by
  intro j hj a
  have hjy : j ≠ y := fun e => hj (e ▸ hy)
  simp [colOp, Matrix.updateCol_apply, hjy, Matrix.one_apply, eq_comm]

lemma unitOff_pdivMat (x y : Fin n) (q : ℤ) : UnitOff (pdivMat x y q) {x, y} := by
  intro j hj a
  simp only [mem_insert, mem_singleton, not_or] at hj
  simp [pdivMat, hj.1, hj.2, Matrix.one_apply, eq_comm]

/-! ### The outer step and loop -/

/-- **One outer iteration with budgets, costed**: the pair choice (`9n² + 1`), the close test and close-pair
arithmetic (`n + 10`), the call (`callC`) and its column (`2n`). Also returns the set `T = {x, y}` of changed frame
columns. -/
def stepEvLC (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na : ℕ) : Costed (SO n × (ℕ × ℕ) × Finset (Fin n)) := do
  tick (9 * n * n + 1)
  match choosePair E h with
  | none => pure (.done, (0, 0), ∅)
  | some (x, y) =>
    if h x = h y then pure (.reject, (0, 0), ∅)
    else do
      tick (n + 10)
      if ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0 then
        if symA E x y = 1 then pure (.next (colOp y (ev y - ev x)), (0, 0), {x, y})
        else if symA E x y = 2 then
          if h x - h x / (h y - h x) * (h y - h x) = 0 then pure (.reject, (0, 0), ∅)
          else pure (.next (pdivMat x y (h x / (h y - h x))), (0, 0), {x, y})
        else pure (.reject, (0, 0), ∅)
      else do
        let r ← callC ⟨E, h, y⟩ F Ne Na
        tick (2 * n)
        pure (callSO y r.1, r.2, {x, y})

/-- **The outer loop with budgets, costed**: each frame write `16n² + 2n`. -/
def loopEvLC (F : EvFuel) : ℕ → Mat n → Vec n → ℕ → ℕ → Costed (Res n × (ℕ × ℕ))
  | 0, _, _, _, _ => pure (.outOfFuel, (0, 0))
  | f + 1, E, h, Ne, Na => do
    let r ← stepEvLC F E h Ne Na
    match r.1 with
    | .done => pure (.ok E h, r.2.1)
    | .reject => pure (.rejected, r.2.1)
    | .next M => do
      tick (16 * n * n + 2 * n)
      let q ← loopEvLC F f (conjM E M r.2.2) (vecM h M r.2.2) (Ne - r.2.1.1) (Na - r.2.1.2)
      pure (q.1, r.2.1 + q.2)
    | .oof => pure (.outOfFuel, r.2.1)

/-- **LEVICT with cut-offs, costed** (`descendEvKRun`): the unit-diagonal check (`n + 1`), the zero test (`n + 1`),
the sign normalization (`4n³ + 2n²`), the loop. -/
def descendEvKRunC (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) : Costed (Res n × (ℕ × ℕ)) := do
  tick (n + 1)
  if unitDiag U then do
    tick (n + 1)
    if (List.finRange n).any fun j => decide (h₀ j = 0) then pure (.rejected, (0, 0))
    else do
      tick (4 * n ^ 3 + 2 * n ^ 2)
      loopEvLC F fuel ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) Ne Na
  else pure (.rejected, (0, 0))

/-- **LEVICT with cut-offs, costed** (result only). -/
def descendEvKC (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) : Costed (Res n) := do
  let r ← descendEvKRunC F U h₀ fuel Ne Na
  pure r.1

/-! ### Values -/

lemma evLoopL_ok (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na : ℕ) (s : St n) (W : Vec n) (ε : ℤ),
    (evLoopL c F k Ne Na s).1 = .ok W ε → evLoop c F k s = .ok W ε
  | 0, _, _, _, _, _, h => by simp [evLoopL] at h
  | k + 1, Ne, Na, s, W, ε, h => by
    simp only [evLoopL] at h
    by_cases hlim : Ne < evN c F s ∨ Na < admN c F s
    · rw [if_pos hlim] at h; simp at h
    · rw [if_neg hlim] at h
      simp only [evLoop]
      rcases hs : sel c F s with s' | ⟨W', ε'⟩ | _ | _ <;> rw [hs] at h <;> simp only at h
      · exact evLoopL_ok c F k _ _ s' W ε h
      · exact h
      all_goals cases h

lemma stepEvL_next {F : EvFuel} {E : Mat n} {h : Vec n} {Ne Na : ℕ} {M : Mat n}
    (hs : (stepEvL F E h Ne Na).1 = .next M) : stepEv F E h = .next M := by
  unfold stepEvL at hs
  unfold stepEv
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs <;> simp only at hs ⊢
  · cases hs
  · by_cases h1 : h x = h y
    · rw [if_pos h1] at hs; cases hs
    · rw [if_neg h1] at hs ⊢
      by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · rw [if_pos h2] at hs ⊢
        by_cases h3 : symA E x y = 1
        · rw [if_pos h3] at hs ⊢; exact hs
        · rw [if_neg h3] at hs ⊢
          by_cases h4 : symA E x y = 2
          · rw [if_pos h4] at hs ⊢
            by_cases h5 : h x - h x / (h y - h x) * (h y - h x) = 0
            · rw [if_pos h5] at hs; cases hs
            · rw [if_neg h5] at hs ⊢; exact hs
          · rw [if_neg h4] at hs; cases hs
      · rw [if_neg h2] at hs ⊢
        unfold callSO at hs ⊢
        rcases hl : (evLoopL ⟨E, h, y⟩ F F.adm Ne Na St.init).1 with ⟨W, ε⟩ | _ | _ <;> rw [hl] at hs
        · unfold evCall; rw [evLoopL_ok _ F _ _ _ _ _ _ hl]; exact hs
        all_goals cases hs

section Val

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **One outer iteration, value** (frame invariant at the iteration). -/
theorem stepEvLC_val {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) {E : Mat n} {h : Vec n} {Mt : Mat n}
    (hFr : FInv U h₀ E h Mt) (Ne Na : ℕ) :
    ((stepEvLC F E h Ne Na).val.1, (stepEvLC F E h Ne Na).val.2.1) = stepEvL F E h Ne Na ∧
      ∀ M, (stepEvLC F E h Ne Na).val.1 = .next M → UnitOff M (stepEvLC F E h Ne Na).val.2.2 := by
  unfold stepEvLC stepEvL
  simp only [val_bind, val_tick]
  rcases hc : choosePair E h with _ | ⟨x, y⟩
  · simp
  · simp only
    split_ifs with h1 h2 h3 h4 h5
    · simp
    · simp only [val_bind, val_tick, val_pure]
      exact ⟨by first | trivial | rfl, fun M hM => by
        simp only [SO.next.injEq] at hM; subst hM; exact unitOff_colOp y _ (by simp)⟩
    · simp
    · simp only [val_bind, val_tick, val_pure]
      exact ⟨by first | trivial | rfl, fun M hM => by
        simp only [SO.next.injEq] at hM; subst hM; exact unitOff_pdivMat x y _⟩
    · simp
    · simp only [val_bind, val_tick, val_pure]
      have hcall := call_pos h2
      rw [callC_val hU hFr hc hF hrep hcall Ne Na]
      refine ⟨by first | trivial | rfl, fun M hM => ?_⟩
      unfold callSO at hM
      split at hM <;> simp only [SO.next.injEq, reduceCtorEq] at hM
      subst hM; exact unitOff_colOp y _ (by simp)

/-- **The outer loop, value** (frame invariant at the start). -/
theorem loopEvLC_val {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n),
    FInv U h₀ E h Mt → ∀ Ne Na, (loopEvLC F f E h Ne Na).val = loopEvL F f E h Ne Na
  | 0, _, _, _, _, _, _ => rfl
  | f + 1, E, h, Mt, hFr, Ne, Na => by
    obtain ⟨v1, v2⟩ := stepEvLC_val hU hF hrep hFr Ne Na
    simp only [loopEvLC, loopEvL, val_bind]
    rcases hr : (stepEvLC F E h Ne Na).val with ⟨o, m, T⟩
    rw [hr] at v1 v2
    simp only at v1 v2
    rw [← v1]
    rcases o with _ | _ | M | _
    · rfl
    · rfl
    · simp only [val_bind, val_tick, val_pure]
      have hT := v2 M rfl
      have hst : stepEv F E h = .next M := stepEvL_next (by rw [← v1])
      have hFr' := stepEv_frame hU hFr hst
      rw [conjM_eq E M T hT, vecM_eq h M T hT, loopEvLC_val hF hrep f _ _ _ hFr' _ _]
    · rfl

/-- **LEVICT with cut-offs, costed: value on every input.** -/
theorem descendEvKRunC_val' {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) (fuel Ne Na : ℕ) :
    (descendEvKRunC F U h₀ fuel Ne Na).val = descendEvKRun F U h₀ fuel Ne Na := by
  simp only [descendEvKRunC, descendEvKRun, descendEvLRun, val_bind, val_tick, (unitDiag_iff U).2 hU, if_true]
  split_ifs with h0
  · rfl
  · simp only [val_bind, val_tick]
    have h0' : ∀ j, h₀ j ≠ 0 := fun j hj => h0 (by simp only [List.any_eq_true]; exact ⟨j, by simp, by simp [hj]⟩)
    exact loopEvLC_val hU hF hrep fuel _ _ _ (finv_init hU h0') Ne Na

end Val

theorem descendEvKRunC_val {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) :
    (descendEvKRunC F U h₀ fuel Ne Na).val = descendEvKRun F U h₀ fuel Ne Na := by
  by_cases hU : unitDiag U = true
  · exact descendEvKRunC_val' ((unitDiag_iff U).1 hU) hF hrep fuel Ne Na
  · simp [descendEvKRunC, descendEvKRun, hU]

/-- **Value equality on every input**: the costed run computes `descendEvK`. -/
theorem descendEvKC_val {F : EvFuel} (hF : AdmGood F n) (hrep : F.rep = Rep.least) (U : Mat n) (h₀ : Vec n) (fuel Ne Na : ℕ) :
    (descendEvKC F U h₀ fuel Ne Na).val = descendEvK F U h₀ fuel Ne Na := by
  simp only [descendEvKC, val_bind, val_pure, descendEvK, descendEvKRunC_val hF hrep]

end QuiverMutation.SimpleDesc.Evict
