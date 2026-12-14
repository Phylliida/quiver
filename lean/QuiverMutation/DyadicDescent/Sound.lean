import QuiverMutation.DyadicDescent.GhostStep

/-!
# Soundness of the dyadic descent on every input (`DESCENT-PROOF.md` Theorem 3.1)

* `nbSlot_adj`: the neighbouring slot is adjacent;
* `ginv_sweepLoop`, `ginv_sweepD`, `ginv_reduceLoop`: the ghost invariant survives every step;
* `nextPairD_none`: when `next_pair()` is `None`, all contacts between labels of different priority are `≤ 0`;
* **`reduceD_sound : SoundStmt`**: an `ok V` result is upper unitriangular, obtuse, and `Lᵀ V L = U` for an
  integral `L` whose columns are real roots of `V + Vᵀ`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ}

lemma nbSlot_adj {pos q : Fin n} {right : Bool} (h : nbSlot pos right = some q) :
    (q.val = pos.val + 1 ∧ right = true) ∨ (pos.val = q.val + 1 ∧ right = false) := by
  unfold nbSlot at h
  cases right <;> simp only [if_true, Bool.false_eq_true, if_false] at h <;> split_ifs at h with h1 <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · right; exact ⟨by simp; omega, rfl⟩
  · left; exact ⟨rfl, rfl⟩

lemma GInv.G_symm {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n} (hI : GInv U w st T)
    (i j : Fin n) : st.G i j = st.G j i := by
  rw [hI.G, hI.G, bilS_comm]

/-- The swap of two slots in the order `(pos, q)` or `(q, pos)` is the same permutation. -/
lemma swap_lohi {pos q : Fin n} :
    (q.val = pos.val + 1 → Equiv.swap pos q = Equiv.swap pos q) ∧
      (pos.val = q.val + 1 → Equiv.swap pos q = Equiv.swap q pos) :=
  ⟨fun _ => rfl, fun _ => Equiv.swap_comm pos q⟩

/-- **One step of the sweep loop** (exchange, then possibly a crossing) keeps the ghost invariant. -/
theorem ginv_step {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n} (hI : GInv U w st T)
    {pos q : Fin n} (hadj : q.val = pos.val + 1 ∨ pos.val = q.val + 1) :
    (st.G (st.order pos) (st.order q) = 0 →
      GInv U w { st with order := (Equiv.swap pos q).trans st.order } T) ∧
    (∀ b st2, crossD { st with order := (Equiv.swap pos q).trans st.order } (st.order pos) (st.order q) =
      .ok (b, st2) → ∃ T2, GInv U w st2 T2) := by
  -- reduce to `lo < hi`
  obtain ⟨lo, hi, hlh, hsw, hpq⟩ : ∃ lo hi : Fin n, hi.val = lo.val + 1 ∧
      Equiv.swap pos q = Equiv.swap lo hi ∧
      ((st.order pos = st.order lo ∧ st.order q = st.order hi) ∨
        (st.order pos = st.order hi ∧ st.order q = st.order lo)) := by
    rcases hadj with h | h
    · exact ⟨pos, q, h, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨q, pos, h, Equiv.swap_comm pos q, Or.inr ⟨rfl, rfl⟩⟩
  rw [hsw]
  constructor
  · intro h0
    apply ginv_swap0 hI hlh
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact h0
    · rw [← h1, ← h2, hI.G_symm]; exact h0
  · intro b st2 hcr
    obtain ⟨x, y, hs, hc⟩ := crossD_ok hcr
    obtain ⟨hxy, hgap1, -⟩ := shorterD_ok hs
    obtain ⟨p, q', r, s, ct, hco, hx, hy, -, ho, hh, he, hG⟩ := crossCore_ok hc
    refine ⟨crossT T x y p q' r s, ginv_cross_core hI hlh ?_ ?_ hco hx hy ho hh he hG⟩
    · rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
    · have := (hI.e x).1; have := (hI.e y).1; simp only at hgap1; omega

/-- The sweep loop keeps the ghost invariant. -/
theorem ginv_sweepLoop {U : Mat n} {w : Fin n → ℤ} (t : Fin n) (right : Bool) :
    ∀ (k : ℕ) (st : FState n) (T : Fin n → Vec n) (b : Bool) (st' : FState n), GInv U w st T →
      sweepLoop t right k st = .ok (b, st') → ∃ T', GInv U w st' T' := by
  intro k
  induction k with
  | zero =>
    intro st T b st' hI h
    simp only [sweepLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact ⟨T, hI⟩
  | succ k ih =>
    intro st T b st' hI h
    simp only [sweepLoop] at h
    cases hq : nbSlot (st.order.symm t) right with
    | none =>
      rw [hq] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact ⟨T, hI⟩
    | some q =>
      rw [hq] at h
      simp only at h
      have hadj : q.val = (st.order.symm t).val + 1 ∨ (st.order.symm t).val = q.val + 1 := by
        rcases nbSlot_adj hq with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have hstep := ginv_step hI hadj
      rw [Equiv.apply_symm_apply] at hstep
      split_ifs at h with hneg hpos
      · cases hcr : crossD { st with order := (Equiv.swap (st.order.symm t) q).trans st.order } t
            (st.order q) with
        | error ex => rw [hcr] at h; cases h
        | ok res =>
          obtain ⟨b2, st2⟩ := res
          obtain ⟨T2, hI2⟩ := hstep.2 b2 st2 hcr
          rw [hcr] at h
          cases b2 with
          | true =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h; exact ⟨T2, hI2⟩
          | false => exact ih st2 T2 b st' hI2 h
      · exact ih _ T b st' (hstep.1 (by omega)) h

theorem ginv_sweepD {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n} (hI : GInv U w st T)
    {x y : Fin n} {b : Bool} {st' : FState n} (h : sweepD st x y = .ok (b, st')) :
    ∃ T', GInv U w st' T' := by
  unfold sweepD at h
  cases hs : shorterD st x y with
  | error ex => rw [hs] at h; cases h
  | ok tg =>
    obtain ⟨t, g⟩ := tg
    rw [hs] at h
    exact ginv_sweepLoop t _ _ st T b st' hI h

/-- When `next_pair()` is `None`, every contact from a lower to a higher priority is `≤ 0`. -/
theorem nextPairD_none {st : FState n} (h : nextPairD st = none) :
    ∀ i j, prio st i < prio st j → st.G i j ≤ 0 := by
  intro i j hij
  by_contra hpos
  push Not at hpos
  have hmem : i ∈ partners st j := by
    simp only [partners, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨hij, hpos⟩
  have hcand : j ∈ (List.finRange n).filter fun y => !(partners st y).isEmpty := by
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem hmem
  unfold nextPairD at h
  cases hy : ((List.finRange n).filter fun y => !(partners st y).isEmpty).argmin (prio st) with
  | none =>
    rw [List.argmin_eq_none] at hy
    rw [hy] at hcand; simp at hcand
  | some y =>
    rw [hy] at h
    simp only at h
    have hymem := List.argmin_mem hy
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.isEmpty_eq_false_iff] at hymem
    cases hx : (partners st y).argmin (fun x => toLex (slotDist st x y, prio st x)) with
    | none => rw [List.argmin_eq_none] at hx; exact hymem hx
    | some x => rw [hx] at h; cases h

/-- `reduce()`'s loop keeps the ghost invariant and ends with `next_pair() = None`. -/
theorem ginv_reduceLoop {U : Mat n} {w : Fin n → ℤ} :
    ∀ (fuel : ℕ) (st : FState n) (T : Fin n → Vec n) (comp : List (Fin n × Fin n)) (st' : FState n),
      GInv U w st T → reduceLoop fuel st comp = some (.ok st') →
        (∃ T', GInv U w st' T') ∧ nextPairD st' = none := by
  intro fuel
  induction fuel with
  | zero => intro st T comp st' _ h; simp [reduceLoop] at h
  | succ fuel ih =>
    intro st T comp st' hI h
    simp only [reduceLoop] at h
    cases hp : nextPairD st with
    | none =>
      rw [hp] at h; simp only [Option.some.injEq, Except.ok.injEq] at h
      subst h; exact ⟨⟨T, hI⟩, hp⟩
    | some xy =>
      obtain ⟨x, y⟩ := xy
      rw [hp] at h
      simp only at h
      cases hs : sweepD st x y with
      | error ex => rw [hs] at h; cases h
      | ok res =>
        obtain ⟨b, st2⟩ := res
        obtain ⟨T2, hI2⟩ := ginv_sweepD hI hs
        rw [hs] at h
        cases b with
        | true => exact ih st2 T2 [] st' hI2 h
        | false =>
          simp only at h
          split_ifs at h
          · simp at h
          · exact ih st2 T2 _ st' hI2 h

lemma prio_injective (st : FState n) : Function.Injective (prio st) := by
  intro i j h
  unfold prio at h
  have hi := i.2
  have hj := j.2
  have h1 : (bitLen (st.h i) * n + i.val) % n = (bitLen (st.h j) * n + j.val) % n := by rw [h]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_comm, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj] at h1
  exact Fin.ext h1

/-- The returned matrix is the Euler Gram matrix of the final slot family. -/
lemma outV_eq {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n} (hI : GInv U w st T) :
    outV st = gramM U (slotF st T) := by
  ext a b
  unfold outV
  split_ifs with h1 h2
  · rw [hI.G, bil_add_symm]
    have := hI.tri.lower b a h1
    simp only [gramM, Matrix.of_apply] at this ⊢
    simp only [slotF] at this
    rw [this, add_zero]; rfl
  · subst h2; exact (hI.tri.diag a).symm
  · have hba : b < a := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2)
    exact (hI.tri.lower a b hba).symm

/-- **Soundness** (`DESCENT-PROOF.md` Theorem 3.1). -/
theorem reduceD_sound : SoundStmt := by
  intro n U w err V hU h
  unfold reduceD at h
  cases hi : initD U w err with
  | error ex => rw [hi] at h; cases ex <;> cases h
  | ok st =>
    rw [hi] at h
    simp only at h
    cases hl : reduceLoop (fuelD w) st [] with
    | none => rw [hl] at h; cases h
    | some res =>
      rw [hl] at h
      cases res with
      | error ex => cases ex <;> cases h
      | ok st' =>
        simp only [Outcome.ok.injEq] at h
        subst h
        obtain ⟨⟨T', hI'⟩, hnone⟩ := ginv_reduceLoop _ st _ [] st' (ginv_init hU hi) hl
        rw [outV_eq hI']
        set F := slotF st' T'
        refine ⟨hI'.tri, fun i j hij => ?_, ?_⟩
        · -- obtuse
          have hne : st'.order i ≠ st'.order j := fun h => (ne_of_lt hij) (st'.order.injective h)
          have hle : st'.G (st'.order i) (st'.order j) ≤ 0 := by
            rcases lt_or_gt_of_ne (fun h => hne (prio_injective st' h)) with h1 | h1
            · exact nextPairD_none hnone _ _ h1
            · rw [hI'.G_symm]; exact nextPairD_none hnone _ _ h1
          have := congrArg (fun M => M i j) (outV_eq hI')
          simp only [outV, if_pos hij] at this
          rw [← this]; exact hle
        · obtain ⟨Lm, hLm, hroot⟩ := hI'.frame
          refine ⟨Lm, ?_, fun k => ?_⟩
          · rw [gramM_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc,
              hLm, transpose_one, Matrix.one_mul, Matrix.mul_one]
          · have e : gramM U F + (gramM U F)ᵀ = (colMat F)ᵀ * (U + Uᵀ) * colMat F := by
              rw [gramM_eq, Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_mul,
                transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]
            rw [e]; exact hroot k

end QuiverMutation.DyadicDescent
