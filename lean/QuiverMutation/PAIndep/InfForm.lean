import QuiverMutation.PAIndep.Sound

/-!
# Closed infinitary formulas and the translation of PA formulas

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 5.

`IF`: closed infinitary formulas in negation normal form over `ℕ` (true/false literals, binary `∧`, `∨`,
`ω`-ary `∀`, `∃`), with involutive negation `IF.neg`, truth `IF.T` and uniform rank bounds `IF.RankLe`.
`IF.tr ρ p` is the closed instance of the PA formula `p` under the assignment `ρ` (atoms are evaluated).
Main facts: `IF.T_tr` (truth), `IF.rankLe_tr` (rank `≤ Fm.depth p`), `IF.tr_subst` (substitution),
`IF.tr_congr`. Design after the Schütte–Tait style used in Mira-Cult/math
(`pa-independent-beepers/lean/BeeperPA/CutElim/InfForm.lean`); our own code.
-/

namespace PAIndep

/-- Closed infinitary formulas in negation normal form. -/
inductive IF where
  | lit (b : Bool)
  | and (A B : IF)
  | or (A B : IF)
  | all (f : ℕ → IF)
  | ex (f : ℕ → IF)

namespace IF

/-- De Morgan negation. -/
def neg : IF → IF
  | lit b => lit (!b)
  | and A B => or A.neg B.neg
  | or A B => and A.neg B.neg
  | all f => ex fun n => (f n).neg
  | ex f => all fun n => (f n).neg

@[simp] theorem neg_neg : ∀ A : IF, A.neg.neg = A
  | lit b => by simp [neg]
  | and A B => by simp [neg, neg_neg A, neg_neg B]
  | or A B => by simp [neg, neg_neg A, neg_neg B]
  | all f => by simp only [neg]; exact congrArg all (funext fun n => neg_neg (f n))
  | ex f => by simp only [neg]; exact congrArg ex (funext fun n => neg_neg (f n))

/-- Truth in `ℕ`. -/
def T : IF → Prop
  | lit b => b = true
  | and A B => T A ∧ T B
  | or A B => T A ∨ T B
  | all f => ∀ n, T (f n)
  | ex f => ∃ n, T (f n)

theorem T_neg : ∀ A : IF, T A.neg ↔ ¬ T A
  | lit b => by cases b <;> simp [neg, T]
  | and A B => by simp only [neg, T, T_neg A, T_neg B]; tauto
  | or A B => by simp only [neg, T, T_neg A, T_neg B]; tauto
  | all f => by simp only [neg, T, T_neg, not_forall]
  | ex f => by simp only [neg, T, T_neg, not_exists]

/-- Rank bound, by recursion on the formula. -/
def rk : IF → ℕ → Prop
  | lit _, _ => True
  | and A B, r => match r with
    | 0 => False
    | r + 1 => rk A r ∧ rk B r
  | or A B, r => match r with
    | 0 => False
    | r + 1 => rk A r ∧ rk B r
  | all f, r => match r with
    | 0 => False
    | r + 1 => ∀ n, rk (f n) r
  | ex f, r => match r with
    | 0 => False
    | r + 1 => ∀ n, rk (f n) r

/-- Uniform rank bound `rank A ≤ r`. -/
def RankLe (r : ℕ) (A : IF) : Prop := rk A r

@[simp] theorem rankLe_lit (r : ℕ) (b : Bool) : RankLe r (lit b) := trivial
@[simp] theorem rankLe_and (r : ℕ) (A B : IF) : RankLe (r + 1) (and A B) ↔ RankLe r A ∧ RankLe r B := Iff.rfl
@[simp] theorem rankLe_or (r : ℕ) (A B : IF) : RankLe (r + 1) (or A B) ↔ RankLe r A ∧ RankLe r B := Iff.rfl
@[simp] theorem rankLe_all (r : ℕ) (f : ℕ → IF) : RankLe (r + 1) (all f) ↔ ∀ n, RankLe r (f n) := Iff.rfl
@[simp] theorem rankLe_ex (r : ℕ) (f : ℕ → IF) : RankLe (r + 1) (ex f) ↔ ∀ n, RankLe r (f n) := Iff.rfl
@[simp] theorem not_rankLe_zero_and (A B : IF) : ¬ RankLe 0 (and A B) := id
@[simp] theorem not_rankLe_zero_or (A B : IF) : ¬ RankLe 0 (or A B) := id
@[simp] theorem not_rankLe_zero_all (f : ℕ → IF) : ¬ RankLe 0 (all f) := id
@[simp] theorem not_rankLe_zero_ex (f : ℕ → IF) : ¬ RankLe 0 (ex f) := id

theorem RankLe.mono : ∀ {A : IF} {r r' : ℕ}, RankLe r A → r ≤ r' → RankLe r' A
  | lit _, _, _, _, _ => trivial
  | and A B, r, r', h, h' => by
      cases r with
      | zero => exact (not_rankLe_zero_and _ _ h).elim
      | succ r =>
        obtain ⟨r', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
        exact ⟨RankLe.mono h.1 (by omega), RankLe.mono h.2 (by omega)⟩
  | or A B, r, r', h, h' => by
      cases r with
      | zero => exact (not_rankLe_zero_or _ _ h).elim
      | succ r =>
        obtain ⟨r', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
        exact ⟨RankLe.mono h.1 (by omega), RankLe.mono h.2 (by omega)⟩
  | all f, r, r', h, h' => by
      cases r with
      | zero => exact (not_rankLe_zero_all _ h).elim
      | succ r =>
        obtain ⟨r', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
        exact fun n => RankLe.mono (h n) (by omega)
  | ex f, r, r', h, h' => by
      cases r with
      | zero => exact (not_rankLe_zero_ex _ h).elim
      | succ r =>
        obtain ⟨r', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
        exact fun n => RankLe.mono (h n) (by omega)

theorem RankLe.neg : ∀ {A : IF} {r : ℕ}, RankLe r A → RankLe r A.neg
  | lit _, _, _ => trivial
  | and A B, r, h => by
      cases r with
      | zero => exact (not_rankLe_zero_and _ _ h).elim
      | succ r => exact ⟨RankLe.neg h.1, RankLe.neg h.2⟩
  | or A B, r, h => by
      cases r with
      | zero => exact (not_rankLe_zero_or _ _ h).elim
      | succ r => exact ⟨RankLe.neg h.1, RankLe.neg h.2⟩
  | all f, r, h => by
      cases r with
      | zero => exact (not_rankLe_zero_all _ h).elim
      | succ r => exact fun n => RankLe.neg (h n)
  | ex f, r, h => by
      cases r with
      | zero => exact (not_rankLe_zero_ex _ h).elim
      | succ r => exact fun n => RankLe.neg (h n)

/-! ### Translation of PA formulas -/

/-- The closed instance of `p` under the assignment `ρ`. -/
def tr : Fm → (ℕ → ℕ) → IF
  | .eq t u, ρ => lit (decide (t.val ρ = u.val ρ))
  | .lt t u, ρ => lit (decide (t.val ρ < u.val ρ))
  | .imp p q, ρ => or (tr p ρ).neg (tr q ρ)
  | .neg p, ρ => (tr p ρ).neg
  | .all x p, ρ => all fun v => tr p (Function.update ρ x v)

/-- Logical depth of a PA formula (negation is free). -/
def _root_.PAIndep.Fm.depth : Fm → ℕ
  | .eq _ _ => 0
  | .lt _ _ => 0
  | .imp p q => max p.depth q.depth + 1
  | .neg p => p.depth
  | .all _ p => p.depth + 1

theorem rankLe_tr : ∀ (p : Fm) (ρ : ℕ → ℕ), RankLe p.depth (tr p ρ)
  | .eq _ _, _ => trivial
  | .lt _ _, _ => trivial
  | .imp p q, ρ => ⟨((rankLe_tr p ρ).neg).mono (Nat.le_max_left _ _),
      (rankLe_tr q ρ).mono (Nat.le_max_right _ _)⟩
  | .neg p, ρ => (rankLe_tr p ρ).neg
  | .all _ p, ρ => fun v => rankLe_tr p _

theorem T_tr : ∀ (p : Fm) (ρ : ℕ → ℕ), T (tr p ρ) ↔ p.sat ρ
  | .eq t u, ρ => by simp [tr, T]
  | .lt t u, ρ => by simp [tr, T]
  | .imp p q, ρ => by simp only [tr, T, T_neg, T_tr p ρ, T_tr q ρ, Fm.sat_imp]; tauto
  | .neg p, ρ => by simp only [tr, T_neg, T_tr p ρ, Fm.sat_neg]
  | .all x p, ρ => by simp only [tr, T, T_tr p, Fm.sat_all]

theorem tr_congr : ∀ (p : Fm) {ρ ρ' : ℕ → ℕ}, (∀ y ∈ p.freeVars, ρ y = ρ' y) → tr p ρ = tr p ρ'
  | .eq t u, ρ, ρ', h => by
      simp only [Fm.freeVars, List.mem_append] at h
      simp [tr, Tm.val_congr t (fun y hy => h y (.inl hy)), Tm.val_congr u (fun y hy => h y (.inr hy))]
  | .lt t u, ρ, ρ', h => by
      simp only [Fm.freeVars, List.mem_append] at h
      simp [tr, Tm.val_congr t (fun y hy => h y (.inl hy)), Tm.val_congr u (fun y hy => h y (.inr hy))]
  | .imp p q, ρ, ρ', h => by
      simp only [Fm.freeVars, List.mem_append] at h
      simp only [tr, tr_congr p (fun y hy => h y (.inl hy)), tr_congr q (fun y hy => h y (.inr hy))]
  | .neg p, ρ, ρ', h => by
      simp only [tr, tr_congr p (fun y hy => h y (by simpa [Fm.freeVars] using hy))]
  | .all x p, ρ, ρ', h => by
      simp only [tr]
      refine congrArg all (funext fun v => tr_congr p fun y hy => ?_)
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
        exact h y (by simp [Fm.freeVars, List.mem_filter, hy, hyx])

theorem tr_update_of_not_mem {p : Fm} {x : ℕ} (h : x ∉ p.freeVars) (ρ : ℕ → ℕ) (v : ℕ) :
    tr p (Function.update ρ x v) = tr p ρ :=
  tr_congr p fun y hy => by
    rw [Function.update_of_ne]; rintro rfl; exact h hy

theorem tr_subst (x : ℕ) (s : Tm) :
    ∀ (p : Fm), p.Substitutable x s → ∀ ρ : ℕ → ℕ,
      tr (p.subst x s) ρ = tr p (Function.update ρ x (s.val ρ))
  | .eq t u, _, ρ => by simp [Fm.subst, tr, Tm.val_subst]
  | .lt t u, _, ρ => by simp [Fm.subst, tr, Tm.val_subst]
  | .imp p q, h, ρ => by simp only [Fm.subst, tr, tr_subst x s p h.1 ρ, tr_subst x s q h.2 ρ]
  | .neg p, h, ρ => by simp only [Fm.subst, tr, tr_subst x s p h ρ]
  | .all y p, h, ρ => by
      by_cases hyx : y = x
      · subst hyx
        simp only [Fm.subst, if_true, tr]
        exact congrArg all (funext fun v => by rw [Function.update_idem])
      · rcases h with h | ⟨hys, hp⟩
        · exact absurd h hyx
        simp only [Fm.subst, hyx, if_false, tr]
        refine congrArg all (funext fun v => ?_)
        rw [tr_subst x s p hp, Tm.val_update_of_not_mem hys, Function.update_comm hyx]

end IF

end PAIndep
