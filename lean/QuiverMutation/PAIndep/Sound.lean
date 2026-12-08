import QuiverMutation.PAIndep.Syntax

/-!
# Substitution lemmas and soundness of PA in `ℕ`

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 2.

* `Tm.val_subst`, `Fm.sat_subst`: semantic substitution (for substitutable terms);
* `Fm.sat_congr`: truth depends only on the free variables;
* `Derives.sound`: every theorem of PA is true in `ℕ` under every assignment; `Derives.consistent`.
-/

namespace PAIndep

open Function

namespace Tm

theorem val_congr {ρ ρ' : ℕ → ℕ} : ∀ (t : Tm), (∀ y ∈ t.vars, ρ y = ρ' y) → t.val ρ = t.val ρ'
  | var i, h => h i (by simp [vars])
  | zero, _ => rfl
  | succ t, h => by simp [val_congr t (by simpa [vars] using h)]
  | add t u, h => by
      simp only [vars, List.mem_append] at h
      simp [val_congr t (fun y hy => h y (.inl hy)), val_congr u (fun y hy => h y (.inr hy))]
  | mul t u, h => by
      simp only [vars, List.mem_append] at h
      simp [val_congr t (fun y hy => h y (.inl hy)), val_congr u (fun y hy => h y (.inr hy))]

theorem val_update_of_not_mem {ρ : ℕ → ℕ} {y : ℕ} {t : Tm} (h : y ∉ t.vars) (v : ℕ) :
    t.val (update ρ y v) = t.val ρ :=
  val_congr t fun z hz => by
    rw [update_of_ne]; rintro rfl; exact h hz

theorem val_subst (ρ : ℕ → ℕ) (x : ℕ) (s : Tm) :
    ∀ t : Tm, (t.subst x s).val ρ = t.val (update ρ x (s.val ρ))
  | var i => by
      by_cases h : i = x
      · subst h; simp [subst]
      · simp [subst, h]
  | zero => rfl
  | succ t => by simp [subst, val_subst ρ x s t]
  | add t u => by simp [subst, val_subst ρ x s t, val_subst ρ x s u]
  | mul t u => by simp [subst, val_subst ρ x s t, val_subst ρ x s u]

end Tm

namespace Fm

theorem sat_congr : ∀ (p : Fm) {ρ ρ' : ℕ → ℕ}, (∀ y ∈ p.freeVars, ρ y = ρ' y) → (p.sat ρ ↔ p.sat ρ')
  | eq t u, ρ, ρ', h => by
      simp only [freeVars, List.mem_append] at h
      simp [Tm.val_congr t (fun y hy => h y (.inl hy)), Tm.val_congr u (fun y hy => h y (.inr hy))]
  | lt t u, ρ, ρ', h => by
      simp only [freeVars, List.mem_append] at h
      simp [Tm.val_congr t (fun y hy => h y (.inl hy)), Tm.val_congr u (fun y hy => h y (.inr hy))]
  | imp p q, ρ, ρ', h => by
      simp only [freeVars, List.mem_append] at h
      simp only [sat_imp, sat_congr p (fun y hy => h y (.inl hy)), sat_congr q (fun y hy => h y (.inr hy))]
  | neg p, ρ, ρ', h => by
      simp only [sat_neg, sat_congr p (fun y hy => h y (by simpa [freeVars] using hy))]
  | all x p, ρ, ρ', h => by
      simp only [sat_all]
      refine forall_congr' fun v => sat_congr p fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [update_of_ne hyx, update_of_ne hyx]
        exact h y (by simp [freeVars, List.mem_filter, hy, hyx])

theorem sat_update_of_not_mem {p : Fm} {x : ℕ} (h : x ∉ p.freeVars) (ρ : ℕ → ℕ) (v : ℕ) :
    p.sat (update ρ x v) ↔ p.sat ρ :=
  sat_congr p fun y hy => by
    rw [update_of_ne]; rintro rfl; exact h hy

theorem sat_subst (x : ℕ) (s : Tm) :
    ∀ (p : Fm), p.Substitutable x s → ∀ ρ : ℕ → ℕ,
      ((p.subst x s).sat ρ ↔ p.sat (update ρ x (s.val ρ)))
  | eq t u, _, ρ => by simp [subst, Tm.val_subst]
  | lt t u, _, ρ => by simp [subst, Tm.val_subst]
  | imp p q, h, ρ => by
      simp only [subst, sat_imp, sat_subst x s p h.1 ρ, sat_subst x s q h.2 ρ]
  | neg p, h, ρ => by simp only [subst, sat_neg, sat_subst x s p h ρ]
  | all y p, h, ρ => by
      by_cases hyx : y = x
      · subst hyx
        simp [subst]
      · rcases h with h | ⟨hys, hp⟩
        · exact absurd h hyx
        simp only [subst, hyx, if_false, sat_all]
        refine forall_congr' fun v => ?_
        rw [sat_subst x s p hp, Tm.val_update_of_not_mem hys, update_comm hyx]

theorem substitutable_of_vars_nil (x : ℕ) {s : Tm} (hs : s.vars = []) :
    ∀ p : Fm, p.Substitutable x s
  | eq _ _ => trivial
  | lt _ _ => trivial
  | imp p q => ⟨substitutable_of_vars_nil x hs p, substitutable_of_vars_nil x hs q⟩
  | neg p => substitutable_of_vars_nil x hs p
  | all _ p => .inr ⟨by simp [hs], substitutable_of_vars_nil x hs p⟩

/-- `S x` is always substitutable for `x`. -/
theorem substitutable_succ_var (x : ℕ) : ∀ p : Fm, p.Substitutable x (.succ (.var x))
  | eq _ _ => trivial
  | lt _ _ => trivial
  | imp p q => ⟨substitutable_succ_var x p, substitutable_succ_var x q⟩
  | neg p => substitutable_succ_var x p
  | all y p => by
      by_cases h : y = x
      · exact .inl h
      · exact .inr ⟨by simp [Tm.vars, h], substitutable_succ_var x p⟩

end Fm

open Fm

/-- **Soundness**: every theorem of PA is true in `ℕ` under every assignment. -/
theorem Derives.sound {p : Fm} (h : Derives p) : ∀ ρ : ℕ → ℕ, p.sat ρ := by
  induction h with
  | mp _ _ ih1 ih2 => exact fun ρ => ih1 ρ (ih2 ρ)
  | gen x _ ih => exact fun ρ v => ih _
  | ax1 p q => intro ρ; simp only [sat_imp]; tauto
  | ax2 p q r => intro ρ; simp only [sat_imp]; tauto
  | ax3 p q => intro ρ; simp only [sat_imp, sat_neg]; tauto
  | allDist x p q => intro ρ; simp only [sat_imp, sat_all]; exact fun h1 h2 v => h1 v (h2 v)
  | allVac x p hx => intro ρ; simp only [sat_imp, sat_all]; exact fun hp v => (sat_update_of_not_mem hx ρ v).2 hp
  | allInst x t p hs =>
      intro ρ
      simp only [sat_imp, sat_all]
      exact fun h => (sat_subst x t p hs ρ).2 (h _)
  | eqRefl t => intro ρ; rfl
  | eqLeib x t u p ht hu =>
      intro ρ
      simp only [sat_imp, sat_eq]
      intro htu hpt
      rw [sat_subst x u p hu ρ, ← htu]
      exact (sat_subst x t p ht ρ).1 hpt
  | succNeZero t => intro ρ; simp
  | succInj t u => intro ρ; simp
  | addZero t => intro ρ; simp
  | addSucc t u => intro ρ; simp; omega
  | mulZero t => intro ρ; simp
  | mulSucc t u => intro ρ; simp [Nat.mul_succ]
  | ltZero t => intro ρ; simp
  | ltSucc t u => intro ρ; simp; omega
  | ind x p =>
      intro ρ
      simp only [inductionAx, sat_imp, sat_all]
      intro h0 hs v
      have h0' := (sat_subst x .zero p (substitutable_of_vars_nil x rfl p) ρ).1 h0
      induction v with
      | zero => simpa using h0'
      | succ n ih =>
          have := (sat_subst x _ p (substitutable_succ_var x p) _).1 (hs n ih)
          simpa using this

/-- **Consistency** of PA. -/
theorem Derives.consistent : ¬ Derives bot := fun h => sat_bot (fun _ => 0) (h.sound _)

end PAIndep
