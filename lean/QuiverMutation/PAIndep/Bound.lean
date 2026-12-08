import QuiverMutation.PAIndep.CutElim

/-!
# Σ₁ witness bounding

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 8.

* `Sigma1`: the syntactic Σ₁ class of PA formulas used here: atoms and negated atoms, `∧`, `∨`, `∃`, and
  bounded `∀ x < y` with a *variable* bound `y ≠ x` (every Σ₁ formula is logically equivalent to one of
  these, via `∀ x < t, φ ⟺ ∃ y (y = t ∧ ∀ x < y, φ)`);
* `IF.Sig k`: the corresponding infinitary class at parameter `k` (bounded-`∀` bounds `≤ k`);
* `Der.bounding`: a cut-free `⊢^α_{0,k} Γ` of `Sig k` formulas makes some member of `Γ` true with all
  `∃`-witnesses `≤ F α k`.
The bounding argument follows the skeleton of Mira-Cult/math (`CutElim/Bounding.lean`); restricting bounded
quantifiers to variable bounds keeps every witness below the current parameter, so no ordinal lifting is
needed (our simplification).
-/

namespace PAIndep

open IF E0

namespace IF

/-- Truth with every `∃`-witness `≤ M`. -/
def EvalB (M : ℕ) : IF → Prop
  | lit b => b = true
  | and A B => EvalB M A ∧ EvalB M B
  | or A B => EvalB M A ∨ EvalB M B
  | all f => ∀ n, EvalB M (f n)
  | ex f => ∃ n ≤ M, EvalB M (f n)

theorem EvalB.mono {M M' : ℕ} (h : M ≤ M') : ∀ {A : IF}, EvalB M A → EvalB M' A
  | lit _, hA => hA
  | and _ _, hA => ⟨EvalB.mono h hA.1, EvalB.mono h hA.2⟩
  | or _ _, hA => hA.elim (fun h' => .inl (EvalB.mono h h')) (fun h' => .inr (EvalB.mono h h'))
  | all _, hA => fun n => EvalB.mono h (hA n)
  | ex _, hA => let ⟨n, hn, h'⟩ := hA; ⟨n, hn.trans h, EvalB.mono h h'⟩

theorem EvalB.T {M : ℕ} : ∀ {A : IF}, EvalB M A → A.T
  | lit _, hA => hA
  | and _ _, hA => ⟨EvalB.T hA.1, EvalB.T hA.2⟩
  | or _ _, hA => hA.elim (fun h' => .inl (EvalB.T h')) (fun h' => .inr (EvalB.T h'))
  | all _, hA => fun n => EvalB.T (hA n)
  | ex _, hA => let ⟨n, _, h'⟩ := hA; ⟨n, EvalB.T h'⟩

/-- Infinitary Σ₁ formulas at parameter `k`. -/
inductive Sig : ℕ → IF → Prop
  | lit (k : ℕ) (b : Bool) : Sig k (lit b)
  | and {k : ℕ} {A B : IF} : Sig k A → Sig k B → Sig k (and A B)
  | or {k : ℕ} {A B : IF} : Sig k A → Sig k B → Sig k (or A B)
  | ex {k : ℕ} {f : ℕ → IF} : (∀ m, Sig (max k m) (f m)) → Sig k (ex f)
  | ball {k V : ℕ} {f : ℕ → IF} : V ≤ k → (∀ n, n < V → Sig k (f n)) →
      Sig k (all fun n => or (lit (!decide (n < V))) (f n))

theorem Sig.mono {k : ℕ} {A : IF} (h : Sig k A) : ∀ {k' : ℕ}, k ≤ k' → Sig k' A := by
  induction h with
  | lit _ b => exact fun _ => .lit _ b
  | and _ _ ih1 ih2 => exact fun hk => .and (ih1 hk) (ih2 hk)
  | or _ _ ih1 ih2 => exact fun hk => .or (ih1 hk) (ih2 hk)
  | ex _ ih => exact fun hk => .ex fun m => ih m (max_le_max hk le_rfl)
  | ball hV _ ih => exact fun hk => .ball (hV.trans hk) fun n hn => ih n hn hk

theorem Sig.inv_all {k : ℕ} {g : ℕ → IF} (h : Sig k (IF.all g)) :
    ∃ (V : ℕ) (f : ℕ → IF), g = (fun n => IF.or (IF.lit (!decide (n < V))) (f n)) ∧ V ≤ k ∧
      ∀ n, n < V → Sig k (f n) := by
  cases h with
  | ball hV hf => exact ⟨_, _, rfl, hV, hf⟩

theorem Sig.inv_ex {k : ℕ} {f : ℕ → IF} (h : Sig k (IF.ex f)) : ∀ m, Sig (max k m) (f m) := by
  cases h with
  | ex hf => exact hf

theorem Sig.inv_and {k : ℕ} {A B : IF} (h : Sig k (IF.and A B)) : Sig k A ∧ Sig k B := by
  cases h with
  | and h1 h2 => exact ⟨h1, h2⟩

theorem Sig.inv_or {k : ℕ} {A B : IF} (h : Sig k (IF.or A B)) : Sig k A ∧ Sig k B := by
  cases h with
  | or h1 h2 => exact ⟨h1, h2⟩

end IF

namespace Der

/-- **Σ₁ witness bounding** for cut-free derivations. -/
theorem bounding {α : E0} {k : ℕ} {Γ : List IF} (d : Der 0 α k Γ) :
    1 ≤ k → (∀ X ∈ Γ, Sig k X) → ∃ X ∈ Γ, EvalB (F α k) X := by
  induction d with
  | ax hm => exact fun _ _ => ⟨_, hm, rfl⟩
  | @and α β₁ β₂ k Γ A B hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro hk hΓ
    obtain ⟨hA, hB⟩ := (hΓ _ hm).inv_and
    have b1 := F_le_of_lt h1 hn1
    have b2 := F_le_of_lt h2 hn2
    obtain ⟨X, hX, hXe⟩ := ih1 hk (by
      intro Y hY; rcases List.mem_cons.1 hY with rfl | hY
      · exact hA
      · exact hΓ Y hY)
    rcases List.mem_cons.1 hX with rfl | hX
    · obtain ⟨Y, hY, hYe⟩ := ih2 hk (by
        intro Z hZ; rcases List.mem_cons.1 hZ with rfl | hZ
        · exact hB
        · exact hΓ Z hZ)
      rcases List.mem_cons.1 hY with rfl | hY
      · exact ⟨_, hm, hXe.mono b1, hYe.mono b2⟩
      · exact ⟨Y, hY, hYe.mono b2⟩
    · exact ⟨X, hX, hXe.mono b1⟩
  | @or α β k Γ A B hm h1 hn1 _ ih =>
    intro hk hΓ
    obtain ⟨hA, hB⟩ := (hΓ _ hm).inv_or
    have b1 := F_le_of_lt h1 hn1
    obtain ⟨X, hX, hXe⟩ := ih hk (by
      intro Y hY; rcases List.mem_cons.1 hY with rfl | hY
      · exact hA
      · rcases List.mem_cons.1 hY with rfl | hY
        · exact hB
        · exact hΓ Y hY)
    rcases List.mem_cons.1 hX with rfl | hX
    · exact ⟨_, hm, .inl (hXe.mono b1)⟩
    · rcases List.mem_cons.1 hX with rfl | hX
      · exact ⟨_, hm, .inr (hXe.mono b1)⟩
      · exact ⟨X, hX, hXe.mono b1⟩
  | @all α β k Γ g hm hb hn _ ih =>
    intro hk hΓ
    obtain ⟨V, f, rfl, hV, hf⟩ := (hΓ _ hm).inv_all
    by_cases hC : ∃ X ∈ Γ, EvalB (F α k) X
    · exact hC
    · refine ⟨_, hm, fun n => ?_⟩
      by_cases hnV : n < V
      · have hkn : max k n = k := max_eq_left (by omega)
        obtain ⟨X, hX, hXe⟩ := ih n (by omega) (by
          intro Y hY; rcases List.mem_cons.1 hY with rfl | hY
          · rw [hkn]; exact .or (.lit _ _) (hf n hnV)
          · exact (hΓ Y hY).mono (le_max_left _ _))
        rw [hkn] at hXe
        have b : F (β n) k ≤ F α k := F_le_of_lt (hb n) (by have := hn n; rw [hkn] at this; exact this)
        rcases List.mem_cons.1 hX with rfl | hX
        · exact hXe.mono b
        · exact absurd ⟨X, hX, hXe.mono b⟩ hC
      · exact Or.inl (by simp [EvalB, hnV])
  | @ex α β k m Γ f hm hmk h1 hn1 _ ih =>
    intro hk hΓ
    have hfm := (hΓ _ hm).inv_ex m
    rw [max_eq_left hmk] at hfm
    have b1 := F_le_of_lt h1 hn1
    obtain ⟨X, hX, hXe⟩ := ih hk (by
      intro Y hY; rcases List.mem_cons.1 hY with rfl | hY
      · exact hfm
      · exact hΓ Y hY)
    rcases List.mem_cons.1 hX with rfl | hX
    · exact ⟨_, hm, m, hmk.trans (lt_F α k).le, hXe.mono b1⟩
    · exact ⟨X, hX, hXe.mono b1⟩
  | cut hr0 => exact absurd hr0 (Nat.not_lt_zero _)
  | @bump α β k Γ hk1 hb0 h1 hn1 _ ih =>
    intro hk hΓ
    obtain ⟨X, hX, hXe⟩ := ih (hk.trans (le_stepParam _)) (fun Y hY => (hΓ Y hY).mono (le_stepParam _))
    exact ⟨X, hX, hXe.mono (F_bump_step hk1 hb0 h1 hn1)⟩

end Der

/-! ### The syntactic Σ₁ class -/

/-- Syntactic Σ₁ formulas (bounded universal quantifiers with variable bounds). -/
inductive Sigma1 : Fm → Prop
  | eq (t u : Tm) : Sigma1 (.eq t u)
  | lt (t u : Tm) : Sigma1 (.lt t u)
  | neq (t u : Tm) : Sigma1 (.neg (.eq t u))
  | nlt (t u : Tm) : Sigma1 (.neg (.lt t u))
  | and {p q : Fm} : Sigma1 p → Sigma1 q → Sigma1 (p.and q)
  | or {p q : Fm} : Sigma1 p → Sigma1 q → Sigma1 (p.or q)
  | ex (x : ℕ) {p : Fm} : Sigma1 p → Sigma1 (Fm.ex x p)
  | ball (x y : ℕ) {p : Fm} : x ≠ y → Sigma1 p → Sigma1 (Fm.bAll x (.var y) p)

theorem sig_tr {p : Fm} (hp : Sigma1 p) : ∀ {k : ℕ} {ρ : ℕ → ℕ}, (∀ v, ρ v ≤ k) → Sig k (tr p ρ) := by
  induction hp with
  | eq t u => exact fun _ => .lit _ _
  | lt t u => exact fun _ => .lit _ _
  | neq t u => exact fun _ => .lit _ _
  | nlt t u => exact fun _ => .lit _ _
  | and _ _ ih1 ih2 =>
    intro k ρ hρ
    have := Sig.and (ih1 hρ) (ih2 hρ)
    simpa [Fm.and, tr, neg] using this
  | or _ _ ih1 ih2 =>
    intro k ρ hρ
    have := Sig.or (ih1 hρ) (ih2 hρ)
    simpa [Fm.or, tr, neg] using this
  | @ex x p _ ih =>
    intro k ρ hρ
    have : Sig k (ex fun v => tr p (Function.update ρ x v)) := by
      refine .ex fun m => ih fun v => ?_
      by_cases hv : v = x
      · subst hv; simp
      · rw [Function.update_of_ne hv]; exact (hρ v).trans (le_max_left _ _)
    simpa [Fm.ex, tr, neg] using this
  | @ball x y p hxy _ ih =>
    intro k ρ hρ
    have hfun : tr (Fm.bAll x (.var y) p) ρ =
        all fun n => or (lit (!decide (n < ρ y))) (tr p (Function.update ρ x n)) := by
      simp only [Fm.bAll, tr, neg, Tm.val_var]
      refine congrArg all (funext fun n => ?_)
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hxy)]
    rw [hfun]
    refine .ball (hρ y) fun n hn => ih fun v => ?_
    by_cases hv : v = x
    · subst hv; simp; exact (hn.trans_le (hρ y)).le
    · rw [Function.update_of_ne hv]; exact hρ v

end PAIndep
