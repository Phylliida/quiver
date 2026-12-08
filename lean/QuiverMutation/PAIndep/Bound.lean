import QuiverMutation.PAIndep.CutElim
import QuiverMutation.PAIndep.Lift

/-!
# Σ₁ witness bounding

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 8.

* `Sigma1`: the standard syntactic Σ₁ class of PA formulas: atoms and negated atoms, `∧`, `∨`, unbounded `∃`,
  and bounded quantifiers `∀ x < t`, `∃ x < t` with arbitrary terms `t` not containing `x`;
* `IF.Sig d k`: the corresponding infinitary class at parameter `k`, bounded-`∀` bounds `≤ iterSP d k`;
* `Der.bounding`: a cut-free `⊢^α_{0,k} Γ` of `Sig d k` formulas makes some member of `Γ` true with all
  `∃`-witnesses `≤ F (lift d α) k`.
The bounding argument follows the skeleton of Mira-Cult/math (`CutElim/Bounding.lean`, with `liftOrd`); our
formulation and proofs.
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

/-- Infinitary Σ₁ formulas at parameter `k` (term depth `d` for bounded quantifiers). -/
inductive Sig (d : ℕ) : ℕ → IF → Prop
  | lit (k : ℕ) (b : Bool) : Sig d k (lit b)
  | and {k : ℕ} {A B : IF} : Sig d k A → Sig d k B → Sig d k (and A B)
  | or {k : ℕ} {A B : IF} : Sig d k A → Sig d k B → Sig d k (or A B)
  | ex {k : ℕ} {f : ℕ → IF} : (∀ m, Sig d (max k m) (f m)) → Sig d k (ex f)
  | ball {k V : ℕ} {f : ℕ → IF} : V ≤ iterSP d k → (∀ n, n < V → Sig d (max k n) (f n)) →
      Sig d k (all fun n => or (lit (!decide (n < V))) (f n))

theorem Sig.mono {d k : ℕ} {A : IF} (h : Sig d k A) : ∀ {k' : ℕ}, k ≤ k' → Sig d k' A := by
  induction h with
  | lit _ b => exact fun _ => .lit _ b
  | and _ _ ih1 ih2 => exact fun hk => .and (ih1 hk) (ih2 hk)
  | or _ _ ih1 ih2 => exact fun hk => .or (ih1 hk) (ih2 hk)
  | ex _ ih => exact fun hk => .ex fun m => ih m (max_le_max hk le_rfl)
  | ball hV _ ih => exact fun hk => .ball (hV.trans (iterSP_mono_k hk _)) fun n hn => ih n hn (max_le_max hk le_rfl)

theorem Sig.inv_all {d k : ℕ} {g : ℕ → IF} (h : Sig d k (IF.all g)) :
    ∃ (V : ℕ) (f : ℕ → IF), g = (fun n => IF.or (IF.lit (!decide (n < V))) (f n)) ∧ V ≤ iterSP d k ∧
      ∀ n, n < V → Sig d (max k n) (f n) := by
  cases h with
  | ball hV hf => exact ⟨_, _, rfl, hV, hf⟩

theorem Sig.inv_ex {d k : ℕ} {f : ℕ → IF} (h : Sig d k (IF.ex f)) : ∀ m, Sig d (max k m) (f m) := by
  cases h with
  | ex hf => exact hf

theorem Sig.inv_and {d k : ℕ} {A B : IF} (h : Sig d k (IF.and A B)) : Sig d k A ∧ Sig d k B := by
  cases h with
  | and h1 h2 => exact ⟨h1, h2⟩

theorem Sig.inv_or {d k : ℕ} {A B : IF} (h : Sig d k (IF.or A B)) : Sig d k A ∧ Sig d k B := by
  cases h with
  | or h1 h2 => exact ⟨h1, h2⟩

end IF

namespace Der

/-- **Σ₁ witness bounding** for cut-free derivations. -/
theorem bounding {d : ℕ} {α : E0} {k : ℕ} {Γ : List IF} (dr : Der 0 α k Γ) :
    d + 2 ≤ k → (∀ X ∈ Γ, Sig d k X) → ∃ X ∈ Γ, EvalB (F (lift d α) k) X := by
  have hstep : ∀ {k : ℕ} {α β : E0} {x : ℕ}, d + 2 ≤ k → β < α → N β ≤ iterSP d k →
      x ≤ iterSP (d + 1) k → F (lift d β) x ≤ F (lift d α) k := fun hk h hn hx => F_lift_step hk h hn hx
  have hkK : ∀ k, k ≤ iterSP (d + 1) k := fun k => le_iterSP k (d + 1)
  have hkd : ∀ k, k ≤ iterSP d k := fun k => le_iterSP k d
  induction dr with
  | ax hm => exact fun _ _ => ⟨_, hm, rfl⟩
  | @and α β₁ β₂ k Γ A B hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro hk hΓ
    obtain ⟨hA, hB⟩ := (hΓ _ hm).inv_and
    have b1 := hstep hk h1 (hn1.trans (hkd k)) (hkK k)
    have b2 := hstep hk h2 (hn2.trans (hkd k)) (hkK k)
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
    have b1 := hstep hk h1 (hn1.trans (hkd k)) (hkK k)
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
    by_cases hC : ∃ X ∈ Γ, EvalB (F (lift d α) k) X
    · exact hC
    · refine ⟨_, hm, fun n => ?_⟩
      by_cases hnV : n < V
      · have hnK : max k n ≤ iterSP d k := max_le (hkd k) (hnV.le.trans hV)
        obtain ⟨X, hX, hXe⟩ := ih n (hk.trans (le_max_left _ _)) (by
          intro Y hY; rcases List.mem_cons.1 hY with rfl | hY
          · exact .or (.lit _ _) (hf n hnV)
          · exact (hΓ Y hY).mono (le_max_left _ _))
        have b := hstep hk (hb n) ((hn n).trans hnK) (hnK.trans (iterSP_mono k (Nat.le_succ d)))
        rcases List.mem_cons.1 hX with rfl | hX
        · exact hXe.mono b
        · exact absurd ⟨X, hX, hXe.mono b⟩ hC
      · exact Or.inl (by simp [EvalB, hnV])
  | @ex α β k m Γ f hm hmk h1 hn1 _ ih =>
    intro hk hΓ
    have hfm := (hΓ _ hm).inv_ex m
    rw [max_eq_left hmk] at hfm
    have b1 := hstep hk h1 (hn1.trans (hkd k)) (hkK k)
    obtain ⟨X, hX, hXe⟩ := ih hk (by
      intro Y hY; rcases List.mem_cons.1 hY with rfl | hY
      · exact hfm
      · exact hΓ Y hY)
    rcases List.mem_cons.1 hX with rfl | hX
    · exact ⟨_, hm, m, hmk.trans (lt_F _ k).le, hXe.mono b1⟩
    · exact ⟨X, hX, hXe.mono b1⟩
  | cut hr0 => exact absurd hr0 (Nat.not_lt_zero _)
  | @bump α β k Γ hk1 hb0 h1 hn1 _ ih =>
    intro hk hΓ
    obtain ⟨X, hX, hXe⟩ := ih (hk.trans (le_stepParam _)) (fun Y hY => (hΓ Y hY).mono (le_stepParam _))
    have hsp : stepParam k ≤ iterSP (d + 1) k := stepParam_mono (le_iterSP k d)
    exact ⟨X, hX, hXe.mono (hstep hk h1 (hn1.trans (hkd k)) hsp)⟩

end Der

/-! ### The syntactic Σ₁ class -/

/-- **Standard Σ₁ formulas**: atoms and negated atoms, `∧`, `∨`, unbounded `∃`, and bounded `∀ x < t` with
`x ∉ t` (bounded `∃ x < t` is `∃ x (x < t ∧ ·)`, see `Sigma1.bex`). -/
inductive Sigma1 : Fm → Prop
  | eq (t u : Tm) : Sigma1 (.eq t u)
  | lt (t u : Tm) : Sigma1 (.lt t u)
  | neq (t u : Tm) : Sigma1 (.neg (.eq t u))
  | nlt (t u : Tm) : Sigma1 (.neg (.lt t u))
  | and {p q : Fm} : Sigma1 p → Sigma1 q → Sigma1 (p.and q)
  | or {p q : Fm} : Sigma1 p → Sigma1 q → Sigma1 (p.or q)
  | ex (x : ℕ) {p : Fm} : Sigma1 p → Sigma1 (Fm.ex x p)
  | ball (x : ℕ) (t : Tm) {p : Fm} : x ∉ t.vars → Sigma1 p → Sigma1 (Fm.bAll x t p)

theorem Sigma1.bex (x : ℕ) (t : Tm) {p : Fm} (hp : Sigma1 p) : Sigma1 (Fm.bEx x t p) :=
  .ex x (.and (.lt _ _) hp)

/-- Maximal depth of the terms of a formula. -/
def Fm.tdm : Fm → ℕ
  | .eq t u => max (tdepth t) (tdepth u)
  | .lt t u => max (tdepth t) (tdepth u)
  | .imp p q => max p.tdm q.tdm
  | .neg p => p.tdm
  | .all _ p => p.tdm

theorem sig_tr {p : Fm} (hp : Sigma1 p) : ∀ {d k : ℕ} {ρ : ℕ → ℕ}, p.tdm ≤ d → 1 ≤ k →
    (∀ v, ρ v ≤ k) → Sig d k (tr p ρ) := by
  induction hp with
  | eq t u => exact fun _ _ _ => .lit _ _
  | lt t u => exact fun _ _ _ => .lit _ _
  | neq t u => exact fun _ _ _ => .lit _ _
  | nlt t u => exact fun _ _ _ => .lit _ _
  | and _ _ ih1 ih2 =>
    intro d k ρ hd hk hρ
    have h1 : _ ≤ d := (Nat.le_max_left _ _).trans (show _ ≤ d from by simpa [Fm.and, Fm.tdm] using hd)
    have h2 : _ ≤ d := (Nat.le_max_right _ _).trans (show _ ≤ d from by simpa [Fm.and, Fm.tdm] using hd)
    have := Sig.and (ih1 h1 hk hρ) (ih2 h2 hk hρ)
    simpa [Fm.and, tr, neg] using this
  | or _ _ ih1 ih2 =>
    intro d k ρ hd hk hρ
    have h1 : _ ≤ d := (Nat.le_max_left _ _).trans (show _ ≤ d from by simpa [Fm.or, Fm.tdm] using hd)
    have h2 : _ ≤ d := (Nat.le_max_right _ _).trans (show _ ≤ d from by simpa [Fm.or, Fm.tdm] using hd)
    have := Sig.or (ih1 h1 hk hρ) (ih2 h2 hk hρ)
    simpa [Fm.or, tr, neg] using this
  | @ex x p _ ih =>
    intro d k ρ hd hk hρ
    have : Sig d k (ex fun v => tr p (Function.update ρ x v)) := by
      refine .ex fun m => ih (by simpa [Fm.ex, Fm.tdm] using hd) (hk.trans (le_max_left _ _)) fun v => ?_
      by_cases hv : v = x
      · subst hv; simp
      · rw [Function.update_of_ne hv]; exact (hρ v).trans (le_max_left _ _)
    simpa [Fm.ex, tr, neg] using this
  | @ball x t p hxt _ ih =>
    intro d k ρ hd hk hρ
    have hdt : tdepth t ≤ d := by
      simp only [Fm.bAll, Fm.tdm, tdepth] at hd; omega
    have hdp : p.tdm ≤ d := by
      simp only [Fm.bAll, Fm.tdm] at hd; omega
    have hfun : tr (Fm.bAll x t p) ρ =
        all fun n => or (lit (!decide (n < t.val ρ))) (tr p (Function.update ρ x n)) := by
      simp only [Fm.bAll, tr, neg, Tm.val_var, Function.update_self, Tm.val_update_of_not_mem hxt]
    rw [hfun]
    refine .ball ((val_le_iterSP hk hρ t).trans (iterSP_mono k hdt)) fun n hn =>
      ih hdp (hk.trans (le_max_left _ _)) fun v => ?_
    by_cases hv : v = x
    · subst hv; simp
    · rw [Function.update_of_ne hv]; exact (hρ v).trans (le_max_left _ _)

end PAIndep
