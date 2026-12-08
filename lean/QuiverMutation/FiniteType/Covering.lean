import QuiverMutation.FiniteType.SeedAct

/-!
# The covering argument (FZFT, Theorem 2b)

An abstract mutation system: states `S` with mutations `mu k`, relabellings `act σ`, and a *shadow*
`sh : S → Seed n` (an extended exchange matrix `(B; C)`) compatible with both. A mutation at `k` is *green*
if column `k` of `C` is nonnegative. Assume, on an invariant set of states:
* mutations are involutive, the `c`-vectors are sign-coherent and have pairwise distinct columns;
* a potential `Φ` (invariant under permuting columns) strictly decreases along green mutations (termination);
* two green mutations at a state can be completed to green paths meeting up to relabelling (local confluence;
  in the application: the rank-2 relations).

Then (Newman's lemma) all states reachable from `s₀` have the same green normal form up to relabelling,
and lifting a green normal-form path shows that **the shadow is injective on reachable states**
(`sh_injective`): two reachable states with the same `(B; C)` coincide.
-/

namespace QuiverMutation

namespace FiniteType

variable {n : ℕ} {S : Type*}

section Defs

variable (mu : Fin n → S → S) (sh : S → Seed n)

/-- Run a mutation sequence (left to right). -/
def runS (s : S) (p : List (Fin n)) : S := p.foldl (fun s k => mu k s) s

/-- Green direction: column `k` of the shadow's `C` is nonnegative. -/
def GreenAt (s : S) (k : Fin n) : Prop := ∀ i, 0 ≤ (sh s).C i k

/-- A path of green mutations. -/
def GreenPath : S → List (Fin n) → Prop
  | _, [] => True
  | s, k :: p => GreenAt sh s k ∧ GreenPath (mu k s) p

/-- No green direction. -/
def SinkAt (s : S) : Prop := ∀ k, ¬ GreenAt sh s k

@[simp] lemma runS_nil (s : S) : runS mu s [] = s := rfl
@[simp] lemma runS_cons (s : S) (k : Fin n) (p : List (Fin n)) : runS mu s (k :: p) = runS mu (mu k s) p := rfl
@[simp] lemma greenPath_nil (s : S) : GreenPath mu sh s [] := trivial
@[simp] lemma greenPath_cons (s : S) (k : Fin n) (p : List (Fin n)) :
    GreenPath mu sh s (k :: p) ↔ GreenAt sh s k ∧ GreenPath mu sh (mu k s) p := Iff.rfl

lemma runS_append (s : S) (p r : List (Fin n)) : runS mu s (p ++ r) = runS mu (runS mu s p) r := by
  simp [runS, List.foldl_append]

lemma greenPath_append (s : S) (p r : List (Fin n)) :
    GreenPath mu sh s (p ++ r) ↔ GreenPath mu sh s p ∧ GreenPath mu sh (runS mu s p) r := by
  induction p generalizing s with
  | nil => simp
  | cons k p ih => simp only [List.cons_append, greenPath_cons, ih, runS_cons, and_assoc]

end Defs

/-- Hypotheses of the covering argument on an invariant set `I` of states. -/
structure CovHyp (mu : Fin n → S → S) (act : Equiv.Perm (Fin n) → S → S) (sh : S → Seed n)
    (I : S → Prop) (Φ : Mat n → ℕ) : Prop where
  mu_I : ∀ s k, I s → I (mu k s)
  act_I : ∀ s σ, I s → I (act σ s)
  mumu : ∀ s k, I s → mu k (mu k s) = s
  act_one : ∀ s, act 1 s = s
  act_mul : ∀ s σ τ, act τ (act σ s) = act (σ * τ) s
  mu_act : ∀ s σ k, I s → mu k (act σ s) = act σ (mu (σ k) s)
  sh_mu : ∀ s k, I s → sh (mu k s) = (sh s).mutate k
  sh_act : ∀ s σ, sh (act σ s) = (sh s).perm σ
  sign : ∀ s k, I s → (∀ i, 0 ≤ (sh s).C i k) ∨ (∀ i, (sh s).C i k ≤ 0)
  pot_perm : ∀ (C : Mat n) (σ : Equiv.Perm (Fin n)), Φ (fun i j => C i (σ j)) = Φ C
  pot : ∀ s k, I s → GreenAt sh s k → Φ (sh (mu k s)).C < Φ (sh s).C
  conf : ∀ s k l, I s → k ≠ l → GreenAt sh s k → GreenAt sh s l →
    ∃ (p q : List (Fin n)) (σ : Equiv.Perm (Fin n)), GreenPath mu sh s (k :: p) ∧
      GreenPath mu sh s (l :: q) ∧ runS mu s (k :: p) = act σ (runS mu s (l :: q))
  inj : ∀ s, I s → Function.Injective fun j i => (sh s).C i j

namespace CovHyp

variable {mu : Fin n → S → S} {act : Equiv.Perm (Fin n) → S → S} {sh : S → Seed n} {I : S → Prop}
  {Φ : Mat n → ℕ} (H : CovHyp mu act sh I Φ)
include H

lemma runS_I {s : S} (hs : I s) (p : List (Fin n)) : I (runS mu s p) := by
  induction p generalizing s with
  | nil => exact hs
  | cons k p ih => exact ih (H.mu_I s k hs)

lemma greenAt_act (s : S) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    GreenAt sh (act σ s) k ↔ GreenAt sh s (σ k) := by
  simp only [GreenAt, H.sh_act, Seed.perm_C]

lemma sinkAt_act (s : S) (σ : Equiv.Perm (Fin n)) : SinkAt sh (act σ s) ↔ SinkAt sh s := by
  simp only [SinkAt, H.greenAt_act]
  constructor
  · intro h k hk; exact h (σ.symm k) (by simpa using hk)
  · intro h k hk; exact h _ hk

/-- Transport of paths along a relabelling. -/
lemma runS_act {s : S} (hs : I s) (σ : Equiv.Perm (Fin n)) (p : List (Fin n)) :
    runS mu (act σ s) p = act σ (runS mu s (p.map σ)) ∧
      (GreenPath mu sh (act σ s) p ↔ GreenPath mu sh s (p.map σ)) := by
  induction p generalizing s with
  | nil => exact ⟨rfl, Iff.rfl⟩
  | cons k p ih =>
    obtain ⟨h1, h2⟩ := ih (H.mu_I s (σ k) hs)
    simp only [runS_cons, greenPath_cons, List.map_cons, H.mu_act s σ k hs, H.greenAt_act]
    exact ⟨h1, and_congr Iff.rfl h2⟩

/-- Equivalence up to relabelling. -/
def Eqv (act : Equiv.Perm (Fin n) → S → S) (s t : S) : Prop := ∃ σ, s = act σ t

omit H in
lemma eqv_refl' (h1 : ∀ s, act 1 s = s) (s : S) : Eqv act s s := ⟨1, (h1 s).symm⟩

lemma eqv_symm {s t : S} (h : Eqv act s t) : Eqv act t s := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ⁻¹, by rw [H.act_mul, mul_inv_cancel, H.act_one]⟩

lemma eqv_trans {s t u : S} (h1 : Eqv act s t) (h2 : Eqv act t u) : Eqv act s u := by
  obtain ⟨σ, rfl⟩ := h1; obtain ⟨τ, rfl⟩ := h2
  exact ⟨τ * σ, by rw [H.act_mul]⟩

/-- Termination: every state has a green path to a sink. -/
lemma exists_nf {s : S} (hs : I s) : ∃ p, GreenPath mu sh s p ∧ SinkAt sh (runS mu s p) := by
  induction h : Φ (sh s).C using Nat.strong_induction_on generalizing s with
  | _ m ih =>
  by_cases hsink : SinkAt sh s
  · exact ⟨[], trivial, hsink⟩
  · simp only [SinkAt, not_forall, not_not] at hsink
    obtain ⟨k, hk⟩ := hsink
    obtain ⟨p, hp, hp'⟩ := ih _ (h ▸ H.pot s k hs hk) (H.mu_I s k hs) rfl
    exact ⟨k :: p, ⟨hk, hp⟩, hp'⟩

/-- **Newman's lemma**: green normal forms are unique up to relabelling. -/
lemma nf_unique {s : S} (hs : I s) {p₁ p₂ : List (Fin n)} (h₁ : GreenPath mu sh s p₁)
    (h₁' : SinkAt sh (runS mu s p₁)) (h₂ : GreenPath mu sh s p₂) (h₂' : SinkAt sh (runS mu s p₂)) :
    Eqv act (runS mu s p₁) (runS mu s p₂) := by
  induction h : Φ (sh s).C using Nat.strong_induction_on generalizing s p₁ p₂ with
  | _ m ih =>
  match p₁, p₂, h₁, h₂ with
  | [], [], _, _ => exact eqv_refl' H.act_one _
  | [], l :: q, _, h₂ => exact absurd h₂.1 (h₁' l)
  | k :: p, [], h₁, _ => exact absurd h₁.1 (h₂' k)
  | k :: p, l :: q, h₁, h₂ =>
    by_cases hkl : k = l
    · subst hkl
      exact ih _ (h ▸ H.pot s k hs h₁.1) (H.mu_I s k hs) h₁.2 h₁' h₂.2 h₂' rfl
    obtain ⟨p', q', σ, hp', hq', heq⟩ := H.conf s k l hs hkl h₁.1 h₂.1
    have hu'I : I (runS mu (mu l s) q') := H.runS_I (H.mu_I s l hs) q'
    obtain ⟨r, hr, hr'⟩ := H.exists_nf hu'I
    -- from `mu l s`: the path `q' ++ r`
    have e2 : Eqv act (runS mu (mu l s) q) (runS mu (mu l s) (q' ++ r)) :=
      ih _ (h ▸ H.pot s l hs h₂.1) (H.mu_I s l hs) h₂.2 h₂' ((greenPath_append _ _ _ _ _).2 ⟨hq'.2, hr⟩)
        (by rw [runS_append]; exact hr') rfl
    -- from `mu k s`: the path `p' ++ σ⁻¹ r`
    have hmap : (r.map σ.symm).map σ = r := by simp [List.map_map, Function.comp_def]
    obtain ⟨t1, t2⟩ := H.runS_act hu'I σ (r.map σ.symm)
    rw [hmap] at t1 t2
    have heq' : runS mu (mu k s) p' = act σ (runS mu (mu l s) q') := heq
    have e1 : Eqv act (runS mu (mu k s) p) (runS mu (mu k s) (p' ++ r.map σ.symm)) :=
      ih _ (h ▸ H.pot s k hs h₁.1) (H.mu_I s k hs) h₁.2 h₁'
        ((greenPath_append _ _ _ _ _).2 ⟨hp'.2, by rw [heq']; exact t2.2 hr⟩)
        (by rw [runS_append, heq', t1, H.sinkAt_act]; exact hr') rfl
    rw [runS_append, heq', t1] at e1
    rw [runS_append] at e2
    exact H.eqv_trans e1 (H.eqv_trans ⟨σ, rfl⟩ (H.eqv_symm e2))

lemma runS_reverse {s : S} (hs : I s) (p : List (Fin n)) : runS mu (runS mu s p) p.reverse = s := by
  induction p generalizing s with
  | nil => rfl
  | cons k p ih =>
    rw [runS_cons, List.reverse_cons, runS_append, ih (H.mu_I s k hs)]
    exact H.mumu s k hs

omit H in
lemma runS_snoc (s : S) (ks : List (Fin n)) (k : Fin n) : runS mu s (ks ++ [k]) = mu k (runS mu s ks) := by
  rw [runS_append]; rfl

/-- All reachable states have the same green normal form up to relabelling. -/
lemma nf_reach {s₀ : S} (h₀ : I s₀) {p₀ : List (Fin n)} (hp₀ : GreenPath mu sh s₀ p₀)
    (hp₀' : SinkAt sh (runS mu s₀ p₀)) (ks : List (Fin n)) :
    ∀ p, GreenPath mu sh (runS mu s₀ ks) p → SinkAt sh (runS mu (runS mu s₀ ks) p) →
      Eqv act (runS mu (runS mu s₀ ks) p) (runS mu s₀ p₀) := by
  induction ks using List.reverseRecOn with
  | nil => exact fun p hp hp' => H.nf_unique h₀ hp hp' hp₀ hp₀'
  | append_singleton ks k ih =>
    intro p hp hp'
    rw [runS_snoc] at hp hp' ⊢
    have hsI := H.runS_I h₀ ks
    set s := runS mu s₀ ks with hsdef
    by_cases hg : GreenAt sh s k
    · exact ih (k :: p) ⟨hg, hp⟩ hp'
    · have hg' : GreenAt sh (mu k s) k := by
        rcases H.sign s k hsI with h | h
        · exact absurd h hg
        · intro i
          show 0 ≤ (sh (mu k s)).C i k
          rw [H.sh_mu s k hsI]; simp only [Seed.mutate, if_pos]; linarith [h i]
      obtain ⟨q, hq, hq'⟩ := H.exists_nf hsI
      have hback : GreenPath mu sh (mu k s) (k :: q) := ⟨hg', by rw [H.mumu s k hsI]; exact hq⟩
      have hback' : SinkAt sh (runS mu (mu k s) (k :: q)) := by
        rw [runS_cons, H.mumu s k hsI]; exact hq'
      have e := H.nf_unique (H.mu_I s k hsI) hp hp' hback hback'
      rw [runS_cons, H.mumu s k hsI] at e
      exact H.eqv_trans e (ih q hq hq')

/-- Two states with the same shadow follow the same green paths. -/
lemma follow {s₁ s₂ : S} (h₁ : I s₁) (h₂ : I s₂) (hsh : sh s₁ = sh s₂) (p : List (Fin n)) :
    (GreenPath mu sh s₁ p → GreenPath mu sh s₂ p) ∧ sh (runS mu s₁ p) = sh (runS mu s₂ p) := by
  induction p generalizing s₁ s₂ with
  | nil => exact ⟨fun _ => trivial, hsh⟩
  | cons k p ih =>
    have e : sh (mu k s₁) = sh (mu k s₂) := by rw [H.sh_mu _ _ h₁, H.sh_mu _ _ h₂, hsh]
    obtain ⟨i1, i2⟩ := ih (H.mu_I _ k h₁) (H.mu_I _ k h₂) e
    refine ⟨fun hp => ⟨?_, i1 hp.2⟩, i2⟩
    have := hp.1; unfold GreenAt at this ⊢; rwa [← hsh]

/-- **The shadow is injective on reachable states.** -/
theorem sh_injective {s₀ : S} (h₀ : I s₀) (ks₁ ks₂ : List (Fin n))
    (hsh : sh (runS mu s₀ ks₁) = sh (runS mu s₀ ks₂)) : runS mu s₀ ks₁ = runS mu s₀ ks₂ := by
  have hI₁ := H.runS_I h₀ ks₁
  have hI₂ := H.runS_I h₀ ks₂
  obtain ⟨p₀, hp₀, hp₀'⟩ := H.exists_nf h₀
  obtain ⟨p, hp, hp'⟩ := H.exists_nf hI₁
  obtain ⟨f1, f2⟩ := H.follow hI₁ hI₂ hsh p
  have hp2 := f1 hp
  have hp2' : SinkAt sh (runS mu (runS mu s₀ ks₂) p) := by
    intro k hk; exact hp' k (by unfold GreenAt at hk ⊢; rwa [f2])
  obtain ⟨σ, hσ⟩ := H.eqv_trans (H.nf_reach h₀ hp₀ hp₀' ks₁ p hp hp')
    (H.eqv_symm (H.nf_reach h₀ hp₀ hp₀' ks₂ p hp2 hp2'))
  have hσ1 : σ = 1 := by
    have hI := H.runS_I hI₂ p
    have e : sh (runS mu (runS mu s₀ ks₂) p) = (sh (runS mu (runS mu s₀ ks₂) p)).perm σ := by
      rw [← H.sh_act, ← hσ, f2]
    ext j
    have := H.inj _ hI (a₁ := σ j) (a₂ := j) (funext fun i => by
      have := congrArg (fun t : Seed n => t.C i j) e
      simp only [Seed.perm_C] at this; exact this.symm)
    rw [this]; rfl
  subst hσ1
  rw [H.act_one] at hσ
  rw [← H.runS_reverse hI₁ p, hσ, H.runS_reverse hI₂ p]

end CovHyp

end FiniteType

end QuiverMutation
