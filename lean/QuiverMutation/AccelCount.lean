import Mathlib

/-!
# Counting the macro-steps of ACCEL-R (writeup Theorem `accelr`, the count)

An abstract run of ACCEL-R: a call on an index set `I` either returns (no positive pair), performs
a thick macro-move and continues, or performs an *episode*: the top `y` of `I`, a recursive call on
`I \ {y}`, a reduction of `y` modulo `I \ {y}` with `k ≤ U_{|I|-1}` macro-firings (hypothesis
UG), and the rest of the call. The indices of `Call` record the number of macro-steps `c`, of thick
steps `t`, of episodes directly followed by an episode of the same call `d`, and whether the call
starts with an episode `s`.

* `cost_le`: `c ≤ t + Σ_{r<|I|} U_r · (t + d + [s])` (pure counting).
* `pot_le`: if thick steps and directly-followed episodes lower a potential `Ψ` by `1`
  (Lemma `consecutive`, which receives the sub-call of the episode) and reductions do not raise
  it, then `t + d ≤ Ψ(start) - Ψ(end)`.
* `accel_count`: with `Ψ ≥ 0` and `Ψ(start) ≤ B`, `c ≤ B + Σ_{r=1}^{n-1} U_r · (B + 1)`; with
  `B = nX` this is Theorem `accelr`.
-/

namespace QuiverMutation

namespace Accel

/-- The data of an ACCEL-R system: positive pairs, thick macro-moves, tops and reductions. -/
structure Sys (σ ι : Type*) where
  pos : Finset ι → σ → Prop
  hasThick : Finset ι → σ → Prop
  thick : Finset ι → σ → σ → Prop
  top : Finset ι → σ → ι → Prop
  red : Finset ι → ι → σ → σ → ℕ → Prop

variable {σ ι : Type*} [DecidableEq ι]

/-- Runs of ACCEL-R: `Call A U I Γ Γ' c t d s`. -/
inductive Call (A : Sys σ ι) (U : ℕ → ℕ) : Finset ι → σ → σ → ℕ → ℕ → ℕ → Bool → Prop
  | done {I : Finset ι} {Γ : σ} : ¬ A.pos I Γ → Call A U I Γ Γ 0 0 0 false
  | thick {I : Finset ι} {Γ Γ1 Γ2 : σ} {c t d : ℕ} {s : Bool} : A.thick I Γ Γ1 →
      Call A U I Γ1 Γ2 c t d s → Call A U I Γ Γ2 (c + 1) (t + 1) d false
  | episode {I : Finset ι} {Γ Γ1 Γ2 Γ3 : σ} {y : ι} {c1 t1 d1 k c2 t2 d2 : ℕ} {s1 s2 : Bool} :
      A.pos I Γ → ¬ A.hasThick I Γ → A.top I Γ y → y ∈ I → 2 ≤ I.card →
      Call A U (I.erase y) Γ Γ1 c1 t1 d1 s1 → A.red (I.erase y) y Γ1 Γ2 k → k ≤ U (I.card - 1) →
      Call A U I Γ2 Γ3 c2 t2 d2 s2 →
      Call A U I Γ Γ3 (c1 + k + c2) (t1 + t2) (d1 + d2 + if s2 then 1 else 0) true

/-- `Σ_{r = 1}^{m - 1} U_r`. -/
def usum (U : ℕ → ℕ) (m : ℕ) : ℕ := ∑ r ∈ Finset.Ico 1 m, U r

lemma usum_succ (U : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) : usum U (m + 1) = usum U m + U m := by
  unfold usum; rw [Finset.sum_Ico_succ_top hm]

lemma bool_le_one (s : Bool) : (if s then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

/-- **The cost invariant.** -/
theorem cost_le {A : Sys σ ι} {U : ℕ → ℕ} {I : Finset ι} {Γ Γ' : σ} {c t d : ℕ} {s : Bool}
    (h : Call A U I Γ Γ' c t d s) :
    c ≤ t + usum U I.card * (t + d + if s then 1 else 0) := by
  induction h with
  | done _ => simp
  | @thick I Γ Γ1 Γ2 c t d s _ _ ih =>
    have hb := bool_le_one s
    have : usum U I.card * (t + d + if s then 1 else 0) ≤ usum U I.card * (t + 1 + d + 0) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [Bool.false_eq_true, if_false]
    omega
  | @episode I Γ Γ1 Γ2 Γ3 y c1 t1 d1 k c2 t2 d2 s1 s2 _ _ _ hy hcard _ _ hk _ ih1 ih2 =>
    rw [Finset.card_erase_of_mem hy] at ih1
    have hm : I.card = (I.card - 1) + 1 := by omega
    have hsplit : usum U I.card = usum U (I.card - 1) + U (I.card - 1) := by
      conv_lhs => rw [hm]
      exact usum_succ U (by omega)
    have hb1 := bool_le_one s1
    have hb2 := bool_le_one s2
    set f := usum U (I.card - 1)
    set u := U (I.card - 1)
    set e2 : ℕ := if s2 then 1 else 0
    set e1 : ℕ := if s1 then 1 else 0
    have h1 : c1 ≤ t1 + f * (t1 + d1 + 1) :=
      ih1.trans (by have := Nat.mul_le_mul_left f (show t1 + d1 + e1 ≤ t1 + d1 + 1 by omega); omega)
    have h2 : k ≤ u * (t1 + d1 + 1) :=
      hk.trans (Nat.le_mul_of_pos_right _ (by omega))
    simp only [if_true]
    rw [hsplit] at ih2 ⊢
    have expand : (f + u) * (t1 + t2 + (d1 + d2 + e2) + 1) =
        f * (t1 + d1 + 1) + u * (t1 + d1 + 1) + (f + u) * (t2 + d2 + e2) := by ring
    rw [expand]
    omega

/-- A call starting with an episode starts at a state with a positive pair and no thick
macro-move. -/
lemma Call.start_episode {A : Sys σ ι} {U : ℕ → ℕ} {I : Finset ι} {Γ Γ' : σ} {c t d : ℕ}
    (h : Call A U I Γ Γ' c t d true) : A.pos I Γ ∧ ¬ A.hasThick I Γ := by
  cases h with
  | episode hp hnt => exact ⟨hp, hnt⟩

/-- **The potential.** `hcons` is Lemma `consecutive`: an episode directly followed by another
episode lowers the potential by `1`. -/
theorem pot_le {A : Sys σ ι} {U : ℕ → ℕ} (Ψ : σ → ℝ)
    (hthick : ∀ I Γ Γ1, A.thick I Γ Γ1 → Ψ Γ1 ≤ Ψ Γ - 1)
    (hred : ∀ S y Γ Γ1 k, A.red S y Γ Γ1 k → Ψ Γ1 ≤ Ψ Γ)
    (hcons : ∀ I Γ y Γ1 Γ2 k c1 t1 d1 s1, A.top I Γ y → y ∈ I →
      Call A U (I.erase y) Γ Γ1 c1 t1 d1 s1 → A.red (I.erase y) y Γ1 Γ2 k →
      A.pos I Γ2 → ¬ A.hasThick I Γ2 → Ψ Γ2 ≤ Ψ Γ1 - 1)
    {I : Finset ι} {Γ Γ' : σ} {c t d : ℕ} {s : Bool} (h : Call A U I Γ Γ' c t d s) :
    ((t + d : ℕ) : ℝ) ≤ Ψ Γ - Ψ Γ' := by
  induction h with
  | done _ => simp
  | @thick I Γ Γ1 Γ2 c t d s hth _ ih =>
    have h1 := hthick _ _ _ hth
    push_cast at ih ⊢; linarith
  | @episode I Γ Γ1 Γ2 Γ3 y c1 t1 d1 k c2 t2 d2 s1 s2 _ _ htop hy _ hsub hr _ hrest ih1 ih2 =>
    have hr1 := hred _ _ _ _ _ hr
    have hdrop : ((if s2 then 1 else 0 : ℕ) : ℝ) ≤ Ψ Γ1 - Ψ Γ2 := by
      cases s2
      · simp only [Bool.false_eq_true, if_false, Nat.cast_zero]; linarith
      · obtain ⟨hp, hnt⟩ := hrest.start_episode
        have := hcons _ _ _ _ _ _ _ _ _ _ htop hy hsub hr hp hnt
        simp only [if_true, Nat.cast_one]; linarith
    push_cast at ih1 ih2 hdrop ⊢
    linarith

/-- **Theorem `accelr`, the count**: a run from a state of potential at most `B` (with `Ψ ≥ 0`)
uses at most `B + Σ_{r=1}^{|I|-1} U_r · (B + 1)` macro-steps. -/
theorem accel_count {A : Sys σ ι} {U : ℕ → ℕ} (Ψ : σ → ℝ)
    (hthick : ∀ I Γ Γ1, A.thick I Γ Γ1 → Ψ Γ1 ≤ Ψ Γ - 1)
    (hred : ∀ S y Γ Γ1 k, A.red S y Γ Γ1 k → Ψ Γ1 ≤ Ψ Γ)
    (hcons : ∀ I Γ y Γ1 Γ2 k c1 t1 d1 s1, A.top I Γ y → y ∈ I →
      Call A U (I.erase y) Γ Γ1 c1 t1 d1 s1 → A.red (I.erase y) y Γ1 Γ2 k →
      A.pos I Γ2 → ¬ A.hasThick I Γ2 → Ψ Γ2 ≤ Ψ Γ1 - 1)
    (hΨ0 : ∀ Γ, 0 ≤ Ψ Γ) {B : ℝ} {I : Finset ι} {Γ Γ' : σ} {c t d : ℕ} {s : Bool}
    (hB : Ψ Γ ≤ B) (h : Call A U I Γ Γ' c t d s) :
    (c : ℝ) ≤ B + usum U I.card * (B + 1) := by
  have hc := cost_le h
  have hp := pot_le Ψ hthick hred hcons h
  have htd : ((t + d : ℕ) : ℝ) ≤ B := by linarith [hΨ0 Γ']
  have hb := bool_le_one s
  have hcR : (c : ℝ) ≤ t + usum U I.card * (t + d + (if s then 1 else 0 : ℕ)) := by
    exact_mod_cast hc
  have ht : (t : ℝ) ≤ B := by push_cast at htd; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hU : (0 : ℝ) ≤ usum U I.card := Nat.cast_nonneg _
  have hs : ((if s then 1 else 0 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hb
  push_cast at htd
  calc (c : ℝ) ≤ t + usum U I.card * (t + d + (if s then 1 else 0 : ℕ)) := hcR
    _ ≤ B + usum U I.card * (B + 1) := by
        have : (t : ℝ) + d + ((if s then 1 else 0 : ℕ) : ℝ) ≤ B + 1 := by linarith
        nlinarith

/-- Every call ends with no positive pair. -/
lemma Call.end_done {A : Sys σ ι} {U : ℕ → ℕ} {I : Finset ι} {Γ Γ' : σ} {c t d : ℕ} {s : Bool}
    (h : Call A U I Γ Γ' c t d s) : ¬ A.pos I Γ' := by
  induction h with
  | done hp => exact hp
  | thick _ _ ih => exact ih
  | episode _ _ _ _ _ _ _ _ _ _ ih2 => exact ih2

end Accel

end QuiverMutation
