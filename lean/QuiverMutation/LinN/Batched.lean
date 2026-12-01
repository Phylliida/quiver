import QuiverMutation.LinN.PSDComp

/-!
# Theorem N, §1.1 and Lemma 1.1: batched witnessed folding, validity and fairness

`docs/lean-ug/LINN-BLUEPRINT.md` §2 (reduce-n-power §1.1, Lemma 1.1). Pairing-level model of the fold of one root
`y` over an obtuse set `S` (the nodes `ι`, Gram matrix `A`, node heights `hα`), in the style of `UGRel.Step`:
`p` are the pairings of `y` with the nodes and `h` its height. Every step is one firing, except the bookkeeping
`round` steps, so the model is firing-level, like `Lin28.LStep`.

Configuration `BCfg`: `p, h`, the PSD set `I`, the remaining batch `B`, the flag `rst` (the batch is a reset batch)
and `aff` (an affine macro-firing in progress, on the component `C`).

Steps `BStep A hα c k σ c'` (`k` the kind, `σ` the fired node):
* `round`: `B = ∅`, no affine block, every node of `I` nonpositive (the fold over `I` is done), not a T-position;
  `J = posSet p` becomes the batch; if `I ∪ J` is PSD then `I := I ∪ J`, else the batch is a reset batch;
* `batch`: fire a node of `B` and remove it; when a reset batch is exhausted, `I := ∅` (a **completed reset**);
* `fold`: fire a positive node of `I` whose component in `I` is positive definite (a finite component);
* `affStart`, `affCont`: the firings of one affine macro-firing on a component `C` of `I` that is not positive
  definite; the block continues while `C` has a positive node. **One block is one macro-step.**

Macro-steps (`IsMacro`): `batch`, `fold`, `affStart`. Rounds are decisions between macro-steps.

Lemma 1.1:
* `good_step`: the invariant `Good` (batch nodes are positive, a PSD batch lies in `I`, `I` is PSD, an affine block is
  a non-positive-definite component of `I`);
* `step_pos`: every firing fires a positive node and is allowed (validity);
* `round_disjoint`: `I ∩ J = ∅` at every round;
* `fired_inv`: every node of `I` outside the current batch has fired since the phase start;
* **`fairness`**: a node positive at the start of a phase whose first batch is exhausted fires in that batch,
  with amplitude at least its initial pairing.
-/

namespace QuiverMutation.LinN

open UGFinite UGStrategy Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Configurations of batched witnessed folding. -/
structure BCfg (ι : Type*) where
  p : ι → ℤ
  h : ℝ
  I : Finset ι
  B : Finset ι
  rst : Bool
  aff : Option (Finset ι)

/-- Kinds of steps. -/
inductive Kind
  | round
  | batch
  | fold
  | affStart
  | affCont
  deriving DecidableEq

/-- The positive nodes. -/
def posSet (p : ι → ℤ) : Finset ι := univ.filter fun τ => 0 < p τ

lemma mem_posSet {p : ι → ℤ} {τ : ι} : τ ∈ posSet p ↔ 0 < p τ := by simp [posSet]

variable (A : Matrix ι ι ℤ) (hα : ι → ℝ)

open Classical in
/-- **One step of batched witnessed folding.** -/
inductive BStep : BCfg ι → Kind → ι → BCfg ι → Prop
  | round {c c' : BCfg ι} {σ : ι} (hB : c.B = ∅) (haff : c.aff = none) (hI : ∀ τ ∈ c.I, c.p τ ≤ 0)
      (hT : ¬ TPos hα c.p c.h) (hp : c'.p = c.p) (hh : c'.h = c.h) (hB' : c'.B = posSet c.p)
      (haff' : c'.aff = none)
      (hpsd : PSDon A (c.I ∪ posSet c.p) → c'.I = c.I ∪ posSet c.p ∧ c'.rst = false)
      (hrst : ¬ PSDon A (c.I ∪ posSet c.p) → c'.I = c.I ∧ c'.rst = true) : BStep c .round σ c'
  | batch {c c' : BCfg ι} {σ : ι} (hσ : σ ∈ c.B) (hT : ¬ TPos hα c.p c.h)
      (hp : c'.p = UGCharge.fire A c.p σ) (hh : c'.h = c.h - (c.p σ : ℝ) * hα σ) (hB' : c'.B = c.B.erase σ)
      (haff' : c'.aff = none) (hdone : c.B.erase σ = ∅ → c.rst = true → c'.I = ∅ ∧ c'.rst = false)
      (hcont : ¬ (c.B.erase σ = ∅ ∧ c.rst = true) → c'.I = c.I ∧ c'.rst = c.rst) : BStep c .batch σ c'
  | fold {c c' : BCfg ι} {σ : ι} (hB : c.B = ∅) (haff : c.aff = none) (hT : ¬ TPos hα c.p c.h) (hσ : σ ∈ c.I)
      (hpos : 0 < c.p σ) (hpd : PDon A (compOf A c.I σ)) (hp : c'.p = UGCharge.fire A c.p σ)
      (hh : c'.h = c.h - (c.p σ : ℝ) * hα σ) (hI' : c'.I = c.I) (hB' : c'.B = ∅) (hrst' : c'.rst = c.rst)
      (haff' : c'.aff = none) : BStep c .fold σ c'
  | affStart {c c' : BCfg ι} {σ : ι} (hB : c.B = ∅) (haff : c.aff = none) (hT : ¬ TPos hα c.p c.h)
      (hσ : σ ∈ c.I) (hpos : 0 < c.p σ) (hnpd : ¬ PDon A (compOf A c.I σ))
      (hp : c'.p = UGCharge.fire A c.p σ) (hh : c'.h = c.h - (c.p σ : ℝ) * hα σ) (hI' : c'.I = c.I)
      (hB' : c'.B = ∅) (hrst' : c'.rst = c.rst)
      (haff' : c'.aff = if ∃ τ ∈ compOf A c.I σ, 0 < c'.p τ then some (compOf A c.I σ) else none) :
      BStep c .affStart σ c'
  | affCont {c c' : BCfg ι} {σ : ι} {C : Finset ι} (haff : c.aff = some C) (hT : ¬ TPos hα c.p c.h)
      (hσ : σ ∈ C) (hpos : 0 < c.p σ) (hp : c'.p = UGCharge.fire A c.p σ)
      (hh : c'.h = c.h - (c.p σ : ℝ) * hα σ) (hI' : c'.I = c.I) (hB' : c'.B = c.B) (hrst' : c'.rst = c.rst)
      (haff' : c'.aff = if ∃ τ ∈ C, 0 < c'.p τ then some C else none) : BStep c .affCont σ c'

/-- A labelled run on `[s, e)`. -/
def BRun (g : ℕ → BCfg ι) (kk : ℕ → Kind) (nn : ℕ → ι) (s e : ℕ) : Prop :=
  ∀ t, s ≤ t → t < e → BStep A hα (g t) (kk t) (nn t) (g (t + 1))

/-- Macro-steps: batch firings, finite-component firings, and the first firing of each affine block. -/
def IsMacro (k : Kind) : Prop := k = .batch ∨ k = .fold ∨ k = .affStart

instance (k : Kind) : Decidable (IsMacro k) := by unfold IsMacro; infer_instance

/-- **The invariant.** -/
structure Good (c : BCfg ι) : Prop where
  bpos : ∀ τ ∈ c.B, 0 < c.p τ
  bsub : c.rst = false → c.B ⊆ c.I
  psd : PSDon A c.I
  aff : ∀ C, c.aff = some C → c.B = ∅ ∧ ∃ σ ∈ c.I, C = compOf A c.I σ ∧ ¬ PDon A C
  rstB : c.rst = true → c.B.Nonempty

variable {A hα}

lemma psdOn_empty : PSDon A (∅ : Finset ι) := by
  intro x hx
  have : x = 0 := funext fun i => hx i (by simp)
  subst this; simp [Q]

lemma good_init (p : ι → ℤ) (h : ℝ) : Good A ⟨p, h, ∅, ∅, false, none⟩ :=
  ⟨by simp, fun _ => by simp, psdOn_empty, by simp, by simp⟩

/-- A firing at `σ` does not lower the pairing at another node. -/
lemma fire_ge (hA : GCM A) {p : ι → ℤ} {σ τ : ι} (hpos : 0 < p σ) (hτ : τ ≠ σ) :
    p τ ≤ UGCharge.fire A p σ τ := by
  unfold UGCharge.fire
  have := hA.off τ σ hτ
  nlinarith

lemma fire_self (hA : GCM A) (p : ι → ℤ) (σ : ι) : UGCharge.fire A p σ σ = -p σ := by
  unfold UGCharge.fire; rw [hA.diag]; ring

/-- A firing at `σ` does not change the pairing at a node `τ` with `A τ σ = 0`. -/
lemma fire_zero {p : ι → ℤ} {σ τ : ι} (h : A τ σ = 0) : UGCharge.fire A p σ τ = p τ := by
  unfold UGCharge.fire; rw [h]; ring

/-- **Lemma 1.1, invariant.** -/
theorem good_step (hA : GCM A) {c c' : BCfg ι} {k : Kind} {σ : ι} (hc : Good A c)
    (h : BStep A hα c k σ c') : Good A c' := by
  classical
  cases h with
  | round hB haff hI hT hp hh hB' haff' hpsd hrst =>
    refine ⟨fun τ hτ => ?_, fun hr => ?_, ?_, fun C hC => by rw [haff'] at hC; simp at hC, fun _ => ?_⟩
    · rw [hB', mem_posSet] at hτ; rw [hp]; exact hτ
    · by_cases hq : PSDon A (c.I ∪ posSet c.p)
      · rw [(hpsd hq).1, hB']; exact subset_union_right
      · rw [(hrst hq).2] at hr; simp at hr
    · by_cases hq : PSDon A (c.I ∪ posSet c.p)
      · rw [(hpsd hq).1]; exact hq
      · rw [(hrst hq).1]; exact hc.psd
    · rw [hB']
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      exact hT (Or.inl fun τ => by
        by_contra h'; push Not at h'
        have : τ ∈ posSet c.p := mem_posSet.2 h'
        rw [hne] at this; simp at this)
  | batch hσ hT hp hh hB' haff' hdone hcont =>
    have hσp := hc.bpos _ hσ
    refine ⟨fun τ hτ => ?_, fun hr => ?_, ?_, fun C hC => by rw [haff'] at hC; simp at hC, fun hr => ?_⟩
    · rw [hB'] at hτ
      obtain ⟨hτσ, hτB⟩ := mem_erase.1 hτ
      rw [hp]; exact lt_of_lt_of_le (hc.bpos τ hτB) (fire_ge hA hσp hτσ)
    · by_cases hq : c.B.erase σ = ∅ ∧ c.rst = true
      · rw [hB', hq.1]; exact empty_subset _
      · obtain ⟨h1, h2⟩ := hcont hq
        rw [hB', h1]; rw [h2] at hr
        exact (erase_subset _ _).trans (hc.bsub hr)
    · by_cases hq : c.B.erase σ = ∅ ∧ c.rst = true
      · rw [(hdone hq.1 hq.2).1]; exact psdOn_empty
      · rw [(hcont hq).1]; exact hc.psd
    · by_cases hq : c.B.erase σ = ∅ ∧ c.rst = true
      · rw [(hdone hq.1 hq.2).2] at hr; simp at hr
      · rw [(hcont hq).2] at hr
        rw [hB', nonempty_iff_ne_empty]; exact fun h' => hq ⟨h', hr⟩
  | fold hB haff hT hσ hpos hpd hp hh hI' hB' hrst' haff' =>
    refine ⟨by simp [hB'], fun _ => by simp [hB'], hI' ▸ hc.psd, fun C hC => by rw [haff'] at hC; simp at hC,
      fun hr => ?_⟩
    rw [hrst'] at hr; have := hc.rstB hr; rw [hB] at this; simp at this
  | affStart hB haff hT hσ hpos hnpd hp hh hI' hB' hrst' haff' =>
    refine ⟨by simp [hB'], fun _ => by simp [hB'], hI' ▸ hc.psd, fun C hC => ?_, fun hr => ?_⟩
    · rw [haff'] at hC
      split_ifs at hC with hq
      · cases hC; exact ⟨hB', _, hI' ▸ hσ, by rw [hI'], hnpd⟩
    · rw [hrst'] at hr; have := hc.rstB hr; rw [hB] at this; simp at this
  | affCont haff hT hσ hpos hp hh hI' hB' hrst' haff' =>
    refine ⟨fun τ hτ => ?_, fun hr => ?_, hI' ▸ hc.psd, fun C' hC' => ?_, fun hr => ?_⟩
    · rw [hB', (hc.aff _ haff).1] at hτ; simp at hτ
    · rw [hB', (hc.aff _ haff).1]; exact empty_subset _
    · rw [haff'] at hC'
      split_ifs at hC' with hq
      · cases hC'; rw [hB', hI']; exact hc.aff _ haff
    · rw [hrst'] at hr; have := hc.rstB hr; rw [(hc.aff _ haff).1] at this; simp at this

/-- **Lemma 1.1, validity.** Every firing fires a positive node and is allowed. -/
theorem step_pos {c c' : BCfg ι} {k : Kind} {σ : ι} (hc : Good A c) (h : BStep A hα c k σ c')
    (hk : k ≠ .round) : 0 < c.p σ ∧ (c.p σ : ℝ) * hα σ < c.h := by
  have key : ∀ (hT : ¬ TPos hα c.p c.h), 0 < c.p σ → 0 < c.p σ ∧ (c.p σ : ℝ) * hα σ < c.h := by
    intro hT hp
    refine ⟨hp, ?_⟩
    by_contra hc'; push Not at hc'
    exact hT (Or.inr ⟨σ, hp, hc'⟩)
  cases h with
  | round => exact absurd rfl hk
  | batch hσ hT => exact key hT (hc.bpos _ hσ)
  | fold hB haff hT hσ hpos => exact key hT hpos
  | affStart hB haff hT hσ hpos => exact key hT hpos
  | affCont haff hT hσ hpos => exact key hT hpos

/-- The pairings after a step: a firing, or unchanged at a round. -/
lemma BStep.p_eq {c c' : BCfg ι} {k : Kind} {σ : ι} (h : BStep A hα c k σ c') :
    (k = .round ∧ c'.p = c.p) ∨ (k ≠ .round ∧ c'.p = UGCharge.fire A c.p σ) := by
  cases h with
  | round hB haff hI hT hp => exact Or.inl ⟨rfl, hp⟩
  | batch hσ hT hp => exact Or.inr ⟨by decide, hp⟩
  | fold hB haff hT hσ hpos hpd hp => exact Or.inr ⟨by decide, hp⟩
  | affStart hB haff hT hσ hpos hnpd hp => exact Or.inr ⟨by decide, hp⟩
  | affCont haff hT hσ hpos hp => exact Or.inr ⟨by decide, hp⟩

/-- The fired node lies in `I` (or, for a reset batch, in the batch). -/
lemma BStep.mem_I {c c' : BCfg ι} {k : Kind} {σ : ι} (hc : Good A c) (h : BStep A hα c k σ c')
    (hk : k ≠ .round) (hr : c.rst = false) : σ ∈ c.I := by
  cases h with
  | round => exact absurd rfl hk
  | batch hσ => exact hc.bsub hr hσ
  | fold hB haff hT hσ => exact hσ
  | affStart hB haff hT hσ => exact hσ
  | affCont haff hT hσ =>
    obtain ⟨-, τ, hτ, hC, -⟩ := hc.aff _ haff
    rw [hC] at hσ; exact compOf_sub _ _ hσ

/-- **Lemma 1.1:** `I ∩ J = ∅` at every round. -/
lemma round_disjoint {c c' : BCfg ι} {σ : ι} (h : BStep A hα c .round σ c') : Disjoint c.I (posSet c.p) := by
  cases h with
  | round hB haff hI =>
    rw [disjoint_left]; intro τ hτ hτJ
    have := hI τ hτ; rw [mem_posSet] at hτJ; omega

/-- While the batch is nonempty, every step is a batch firing. -/
lemma BStep.batch_of_ne {c c' : BCfg ι} {k : Kind} {σ : ι} (hc : Good A c) (h : BStep A hα c k σ c')
    (hB : c.B.Nonempty) : k = .batch ∧ σ ∈ c.B ∧ c'.B = c.B.erase σ := by
  cases h with
  | round hB0 => rw [hB0] at hB; simp at hB
  | batch hσ hT hp hh hB' => exact ⟨rfl, hσ, hB'⟩
  | fold hB0 => rw [hB0] at hB; simp at hB
  | affStart hB0 => rw [hB0] at hB; simp at hB
  | affCont haff => rw [(hc.aff _ haff).1] at hB; simp at hB

section RunFacts

variable {g : ℕ → BCfg ι} {kk : ℕ → Kind} {nn : ℕ → ι} {s e : ℕ}

lemma BRun.good (hA : GCM A) (hr : BRun A hα g kk nn s e) (h0 : Good A (g s)) :
    ∀ t, s ≤ t → t ≤ e → Good A (g t) := by
  intro t hst hte
  induction t, hst using Nat.le_induction with
  | base => exact h0
  | succ t hst ih => exact good_step hA (ih (by omega)) (hr t hst (by omega))

/-- **Fairness, batch form.** A node of the batch at time `a` is batch-fired before the batch is next empty, with
amplitude at least its pairing at time `a`. -/
theorem batch_fires (hA : GCM A) (hr : BRun A hα g kk nn s e) (hg : ∀ t, s ≤ t → t ≤ e → Good A (g t))
    {a : ℕ} (hsa : s ≤ a) {u : ι} (hu : u ∈ (g a).B) {b : ℕ} (hab : a ≤ b) (hbe : b ≤ e) (hb : (g b).B = ∅) :
    ∃ t, a ≤ t ∧ t < b ∧ kk t = .batch ∧ nn t = u ∧ (g a).p u ≤ (g t).p u := by
  -- before `u` is fired, `u` stays in the batch and its pairing does not decrease
  by_contra hno
  push Not at hno
  have key : ∀ t, a ≤ t → t ≤ b → u ∈ (g t).B ∧ (g a).p u ≤ (g t).p u := by
    intro t hat htb
    induction t, hat using Nat.le_induction with
    | base => exact ⟨hu, le_rfl⟩
    | succ t hat ih =>
      obtain ⟨huB, hle⟩ := ih (by omega)
      obtain ⟨hk, hσB, hB'⟩ := (hr t (by omega) (by omega)).batch_of_ne (hg t (by omega) (by omega))
        ⟨u, huB⟩
      have hσu : nn t ≠ u := fun h => by
        have := hno t hat (by omega) hk h; omega
      refine ⟨by rw [hB']; exact mem_erase.2 ⟨Ne.symm hσu, huB⟩, ?_⟩
      have hpos := (step_pos (hg t (by omega) (by omega)) (hr t (by omega) (by omega)) (by rw [hk]; decide)).1
      rcases (hr t (by omega) (by omega)).p_eq with ⟨hk', -⟩ | ⟨-, hp⟩
      · rw [hk] at hk'; exact absurd hk' (by decide)
      · rw [hp]; exact hle.trans (fire_ge hA hpos (Ne.symm hσu))
  have := (key b hab le_rfl).1
  rw [hb] at this; simp at this

/-- **Lemma 1.1, fairness.** At a phase start (`I = ∅`, `B = ∅`, no affine block), the next step is a round; if
its batch is exhausted by time `b`, every node positive at the phase start is batch-fired in `[s, b)` with
amplitude at least its initial pairing. -/
theorem fairness (hA : GCM A) (hr : BRun A hα g kk nn s e) (h0 : Good A (g s)) (hI0 : (g s).I = ∅)
    (hB0 : (g s).B = ∅) (haff0 : (g s).aff = none) {b : ℕ} (hsb : s < b) (hbe : b ≤ e) (hb : (g b).B = ∅)
    {u : ι} (hu : 0 < (g s).p u) : ∃ t, s ≤ t ∧ t < b ∧ kk t = .batch ∧ nn t = u ∧ (g s).p u ≤ (g t).p u := by
  have hg := hr.good hA h0
  have hst := hr s le_rfl (by omega)
  -- the first step is a round
  have hround : kk s = .round ∧ (g (s + 1)).B = posSet (g s).p ∧ (g (s + 1)).p = (g s).p := by
    generalize hk : kk s = k at hst
    cases hst with
    | round hB haff hI hT hp hh hB' => exact ⟨rfl, hB', hp⟩
    | batch hσ => rw [hB0] at hσ; simp at hσ
    | fold hB haff hT hσ => rw [hI0] at hσ; simp at hσ
    | affStart hB haff hT hσ => rw [hI0] at hσ; simp at hσ
    | affCont haff => rw [haff0] at haff; simp at haff
  have hu1 : u ∈ (g (s + 1)).B := by rw [hround.2.1, mem_posSet]; exact hu
  have hsb1 : s + 1 ≤ b := by
    by_contra h'
    have : b = s := by omega
    rw [this, hB0] at hb
    have : b = s + 1 := by omega
    omega
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := batch_fires hA hr hg (by omega) hu1 hsb1 hbe hb
  exact ⟨t, by omega, h2, h3, h4, by rw [← hround.2.2]; exact h5⟩

/-- **Lemma 1.1, fired nodes.** From a time with `I = ∅`, every node of `I` outside the batch has been
batch-fired. -/
theorem fired_inv (hr : BRun A hα g kk nn s e) (hg : ∀ t, s ≤ t → t ≤ e → Good A (g t))
    (hI0 : (g s).I = ∅) : ∀ t, s ≤ t → t ≤ e → ∀ τ ∈ (g t).I, τ ∉ (g t).B →
      ∃ t', s ≤ t' ∧ t' < t ∧ kk t' = .batch ∧ nn t' = τ := by
  intro t hst hte
  induction t, hst using Nat.le_induction with
  | base => intro τ hτ; rw [hI0] at hτ; simp at hτ
  | succ t hst ih =>
    intro τ hτ hτB
    have ih := ih (by omega)
    have hc := hg t hst (by omega)
    have hgood := hg (t + 1) (by omega) hte
    have lift : (∃ t', s ≤ t' ∧ t' < t ∧ kk t' = .batch ∧ nn t' = τ) →
        ∃ t', s ≤ t' ∧ t' < t + 1 ∧ kk t' = .batch ∧ nn t' = τ :=
      fun ⟨t', a, b, c, d⟩ => ⟨t', a, by omega, c, d⟩
    cases h : kk t with
    | round =>
      have hstep := hr t hst (by omega); rw [h] at hstep
      cases hstep with
      | round hB haff hI hT hp hh hB' haff' hpsd hrst =>
        by_cases hq : PSDon A ((g t).I ∪ posSet (g t).p)
        · rw [(hpsd hq).1, mem_union] at hτ
          rcases hτ with hτ | hτ
          · exact lift (ih τ hτ (by rw [hB]; simp))
          · exact absurd (by rw [hB']; exact hτ) hτB
        · rw [(hrst hq).1] at hτ; exact lift (ih τ hτ (by rw [hB]; simp))
    | batch =>
      have hstep := hr t hst (by omega); rw [h] at hstep
      cases hstep with
      | batch hσ hT hp hh hB' haff' hdone hcont =>
        by_cases hq : (g t).B.erase (nn t) = ∅ ∧ (g t).rst = true
        · rw [(hdone hq.1 hq.2).1] at hτ; simp at hτ
        · rw [(hcont hq).1] at hτ
          by_cases hτσ : τ = nn t
          · exact ⟨t, hst, by omega, h, hτσ.symm⟩
          · exact lift (ih τ hτ fun hm => hτB (by rw [hB']; exact mem_erase.2 ⟨hτσ, hm⟩))
    | fold =>
      have hstep := hr t hst (by omega); rw [h] at hstep
      cases hstep with
      | fold hB haff hT hσ hpos hpd hp hh hI' hB' =>
        rw [hI'] at hτ; exact lift (ih τ hτ (by rw [hB]; simp))
    | affStart =>
      have hstep := hr t hst (by omega); rw [h] at hstep
      cases hstep with
      | affStart hB haff hT hσ hpos hnpd hp hh hI' hB' =>
        rw [hI'] at hτ; exact lift (ih τ hτ (by rw [hB]; simp))
    | affCont =>
      have hstep := hr t hst (by omega); rw [h] at hstep
      cases hstep with
      | affCont haff hT hσ hpos hp hh hI' hB' =>
        rw [hI'] at hτ; rw [hB'] at hτB; exact lift (ih τ hτ hτB)

end RunFacts

end QuiverMutation.LinN
