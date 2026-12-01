import QuiverMutation.Lin28.Final
import QuiverMutation.LinN.Batched

/-!
# Theorem N, assembly step A: the batched witnessed descent strategy on Accel states

`docs/lean-ug/LINN-BLUEPRINT.md`, "Assembly", step A. The bin-ordered strategy of `Lin28/Strategy.lean` with the
fold of the current root `y` executed by **batched witnessed folding** (`LinN.BStep`, §1.1 of reduce-n-power).

**Nodes.** The fold of `y` runs over `S = low y` (the positions of strictly lower bins). To avoid subtypes the
pairing-level model is instantiated on all of `Fin n`:
* `AS Γ y`: the Gram matrix of the roots at `S`, extended by the identity outside `S × S` (a GCM when the lower
  bins are clean, `AS_gcm`);
* `pS Γ y`: the pairings of `y` with the roots at `S`, extended by `0` (`pS_fire`: a firing of `y` at `σ ∈ S`
  acts on `pS` as `UGCharge.fire (AS Γ y)`);
* `hαS Γ y`: the heights of the roots at `S` (`1` outside).
All three only depend on the roots at `S` and the bins, so they are frozen while `S` is.

**Configurations** `CfgN`: the state `st`, the root `cur` of the current fold, and the control of batched folding:
the PSD set `I`, the remaining batch `bat`, the reset flag `rst`, the affine block `aff`. The pairing-level view
`bcfg c y` is the control of `c` when `cur = some y` and it satisfies the invariant `GoodN`, and the fresh control
otherwise (along runs it is always the actual control: `bcfg_of_step`).

**Steps** `LStepN`:
* `blocked`, `within`: the Euclidean macro-moves of `Lin28.LStep` (control cleared);
* `fold` (`FoldStep c c' y k σ`): `y` is the fold root, no blocked pair, and the view makes the `LinN.BStep` of
  kind `k` at the node `σ` (a round keeps the state; every other kind fires `y` at `σ`); the new control is the
  output of the `BStep`, unless the bin of `y` drops, which clears it.

**Counted steps** `CountedN`: every step except rounds and `affCont` (internal firings of an affine block), i.e.
the Euclidean steps and the fold steps of a kind in `LinN.IsMacro`.

Proved here: per-step facts (`step_shapeN`, `step_ht_leN`, `step_bin_leN`, `step_partnerN`), the bin sum
(`noncalm_cardN`), frozen lower bins (`frozenN`), the fold order (`never_returnN`, `call_sepN`), and termination
(`progressN`, `halt_piN`, `exists_haltN`).
-/

namespace QuiverMutation.LinN

open Matrix Kac Accel Finset
open Lin28 (pr lg bin Bad WBad Clean FoldRoot Blocked low PSDsel fireV moveV Setting FireStep MoveStep binsum)

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Definitions -/

section Defs

variable {B : Mat n} {φ : Fin n → ℝ}

/-- **Configurations of the batched strategy**: the state, the root of the current fold, and the control of
batched witnessed folding (PSD set `I`, remaining batch `bat`, reset flag `rst`, affine block `aff`). -/
structure CfgN (B : Mat n) (φ : Fin n → ℝ) where
  st : St B φ
  cur : Option (Fin n)
  I : Finset (Fin n)
  bat : Finset (Fin n)
  rst : Bool
  aff : Option (Finset (Fin n))

/-- The initial configuration of a state. -/
def initN (Γ : St B φ) : CfgN B φ := ⟨Γ, none, ∅, ∅, false, none⟩

/-- The Lin28 configuration underlying a configuration (to reuse `FireStep`, `MoveStep` and their lemmas). -/
def CfgN.base (c : CfgN B φ) : Lin28.Cfg B φ := ⟨c.st, c.cur, c.I⟩

/-- The control is cleared. -/
def Cleared (c : CfgN B φ) : Prop := c.cur = none ∧ c.I = ∅ ∧ c.bat = ∅ ∧ c.rst = false ∧ c.aff = none

variable (hmin : ℝ)

/-- The Gram matrix of the fold of `y`: the Gram matrix of the roots at `S = low y`, the identity elsewhere. -/
noncomputable def AS (Γ : St B φ) (y : Fin n) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i ∈ low hmin Γ y ∧ j ∈ low hmin Γ y then pr Γ i j else if i = j then 2 else 0

/-- The pairings of `y` with the roots at `S = low y`, extended by `0`. -/
noncomputable def pS (Γ : St B φ) (y : Fin n) : Fin n → ℤ := fun σ =>
  if σ ∈ low hmin Γ y then pr Γ y σ else 0

/-- The heights of the roots at `S = low y` (`1` elsewhere). -/
noncomputable def hαS (Γ : St B φ) (y : Fin n) : Fin n → ℝ := fun σ =>
  if σ ∈ low hmin Γ y then ev φ (Γ.1 σ) else 1

/-- The pairing-level invariant: `LinN.Good`, and an affine block has a positive node. -/
structure GoodN (A : Matrix (Fin n) (Fin n) ℤ) (d : BCfg (Fin n)) : Prop where
  good : Good A d
  affpos : ∀ C, d.aff = some C → ∃ τ ∈ C, 0 < d.p τ

/-- The pairing-level view of the fold of `y` with the control of `c`. -/
noncomputable def view (c : CfgN B φ) (y : Fin n) : BCfg (Fin n) :=
  ⟨pS hmin c.st y, ev φ (c.st.1 y), c.I, c.bat, c.rst, c.aff⟩

/-- The pairing-level view of the fold of `y` with fresh control. -/
noncomputable def fresh (c : CfgN B φ) (y : Fin n) : BCfg (Fin n) :=
  ⟨pS hmin c.st y, ev φ (c.st.1 y), ∅, ∅, false, none⟩

open Classical in
/-- **The view used by the strategy**: the control of `c` if it belongs to `y` and is good, fresh otherwise. -/
noncomputable def bcfg (c : CfgN B φ) (y : Fin n) : BCfg (Fin n) :=
  if c.cur = some y ∧ GoodN (AS hmin c.st y) (view hmin c y) then view hmin c y else fresh hmin c y

/-- **A fold step** of `y`, of kind `k` at the node `σ`: `y` is the fold root, no pair is blocked, and the view
makes the batched-folding step `BStep … k σ d'`; a round keeps the state, every other kind fires `y` at `σ`; the new
control is that of `d'`, unless the bin of `y` drops, which clears the control. -/
def FoldStep (c c' : CfgN B φ) (y : Fin n) (k : Kind) (σ : Fin n) : Prop :=
  FoldRoot hmin c.st y ∧ (∀ τ, ¬ Blocked hmin c.st y τ) ∧
    ∃ d' : BCfg (Fin n), BStep (AS hmin c.st y) (hαS hmin c.st y) (bcfg hmin c y) k σ d' ∧
      (k = .round → c'.st = c.st) ∧ (k ≠ .round → c'.st.1 = fireV c.st y σ) ∧
      (bin hmin c'.st y = bin hmin c.st y →
        c'.cur = some y ∧ c'.I = d'.I ∧ c'.bat = d'.B ∧ c'.rst = d'.rst ∧ c'.aff = d'.aff) ∧
      (bin hmin c'.st y ≠ bin hmin c.st y → Cleared c')

/-- **One step of the batched strategy.** -/
inductive LStepN : CfgN B φ → CfgN B φ → Prop
  | blocked {c c' : CfgN B φ} {y σ : Fin n} :
      FoldRoot hmin c.st y → Blocked hmin c.st y σ → IsThick B φ (c.st.1 σ) (c.st.1 y) →
      c'.st.1 = moveV c.st σ y → Cleared c' → LStepN c c'
  | within {c c' : CfgN B φ} {i j : Fin n} :
      Clean hmin c.st (bin hmin c.st j) → (∀ k, bin hmin c.st k = bin hmin c.st j → ¬ Bad hmin c.st k) →
      i ≠ j → bin hmin c.st i = bin hmin c.st j → 0 < pr c.st i j → ev φ (c.st.1 i) < ev φ (c.st.1 j) →
      IsThick B φ (c.st.1 i) (c.st.1 j) → c'.st.1 = moveV c.st i j → Cleared c' → LStepN c c'
  | fold {c c' : CfgN B φ} {y σ : Fin n} {k : Kind} : FoldStep hmin c c' y k σ → LStepN c c'

/-- **Counted steps**: the Euclidean steps and the fold steps of a macro kind (batch firings, finite-component
firings, the first firing of each affine block); not the rounds and not the internal firings of an affine block. -/
inductive CountedN : CfgN B φ → CfgN B φ → Prop
  | blocked {c c' : CfgN B φ} {y σ : Fin n} :
      FoldRoot hmin c.st y → Blocked hmin c.st y σ → IsThick B φ (c.st.1 σ) (c.st.1 y) →
      c'.st.1 = moveV c.st σ y → Cleared c' → CountedN c c'
  | within {c c' : CfgN B φ} {i j : Fin n} :
      Clean hmin c.st (bin hmin c.st j) → (∀ k, bin hmin c.st k = bin hmin c.st j → ¬ Bad hmin c.st k) →
      i ≠ j → bin hmin c.st i = bin hmin c.st j → 0 < pr c.st i j → ev φ (c.st.1 i) < ev φ (c.st.1 j) →
      IsThick B φ (c.st.1 i) (c.st.1 j) → c'.st.1 = moveV c.st i j → Cleared c' → CountedN c c'
  | fold {c c' : CfgN B φ} {y σ : Fin n} {k : Kind} : FoldStep hmin c c' y k σ → IsMacro k → CountedN c c'

/-- A run of `T` steps. -/
def RunN (g : ℕ → CfgN B φ) (T : ℕ) : Prop := ∀ t < T, LStepN hmin (g t) (g (t + 1))

/-- Step `t` is *calm*: no bin changes (it lies inside an epoch). -/
def CalmN (g : ℕ → CfgN B φ) (t : ℕ) : Prop := ∀ k, bin hmin (g (t + 1)).st k = bin hmin (g t).st k

/-- The epoch of time `t`: the number of non-calm steps before `t`. -/
noncomputable def epochN (g : ℕ → CfgN B φ) (t : ℕ) : ℕ :=
  open Classical in ((range t).filter fun u => ¬ CalmN hmin g u).card

/-- Step `t` is a calm fold step of `ℓ`. -/
def CalmFold (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : Prop :=
  (∃ k σ, FoldStep hmin (g t) (g (t + 1)) ℓ k σ) ∧ CalmN hmin g t

/-- Step `t` fires `ℓ` at `u` (a fold step of a kind other than a round). -/
def FiresAt (g : ℕ → CfgN B φ) (ℓ u : Fin n) (t : ℕ) : Prop :=
  ∃ k, k ≠ .round ∧ FoldStep hmin (g t) (g (t + 1)) ℓ k u

/-- **A phase of `ℓ` starts at step `t`**: a calm fold step of `ℓ` from fresh control (`I = B = ∅`, no affine
block); its first step is a round. -/
def PhaseStart (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : Prop :=
  CalmFold hmin g ℓ t ∧ (bcfg hmin (g t) ℓ).I = ∅ ∧ (bcfg hmin (g t) ℓ).B = ∅ ∧ (bcfg hmin (g t) ℓ).aff = none

/-- **A completed reset of `ℓ` at step `t`**: the calm batch firing that exhausts a reset batch (afterwards
`I = ∅`). -/
def ResetDone (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : Prop :=
  CalmFold hmin g ℓ t ∧ (bcfg hmin (g t) ℓ).rst = true ∧ (g (t + 1)).bat = ∅

/-- **A fold call of `ℓ` starts at step `t`**: a calm fold step of `ℓ` while the control does not belong to `ℓ`. -/
def CallStart (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : Prop :=
  CalmFold hmin g ℓ t ∧ (g t).cur ≠ some ℓ

open Classical in
/-- **The start of the phase** of `ℓ` containing step `t`: the last phase start `≤ t` (for a completed reset at
`t`, its phase is `[phStart t, t + 1)`, `reset_props`). -/
noncomputable def phStart (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun s => PhaseStart hmin g ℓ s) t

open Classical in
/-- The last round of a fold of `ℓ` at or before step `t` (for a completed reset at `t`: its reset round). -/
noncomputable def lastRound (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun r => ∃ σ, FoldStep hmin (g r) (g (r + 1)) ℓ .round σ) t

/-- The set tested at a round of `ℓ` at `c`: `I ∪ J`, `J` the positive nodes. -/
noncomputable def testSet (c : CfgN B φ) (ℓ : Fin n) : Finset (Fin n) :=
  (bcfg hmin c ℓ).I ∪ posSet (pS hmin c.st ℓ)

/-- **The pattern of the completed reset** of `ℓ` at step `t`: the connected witness of the pattern lemma
(`Lin28.pattAt`, `Lin28.PattProps`) for the failed PSD test of its reset round. -/
noncomputable def resetPat (g : ℕ → CfgN B φ) (ℓ : Fin n) (t : ℕ) : Finset (Fin n) :=
  Lin28.pattAt (g (lastRound hmin g ℓ t)).st hmin ℓ (testSet hmin (g (lastRound hmin g ℓ t)) ℓ)

end Defs

/-! ### The fold view: basic facts -/

section Basics

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

lemma mem_low {Γ : St B φ} {y k : Fin n} : k ∈ low hmin Γ y ↔ bin hmin Γ k < bin hmin Γ y := by
  simp [low]

lemma not_mem_low_self (Γ : St B φ) (y : Fin n) : y ∉ low hmin Γ y := by simp [low]

lemma pS_of_mem {Γ : St B φ} {y σ : Fin n} (h : σ ∈ low hmin Γ y) : pS hmin Γ y σ = pr Γ y σ := by
  simp [pS, h]

lemma pS_of_not_mem {Γ : St B φ} {y σ : Fin n} (h : σ ∉ low hmin Γ y) : pS hmin Γ y σ = 0 := by
  simp [pS, h]

lemma hαS_of_mem {Γ : St B φ} {y σ : Fin n} (h : σ ∈ low hmin Γ y) : hαS hmin Γ y σ = ev φ (Γ.1 σ) := by
  simp [hαS, h]

lemma pS_pos {Γ : St B φ} {y σ : Fin n} (h : 0 < pS hmin Γ y σ) : σ ∈ low hmin Γ y ∧ 0 < pr Γ y σ := by
  by_cases hm : σ ∈ low hmin Γ y
  · rw [pS_of_mem hm] at h; exact ⟨hm, h⟩
  · rw [pS_of_not_mem hm] at h; exact absurd h (lt_irrefl _)

lemma bcfg_p (c : CfgN B φ) (y : Fin n) : (bcfg hmin c y).p = pS hmin c.st y := by
  unfold bcfg; split_ifs <;> rfl

lemma bcfg_h (c : CfgN B φ) (y : Fin n) : (bcfg hmin c y).h = ev φ (c.st.1 y) := by
  unfold bcfg; split_ifs <;> rfl

lemma bcfg_of_ne {c : CfgN B φ} {y : Fin n} (h : c.cur ≠ some y) : bcfg hmin c y = fresh hmin c y := by
  unfold bcfg; rw [if_neg (fun h' => h h'.1)]

lemma bcfg_of_good {c : CfgN B φ} {y : Fin n} (h1 : c.cur = some y) (h2 : GoodN (AS hmin c.st y) (view hmin c y)) :
    bcfg hmin c y = view hmin c y := by
  unfold bcfg; rw [if_pos ⟨h1, h2⟩]

lemma goodN_fresh (A : Matrix (Fin n) (Fin n) ℤ) (c : CfgN B φ) (y : Fin n) : GoodN A (fresh hmin c y) :=
  ⟨good_init _ _, fun C hC => by simp [fresh] at hC⟩

lemma bcfg_goodN (c : CfgN B φ) (y : Fin n) : GoodN (AS hmin c.st y) (bcfg hmin c y) := by
  unfold bcfg; split_ifs with h
  · exact h.2
  · exact goodN_fresh _ _ _

/-- A fresh-like view (`I = B = ∅`, no affine block) is the fresh view up to the reset flag, which is `false`. -/
lemma bcfg_freshlike {c : CfgN B φ} {y : Fin n} (hI : (bcfg hmin c y).I = ∅) (hB : (bcfg hmin c y).B = ∅) :
    (bcfg hmin c y).rst = false := by
  by_contra hr
  have := (bcfg_goodN c y).good.rstB (by simpa using hr)
  rw [hB] at this; simp at this

lemma BCfg.ext' {d d' : BCfg (Fin n)} (hp : d.p = d'.p) (hh : d.h = d'.h) (hI : d.I = d'.I) (hB : d.B = d'.B)
    (hr : d.rst = d'.rst) (ha : d.aff = d'.aff) : d = d' := by
  cases d; cases d'; simp_all

/-- The height after a step: a firing, or unchanged at a round. -/
lemma BStep.h_eq {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d d' : BCfg (Fin n)} {k : Kind} {σ : Fin n}
    (h : BStep A hα d k σ d') : (k = .round ∧ d'.h = d.h) ∨ (k ≠ .round ∧ d'.h = d.h - (d.p σ : ℝ) * hα σ) := by
  cases h with
  | round hB haff hI hT hp hh => exact Or.inl ⟨rfl, hh⟩
  | batch hσ hT hp hh => exact Or.inr ⟨by decide, hh⟩
  | fold hB haff hT hσ hpos hpd hp hh => exact Or.inr ⟨by decide, hh⟩
  | affStart hB haff hT hσ hpos hnpd hp hh => exact Or.inr ⟨by decide, hh⟩
  | affCont haff hT hσ hpos hp hh => exact Or.inr ⟨by decide, hh⟩

/-- **The invariant `GoodN` is preserved.** -/
lemma goodN_step {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} (hA : UGFinite.GCM A) {d d' : BCfg (Fin n)}
    {k : Kind} {σ : Fin n} (hd : GoodN A d) (h : BStep A hα d k σ d') : GoodN A d' := by
  refine ⟨good_step hA hd.good h, fun C hC => ?_⟩
  cases h with
  | round hB haff hI hT hp hh hB' haff' => rw [haff'] at hC; simp at hC
  | batch hσ hT hp hh hB' haff' => rw [haff'] at hC; simp at hC
  | fold hB haff hT hσ hpos hpd hp hh hI' hB' hrst' haff' => rw [haff'] at hC; simp at hC
  | affStart hB haff hT hσ hpos hnpd hp hh hI' hB' hrst' haff' =>
    rw [haff'] at hC; split_ifs at hC with hq
    · cases hC; exact hq
  | affCont haff hT hσ hpos hp hh hI' hB' hrst' haff' =>
    rw [haff'] at hC; split_ifs at hC with hq
    · cases hC; exact hq

/-- **Progress of batched folding**: a good view that is not a T-position can make a step. -/
lemma exists_bstep {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d : BCfg (Fin n)} (hd : GoodN A d)
    (hT : ¬ UGStrategy.TPos hα d.p d.h) : ∃ k σ d', BStep A hα d k σ d' := by
  classical
  rcases haff : d.aff with _ | C
  · by_cases hB : d.B.Nonempty
    · obtain ⟨σ, hσ⟩ := hB
      exact ⟨.batch, σ, ⟨UGCharge.fire A d.p σ, d.h - (d.p σ : ℝ) * hα σ,
        if d.B.erase σ = ∅ ∧ d.rst = true then ∅ else d.I, d.B.erase σ,
        if d.B.erase σ = ∅ ∧ d.rst = true then false else d.rst, none⟩,
        BStep.batch hσ hT rfl rfl rfl rfl (fun h1 h2 => by simp [h1, h2])
          (fun hq => ⟨by simp only [if_neg hq], by simp only [if_neg hq]⟩)⟩
    · rw [not_nonempty_iff_eq_empty] at hB
      by_cases hpos : ∃ σ ∈ d.I, 0 < d.p σ
      · obtain ⟨σ, hσ, hp⟩ := hpos
        by_cases hpd : PDon A (compOf A d.I σ)
        · exact ⟨.fold, σ, ⟨UGCharge.fire A d.p σ, d.h - (d.p σ : ℝ) * hα σ, d.I, ∅, d.rst, none⟩,
            BStep.fold hB haff hT hσ hp hpd rfl rfl rfl rfl rfl rfl⟩
        · exact ⟨.affStart, σ, ⟨UGCharge.fire A d.p σ, d.h - (d.p σ : ℝ) * hα σ, d.I, ∅, d.rst,
            if ∃ τ ∈ compOf A d.I σ, 0 < UGCharge.fire A d.p σ τ then some (compOf A d.I σ) else none⟩,
            BStep.affStart hB haff hT hσ hp hpd rfl rfl rfl rfl rfl (by dsimp only; congr)⟩
      · push Not at hpos
        obtain ⟨σ0, -⟩ : ∃ i, 0 < d.p i := by
          by_contra h'; push Not at h'; exact hT (Or.inl h')
        exact ⟨.round, σ0, ⟨d.p, d.h, if UGStrategy.PSDon A (d.I ∪ posSet d.p) then d.I ∪ posSet d.p else d.I,
          posSet d.p, if UGStrategy.PSDon A (d.I ∪ posSet d.p) then false else true, none⟩,
          BStep.round hB haff hpos hT rfl rfl rfl rfl (fun hq => by simp [hq]) (fun hq => by simp [hq])⟩
  · obtain ⟨τ, hτ, hp⟩ := hd.affpos C haff
    exact ⟨.affCont, τ, ⟨UGCharge.fire A d.p τ, d.h - (d.p τ : ℝ) * hα τ, d.I, d.B, d.rst,
      if ∃ τ' ∈ C, 0 < UGCharge.fire A d.p τ τ' then some C else none⟩,
      BStep.affCont haff hT hτ hp rfl rfl rfl rfl rfl (by dsimp only; congr)⟩

end Basics

/-! ### Fold steps on states -/

section FoldFacts

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-- At a fold root with no blocked pair, the view is not a T-position. -/
lemma not_tpos {Γ : St B φ} {y : Fin n} (hfr : FoldRoot hmin Γ y) (hnb : ∀ τ, ¬ Blocked hmin Γ y τ) :
    ¬ UGStrategy.TPos (hαS hmin Γ y) (pS hmin Γ y) (ev φ (Γ.1 y)) := by
  rintro (h | ⟨i, hi, hle⟩)
  · obtain ⟨j, hj1, hj2⟩ := hfr.1
    have := h j; rw [pS_of_mem (mem_low.2 hj1)] at this; omega
  · obtain ⟨hm, hp⟩ := pS_pos hi
    rw [pS_of_mem hm, hαS_of_mem hm] at hle
    exact hnb i ⟨mem_low.1 hm, hp, hle⟩

lemma low_congr {Γ Γ' : St B φ} {y : Fin n} (hb : ∀ k, bin hmin Γ' k = bin hmin Γ k) :
    low hmin Γ' y = low hmin Γ y := by
  ext k; simp [low, hb]

lemma AS_congr {Γ Γ' : St B φ} {y : Fin n} (hb : ∀ k, bin hmin Γ' k = bin hmin Γ k)
    (hfix : ∀ k ∈ low hmin Γ y, Γ'.1 k = Γ.1 k) : AS hmin Γ' y = AS hmin Γ y := by
  funext i j; unfold AS; rw [low_congr hb]
  split_ifs with h
  · unfold pr; rw [hfix i h.1, hfix j h.2]
  · rfl
  · rfl

lemma hαS_congr {Γ Γ' : St B φ} {y : Fin n} (hb : ∀ k, bin hmin Γ' k = bin hmin Γ k)
    (hfix : ∀ k ∈ low hmin Γ y, Γ'.1 k = Γ.1 k) : hαS hmin Γ' y = hαS hmin Γ y := by
  funext i; unfold hαS; rw [low_congr hb]
  split_ifs with h
  · rw [hfix i h]
  · rfl

lemma pS_congr {Γ Γ' : St B φ} {y : Fin n} (hb : ∀ k, bin hmin Γ' k = bin hmin Γ k)
    (hfix : ∀ k ∈ low hmin Γ y, Γ'.1 k = Γ.1 k) (hy : Γ'.1 y = Γ.1 y) : pS hmin Γ' y = pS hmin Γ y := by
  funext i; unfold pS; rw [low_congr hb]
  split_ifs with h
  · unfold pr; rw [hfix i h, hy]
  · rfl

/-- A firing of `y` that keeps its bin keeps all bins. -/
lemma fire_bins {Γ Γ' : St B φ} {y σ : Fin n} (hst : Γ'.1 = fireV Γ y σ) (hb : bin hmin Γ' y = bin hmin Γ y) :
    ∀ k, bin hmin Γ' k = bin hmin Γ k := by
  intro k
  by_cases hk : k = y
  · subst hk; exact hb
  · unfold bin; rw [hst, Lin28.fireV_of_ne _ hk]

variable (hs : Setting B φ w0 hmin)
include hs

/-- **The fold matrix is a GCM** when the lower bins are clean. -/
lemma AS_gcm (Γ : St B φ) (y : Fin n) (hcl : Clean hmin Γ (bin hmin Γ y)) : UGFinite.GCM (AS hmin Γ y) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · unfold AS
    by_cases h : i ∈ low hmin Γ y
    · rw [if_pos ⟨h, h⟩]; exact Lin28.bil_self_two hs Γ i
    · rw [if_neg (fun h' => h h'.1), if_pos rfl]
  · unfold AS
    by_cases h : i ∈ low hmin Γ y ∧ j ∈ low hmin Γ y
    · rw [if_pos h]; exact Lin28.clean_obtuse hs Γ hcl (mem_low.1 h.1) (mem_low.1 h.2) hij
    · rw [if_neg h, if_neg hij]
  · unfold AS
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases h : i ∈ low hmin Γ y ∧ j ∈ low hmin Γ y
      · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; exact Lin28.pr_comm hs Γ i j
      · have h2 : ¬ (j ∈ low hmin Γ y ∧ i ∈ low hmin Γ y) := fun h' => h ⟨h'.2, h'.1⟩
        rw [if_neg h, if_neg h2, if_neg hij, if_neg (Ne.symm hij)]

/-- **A firing acts on the fold pairings as `UGCharge.fire`.** -/
lemma pS_fire {Γ Γ' : St B φ} {y σ : Fin n} (hσ : σ ∈ low hmin Γ y) (hst : Γ'.1 = fireV Γ y σ)
    (hb : bin hmin Γ' y = bin hmin Γ y) : pS hmin Γ' y = UGCharge.fire (AS hmin Γ y) (pS hmin Γ y) σ := by
  have hlow := low_congr (y := y) (fire_bins hst hb)
  funext τ
  unfold pS UGCharge.fire AS
  rw [hlow]
  by_cases hτ : τ ∈ low hmin Γ y
  · have hτy : τ ≠ y := fun e => not_mem_low_self Γ y (e ▸ hτ)
    simp only [hτ, hσ, and_self, if_true]
    unfold pr
    rw [hst, Lin28.fireV_self, Lin28.fireV_of_ne _ hτy, bil_sub_smul_left]
    have := Lin28.pr_comm hs Γ σ τ
    unfold pr at this
    rw [this]; unfold pr; ring
  · have hτσ : τ ≠ σ := fun e => hτ (e ▸ hσ)
    simp [hτ, hτσ]

/-- **The data of a fold step**: a round keeps the state; every other kind fires `y` at a node of `S`. -/
lemma fold_fire {c c' : CfgN B φ} {y σ : Fin n} {k : Kind} (h : FoldStep hmin c c' y k σ) (hk : k ≠ .round) :
    σ ∈ low hmin c.st y ∧ FireStep c.base c'.base y σ := by
  obtain ⟨-, -, d', hb, -, hst, -, -⟩ := h
  have hpos := step_pos (bcfg_goodN c y).good hb hk
  rw [bcfg_p, bcfg_h] at hpos
  obtain ⟨hm, hp⟩ := pS_pos hpos.1
  have h2 := hpos.2
  rw [pS_of_mem hm, hαS_of_mem hm] at h2
  exact ⟨hm, fun e => not_mem_low_self c.st y (e ▸ hm), hp, h2, hst hk⟩

omit hs in
lemma fold_round {c c' : CfgN B φ} {y σ : Fin n} (h : FoldStep hmin c c' y .round σ) : c'.st = c.st := by
  obtain ⟨-, -, d', -, hr, -⟩ := h; exact hr rfl

/-- A fold step of `y` moves only `y`. -/
lemma fold_other {c c' : CfgN B φ} {y σ : Fin n} {k : Kind} (h : FoldStep hmin c c' y k σ) {j : Fin n}
    (hj : j ≠ y) : c'.st.1 j = c.st.1 j := by
  by_cases hk : k = .round
  · subst hk; rw [fold_round h]
  · have := (fold_fire hs h hk).2.2.2.2
    exact (congrFun this j).trans (Lin28.fireV_of_ne _ hj)

/-- A fold step of `y` that keeps the bin of `y` keeps all bins. -/
lemma fold_bins {c c' : CfgN B φ} {y σ : Fin n} {k : Kind} (h : FoldStep hmin c c' y k σ)
    (hb : bin hmin c'.st y = bin hmin c.st y) : ∀ j, bin hmin c'.st j = bin hmin c.st j := by
  intro j
  by_cases hj : j = y
  · subst hj; exact hb
  · unfold bin; rw [fold_other hs h hj]

/-- **After a fold step that keeps the bin of `y`**, the control belongs to `y`, the fold matrix and heights are
unchanged, and the view of the new configuration is the output of the batched-folding step. -/
lemma fold_view {c c' : CfgN B φ} {y σ : Fin n} {k : Kind} (h : FoldStep hmin c c' y k σ)
    (hb : bin hmin c'.st y = bin hmin c.st y) :
    c'.cur = some y ∧ AS hmin c'.st y = AS hmin c.st y ∧ hαS hmin c'.st y = hαS hmin c.st y ∧
      BStep (AS hmin c.st y) (hαS hmin c.st y) (bcfg hmin c y) k σ (view hmin c' y) := by
  have hbins := fold_bins hs h hb
  have hfix : ∀ j ∈ low hmin c.st y, c'.st.1 j = c.st.1 j := fun j hj =>
    fold_other hs h (fun e => not_mem_low_self c.st y (e ▸ hj))
  have h' := h
  obtain ⟨-, -, d', hbs, hround, hfire, hctl, -⟩ := h'
  obtain ⟨hcur, hI, hB, hr, ha⟩ := hctl hb
  refine ⟨hcur, AS_congr hbins hfix, hαS_congr hbins hfix, ?_⟩
  have hview : view hmin c' y = d' := by
    refine BCfg.ext' ?_ ?_ hI hB hr ha
    · rcases hbs.p_eq with ⟨hk, hp⟩ | ⟨hk, hp⟩
      · rw [hp, bcfg_p]; show pS hmin c'.st y = pS hmin c.st y
        rw [hround hk]
      · rw [hp, bcfg_p]; show pS hmin c'.st y = _
        exact pS_fire hs (fold_fire hs h hk).1 (hfire hk) hb
    · rcases hbs.h_eq with ⟨hk, hh⟩ | ⟨hk, hh⟩
      · rw [hh, bcfg_h]; show ev φ (c'.st.1 y) = _
        rw [hround hk]
      · rw [hh, bcfg_h, bcfg_p]; show ev φ (c'.st.1 y) = _
        have hm := (fold_fire hs h hk).1
        rw [hfire hk, Lin28.ev_fire_self, pS_of_mem hm, hαS_of_mem hm]
  rw [hview]; exact hbs

/-- **Along runs the view is the actual control**: after a fold step of `y` that keeps its bin, `bcfg` is the view
and it is good. -/
lemma bcfg_of_fold {c c' : CfgN B φ} {y σ : Fin n} {k : Kind} (h : FoldStep hmin c c' y k σ)
    (hb : bin hmin c'.st y = bin hmin c.st y) :
    c'.cur = some y ∧ bcfg hmin c' y = view hmin c' y ∧ GoodN (AS hmin c'.st y) (view hmin c' y) := by
  obtain ⟨hcur, hA, -, hbs⟩ := fold_view hs h hb
  have hg : GoodN (AS hmin c'.st y) (view hmin c' y) := by
    rw [hA]; exact goodN_step (AS_gcm hs c.st y h.1.2.1) (bcfg_goodN c y) hbs
  exact ⟨hcur, bcfg_of_good hcur hg, hg⟩

/-- **Every step** is a round (state unchanged), a firing of a fold root at a lower position, or a Euclidean
step. -/
lemma step_shapeN {c c' : CfgN B φ} (h : LStepN hmin c c') :
    c'.st = c.st ∨ (∃ y σ, FoldRoot hmin c.st y ∧ bin hmin c.st σ < bin hmin c.st y ∧ FireStep c.base c'.base y σ) ∨
      ∃ i j, MoveStep c.base c'.base i j := by
  rcases h with ⟨hfr, hb, hth, hst, -⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -⟩ | ⟨hf⟩
  · exact Or.inr (Or.inr ⟨_, _, Lin28.blocked_move (c := c.base) (c' := c'.base) hs hb hth hst⟩)
  · exact Or.inr (Or.inr ⟨_, _, ⟨hij, hp, hlt⟩, hth, hst⟩)
  · rename_i y σ k
    by_cases hk : k = .round
    · subst hk; exact Or.inl (fold_round hf)
    · obtain ⟨hm, hfs⟩ := fold_fire hs hf hk
      exact Or.inr (Or.inl ⟨y, σ, hf.1, mem_low.1 hm, hfs⟩)

/-- **Heights never increase.** -/
lemma step_ht_leN {c c' : CfgN B φ} (h : LStepN hmin c c') (k : Fin n) : ev φ (c'.st.1 k) ≤ ev φ (c.st.1 k) := by
  rcases step_shapeN hs h with he | ⟨y, σ, -, -, hf⟩ | ⟨i, j, hmv⟩
  · rw [he]
  · exact Lin28.fire_ht_le hf k
  · exact Lin28.move_ht_le hs hmv k

/-- **Bins never increase.** -/
lemma step_bin_leN {c c' : CfgN B φ} (h : LStepN hmin c c') (k : Fin n) : bin hmin c'.st k ≤ bin hmin c.st k :=
  Int.floor_le_floor (Lin28.lg_le_lg hs.hm (Lin28.ev_pos _ k) (step_ht_leN hs h k))

lemma step_binsum_leN {c c' : CfgN B φ} (h : LStepN hmin c c') : binsum hmin c'.st ≤ binsum hmin c.st :=
  Finset.sum_le_sum fun k _ => step_bin_leN hs h k

/-- A step that is not a round strictly lowers some height. -/
lemma step_ht_ltN {c c' : CfgN B φ} (h : LStepN hmin c c') (hne : c'.st ≠ c.st) :
    ∃ k, ev φ (c'.st.1 k) < ev φ (c.st.1 k) := by
  rcases step_shapeN hs h with he | ⟨y, σ, -, -, hf⟩ | ⟨i, j, hmv⟩
  · exact absurd he hne
  · exact ⟨y, Lin28.fire_ht_lt hf⟩
  · by_contra hc; push Not at hc
    have heq : ∀ k, bin hmin c'.st k = bin hmin c.st k := fun k => by
      have : ev φ (c'.st.1 k) = ev φ (c.st.1 k) := le_antisymm (Lin28.move_ht_le hs hmv k) (hc k)
      unfold bin; rw [this]
    have := Lin28.move_binsum_lt hs hmv
    unfold binsum at this
    simp only [CfgN.base, heq] at this
    exact lt_irrefl _ this

end FoldFacts

/-! ### Runs: calm steps, frozen lower bins, the fold order -/

section Runs

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-- The fold root is unique. -/
lemma foldRoot_unique {Γ : St B φ} {y y' : Fin n} (h1 : FoldRoot hmin Γ y) (h2 : FoldRoot hmin Γ y') : y = y' := by
  rcases lt_trichotomy (bin hmin Γ y) (bin hmin Γ y') with hlt | heq | hgt
  · exact absurd h1.1 (h2.2.1 y hlt).1
  · exact le_antisymm (h1.2.2 y' heq.symm h2.1) (h2.2.2 y heq h1.1)
  · exact absurd h2.1 (h1.2.1 y' hgt).1

lemma BStep.round_B {A : Matrix (Fin n) (Fin n) ℤ} {hα : Fin n → ℝ} {d d' : BCfg (Fin n)} {σ : Fin n}
    (h : BStep A hα d .round σ d') : d.B = ∅ ∧ d'.B.Nonempty := by
  cases h with
  | round hB haff hI hT hp hh hB' =>
    refine ⟨hB, ?_⟩
    rw [hB']
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    exact hT (Or.inl fun τ => by
      by_contra h'; push Not at h'
      have : τ ∈ posSet d.p := mem_posSet.2 h'
      rw [hne] at this; simp at this)

variable (hs : Setting B φ w0 hmin)
include hs

lemma run_ht_antiN {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {t t' : ℕ} (htt : t ≤ t') (hT : t' ≤ T)
    (k : Fin n) : ev φ ((g t').st.1 k) ≤ ev φ ((g t).st.1 k) := by
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs' ih => exact (step_ht_leN hs (hrun s (by omega)) k).trans (ih (by omega))

lemma run_bin_antiN {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {t t' : ℕ} (htt : t ≤ t') (hT : t' ≤ T)
    (k : Fin n) : bin hmin (g t').st k ≤ bin hmin (g t).st k :=
  Int.floor_le_floor (Lin28.lg_le_lg hs.hm (Lin28.ev_pos _ k) (run_ht_antiN hs hrun htt hT k))

lemma move_not_calmN {g : ℕ → CfgN B φ} {t : ℕ} {i j : Fin n} (hmv : MoveStep (g t).base (g (t + 1)).base i j) :
    ¬ CalmN hmin g t := by
  intro hc
  have hc' : ∀ k, bin hmin (g (t + 1)).st k = bin hmin (g t).st k := hc
  have := Lin28.move_binsum_lt hs hmv
  unfold binsum at this
  simp only [CfgN.base, hc'] at this
  exact lt_irrefl _ this

/-- A fold step is calm iff it keeps the bin of its root. -/
lemma calm_of_fold {g : ℕ → CfgN B φ} {t : ℕ} {y σ : Fin n} {k : Kind}
    (h : FoldStep hmin (g t) (g (t + 1)) y k σ) (hb : bin hmin (g (t + 1)).st y = bin hmin (g t).st y) :
    CalmN hmin g t :=
  fold_bins hs h hb

lemma noncalm_binsumN {g : ℕ → CfgN B φ} {t : ℕ} (h : LStepN hmin (g t) (g (t + 1))) (hnc : ¬ CalmN hmin g t) :
    binsum hmin (g (t + 1)).st < binsum hmin (g t).st := by
  unfold CalmN at hnc; push Not at hnc
  obtain ⟨k, hk⟩ := hnc
  exact Finset.sum_lt_sum (fun j _ => step_bin_leN hs h j) ⟨k, mem_univ _, lt_of_le_of_ne (step_bin_leN hs h k) hk⟩

open Classical in
/-- **At most `binsum(0)` steps change a bin.** -/
theorem noncalm_cardN {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) :
    (((range T).filter fun t => ¬ CalmN hmin g t).card : ℤ) ≤ binsum hmin (g 0).st - binsum hmin (g T).st := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih (fun t ht => hrun t (by omega))
    rw [range_add_one, filter_insert]
    have hle := step_binsum_leN hs (hrun T (by omega))
    split_ifs with hc
    · linarith
    · have hnot : T ∉ (range T).filter fun t => ¬ CalmN hmin g t := by simp
      have hlt := noncalm_binsumN hs (hrun T (by omega)) hc
      rw [card_insert_of_notMem hnot]; push_cast; linarith

open Classical in
/-- **At most `n·X` steps change a bin** (`X = log₂(H₀/h_min)`). -/
theorem noncalm_leN {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {H0 : ℝ}
    (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) :
    ((((range T).filter fun t => ¬ CalmN hmin g t).card : ℕ) : ℝ) ≤ n * Real.logb 2 (H0 / hmin) := by
  have h1 := noncalm_cardN hs hrun
  have h2 := Lin28.binsum_nonneg hs (g T).st
  have h3 := Lin28.binsum_le hs (g 0).st hH0
  have h4 : (((range T).filter fun t => ¬ CalmN hmin g t).card : ℤ) ≤ binsum hmin (g 0).st := by linarith
  have h5 : ((((range T).filter fun t => ¬ CalmN hmin g t).card : ℤ) : ℝ) ≤ (binsum hmin (g 0).st : ℝ) := by
    exact_mod_cast h4
  push_cast at h5
  linarith

/-- **Frozen lower bins.** Inside an epoch, once the bins below `b` are clean they stay clean, and their roots
never change. -/
theorem frozenN {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (hT : t₂ ≤ T)
    {b : ℤ} (hcl : Clean hmin (g t₁).st b) (hcalm : ∀ t, t₁ ≤ t → t < t₂ → CalmN hmin g t) :
    ∀ t, t₁ ≤ t → t ≤ t₂ → (∀ k, bin hmin (g t).st k = bin hmin (g t₁).st k) ∧
      (∀ k, bin hmin (g t₁).st k < b → (g t).st.1 k = (g t₁).st.1 k) ∧ Clean hmin (g t).st b := by
  intro t ht1 ht2
  induction t, ht1 using Nat.le_induction with
  | base => exact ⟨fun _ => rfl, fun _ _ => rfl, hcl⟩
  | succ t ht ih =>
    obtain ⟨hbin, hfix, hcl'⟩ := ih (by omega)
    have hc := hcalm t ht (by omega)
    have hstep := hrun t (by omega)
    rcases step_shapeN hs hstep with he | ⟨y, σ, hfr, -, hf⟩ | ⟨i, j, hmv⟩
    · refine ⟨fun k => (hc k).trans (hbin k), fun k hk => by rw [he]; exact hfix k hk, ?_⟩
      rw [he]; exact hcl'
    · have hyb : b ≤ bin hmin (g t).st y := by
        by_contra hlt; push Not at hlt; exact (hcl' y hlt).1 hfr.1
      have hunch : ∀ k, bin hmin (g t).st k < b → (g (t + 1)).st.1 k = (g t).st.1 k := by
        intro k hk
        have hky : k ≠ y := fun h => by rw [h] at hk; omega
        exact (congrFun hf.2.2.2 k).trans (Lin28.fireV_of_ne _ hky)
      refine ⟨fun k => (hc k).trans (hbin k), fun k hk => ?_, ?_⟩
      · rw [hunch k (by rw [hbin k]; exact hk), hfix k hk]
      · intro k hk
        rw [hc k] at hk
        have hk' := hunch k hk
        constructor
        · rintro ⟨j, hj1, hj2⟩
          rw [hc j, hc k] at hj1
          have hj' := hunch j (hj1.trans hk)
          unfold pr at hj2; rw [hk', hj'] at hj2
          exact (hcl' k hk).1 ⟨j, hj1, hj2⟩
        · rintro ⟨j, hjk, hj1, hj2⟩
          rw [hc j, hc k] at hj1
          have hj' := hunch j (hj1 ▸ hk)
          unfold pr at hj2; rw [hk', hj'] at hj2
          exact (hcl' k hk).2 ⟨j, hjk, hj1, hj2⟩
    · exact absurd hc (move_not_calmN hs hmv)

/-- **Inside an epoch the fold never returns to a root it has left.** -/
theorem never_returnN {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {t₁ t₂ t₃ : ℕ} (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h3T : t₃ ≤ T) (hcalm : ∀ u, t₁ ≤ u → u < t₃ → CalmN hmin g u) {y y'' : Fin n}
    (hy1 : FoldRoot hmin (g t₁).st y) (hy2 : FoldRoot hmin (g t₂).st y'') (hy3 : FoldRoot hmin (g t₃).st y)
    (hne : y'' ≠ y) : False := by
  set b := bin hmin (g t₁).st y with hb
  have hfz := frozenN hs hrun (by omega) h3T hy1.2.1 hcalm
  have hbin : ∀ u, t₁ ≤ u → u ≤ t₃ → ∀ k, bin hmin (g u).st k = bin hmin (g t₁).st k := fun u h1 h2 =>
    (hfz u h1 h2).1
  have hbad_iff : ∀ u u', t₁ ≤ u → u ≤ t₃ → t₁ ≤ u' → u' ≤ t₃ → ∀ k, (g u).st.1 k = (g u').st.1 k →
      bin hmin (g t₁).st k = b → (Bad hmin (g u).st k ↔ Bad hmin (g u').st k) := by
    intro u u' h1 h2 h1' h2' k hk hkb
    have hlowfix : ∀ j, bin hmin (g t₁).st j < b → (g u).st.1 j = (g u').st.1 j := fun j hj =>
      ((hfz u h1 h2).2.1 j hj).trans ((hfz u' h1' h2').2.1 j hj).symm
    constructor
    · rintro ⟨j, hj1, hj2⟩
      rw [hbin u h1 h2, hbin u h1 h2] at hj1
      refine ⟨j, by rw [hbin u' h1' h2', hbin u' h1' h2']; exact hj1, ?_⟩
      unfold pr at hj2 ⊢; rw [← hk, ← hlowfix j (hkb ▸ hj1)]; exact hj2
    · rintro ⟨j, hj1, hj2⟩
      rw [hbin u' h1' h2', hbin u' h1' h2'] at hj1
      refine ⟨j, by rw [hbin u h1 h2, hbin u h1 h2]; exact hj1, ?_⟩
      unfold pr at hj2 ⊢; rw [hk, hlowfix j (hkb ▸ hj1)]; exact hj2
  have hpersist : ∀ k, bin hmin (g t₁).st k = b → ∀ u, t₁ ≤ u → u ≤ t₃ → ¬ Bad hmin (g u).st k →
      ∀ u', u ≤ u' → u' ≤ t₃ → ¬ Bad hmin (g u').st k ∧ (g u').st.1 k = (g u).st.1 k := by
    intro k hkb u hu1 hu2 hnb u' huu hu'
    induction u', huu using Nat.le_induction with
    | base => exact ⟨hnb, rfl⟩
    | succ v hv ih =>
      obtain ⟨ihb, ihf⟩ := ih (by omega)
      have hstep := hrun v (by omega)
      rcases step_shapeN hs hstep with he | ⟨y', σ, hfr, -, hf⟩ | ⟨i, j, hmv⟩
      · rw [he]; exact ⟨ihb, ihf⟩
      · have hky : k ≠ y' := fun h => ihb (h ▸ hfr.1)
        have hfix : (g (v + 1)).st.1 k = (g v).st.1 k := (congrFun hf.2.2.2 k).trans (Lin28.fireV_of_ne _ hky)
        refine ⟨fun hbad => ihb ((hbad_iff (v + 1) v (by omega) (by omega) (by omega) (by omega) k hfix hkb).1
          hbad), hfix.trans ihf⟩
      · exact absurd (hcalm v (by omega) (by omega)) (move_not_calmN hs hmv)
  have hb2 : bin hmin (g t₂).st y'' = bin hmin (g t₁).st y'' := hbin t₂ (by omega) (by omega) y''
  have hb2y : bin hmin (g t₂).st y = b := hbin t₂ (by omega) (by omega) y
  rcases lt_trichotomy (bin hmin (g t₁).st y'') b with hlt | heq | hgt
  · exact ((hfz t₂ (by omega) (by omega)).2.2 y'' (by rw [hb2]; exact hlt)).1 hy2.1
  · have hyBad2 : Bad hmin (g t₂).st y := by
      by_contra hnb
      exact (hpersist y rfl t₂ (by omega) (by omega) hnb t₃ (by omega) le_rfl).1 hy3.1
    have hle1 : y'' ≤ y := hy2.2.2 y (by rw [hb2y, hb2, heq]) hyBad2
    have hy''Bad1 : Bad hmin (g t₁).st y'' := by
      by_contra hnb
      exact (hpersist y'' heq t₁ le_rfl (by omega) hnb t₂ (by omega) (by omega)).1 hy2.1
    have hle2 : y ≤ y'' := hy1.2.2 y'' heq hy''Bad1
    exact hne (le_antisymm hle1 hle2)
  · have hnb : ¬ Bad hmin (g t₂).st y := (hy2.2.1 y (by rw [hb2y, hb2]; exact hgt)).1
    exact (hpersist y rfl t₂ (by omega) (by omega) hnb t₃ (by omega) le_rfl).1 hy3.1

/-- **The control belongs to `ℓ` only after a calm fold step of `ℓ`.** -/
lemma calmFold_of_cur {g : ℕ → CfgN B φ} {t : ℕ} (h : LStepN hmin (g t) (g (t + 1))) {ℓ : Fin n}
    (hc : (g (t + 1)).cur = some ℓ) : CalmFold hmin g ℓ t := by
  rcases h with ⟨-, -, -, -, hcl⟩ | ⟨-, -, -, -, -, -, -, -, hcl⟩ | ⟨hf⟩
  · rw [hcl.1] at hc; exact absurd hc (by simp)
  · rw [hcl.1] at hc; exact absurd hc (by simp)
  · rename_i y σ k
    by_cases hb : bin hmin (g (t + 1)).st y = bin hmin (g t).st y
    · have hcur := (fold_view hs hf hb).1
      rw [hcur] at hc; cases hc
      exact ⟨⟨k, σ, hf⟩, calm_of_fold hs hf hb⟩
    · have := (hf.2.2.choose_spec.2.2.2.2 hb).1
      rw [this] at hc; exact absurd hc (by simp)

/-- **Two fold calls of the same root are separated by a bin change.** -/
theorem call_sepN {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {ℓ : Fin n} {t t' : ℕ} (htt : t < t')
    (ht'T : t' < T) (h1 : CallStart hmin g ℓ t) (h2 : CallStart hmin g ℓ t') :
    ∃ u, t ≤ u ∧ u < t' ∧ ¬ CalmN hmin g u := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨⟨⟨k1, σ1, hf1⟩, hcalm1⟩, -⟩ := h1
  have hcur1 : (g (t + 1)).cur = some ℓ := (fold_view hs hf1 (hcalm1 ℓ)).1
  have hex : ∃ u, t + 1 ≤ u ∧ u ≤ t' ∧ (g u).cur ≠ some ℓ := ⟨t', htt, le_rfl, h2.2⟩
  let u0 := Nat.find hex
  have hu0 : t + 1 ≤ u0 ∧ u0 ≤ t' ∧ (g u0).cur ≠ some ℓ := Nat.find_spec hex
  have hu0t : t + 1 < u0 := by
    rcases eq_or_lt_of_le hu0.1 with h | h
    · exact absurd (h ▸ hcur1) hu0.2.2
    · exact h
  have hstep := hrun (u0 - 1) (by omega)
  rw [show u0 - 1 + 1 = u0 by omega] at hstep
  have hcalm : CalmN hmin g (u0 - 1) := hno (u0 - 1) (by omega) (by omega)
  have hcalm' : ∀ k, bin hmin (g u0).st k = bin hmin (g (u0 - 1)).st k := by
    intro k; have := hcalm k; rwa [show u0 - 1 + 1 = u0 by omega] at this
  have hmv : ∀ {i j : Fin n}, MoveStep (g (u0 - 1)).base (g u0).base i j → False := by
    intro i j hmv
    have hmv' : MoveStep (g (u0 - 1)).base (g (u0 - 1 + 1)).base i j := by
      rw [show u0 - 1 + 1 = u0 by omega]; exact hmv
    exact move_not_calmN hs hmv' hcalm
  rcases hstep with ⟨-, hb, hth, hst, -⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -⟩ | ⟨hf⟩
  · exact hmv (Lin28.blocked_move (c := (g (u0 - 1)).base) (c' := (g u0).base) hs hb hth hst)
  · exact hmv ⟨⟨hij, hp, hlt⟩, hth, hst⟩
  · rename_i y' σ k
    have hcur' : (g u0).cur = some y' := (fold_view hs hf (hcalm' y')).1
    have hy' : y' ≠ ℓ := fun h => hu0.2.2 (h ▸ hcur')
    exact never_returnN hs hrun (t₁ := t) (t₂ := u0 - 1) (t₃ := t') (by omega) (by omega) ht'T.le
      (fun u h1 h2 => hno u h1 h2) hf1.1 hf.1 h2.1.1.choose_spec.choose_spec.1 hy'

end Runs

/-! ### Progress, termination, and the end state -/

section Term

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ} (hs : Setting B φ w0 hmin)
include hs

open Classical in
/-- **Progress**: if two positions pair positively, the strategy can make a step. -/
theorem progressN (c : CfgN B φ) (hpos : ∃ i j, i ≠ j ∧ 0 < pr c.st i j) : ∃ c', LStepN hmin c c' := by
  have hS := isCartanLike_cartan hs.skew
  set Γ := c.st with hΓ
  set P := univ.filter fun k => Bad hmin Γ k ∨ WBad hmin Γ k with hPdef
  have hne : P.Nonempty := by
    obtain ⟨i, j, hij, hp⟩ := hpos
    rcases lt_trichotomy (bin hmin Γ j) (bin hmin Γ i) with h | h | h
    · exact ⟨i, by simp only [hPdef, mem_filter, mem_univ, true_and]; exact Or.inl ⟨j, h, hp⟩⟩
    · exact ⟨i, by simp only [hPdef, mem_filter, mem_univ, true_and]; exact Or.inr ⟨j, Ne.symm hij, h, hp⟩⟩
    · exact ⟨j, by
        simp only [hPdef, mem_filter, mem_univ, true_and]
        exact Or.inl ⟨i, h, by rw [Lin28.pr_comm hs]; exact hp⟩⟩
  set b := (P.image (bin hmin Γ)).min' (hne.image _) with hbdef
  have hclean : Clean hmin Γ b := by
    intro k hk
    by_contra hcon
    have hkP : k ∈ P := by
      simp only [hPdef, mem_filter, mem_univ, true_and]; tauto
    have := min'_le (P.image (bin hmin Γ)) (bin hmin Γ k) (mem_image_of_mem _ hkP)
    rw [← hbdef] at this; omega
  obtain ⟨k0, hk0P, hk0b⟩ : ∃ k ∈ P, bin hmin Γ k = b := by
    have := min'_mem (P.image (bin hmin Γ)) (hne.image _)
    rw [← hbdef, mem_image] at this; exact this
  by_cases hbad : ∃ k, bin hmin Γ k = b ∧ Bad hmin Γ k
  · set Q := univ.filter fun k => bin hmin Γ k = b ∧ Bad hmin Γ k with hQdef
    have hQ : Q.Nonempty := by
      obtain ⟨k, hk⟩ := hbad; exact ⟨k, by simp only [hQdef, mem_filter, mem_univ, true_and]; exact hk⟩
    set y := Q.min' hQ with hydef
    have hy : bin hmin Γ y = b ∧ Bad hmin Γ y := by
      have := min'_mem Q hQ; rw [← hydef] at this
      simpa only [hQdef, mem_filter, mem_univ, true_and] using this
    have hfr : FoldRoot hmin Γ y := by
      refine ⟨hy.2, hy.1 ▸ hclean, fun k hk hbk => ?_⟩
      exact min'_le Q k (by simp only [hQdef, mem_filter, mem_univ, true_and]; exact ⟨hk.trans hy.1, hbk⟩)
    by_cases hbl : ∃ σ, Blocked hmin Γ y σ
    · obtain ⟨σ, hσ⟩ := hbl
      obtain ⟨hσb, hσp, hσh⟩ := hσ
      have hσy : σ ≠ y := fun h => by rw [h] at hσb; exact lt_irrefl _ hσb
      have hlt : ev φ (Γ.1 σ) < ev φ (Γ.1 y) := Lin28.bin_lt_ht hs Γ hσb
      have hpp : PosPair B φ Γ.1 σ y := ⟨hσy, by rw [← pr, Lin28.pr_comm hs]; exact hσp, hlt⟩
      have hth : IsThick B φ (Γ.1 σ) (Γ.1 y) := by
        by_contra hnt
        have := f3 hs.skew hs.gen hs.w hs.pos (Γ.2.pos σ) (Γ.2.pos y) (ne_of_unimod Γ.2.unimod hσy) hσp hlt hnt
        unfold pr at hσh
        linarith [Lin28.ev_pos Γ y]
      exact ⟨⟨⟨moveV Γ σ y, macro_valid hs.skew hs.gen Γ.2 hpp hth⟩, none, ∅, ∅, false, none⟩,
        LStepN.blocked hfr ⟨hσb, hσp, hσh⟩ hth rfl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · push Not at hbl
      have hT := not_tpos hfr hbl
      obtain ⟨k, σ, d', hbs⟩ := exists_bstep (bcfg_goodN c y) (by rw [bcfg_p, bcfg_h]; exact hT)
      by_cases hk : k = .round
      · subst hk
        exact ⟨⟨Γ, some y, d'.I, d'.B, d'.rst, d'.aff⟩, LStepN.fold ⟨hfr, hbl, d', hbs, fun _ => rfl,
          fun h => absurd rfl h, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd rfl h⟩⟩
      · have hpos := step_pos (bcfg_goodN c y).good hbs hk
        rw [bcfg_p, bcfg_h] at hpos
        obtain ⟨hm, hp⟩ := pS_pos hpos.1
        have h2 := hpos.2
        rw [pS_of_mem hm, hαS_of_mem hm] at h2
        have hσy : σ ≠ y := fun e => not_mem_low_self Γ y (e ▸ hm)
        let Γ' : St B φ := ⟨fireV Γ y σ, fire_valid hs.skew hs.gen Γ.2 hσy hp h2⟩
        by_cases hb : bin hmin Γ' y = bin hmin Γ y
        · exact ⟨⟨Γ', some y, d'.I, d'.B, d'.rst, d'.aff⟩, LStepN.fold ⟨hfr, hbl, d', hbs, fun h => absurd h hk,
            fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun h => absurd hb h⟩⟩
        · exact ⟨⟨Γ', none, ∅, ∅, false, none⟩, LStepN.fold ⟨hfr, hbl, d', hbs, fun h => absurd h hk,
            fun _ => rfl, fun h => absurd h hb, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · push Not at hbad
    have hk0w : WBad hmin Γ k0 := by
      have := (mem_filter.1 hk0P).2
      rcases this with h | h
      · exact absurd h (hbad k0 hk0b)
      · exact h
    obtain ⟨j, hjk, hbj, hp⟩ := hk0w
    have hnoBad : ∀ k, bin hmin Γ k = bin hmin Γ j → ¬ Bad hmin Γ k := fun k hk =>
      hbad k (hk.trans (hbj.trans hk0b))
    have hcl : Clean hmin Γ (bin hmin Γ j) := by rw [hbj, hk0b]; exact hclean
    have hne' : ev φ (Γ.1 k0) ≠ ev φ (Γ.1 j) := by
      refine heights_ne hs.skew hs.w hs.pos hs.gen (Γ.2.pos k0) (Γ.2.pos j)
        (ne_of_unimod Γ.2.unimod (Ne.symm hjk)) ?_
      rw [bil_comm hS]; exact hp
    have hthick : ∀ i j', bin hmin Γ i = bin hmin Γ j' → i ≠ j' → 0 < pr Γ i j' →
        ev φ (Γ.1 i) < ev φ (Γ.1 j') → IsThick B φ (Γ.1 i) (Γ.1 j') := by
      intro i j' hb hij' hp' hlt'
      by_contra hnt
      have hp'' : 0 < bil (cartan B) (Γ.1 j') (Γ.1 i) := by rw [bil_comm hS]; exact hp'
      have := f3 hs.skew hs.gen hs.w hs.pos (Γ.2.pos i) (Γ.2.pos j') (ne_of_unimod Γ.2.unimod hij') hp''
        hlt' hnt
      have hhalf := Lin28.bin_ge_half hs Γ (show bin hmin Γ j' ≤ bin hmin Γ i from hb.symm.le)
      have h1 : (1 : ℝ) ≤ bil (cartan B) (Γ.1 j') (Γ.1 i) := by exact_mod_cast hp''
      nlinarith [Lin28.ev_pos Γ i]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hpp : PosPair B φ Γ.1 k0 j := ⟨Ne.symm hjk, hp, hlt⟩
      have hth := hthick k0 j hbj.symm (Ne.symm hjk) hp hlt
      exact ⟨⟨⟨moveV Γ k0 j, macro_valid hs.skew hs.gen Γ.2 hpp hth⟩, none, ∅, ∅, false, none⟩,
        LStepN.within hcl hnoBad (Ne.symm hjk) hbj.symm hp hlt hth rfl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · have hp2 : 0 < pr Γ j k0 := by rw [Lin28.pr_comm hs]; exact hp
      have hpp : PosPair B φ Γ.1 j k0 := ⟨hjk, hp2, hgt⟩
      have hth := hthick j k0 hbj hjk hp2 hgt
      have hcl' : Clean hmin Γ (bin hmin Γ k0) := by rw [hk0b]; exact hclean
      have hnoBad' : ∀ k, bin hmin Γ k = bin hmin Γ k0 → ¬ Bad hmin Γ k := fun k hk => hbad k (hk.trans hk0b)
      exact ⟨⟨⟨moveV Γ j k0, macro_valid hs.skew hs.gen Γ.2 hpp hth⟩, none, ∅, ∅, false, none⟩,
        LStepN.within hcl' hnoBad' hjk hbj hp2 hgt hth rfl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- **A halted configuration is at `Π_φ`.** -/
theorem halt_piN (c : CfgN B φ) (hstop : ∀ c', ¬ LStepN hmin c c') :
    ∃ π : Equiv.Perm (Fin n), ∀ i, c.st.1 i = w0 *ᵥ simple (π i) := by
  have hobt : ∀ i j, i ≠ j → bil (cartan B) (c.st.1 i) (c.st.1 j) ≤ 0 := by
    intro i j hij
    by_contra hc; push Not at hc
    obtain ⟨c', hc'⟩ := progressN hs c ⟨i, j, hij, hc⟩
    exact hstop c' hc'
  exact dyer_simple_system hs.skew hs.w c.st.1 (fun i => (c.st.2.pos i).1) (fun i => hs.pos ▸ c.st.2.pos i)
    hobt c.st.2.gen c.st.2.unimod

/-- A step that keeps the state is a round of a fold. -/
lemma round_of_eq {c c' : CfgN B φ} (h : LStepN hmin c c') (he : c'.st = c.st) :
    ∃ y σ, FoldStep hmin c c' y .round σ := by
  rcases h with ⟨hfr, hb, hth, hst, -⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -⟩ | ⟨hf⟩
  · have := Lin28.move_binsum_lt (c := c.base) (c' := c'.base) hs (Lin28.blocked_move hs hb hth hst)
    simp only [CfgN.base, he] at this; exact absurd this (lt_irrefl _)
  · have := Lin28.move_binsum_lt (c := c.base) (c' := c'.base) hs (i := _) (j := _) ⟨⟨hij, hp, hlt⟩, hth, hst⟩
    simp only [CfgN.base, he] at this; exact absurd this (lt_irrefl _)
  · rename_i y σ k
    by_cases hk : k = .round
    · subst hk; exact ⟨y, σ, hf⟩
    · have := Lin28.fire_ht_lt (fold_fire hs hf hk).2
      simp only [CfgN.base, he] at this; exact absurd this (lt_irrefl _)

/-- **No two consecutive rounds**: a round is followed by a firing (its batch is nonempty). -/
lemma no_round_round {c c' c'' : CfgN B φ} (h : LStepN hmin c c') (he : c'.st = c.st) (h' : LStepN hmin c' c'')
    (he' : c''.st = c'.st) : False := by
  obtain ⟨y, σ, hf⟩ := round_of_eq hs h he
  obtain ⟨y', σ', hf'⟩ := round_of_eq hs h' he'
  have hb : bin hmin c'.st y = bin hmin c.st y := by rw [he]
  obtain ⟨-, -, -, hbs⟩ := fold_view hs hf hb
  obtain ⟨-, hview, -⟩ := bcfg_of_fold hs hf hb
  have hyy : y' = y := foldRoot_unique hf'.1 (he ▸ hf.1)
  subst hyy
  obtain ⟨-, -, d'', hbs', -⟩ := hf'
  have h1 := (BStep.round_B hbs).2
  have h2 := (BStep.round_B hbs').1
  rw [hview] at h2
  rw [h2] at h1; simp at h1

/-- **Termination**: from every configuration there is a run to a halted configuration. -/
theorem exists_haltN (H0 : ℝ) :
    ∀ (m : ℕ) (c : CfgN B φ), (∀ k, ev φ (c.st.1 k) ≤ H0) →
      meas H0 (finite_low hs.w hs.pos H0) c.st = m →
      ∃ (T : ℕ) (g : ℕ → CfgN B φ), g 0 = c ∧ RunN hmin g T ∧ ∀ c', ¬ LStepN hmin (g T) c' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c hH hm
  by_cases hex : ∃ c', LStepN hmin c c'
  · obtain ⟨c', hc'⟩ := hex
    have hH' : ∀ k, ev φ (c'.st.1 k) ≤ H0 := fun k => (step_ht_leN hs hc' k).trans (hH k)
    by_cases he : c'.st = c.st
    · by_cases hex' : ∃ c'', LStepN hmin c' c''
      · obtain ⟨c'', hc''⟩ := hex'
        have hne : c''.st ≠ c'.st := fun he' => no_round_round hs hc' he hc'' he'
        have hH'' : ∀ k, ev φ (c''.st.1 k) ≤ H0 := fun k => (step_ht_leN hs hc'' k).trans (hH' k)
        obtain ⟨k, hk⟩ := step_ht_ltN hs hc'' hne
        have hlt := meas_lt H0 (finite_low hs.w hs.pos H0) (step_ht_leN hs hc'') hH' hk
        rw [he] at hlt
        obtain ⟨T, g, hg0, hrun, hstop⟩ := ih _ (hm ▸ hlt) c'' hH'' rfl
        refine ⟨T + 2, fun t => Nat.casesOn t c fun t => Nat.casesOn t c' g, rfl, fun t ht => ?_, hstop⟩
        rcases t with _ | _ | t
        · exact hc'
        · simpa [hg0] using hc''
        · exact hrun t (by omega)
      · push Not at hex'
        refine ⟨1, fun t => Nat.casesOn t c fun _ => c', rfl, fun t ht => ?_, hex'⟩
        rcases t with _ | t
        · exact hc'
        · omega
    · obtain ⟨k, hk⟩ := step_ht_ltN hs hc' he
      have hlt := meas_lt H0 (finite_low hs.w hs.pos H0) (step_ht_leN hs hc') hH hk
      obtain ⟨T, g, hg0, hrun, hstop⟩ := ih _ (hm ▸ hlt) c' hH' rfl
      refine ⟨T + 1, fun t => Nat.casesOn t c g, rfl, fun t ht => ?_, hstop⟩
      cases t with
      | zero => simpa [hg0] using hc'
      | succ t => exact hrun t (by omega)
  · push Not at hex
    exact ⟨0, fun _ => c, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), hex⟩

end Term

end QuiverMutation.LinN
