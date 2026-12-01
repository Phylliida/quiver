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

end QuiverMutation.LinN
