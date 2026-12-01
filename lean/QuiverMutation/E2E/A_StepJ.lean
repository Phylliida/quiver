import QuiverMutation.E2E.A_Step

/-!
# E2E (A), the computable step, part 2: `jumpC` computes `jumpN`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, item 2 of the remaining (A) work. `jumpC A O D w X E : GCfg n →
Costed (Option (GCfg n))` is the computable macro-step: every height comparison is one exact sign query
(`RawO`), every pairing-level decision is computed from the integer pairings (`A_Step.lean`), the affine block is
the closed-form jump `affJump`. The parameter `E` is the range of the Euclidean quotients (`divKC`).

* `binsC`, `foldRootC` (bins, fold root); `blockedC` scan; `blockedMoveC` (first blocked thick pair, macro-move);
  `restC` (the view control `ctlOf` via `goodNB`, batch / finite-component / affine-start / round firings with
  `fireOutC`, the block continuation `contC = affJump + fixC`); `withinC` (within-bin pair search).
* **`val_jumpC`**: `(jumpC A O D w X E c).val = jumpN A φ hmin O D w X c` under `JHyp` (symmetric form,
  `0 < h_min = ψ(w)/D`), `Inv c` (norms `2`, heights in `[h_min, h_min 2^X]`; the hypothesis of `jumpN_spec`) and
  `GDivOK A φ E c.st` (the Euclidean quotients of positive pairs lie in `[0, 2E+1]`, the analogue of ACCEL-R's
  `Accel.DivOK`; it holds along runs by the entry caps, `Accel.divOK_of_entries`).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac Accel Affine Finset LinN UGStrategy UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- The Euclidean quotients of the positive pairs of `Γ` lie in `[0, 2E+1]`. -/
def GDivOK (A : Mat n) (φ : Fin n → ℝ) (E : ℕ) (Γ : Fin n → Vec n) : Prop :=
  ∀ i j, i ≠ j → 0 < bil A (Γ i) (Γ j) → ev φ (Γ i) < ev φ (Γ j) →
    bil A (Γ j) (Γ i) = 2 ∧ ev φ (Γ j) < 2 * ev φ (Γ i) → 0 ≤ divK φ (Γ i) (Γ j) ∧ divK φ (Γ i) (Γ j) ≤ 2 * E + 1

/-- The control fields of a configuration. -/
structure Ctl (n : ℕ) where
  I : Finset (Fin n)
  B : Finset (Fin n)
  rst : Bool
  aff : Option (Finset (Fin n))

/-- The control after a batch firing at `σ`. -/
def batCtl (k : Ctl n) (σ : Fin n) : Ctl n :=
  if k.B.erase σ = ∅ ∧ k.rst = true then ⟨∅, k.B.erase σ, false, none⟩ else ⟨k.I, k.B.erase σ, k.rst, none⟩

/-! ### Definitions -/

section Defs

variable (A : Mat n) (O : RawO n) (D : ℕ) (w : Vec n) (X E : ℕ)

/-- The combinational part of the within-bin test (`n⁴` unit steps). -/
def cWB (n : ℕ) : ℕ := 8 * n ^ 4 + 1

/-- The bookkeeping of the view and of the pairing-level step: two PSD tests, the components and the positive
definiteness test (`O(n⁴)` besides the PSD tests). -/
def cCtl (n : ℕ) : ℕ := 2 * psdCost n + 2 * (4 * n ^ 2 + 1) * (2 * n + 2) + (n + 2) * (n ^ 4 + 1) + 16 * n ^ 4 + 1

/-- The macro-move of the pair `(i, j)`. -/
def moveC (Γ : Fin n → Vec n) (i j : Fin n) : Costed (Fin n → Vec n) := do
  let mv ← macroNewC O A E (Γ i) (Γ j)
  pure (Function.update (Function.update Γ i mv.1) j mv.2)

/-- `(y, σ)` is blocked and `(γ_σ, γ_y)` is thick. -/
def blkThickC (bn : Fin n → ℤ) (Γ : Fin n → Vec n) (y σ : Fin n) : Costed Bool := do
  let b ← blockedC A O bn Γ y σ
  if b then thickC O A E (Γ σ) (Γ y) else pure false

/-- The blocked move: the first blocked thick pair, moved. -/
def blockedMoveC (bn : Fin n → ℤ) (c : GCfg n) (y : Fin n) : Costed (Option (GCfg n)) := do
  let r ← findC (List.finRange n) (blkThickC A O E bn c.st y)
  match r with
  | some σ => do
    let Γ' ← moveC A O E c.st σ y
    pure (some ⟨Γ', none, ∅, ∅, false, none⟩)
  | none => pure none

/-- The combinational part of `WithinOK` with given bins. -/
def WithinB (bn : Fin n → ℤ) (Γ : Fin n → Vec n) (i j : Fin n) : Prop :=
  CleanB A bn Γ (bn j) ∧ (∀ k, bn k = bn j → ¬ BadB A bn Γ k) ∧ i ≠ j ∧ bn i = bn j ∧ 0 < gpr A Γ i j

instance (bn : Fin n → ℤ) (Γ : Fin n → Vec n) (i j : Fin n) : Decidable (WithinB A bn Γ i j) := by
  unfold WithinB; infer_instance

/-- The within-bin test of a pair. -/
def withinTestC (bn : Fin n → ℤ) (Γ : Fin n → Vec n) (ij : Fin n × Fin n) : Costed Bool := do
  tick (cWB n)
  if WithinB A bn Γ ij.1 ij.2 then do
    let lt ← ltC O (Γ ij.1) (Γ ij.2)
    if lt then thickC O A E (Γ ij.1) (Γ ij.2) else pure false
  else pure false

/-- The within-bin move: the first pair passing `WithinOK`, moved. -/
def withinC (bn : Fin n → ℤ) (c : GCfg n) : Costed (Option (GCfg n)) := do
  let r ← findC ((List.finRange n).product (List.finRange n)) (withinTestC A O E bn c.st)
  match r with
  | some ij => do
    let Γ' ← moveC A O E c.st ij.1 ij.2
    pure (some ⟨Γ', none, ∅, ∅, false, none⟩)
  | none => pure none

/-- The configuration after firing `y` at `σ` with new control `k` (kept iff the bin of `y` is unchanged:
one sign query). -/
def fireOutC (bn : Fin n → ℤ) (c : GCfg n) (y σ : Fin n) (k : Ctl n) : Costed (GCfg n) := do
  let t ← binTest O D w (gfireV A c.st y σ y) (bn y)
  pure (if t then ⟨gfireV A c.st y σ, some y, k.I, k.B, k.rst, k.aff⟩
    else ⟨gfireV A c.st y σ, none, ∅, ∅, false, none⟩)

/-- The test `NoBlk` (one sign query per positive node of `S`). -/
def noBlkC (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) : Costed Bool :=
  allC (List.finRange n) fun τ =>
    if τ ∈ S ∧ 0 < posR A Γ y τ then do
      let s ← O.lin (Γ y - posR A Γ y τ • Γ τ)
      tick (2 * n)
      pure (decide (s = SignType.pos))
    else pure true

/-- The boundary firing at the end of a block continuation (when the block is still open and no pair is
blocked). -/
def fixTail (bn : Fin n → ℤ) (y : Fin n) (C P : Finset (Fin n)) (Γe : Fin n → Vec n) (e : GCfg n) (nb : Bool) :
    Costed (GCfg n) :=
  if e.aff = some C ∧ nb = true then
    match selC A P y Γe with
    | some σ => do
      let t2 ← binTest O D w (gfireV A Γe y σ y) (bn y)
      pure (if t2 then ⟨gfireV A Γe y σ, some y, e.I, e.bat, e.rst,
          if ∃ τ ∈ C, 0 < pSB A bn (gfireV A Γe y σ) y τ then some C else none⟩
        else ⟨gfireV A Γe y σ, none, ∅, ∅, false, none⟩)
    | none => pure e
  else pure e

/-- The end of a block continuation (`fixCfg`) with the bins `bn` of the block start. -/
def fixC (bn : Fin n → ℤ) (y : Fin n) (I : Finset (Fin n)) (rst : Bool) (C P : Finset (Fin n))
    (Γe : Fin n → Vec n) : Costed (GCfg n) := do
  let t1 ← binTest O D w (Γe y) (bn y)
  let e : GCfg n := if t1 then ⟨Γe, some y, I, ∅, rst, if ∃ τ ∈ C, 0 < pSB A bn Γe y τ then some C else none⟩
    else ⟨Γe, none, ∅, ∅, false, none⟩
  let nb ← noBlkC A O (lowB bn y) y Γe
  tick (8 * n ^ 4 + 1)
  fixTail A O D w bn y C P Γe e nb

/-- **The continuation of an open block**: the affine jump with floor `2^b h_min`, then `fixC`. -/
def contC (bn : Fin n → ℤ) (Γ0 : Fin n → Vec n) (y : Fin n) (I : Finset (Fin n)) (rst : Bool)
    (C : Finset (Fin n)) : Costed (GCfg n) := do
  let Γe ← affJump A O D ((2 : ℤ) ^ (bn y).toNat • w) (lowB bn y) y X Γ0 (C.filter (· ∈ lowB bn y))
  fixC A O D w bn y I rst C (C.filter (· ∈ lowB bn y)) Γe

/-- After the first firing of a block: continue if the block is open. -/
def afterStartC (bn : Fin n → ℤ) (y : Fin n) (c1 : GCfg n) : Costed (GCfg n) :=
  match c1.aff with
  | some C => contC A O D w X bn c1.st y c1.I c1.rst C
  | none => pure c1

/-- The control of the view (`gbcfg`): that of `c` if it belongs to `y` and is good, fresh otherwise. -/
def ctlOf (bn : Fin n → ℤ) (c : GCfg n) (y : Fin n) : Ctl n :=
  if c.cur = some y ∧ goodNB (ASB A bn c.st y) (pSB A bn c.st y) c.I c.bat c.rst c.aff = true then
    ⟨c.I, c.bat, c.rst, c.aff⟩ else ⟨∅, ∅, false, none⟩

/-- The control after a round. -/
def rndCtl (bn : Fin n → ℤ) (Γ : Fin n → Vec n) (y : Fin n) (k : Ctl n) : Ctl n :=
  if UGTest.psdTest (ASB A bn Γ y) (k.I ∪ posSet (pSB A bn Γ y)) = true then
    ⟨k.I ∪ posSet (pSB A bn Γ y), posSet (pSB A bn Γ y), false, none⟩
  else ⟨k.I, posSet (pSB A bn Γ y), true, none⟩

/-- The affine-block field after the first firing of a block at `σ`. -/
def startAff (bn : Fin n → ℤ) (Γ : Fin n → Vec n) (y : Fin n) (k : Ctl n) (σ : Fin n) :
    Option (Finset (Fin n)) :=
  if ∃ τ ∈ compOfC (ASB A bn Γ y) k.I σ, 0 < UGCharge.fire (ASB A bn Γ y) (pSB A bn Γ y) σ τ then
    some (compOfC (ASB A bn Γ y) k.I σ) else none

/-- **A fold step without blocked pair**: batch firing, block continuation, finite-component firing, affine
start with its continuation, or round with the first firing of its batch. -/
def restC (bn : Fin n → ℤ) (c : GCfg n) (y : Fin n) : Costed (Option (GCfg n)) := do
  tick (cCtl n)
  let k := ctlOf A bn c y
  match (List.finRange n).find? (fun i => decide (i ∈ k.B)) with
  | some σ => do
    let c' ← fireOutC A O D w bn c y σ (batCtl k σ)
    pure (some c')
  | none =>
    match k.aff with
    | some C => do
      let c' ← contC A O D w X bn c.st y c.I c.rst C
      pure (some c')
    | none =>
      match (List.finRange n).find? (fun τ => decide (τ ∈ k.I ∧ 0 < pSB A bn c.st y τ)) with
      | some σ =>
        if pdTest (ASB A bn c.st y) (compOfC (ASB A bn c.st y) k.I σ) = true then do
          let c' ← fireOutC A O D w bn c y σ ⟨k.I, ∅, k.rst, none⟩
          pure (some c')
        else do
          let c1 ← fireOutC A O D w bn c y σ ⟨k.I, ∅, k.rst, startAff A bn c.st y k σ⟩
          let c2 ← afterStartC A O D w X bn y c1
          pure (some c2)
      | none =>
        match (List.finRange n).find? (fun i => decide (i ∈ (rndCtl A bn c.st y k).B)) with
        | some σ => do
          let c' ← fireOutC A O D w bn ⟨c.st, some y, (rndCtl A bn c.st y k).I, (rndCtl A bn c.st y k).B,
            (rndCtl A bn c.st y k).rst, none⟩ y σ (batCtl (rndCtl A bn c.st y k) σ)
          pure (some c')
        | none => pure none

/-- **The computable macro-step.** -/
def jumpC (c : GCfg n) : Costed (Option (GCfg n)) := do
  let bn ← binsC O D w X c.st
  let fr ← foldRootC A bn c.st
  match fr with
  | some y => do
    let bl ← anyC (List.finRange n) (blockedC A O bn c.st y)
    if bl = true then blockedMoveC A O E bn c y else restC A O D w X bn c y
  | none => withinC A O E bn c

end Defs

/-! ### Exactness of the pieces -/

lemma firstOf_eq' (p : Fin n → Prop) (f : Fin n → Bool) (hf : ∀ i, f i = true ↔ p i) :
    firstOf p = (List.finRange n).find? f := by
  classical
  unfold firstOf
  congr 1
  funext i
  rw [Bool.eq_iff_iff, hf, decide_eq_true_iff]

lemma firstPair_eq' (p : Fin n → Fin n → Prop) (f : Fin n × Fin n → Bool) (hf : ∀ ij, f ij = true ↔ p ij.1 ij.2) :
    firstPair p = ((List.finRange n).product (List.finRange n)).find? f := by
  classical
  unfold firstPair
  congr 1
  funext ij
  rw [Bool.eq_iff_iff, hf, decide_eq_true_iff]

section Val

variable {A : Mat n} {φ : Fin n → ℝ} {hmin : ℝ} (O : Oracle φ) {D : ℕ} {w : Vec n} {X E : ℕ}

lemma gbin_eq_of_agree {Γ Γ0 : Fin n → Vec n} {y : Fin n} (hag : AgreeOff Γ Γ0 y)
    (hb : gbin φ hmin Γ y = gbin φ hmin Γ0 y) : gbin φ hmin Γ = gbin φ hmin Γ0 := by
  funext k
  by_cases hk : k = y
  · subst hk; exact hb
  · exact gbin_agree hag hk

lemma ht_lt_of_bin_lt (hm : 0 < hmin) {Γ : Fin n → Vec n} {σ y : Fin n} (h0 : 0 < ev φ (Γ y))
    (hb : gbin φ hmin Γ σ < gbin φ hmin Γ y) : ev φ (Γ σ) < ev φ (Γ y) := by
  by_contra h
  push Not at h
  exact absurd (gbin_mono hm h0 h) (not_le.2 hb)

/-- The bin test decides whether a lowered height kept its bin. -/
lemma binTest_eq (hD : 0 < D) (hmw : hmin = ev φ w / D) (hm : 0 < hmin) {Γ Γ' : Fin n → Vec n} {y : Fin n}
    (hy : hmin ≤ ev φ (Γ y)) (h0 : 0 < ev φ (Γ' y)) (hle : ev φ (Γ' y) ≤ ev φ (Γ y)) :
    (binTest O D w (Γ' y) (gbin φ hmin Γ y)).val = decide (gbin φ hmin Γ' y = gbin φ hmin Γ y) := by
  rw [Bool.eq_iff_iff, val_binTest O hD hmw, decide_eq_true_iff, gbin_eq_iff_floor hm hy h0 hle]

lemma val_moveC (A : Mat n) (E : ℕ) {Γ : Fin n → Vec n} {i j : Fin n} (hd : 0 < ev φ (Γ j - Γ i))
    (hk : bil A (Γ j) (Γ i) = 2 ∧ ev φ (Γ j) < 2 * ev φ (Γ i) →
      0 ≤ divK φ (Γ i) (Γ j) ∧ divK φ (Γ i) (Γ j) ≤ 2 * E + 1) :
    (moveC A O E Γ i j).val = gmoveV A φ Γ i j := by
  simp only [moveC, Costed.val_bind, Costed.val_pure, val_gmacroNewC O A E hd hk, gmoveV]

open Classical in
lemma val_blockedScan (Γ : Fin n → Vec n) (y : Fin n) :
    (anyC (List.finRange n) (blockedC A O (gbin φ hmin Γ) Γ y)).val = decide (∃ σ, GBlocked A φ hmin Γ y σ) := by
  rw [val_anyC, Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp only [val_blockedC, decide_eq_true_iff, List.mem_finRange, true_and]

/-- Blocked pairs are ordered by height. -/
lemma blocked_facts (hsym : ∀ x z : Vec n, bil A x z = bil A z x) (hm : 0 < hmin) {Γ : Fin n → Vec n}
    {y σ : Fin n} (h0 : 0 < ev φ (Γ y)) (hb : GBlocked A φ hmin Γ y σ) :
    σ ≠ y ∧ 0 < bil A (Γ σ) (Γ y) ∧ ev φ (Γ σ) < ev φ (Γ y) := by
  obtain ⟨hσb, hp, -⟩ := hb
  refine ⟨fun e => by rw [e] at hσb; exact lt_irrefl _ hσb, by rw [hsym]; exact hp,
    ht_lt_of_bin_lt hm h0 hσb⟩

open Classical in
lemma val_blkThickC (hsym : ∀ x z : Vec n, bil A x z = bil A z x) (hm : 0 < hmin) {Γ : Fin n → Vec n}
    {y : Fin n} (h0 : 0 < ev φ (Γ y)) (hdiv : GDivOK A φ E Γ) (σ : Fin n) :
    (blkThickC A O E (gbin φ hmin Γ) Γ y σ).val =
      decide (GBlocked A φ hmin Γ y σ ∧ GIsThick A φ (Γ σ) (Γ y)) := by
  unfold blkThickC
  simp only [Costed.val_bind]
  rw [val_blockedC]
  by_cases hb : GBlocked A φ hmin Γ y σ
  · obtain ⟨hne, hp, hlt⟩ := blocked_facts hsym hm h0 hb
    have hd : 0 < ev φ (Γ y - Γ σ) := by rw [ev_sub']; linarith
    simp only [hb, decide_true, if_true, true_and]
    exact val_gthickC O A E hd (hdiv σ y hne hp hlt)
  · simp [hb]

/-- **The blocked move is exact.** -/
theorem val_blockedMoveC (hsym : ∀ x z : Vec n, bil A x z = bil A z x) (hm : 0 < hmin) {c : GCfg n}
    {y : Fin n} (h0 : 0 < ev φ (c.st y)) (hdiv : GDivOK A φ E c.st) :
    (blockedMoveC A O E (gbin φ hmin c.st) c y).val =
      (firstOf fun σ => GBlocked A φ hmin c.st y σ ∧ GIsThick A φ (c.st σ) (c.st y)).map
        fun σ => ⟨gmoveV A φ c.st σ y, none, ∅, ∅, false, none⟩ := by
  classical
  unfold blockedMoveC
  simp only [Costed.val_bind]
  rw [val_findC, ← firstOf_eq' _ _ (fun σ => by rw [val_blkThickC O hsym hm h0 hdiv σ, decide_eq_true_iff])]
  cases h : firstOf fun σ => GBlocked A φ hmin c.st y σ ∧ GIsThick A φ (c.st σ) (c.st y) with
  | none => rfl
  | some σ =>
    obtain ⟨hb, -⟩ := firstOf_some h
    obtain ⟨hne, hp, hlt⟩ := blocked_facts hsym hm h0 hb
    have hd : 0 < ev φ (c.st y - c.st σ) := by rw [ev_sub']; linarith
    simp only [Costed.val_bind, Costed.val_pure, Option.map_some, val_moveC O A E hd (hdiv σ y hne hp hlt)]

open Classical in
lemma val_withinTestC {Γ : Fin n → Vec n} (hdiv : GDivOK A φ E Γ) (ij : Fin n × Fin n) :
    (withinTestC A O E (gbin φ hmin Γ) Γ ij).val = decide (WithinOK A φ hmin Γ ij.1 ij.2) := by
  unfold withinTestC WithinOK
  simp only [Costed.val_bind]
  by_cases hw : WithinB A (gbin φ hmin Γ) Γ ij.1 ij.2
  · rw [if_pos hw]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hw
    simp only [Costed.val_bind]
    rw [val_ltC]
    by_cases hlt : ev φ (Γ ij.1) < ev φ (Γ ij.2)
    · have hd : 0 < ev φ (Γ ij.2 - Γ ij.1) := by rw [ev_sub']; linarith
      rw [decide_eq_true hlt, if_pos rfl]
      rw [val_gthickC O A E hd (hdiv ij.1 ij.2 h3 h5 hlt), Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact ⟨fun h => ⟨h1, h2, h3, h4, h5, hlt, h⟩, fun h => h.2.2.2.2.2.2⟩
    · rw [decide_eq_false hlt, if_neg Bool.false_ne_true, Costed.val_pure]
      symm; rw [decide_eq_false_iff_not]
      exact fun h => hlt h.2.2.2.2.2.1
  · rw [if_neg hw]
    simp only [Costed.val_pure]
    symm; rw [decide_eq_false_iff_not]
    exact fun h => hw ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **The within-bin move is exact.** -/
theorem val_withinC {c : GCfg n} (hdiv : GDivOK A φ E c.st) :
    (withinC A O E (gbin φ hmin c.st) c).val =
      (firstPair (WithinOK A φ hmin c.st)).map fun ij => ⟨gmoveV A φ c.st ij.1 ij.2, none, ∅, ∅, false, none⟩ := by
  classical
  unfold withinC
  simp only [Costed.val_bind]
  rw [val_findC, ← firstPair_eq' _ _ (fun ij => by rw [val_withinTestC O hdiv ij, decide_eq_true_iff])]
  cases h : firstPair (WithinOK A φ hmin c.st) with
  | none => rfl
  | some ij =>
    obtain ⟨-, -, h3, -, h5, h6, -⟩ := firstPair_some h
    have hd : 0 < ev φ (c.st ij.2 - c.st ij.1) := by rw [ev_sub']; linarith
    simp only [Costed.val_bind, Costed.val_pure, Option.map_some, val_moveC O A E hd (hdiv ij.1 ij.2 h3 h5 h6)]

/-- **A firing with its bin test is exact** (lowered positive height). -/
theorem val_fireOutC (hD : 0 < D) (hmw : hmin = ev φ w / D) (hm : 0 < hmin) {bn : Fin n → ℤ} {c : GCfg n}
    {y σ : Fin n} (hbn : bn y = gbin φ hmin c.st y) (hy : hmin ≤ ev φ (c.st y))
    (h0 : 0 < ev φ (gfireV A c.st y σ y)) (hle : ev φ (gfireV A c.st y σ y) ≤ ev φ (c.st y)) {k : Ctl n}
    {d' : BCfg (Fin n)} (hI : d'.I = k.I) (hB : d'.B = k.B) (hr : d'.rst = k.rst) (ha : d'.aff = k.aff) :
    (fireOutC A O D w bn c y σ k).val = fireOut A φ hmin c y σ d' := by
  unfold fireOutC fireOut
  simp only [Costed.val_bind, Costed.val_pure]
  rw [hbn, binTest_eq O hD hmw hm hy h0 hle, hI, hB, hr, ha]
  by_cases hb : gbin φ hmin (gfireV A c.st y σ) y = gbin φ hmin c.st y
  · simp only [hb, decide_true, if_true]
  · simp only [hb, decide_false, Bool.false_eq_true, if_false]

open Classical in
/-- **The test `NoBlk` is exact.** -/
lemma val_noBlkC (S : Finset (Fin n)) (y : Fin n) (Γ : Fin n → Vec n) :
    (noBlkC A O S y Γ).val = decide (NoBlk A φ S y Γ) := by
  unfold noBlkC NoBlk
  rw [val_allC, Bool.eq_iff_iff, List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro h τ hτ hp
    have := h τ (List.mem_finRange τ)
    rw [if_pos ⟨hτ, hp⟩] at this
    simp only [Costed.val_bind, Costed.val_pure, O.lin_spec, sign_eq_pos_iff', decide_eq_true_iff,
      ev_sub_smul] at this
    linarith
  · intro h τ _
    by_cases hc : τ ∈ S ∧ 0 < posR A Γ y τ
    · rw [if_pos hc]
      simp only [Costed.val_bind, Costed.val_pure, O.lin_spec, sign_eq_pos_iff', decide_eq_true_iff,
        ev_sub_smul]
      have := h τ hc.1 hc.2
      linarith
    · rw [if_neg hc]; rfl

/-! ### The block continuation -/

/-- Heights along a floored play stay positive and decrease. -/
lemma TReach.ht {θ : ℝ} {S P : Finset (Fin n)} {y : Fin n} {Γ Γe : Fin n → Vec n}
    (h : TReach A φ θ S P y Γ Γe) (hPS : P ⊆ S) (hyS : y ∉ S) :
    (∀ σ ∈ S, 0 < ev φ (Γ σ)) → 0 < ev φ (Γ y) → 0 < ev φ (Γe y) ∧ ev φ (Γe y) ≤ ev φ (Γ y) := by
  induction h with
  | refl => intro _ h0; exact ⟨h0, le_rfl⟩
  | @step Γ Γ' σ hnb _ hσ hp _ ih =>
    intro hpos h0
    have hσS := hPS hσ
    have hσy : σ ≠ y := fun e => hyS (e ▸ hσS)
    have hev := ev_fireAt (φ := φ) A Γ (y := y) σ
    have h1 := hnb σ hσS hp
    have hpR : (0 : ℝ) < posR A Γ y σ := by exact_mod_cast hp
    have hσ0 := hpos σ hσS
    obtain ⟨h2, h3⟩ := ih (fun τ hτ => by
      have hτy : τ ≠ y := fun e => hyS (e ▸ hτ)
      rw [fireAt_ne A hτy]; exact hpos τ hτ) (by rw [hev]; linarith)
    refine ⟨h2, h3.trans ?_⟩
    rw [hev]; nlinarith

open Classical in
/-- The affine jump of a block continuation is the end of a floored play (the first half of `cont_spec`). -/
lemma cont_reach (hD : 0 < D) (hmw : hmin = ev φ w / D) {Γ0 : Fin n → Vec n} {y : Fin n} {I : Finset (Fin n)}
    {rst : Bool} {C : Finset (Fin n)} (hd : BlockData A φ hmin Γ0 y I rst C)
    (hdiag : ∀ k, bil A (Γ0 k) (Γ0 k) = 2) (hX : ev φ (Γ0 y) ≤ hmin * 2 ^ X) :
    TReach A φ (2 ^ (gbin φ hmin Γ0 y).toNat * hmin) (glow φ hmin Γ0 y) (C.filter (· ∈ glow φ hmin Γ0 y)) y Γ0
      (affJump A O D ((2 : ℤ) ^ (gbin φ hmin Γ0 y).toNat • w) (glow φ hmin Γ0 y) y X Γ0
        (C.filter (· ∈ glow φ hmin Γ0 y))).val := by
  set S := glow φ hmin Γ0 y
  set P := C.filter (· ∈ glow φ hmin Γ0 y)
  set b := (gbin φ hmin Γ0 y).toNat with hbdef
  set θ := (2 : ℝ) ^ b * hmin with hθdef
  have hm := hd.hm
  have hθw : ev φ ((2 : ℤ) ^ b • w) / D = θ := by
    rw [ev_smul, hθdef, hmw]; push_cast; ring
  have hyS : y ∉ S := fun h => ne_of_mem_glow h rfl
  have hPS : P ⊆ S := fun x hx => (mem_filter.1 hx).2
  have hoff : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil A (Γ0 σ) (Γ0 τ) ≤ 0 := by
    intro σ hσ τ hτ hστ
    have hσb := mem_glow.1 hσ; have hτb := mem_glow.1 hτ
    have hcl := hd.fr.2.1
    rcases lt_trichotomy (gbin φ hmin Γ0 σ) (gbin φ hmin Γ0 τ) with h | h | h
    · have := (hcl τ hτb).1
      by_contra hc; push Not at hc
      exact this ⟨σ, h, by unfold gpr; rw [hd.sym]; exact hc⟩
    · have := (hcl σ hσb).2
      by_contra hc; push Not at hc
      exact this ⟨τ, Ne.symm hστ, h.symm, hc⟩
    · have := (hcl σ hσb).1
      by_contra hc; push Not at hc
      exact this ⟨τ, h, hc⟩
  have hF : Frame A φ S y Γ0 := ⟨hyS, fun σ _ τ _ => hd.sym _ _, fun σ _ => hdiag σ, hoff,
    fun σ _ => lt_of_lt_of_le hm (hd.hle σ)⟩
  have hCI : C ⊆ I := by
    obtain ⟨-, σ, hσ, hCσ, -⟩ := hd.good.aff C rfl
    rw [hCσ]; exact filter_subset _ _
  have hpsd : PsdSpan A Γ0 P := by
    intro x hx
    have hQ := hd.good.psd x (fun i hi => hx i fun hP => hi (hCI (mem_filter.1 hP).1))
    have e : bil A (∑ i, x i • Γ0 i) (∑ i, x i • Γ0 i) = UGFinite.Q (gAS A φ hmin Γ0 y) x x := by
      rw [bil_sum_left]
      unfold UGFinite.Q
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [bil_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i ∈ P
      · by_cases hj : j ∈ P
        · have hiS := (mem_filter.1 hi).2; have hjS := (mem_filter.1 hj).2
          simp only [gAS, if_pos (And.intro hiS hjS), gpr]; ring
        · rw [hx j hj]; ring
      · rw [hx i hi]; ring
    rw [e]; exact hQ
  have hθ1 : hmin ≤ ev φ ((2 : ℤ) ^ b • w) / D := by
    rw [hθw, hθdef]; nlinarith [one_le_pow₀ (n := b) (by norm_num : (1 : ℝ) ≤ 2)]
  have h0 : 0 < ev φ (Γ0 y) := lt_of_lt_of_le hm (hd.hle y)
  obtain ⟨htr, -⟩ := affJump_spec O hD _ hPS hF hpsd hm (fun σ _ => hd.hle σ) hθ1 h0 hX
  rw [hθw] at htr
  exact htr

/-- **The end of a block continuation is exact** (heights of the play end positive and below the start). -/
theorem val_fixC (hD : 0 < D) (hmw : hmin = ev φ w / D) (hm : 0 < hmin) {Γ0 Γe : Fin n → Vec n} {y : Fin n}
    {I : Finset (Fin n)} {rst : Bool} {C P : Finset (Fin n)} (hy : hmin ≤ ev φ (Γ0 y))
    (he0 : 0 < ev φ (Γe y)) (hele : ev φ (Γe y) ≤ ev φ (Γ0 y)) (hag : AgreeOff Γe Γ0 y)
    (hS : ∀ σ ∈ glow φ hmin Γ0 y, 0 < ev φ (Γ0 σ)) (hPS : P ⊆ glow φ hmin Γ0 y) :
    (fixC A O D w (gbin φ hmin Γ0) y I rst C P Γe).val = fixCfg A φ hmin Γ0 y I rst C P Γe := by
  classical
  have hb1 := binTest_eq O hD hmw hm hy he0 hele
  have hpSe : ∀ Γ : Fin n → Vec n, AgreeOff Γ Γ0 y → gbin φ hmin Γ y = gbin φ hmin Γ0 y →
      ∀ τ, pSB A (gbin φ hmin Γ0) Γ y τ = gpS A φ hmin Γ y τ := fun Γ hagΓ hb τ => by
    rw [gpS_eq, gbin_eq_of_agree hagΓ hb]
  have hend : (if (binTest O D w (Γe y) (gbin φ hmin Γ0 y)).val = true then
      (⟨Γe, some y, I, ∅, rst, if ∃ τ ∈ C, 0 < pSB A (gbin φ hmin Γ0) Γe y τ then some C else none⟩ : GCfg n)
      else ⟨Γe, none, ∅, ∅, false, none⟩) = endCfg A φ hmin Γ0 y I rst C Γe := by
    rw [hb1]
    unfold endCfg contCfg
    by_cases hb : gbin φ hmin Γe y = gbin φ hmin Γ0 y
    · rw [decide_eq_true hb, if_pos rfl, if_pos hb]
      simp only [hpSe Γe hag hb]
    · rw [decide_eq_false hb, if_neg Bool.false_ne_true, if_neg hb]
  have hlow : lowB (gbin φ hmin Γ0) y = glow φ hmin Γ0 y := rfl
  unfold fixC
  simp only [Costed.val_bind, hend, hlow, val_noBlkC]
  unfold fixTail fixCfg
  set e := endCfg A φ hmin Γ0 y I rst C Γe with he
  by_cases hc : e.aff = some C ∧ NoBlk A φ (glow φ hmin Γ0 y) y Γe
  · rw [if_pos ⟨hc.1, decide_eq_true hc.2⟩, if_pos hc]
    have hb : gbin φ hmin Γe y = gbin φ hmin Γ0 y := by
      by_contra hb; have : e.aff = none := by simp only [he, endCfg, contCfg, if_neg hb]
      rw [hc.1] at this; simp at this
    have hee : e = ⟨Γe, some y, I, ∅, rst, some C⟩ := by
      have h1 : e = ⟨Γe, some y, I, ∅, rst, e.aff⟩ := by
        simp only [he, endCfg, contCfg, if_pos hb]
      rw [h1, hc.1]
    cases hs : selC A P y Γe with
    | none => simp only [Costed.val_pure]
    | some σ =>
      simp only [Costed.val_bind, Costed.val_pure]
      obtain ⟨hσP, hσp⟩ := selC_spec' hs
      have hσS := hPS hσP
      have hσy : σ ≠ y := ne_of_mem_glow hσS
      have hσ0 : 0 < ev φ (Γe σ) := by rw [hag σ hσy]; exact hS σ hσS
      have hev := ev_fireAt (φ := φ) A Γe (y := y) σ
      have hpl := hc.2 σ hσS hσp
      have hpR : (0 : ℝ) < posR A Γe y σ := by exact_mod_cast hσp
      have h10 : 0 < ev φ (gfireV A Γe y σ y) := by rw [← fireAt_eq_gfireV, hev]; linarith
      have h1le : ev φ (gfireV A Γe y σ y) ≤ ev φ (Γe y) := by rw [← fireAt_eq_gfireV, hev]; nlinarith
      have hye : hmin ≤ ev φ (Γe y) := by
        have := (le_gbin_iff (Γ := Γe) (k := y) hm he0 0).1 (by rw [hb]; simpa using gbin_nonneg hm hy)
        simpa using this
      have hb2 := binTest_eq O hD hmw hm hye h10 h1le
      rw [← hb, hb2, hee]
      unfold contCfg
      have hag2 : AgreeOff (gfireV A Γe y σ) Γ0 y := fun k hk => by
        rw [agree_fire (A := A) Γe y σ k hk]; exact hag k hk
      by_cases hb' : gbin φ hmin (gfireV A Γe y σ) y = gbin φ hmin Γe y
      · rw [decide_eq_true hb', if_pos rfl, if_pos hb']
        simp only [hpSe _ hag2 (hb'.trans hb)]
      · rw [decide_eq_false hb', if_neg Bool.false_ne_true, if_neg hb']
  · have hc' : ¬ (e.aff = some C ∧ decide (NoBlk A φ (glow φ hmin Γ0 y) y Γe) = true) := fun h =>
      hc ⟨h.1, of_decide_eq_true h.2⟩
    rw [if_neg hc', if_neg hc]
    rfl

/-- **The block continuation is exact.** -/
theorem val_contC (hD : 0 < D) (hmw : hmin = ev φ w / D) {Γ0 : Fin n → Vec n} {y : Fin n}
    {I : Finset (Fin n)} {rst : Bool} {C : Finset (Fin n)} (hd : BlockData A φ hmin Γ0 y I rst C)
    (hdiag : ∀ k, bil A (Γ0 k) (Γ0 k) = 2) (hX : ev φ (Γ0 y) ≤ hmin * 2 ^ X) {bn : Fin n → ℤ}
    (hbn : bn = gbin φ hmin Γ0) :
    (contC A O D w X bn Γ0 y I rst C).val = contOut A φ hmin O D w X Γ0 y I rst C := by
  subst hbn
  have htr := cont_reach O hD hmw hd hdiag hX
  have hyS : y ∉ glow φ hmin Γ0 y := fun h => ne_of_mem_glow h rfl
  have hPS : C.filter (· ∈ glow φ hmin Γ0 y) ⊆ glow φ hmin Γ0 y := fun x hx => (mem_filter.1 hx).2
  have hS : ∀ σ ∈ glow φ hmin Γ0 y, 0 < ev φ (Γ0 σ) := fun σ _ => lt_of_lt_of_le hd.hm (hd.hle σ)
  have h0 : 0 < ev φ (Γ0 y) := lt_of_lt_of_le hd.hm (hd.hle y)
  obtain ⟨he0, hele⟩ := htr.ht hPS hyS hS h0
  have hag := htr.agree
  unfold contC contOut
  simp only [Costed.val_bind]
  exact val_fixC O hD hmw hd.hm (hd.hle y) he0 hele hag hS hPS

/-! ### The view and the pairing-level outputs -/

/-- **The view of the strategy, computed**: its control is `ctlOf` (for a symmetric GCM fold matrix). -/
lemma gbcfg_eq {c : GCfg n} {y : Fin n} (hM : GCM (gAS A φ hmin c.st y)) :
    gbcfg A φ hmin c y = ⟨gpS A φ hmin c.st y, ev φ (c.st y), (ctlOf A (gbin φ hmin c.st) c y).I,
      (ctlOf A (gbin φ hmin c.st) c y).B, (ctlOf A (gbin φ hmin c.st) c y).rst,
      (ctlOf A (gbin φ hmin c.st) c y).aff⟩ := by
  classical
  have hg : GoodN (gAS A φ hmin c.st y) (gview A φ hmin c y) ↔
      goodNB (ASB A (gbin φ hmin c.st) c.st y) (pSB A (gbin φ hmin c.st) c.st y) c.I c.bat c.rst c.aff = true :=
    (goodNB_iff (M := gAS A φ hmin c.st y) (p := gpS A φ hmin c.st y) hM (ev φ (c.st y))).symm
  unfold gbcfg ctlOf
  by_cases h : c.cur = some y ∧
      goodNB (ASB A (gbin φ hmin c.st) c.st y) (pSB A (gbin φ hmin c.st) c.st y) c.I c.bat c.rst c.aff = true
  · rw [if_pos ⟨h.1, hg.2 h.2⟩, if_pos h]; rfl
  · rw [if_neg (fun h' => h ⟨h'.1, hg.1 h'.2⟩), if_neg h]; rfl

open Classical in
lemma batchD_ctl (M : Matrix (Fin n) (Fin n) ℤ) (hα : Fin n → ℝ) (d : BCfg (Fin n)) (σ : Fin n) :
    (batchD M hα d σ).I = (batCtl ⟨d.I, d.B, d.rst, d.aff⟩ σ).I ∧
      (batchD M hα d σ).B = (batCtl ⟨d.I, d.B, d.rst, d.aff⟩ σ).B ∧
      (batchD M hα d σ).rst = (batCtl ⟨d.I, d.B, d.rst, d.aff⟩ σ).rst ∧
      (batchD M hα d σ).aff = (batCtl ⟨d.I, d.B, d.rst, d.aff⟩ σ).aff := by
  by_cases hc : d.B.erase σ = ∅ ∧ d.rst = true <;> simp [batchD, batCtl, hc]

/-- The firing of a positive node of the lower set at a fold root without blocked pair lowers the height of
`y`, keeping it positive. -/
lemma fire_ht (hJ : JHyp A φ hmin D w) {c : GCfg n} (hI : Inv A φ hmin X c) {y σ : Fin n}
    (hnb : ∀ τ, ¬ GBlocked A φ hmin c.st y τ) (hp : 0 < gpS A φ hmin c.st y σ) :
    0 < ev φ (gfireV A c.st y σ y) ∧ ev φ (gfireV A c.st y σ y) ≤ ev φ (c.st y) := by
  have hσS : σ ∈ glow φ hmin c.st y := mem_glow_of_gpS_pos hp
  rw [gpS_of_mem hσS] at hp
  have hev : ev φ (gfireV A c.st y σ y) = ev φ (c.st y) - gpr A c.st y σ * ev φ (c.st σ) := ev_fireAt A c.st σ
  have hlt : (gpr A c.st y σ : ℝ) * ev φ (c.st σ) < ev φ (c.st y) := by
    by_contra h; push Not at h; exact hnb σ ⟨mem_glow.1 hσS, hp, h⟩
  have hpR : (0 : ℝ) < gpr A c.st y σ := by exact_mod_cast hp
  have hσ0 := lt_of_lt_of_le hJ.hm (hI.hle σ)
  constructor
  · rw [hev]; linarith
  · rw [hev]; nlinarith

/-- **After the first firing of an affine block**: if the block stays open, the new state carries the data of a
block continuation (the first half of `afterStart_case`). -/
lemma start_block (hJ : JHyp A φ hmin D w) {c : GCfg n} {y σ : Fin n} (hI : Inv A φ hmin X c)
    (hfr : GFoldRoot A φ hmin c.st y) (hM : UGFinite.GCM (gAS A φ hmin c.st y)) {d : BCfg (Fin n)}
    (hgd : Good (gAS A φ hmin c.st y) d) (hdp : d.p = gpS A φ hmin c.st y) (hdh : d.h = ev φ (c.st y))
    (hbs : BStep (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) d .affStart σ
      (startD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) d σ)) {C : Finset (Fin n)}
    (ha : (fireOut A φ hmin c y σ (startD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) d σ)).aff = some C) :
    gbin φ hmin (gfireV A c.st y σ) = gbin φ hmin c.st ∧
      fireOut A φ hmin c y σ (startD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) d σ) =
        ⟨gfireV A c.st y σ, some y, d.I, ∅, d.rst, some C⟩ ∧
      BlockData A φ hmin (gfireV A c.st y σ) y d.I d.rst C ∧
      (∀ k, bil A (gfireV A c.st y σ k) (gfireV A c.st y σ k) = 2) ∧
      ev φ (gfireV A c.st y σ y) ≤ hmin * 2 ^ X := by
  set M := gAS A φ hmin c.st y with hMdef
  set hα := ghαS φ hmin c.st y with hαdef
  set d' := startD M hα d σ with hd'def
  set c1 := fireOut A φ hmin c y σ d' with hc1
  set Γ' := gfireV A c.st y σ with hΓ'
  have hbin : gbin φ hmin Γ' y = gbin φ hmin c.st y := by
    by_contra hb
    have : c1.aff = none := by rw [hc1]; unfold fireOut; rw [if_neg hb]
    rw [ha] at this; simp at this
  have hc1eq : c1 = ⟨Γ', some y, d.I, ∅, d.rst, d'.aff⟩ := by
    rw [hc1]; unfold fireOut; rw [if_pos hbin]; rfl
  have hd'aff : d'.aff = some C := by rw [← ha, hc1eq]
  have hag : AgreeOff Γ' c.st y := agree_fire (A := A) c.st y σ
  obtain ⟨hpσ, hlt⟩ := step_pos hgd hbs (by decide)
  rw [hdp] at hpσ hlt
  rw [hdh] at hlt
  have hσS : σ ∈ glow φ hmin c.st y := mem_glow_of_gpS_pos hpσ
  rw [gpS_of_mem hσS] at hpσ hlt
  rw [hαdef, show ghαS φ hmin c.st y σ = ev φ (c.st σ) by unfold ghαS; rw [if_pos hσS]] at hlt
  have hev1 : ev φ (Γ' y) = ev φ (c.st y) - gpr A c.st y σ * ev φ (c.st σ) := ev_fireAt A c.st σ
  have hσh := hI.hle σ
  have hpR : (0 : ℝ) < gpr A c.st y σ := by exact_mod_cast hpσ
  have h10 : 0 < ev φ (Γ' y) := by rw [hev1]; linarith
  have h1le : ev φ (Γ' y) ≤ ev φ (c.st y) := by rw [hev1]; nlinarith [hJ.hm]
  have hgpS : gpS A φ hmin Γ' y = UGCharge.fire M (gpS A φ hmin c.st y) σ := gpS_fire hJ.sym hσS hbin
  have hpos : ∃ τ ∈ C, τ ∈ glow φ hmin Γ' y ∧ 0 < gpr A Γ' y τ := by
    have h' := hd'aff
    simp only [hd'def, startD] at h'
    split_ifs at h' with hex
    · cases h'
      obtain ⟨τ, hτC, hτp⟩ := hex
      rw [hdp, ← hgpS] at hτp
      have hτS := mem_glow_of_gpS_pos hτp
      rw [gpS_of_mem hτS] at hτp
      exact ⟨τ, hτC, hτS, hτp⟩
  obtain ⟨τ, hτC, hτS, hτp⟩ := hpos
  have hgood : Good (gAS A φ hmin Γ' y) ⟨gpS A φ hmin Γ' y, ev φ (Γ' y), d.I, ∅, d.rst, some C⟩ := by
    rw [gAS_agree hag hbin]
    have := good_step hM hgd hbs
    exact good_congr this rfl rfl rfl rfl (by rw [hd'aff])
  have hfr' : GFoldRoot A φ hmin Γ' y :=
    gfoldRoot_agree hag hbin hfr ⟨τ, by rw [← glow_agree hag hbin]; exact hτS, hτp⟩
  have hle' : ∀ k, hmin ≤ ev φ (Γ' k) := by
    intro k
    by_cases hk : k = y
    · subst hk
      have h2 := (gbin_eq_iff_floor hJ.hm (hI.hle k) h10 h1le).1 hbin
      have : hmin ≤ 2 ^ (gbin φ hmin c.st k).toNat * hmin := by
        have := one_le_pow₀ (n := (gbin φ hmin c.st k).toNat) (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith [hJ.hm]
      linarith
    · rw [hag k hk]; exact hI.hle k
  refine ⟨gbin_eq_of_agree hag hbin, by rw [hc1eq, hd'aff], ⟨hJ.sym, hJ.hm, hgood, hfr', hle'⟩,
    diag_fire hJ.sym hI.diag y σ, h1le.trans (hI.hX y)⟩

variable (A φ hmin D w X) in
open Classical in
/-- The branch of `jumpN` at a fold root without blocked pair (verbatim). -/
noncomputable def restN (c : GCfg n) (y : Fin n) : Option (GCfg n) :=
  match firstOf (· ∈ (gbcfg A φ hmin c y).B) with
  | some σ => some (fireOut A φ hmin c y σ
      (batchD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ))
  | none =>
    match (gbcfg A φ hmin c y).aff with
    | some C => some (contOut A φ hmin O D w X c.st y c.I c.rst C)
    | none =>
      match firstOf fun τ => τ ∈ (gbcfg A φ hmin c y).I ∧ 0 < (gbcfg A φ hmin c y).p τ with
      | some σ =>
        if PDon (gAS A φ hmin c.st y) (compOf (gAS A φ hmin c.st y) (gbcfg A φ hmin c y).I σ) then
          some (fireOut A φ hmin c y σ
            (foldD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ))
        else
          some (afterStart A φ hmin O D w X y (fireOut A φ hmin c y σ
            (startD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ)))
      | none =>
        (firstOf (· ∈ (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)).B)).map fun σ =>
          fireOut A φ hmin
            ⟨c.st, some y, (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)).I,
              (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)).B,
              (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)).rst, none⟩ y σ
            (batchD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y)
              (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)) σ)

open Classical in
lemma jumpN_eq (c : GCfg n) : jumpN A φ hmin O D w X c =
    match firstOf (GFoldRoot A φ hmin c.st) with
    | some y =>
      if ∃ σ, GBlocked A φ hmin c.st y σ then
        (firstOf fun σ => GBlocked A φ hmin c.st y σ ∧ GIsThick A φ (c.st σ) (c.st y)).map fun σ =>
          ⟨gmoveV A φ c.st σ y, none, ∅, ∅, false, none⟩
      else restN A φ hmin O D w X c y
    | none =>
      (firstPair (WithinOK A φ hmin c.st)).map fun ij => ⟨gmoveV A φ c.st ij.1 ij.2, none, ∅, ∅, false, none⟩ :=
  rfl

/-- **The fold step without blocked pair is exact.** -/
theorem val_restC (hJ : JHyp A φ hmin D w) {c : GCfg n} {y : Fin n} (hI : Inv A φ hmin X c)
    (hfr : GFoldRoot A φ hmin c.st y) (hnb : ∀ τ, ¬ GBlocked A φ hmin c.st y τ) :
    (restC A O D w X (gbin φ hmin c.st) c y).val = restN A φ hmin O D w X c y := by
  classical
  have hM : GCM (gAS A φ hmin c.st y) := gcm_gAS hJ.sym hI.diag hfr.2.1
  have hgd0 := good_gbcfg (A := A) (φ := φ) (hmin := hmin) c y
  have hgb := gbcfg_eq (A := A) (φ := φ) (hmin := hmin) (c := c) (y := y) hM
  have hT0 := not_tpos (c := c) hfr hnb
  set k := ctlOf A (gbin φ hmin c.st) c y with hk
  set M := gAS A φ hmin c.st y with hMdef
  set hα := ghαS φ hmin c.st y with hαdef
  set d : BCfg (Fin n) := ⟨gpS A φ hmin c.st y, ev φ (c.st y), k.I, k.B, k.rst, k.aff⟩ with hd
  have hgd : Good M d := hgb ▸ hgd0
  have hT : ¬ TPos hα d.p d.h := hgb ▸ hT0
  have hy := hI.hle y
  have hASB : ASB A (gbin φ hmin c.st) c.st y = M := rfl
  have hpSB : pSB A (gbin φ hmin c.st) c.st y = gpS A φ hmin c.st y := rfl
  unfold restC restN
  simp only [Costed.val_bind]
  rw [← hk, hgb]
  rw [firstOf_eq' (fun x => x ∈ d.B) (fun i => decide (i ∈ k.B)) (fun i => by simp only [decide_eq_true_eq]; rfl)]
  cases hσ : List.find? (fun i => decide (i ∈ k.B)) (List.finRange n) with
  | some σ =>
    -- a batch firing
    simp only [Costed.val_bind, Costed.val_pure]
    have hσB : σ ∈ k.B := by simpa using List.find?_some hσ
    obtain ⟨h0, hle⟩ := fire_ht hJ hI hnb (hgd.bpos σ hσB)
    obtain ⟨e1, e2, e3, e4⟩ := batchD_ctl M hα d σ
    rw [val_fireOutC O hJ.hD hJ.hmw hJ.hm rfl hy h0 hle e1 e2 e3 e4]
  | none =>
    have hB : k.B = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      have := List.find?_eq_none.1 hσ i (List.mem_finRange i)
      simp only [decide_eq_true_eq] at this
      exact this hi
    have hda : d.aff = k.aff := rfl
    simp only [hda]
    cases ha : k.aff with
    | some C =>
      -- the continuation of an open block
      simp only [Costed.val_bind, Costed.val_pure]
      have hkc : k.I = c.I ∧ k.B = c.bat ∧ k.rst = c.rst ∧ k.aff = c.aff := by
        have ha' := ha
        rw [hk] at ha' ⊢
        unfold ctlOf at ha' ⊢
        split_ifs at ha' ⊢
        · exact ⟨rfl, rfl, rfl, rfl⟩
      have hgood : Good (gAS A φ hmin c.st y) ⟨gpS A φ hmin c.st y, ev φ (c.st y), c.I, ∅, c.rst, some C⟩ :=
        good_congr hgd hkc.1.symm rfl hB hkc.2.2.1.symm ha.symm
      have hbd : BlockData A φ hmin c.st y c.I c.rst C := ⟨hJ.sym, hJ.hm, hgood, hfr, hI.hle⟩
      rw [val_contC O hJ.hD hJ.hmw hbd hI.diag (hI.hX y) rfl]
    | none =>
      simp only
      rw [firstOf_eq' (fun τ => τ ∈ d.I ∧ 0 < d.p τ)
        (fun τ => decide (τ ∈ k.I ∧ 0 < pSB A (gbin φ hmin c.st) c.st y τ))
        (fun τ => by simp only [decide_eq_true_eq]; rfl)]
      cases hτ : List.find? (fun τ => decide (τ ∈ k.I ∧ 0 < pSB A (gbin φ hmin c.st) c.st y τ))
          (List.finRange n) with
      | some σ =>
        have hσ' : σ ∈ k.I ∧ 0 < gpS A φ hmin c.st y σ := by simpa using List.find?_some hτ
        obtain ⟨h0, hle⟩ := fire_ht hJ hI hnb hσ'.2
        simp only
        have hpdiff : pdTest (ASB A (gbin φ hmin c.st) c.st y) (compOfC (ASB A (gbin φ hmin c.st) c.st y) k.I σ) =
            true ↔ PDon M (compOf M d.I σ) := by
          rw [hASB, compOfC_eq]
          exact pdTest_iff hM (compOf_conn hM) (UGTest.psdOn_mono (compOf_sub _ _) hgd.psd)
        by_cases hpd : PDon M (compOf M d.I σ)
        · -- a finite-component firing
          rw [if_pos (hpdiff.2 hpd), if_pos hpd]
          simp only [Costed.val_bind, Costed.val_pure]
          rw [val_fireOutC O hJ.hD hJ.hmw hJ.hm rfl hy h0 hle (k := ⟨k.I, ∅, k.rst, none⟩) (d' := foldD M hα d σ)
            rfl rfl rfl rfl]
        · -- an affine start and its continuation
          rw [if_neg (fun h => hpd (hpdiff.1 h)), if_neg hpd]
          simp only [Costed.val_bind, Costed.val_pure]
          have haff : (startD M hα d σ).aff = startAff A (gbin φ hmin c.st) c.st y k σ := by
            unfold startD startAff
            rw [hASB, hpSB, compOfC_eq]
          rw [val_fireOutC O hJ.hD hJ.hmw hJ.hm rfl hy h0 hle
            (k := ⟨k.I, ∅, k.rst, startAff A (gbin φ hmin c.st) c.st y k σ⟩) (d' := startD M hα d σ) rfl rfl rfl haff]
          have hbs : BStep M hα d .affStart σ (startD M hα d σ) :=
            BStep.affStart hB ha hT hσ'.1 hσ'.2 hpd rfl rfl rfl rfl rfl
              (by simp only [startD]; split_ifs <;> rfl)
          unfold afterStartC afterStart
          cases hac : (fireOut A φ hmin c y σ (startD M hα d σ)).aff with
          | none => simp only [Costed.val_pure]; rfl
          | some C =>
            simp only
            obtain ⟨hbins, hceq, hbd, hdiag, hX⟩ := start_block hJ hI hfr hM hgd rfl rfl hbs hac
            rw [hceq]
            exact congrArg some (val_contC O hJ.hD hJ.hmw hbd hdiag hX hbins.symm)
      | none =>
        -- a round and the first firing of its batch
        simp only
        have hrnd : rndCtl A (gbin φ hmin c.st) c.st y k =
            ⟨(roundD M d).I, (roundD M d).B, (roundD M d).rst, (roundD M d).aff⟩ := by
          unfold rndCtl roundD
          rw [hASB, hpSB]
          by_cases hps : PSDon M (d.I ∪ posSet d.p)
          · rw [if_pos ((UGTest.psdTest_iff hM _).2 hps), if_pos hps, if_pos hps]
          · rw [if_neg (fun h => hps ((UGTest.psdTest_iff hM _).1 h)), if_neg hps, if_neg hps]
        rw [hrnd, firstOf_eq' (fun x => x ∈ (roundD M d).B) (fun i => decide (i ∈ (roundD M d).B))
          (fun i => by simp only [decide_eq_true_eq])]
        cases hσ2 : List.find? (fun i => decide (i ∈ (roundD M d).B)) (List.finRange n) with
        | none => simp only [Costed.val_pure, Option.map_none]
        | some σ =>
          simp only [Costed.val_bind, Costed.val_pure, Option.map_some]
          have hσB : σ ∈ (roundD M d).B := by simpa using List.find?_some hσ2
          have hp : 0 < gpS A φ hmin c.st y σ := mem_posSet.1 hσB
          obtain ⟨h0, hle⟩ := fire_ht hJ hI hnb hp
          obtain ⟨e1, e2, e3, e4⟩ := batchD_ctl M hα (roundD M d) σ
          rw [val_fireOutC O hJ.hD hJ.hmw hJ.hm (c := ⟨c.st, some y, (roundD M d).I, (roundD M d).B,
            (roundD M d).rst, none⟩) rfl hy h0 hle e1 e2 e3 e4]


/-- **The computable macro-step computes `jumpN`.** Hypotheses: `JHyp` (symmetric form, `0 < h_min = ψ(w)/D`),
`Inv c` (the hypothesis of `jumpN_spec`: norms `2`, heights in `[h_min, h_min 2^X]`) and `GDivOK A φ E c.st`
(Euclidean quotients of positive pairs in `[0, 2E+1]`). -/
theorem val_jumpC (hJ : JHyp A φ hmin D w) {c : GCfg n} (hI : Inv A φ hmin X c) (hdiv : GDivOK A φ E c.st) :
    (jumpC A O D w X E c).val = jumpN A φ hmin O D w X c := by
  classical
  have hX1 : ∀ k, ev φ (c.st k) < hmin * 2 ^ (X + 1) := fun k =>
    lt_of_le_of_lt (hI.hX k) (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self X)) hJ.hm)
  have hbins : (binsC O D w X c.st).val = gbin φ hmin c.st := val_binsC O hJ.hD hJ.hmw hJ.hm hI.hle hX1
  rw [jumpN_eq]
  unfold jumpC
  simp only [Costed.val_bind, hbins, val_foldRootC]
  cases hfr : firstOf (GFoldRoot A φ hmin c.st) with
  | none => exact val_withinC O hdiv
  | some y =>
    have hy := firstOf_some hfr
    simp only [Costed.val_bind]
    rw [val_blockedScan]
    by_cases hbl : ∃ σ, GBlocked A φ hmin c.st y σ
    · rw [if_pos (decide_eq_true hbl), if_pos hbl]
      exact val_blockedMoveC O hJ.sym hJ.hm (lt_of_lt_of_le hJ.hm (hI.hle y)) hdiv
    · rw [if_neg (by simpa using hbl), if_neg hbl]
      push Not at hbl
      exact val_restC O hJ hI hy hbl

end Val

end QuiverMutation.E2E.A
