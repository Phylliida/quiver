import QuiverMutation.E2E.A_Jump
import QuiverMutation.AccelCost

/-!
# E2E (A), task 3: costed primitives of one macro-step

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, item 1. Computable pieces of `jumpN` with `val` lemmas matching the
relational definitions of `E2E/Strategy.lean` and explicit costs (unit-cost arithmetic, oracle calls charged by
the oracle's own cost; the conventions of `AccelCost.lean`).

* **Bins**: `binC` (binary search on `[0, K]` with one sign query `D ψ(v) − 2^j ψ(w)` per step, for
  `h_min = ψ(w)/D`), `binsC` (all positions); `val_binC`, `val_binsC` (`= gbin` when `h_min ≤ h < h_min 2^{K+1}`),
  `cost_binC_le`.
* **Combinatorial predicates from the bins**: `BadB`, `WBadB`, `CleanB`, `FoldRootB`, `lowB` are decidable and
  equal the relational ones at `bn = gbin` (`gBad_iff`, …, by definition); `foldRootC` finds the fold root.
* **Height tests**: `blockedC` (`GBlocked`, one query), `withinOKC` (`WithinOK`: one comparison and one thick test).
* **The macro-move for a generic form**: `val_gmacroNewC`, `val_gthickC` (`Accel.macroNewC`/`thickC` compute
  `gmacroNew`/`GIsThick` for any form `A`); costs are `Accel.cost_macroNewC`, `Accel.cost_thickC` (generic).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac Accel Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The macro-move and thick test for a generic form -/

section Macro

variable {φ : Fin n → ℝ} (O : Oracle φ) (A : Mat n)

/-- **The computable macro-move is `gmacroNew`** for any form, when the Euclidean quotient lies in `[0, 2E+1]`. -/
lemma val_gmacroNewC (E : ℕ) {x y : Vec n} (hd : 0 < ev φ (y - x))
    (hk : bil A y x = 2 ∧ ev φ y < 2 * ev φ x → 0 ≤ divK φ x y ∧ divK φ x y ≤ 2 * E + 1) :
    (macroNewC O A E x y).val = gmacroNew A φ x y := by
  have hs : (O.lin ((2 : ℤ) • x - y)).val = SignType.pos ↔ ev φ y < 2 * ev φ x := by
    rw [O.lin_spec, sign_eq_pos_iff', ev_sub', ev_smul]; push_cast; constructor <;> intro h <;> linarith
  unfold macroNewC gmacroNew
  simp only [Costed.val_bind]
  by_cases hc : bil A y x = 2 ∧ ev φ y < 2 * ev φ x
  · have hc' : bil A y x = 2 ∧ (O.lin ((2 : ℤ) • x - y)).val = SignType.pos := ⟨hc.1, hs.2 hc.2⟩
    rw [if_pos hc', if_pos hc]
    simp only [Costed.val_bind, Costed.val_pure]
    obtain ⟨h0, hE⟩ := hk hc
    rw [val_divKC O E hd h0 hE]
  · have hc' : ¬ (bil A y x = 2 ∧ (O.lin ((2 : ℤ) • x - y)).val = SignType.pos) := fun h => hc ⟨h.1, hs.1 h.2⟩
    rw [if_neg hc', if_neg hc]
    simp only [Costed.val_bind, Costed.val_pure, val_normPosC]

open Classical in
/-- **The computable thick test is `GIsThick`** for any form. -/
lemma val_gthickC (E : ℕ) {x y : Vec n} (hd : 0 < ev φ (y - x))
    (hk : bil A y x = 2 ∧ ev φ y < 2 * ev φ x → 0 ≤ divK φ x y ∧ divK φ x y ≤ 2 * E + 1) :
    (thickC O A E x y).val = decide (GIsThick A φ x y) := by
  unfold thickC GIsThick
  simp only [Costed.val_bind, Costed.val_pure, O.quad_spec, val_gmacroNewC O A E hd hk, ne_eq,
    sign_eq_neg_iff', not_lt]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

end Macro

/-! ### Bins -/

section Bins

variable {φ : Fin n → ℝ}

lemma le_floor_lg_iff {hmin h : ℝ} (hm : 0 < hmin) (h0 : 0 < h) (b : ℕ) :
    (b : ℤ) ≤ ⌊Lin28.lg hmin h⌋ ↔ 2 ^ b * hmin ≤ h := by
  unfold Lin28.lg
  rw [Int.le_floor, Int.cast_natCast, Real.le_logb_iff_rpow_le one_lt_two (div_pos h0 hm), Real.rpow_natCast,
    le_div_iff₀ hm]

/-- The bin test `2^b h_min ≤ h(v)` with `h_min = ψ(w)/D`: one sign query. -/
def binTest (O : RawO n) (D : ℕ) (w : Vec n) (v : Vec n) (b : ℤ) : Costed Bool := do
  let s ← O.lin ((D : ℤ) • v - (2 : ℤ) ^ b.toNat • w)
  tick (2 * n)
  pure (decide (s ≠ SignType.neg))

/-- **The bin** `⌊log₂(h(v)/h_min)⌋`, by a binary search on `[0, K]`. -/
def binC (O : RawO n) (D : ℕ) (w : Vec n) (K : ℕ) (v : Vec n) : Costed ℤ :=
  floorSearchC (binTest O D w v) 0 K (Nat.size K + 1)

lemma val_binTest (O : Oracle φ) {D : ℕ} (hD : 0 < D) {w : Vec n} {hmin : ℝ} (hmw : hmin = ev φ w / D)
    (v : Vec n) (b : ℤ) : (binTest O D w v b).val = true ↔ 2 ^ b.toNat * hmin ≤ ev φ v := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold binTest
  simp only [Costed.val_bind, Costed.val_pure, O.lin_spec, ne_eq, sign_eq_neg_iff', not_lt, decide_eq_true_eq]
  rw [ev_sub', ev_smul, ev_smul, hmw]
  push_cast
  rw [mul_div_assoc', div_le_iff₀ hD']
  constructor <;> intro h <;> nlinarith

/-- **The computed bin is the bin**, for heights in `[h_min, h_min 2^{K+1})`. -/
theorem val_binC (O : Oracle φ) {D : ℕ} (hD : 0 < D) {w : Vec n} {hmin : ℝ} (hmw : hmin = ev φ w / D)
    (hm : 0 < hmin) {K : ℕ} {v : Vec n} (hlo : hmin ≤ ev φ v) (hhi : ev φ v < hmin * 2 ^ (K + 1)) :
    (binC O D w K v).val = ⌊Lin28.lg hmin (ev φ v)⌋ := by
  have h0 : 0 < ev φ v := lt_of_lt_of_le hm hlo
  have hb0 : (0 : ℤ) ≤ ⌊Lin28.lg hmin (ev φ v)⌋ := by
    have := (le_floor_lg_iff hm h0 0).2 (by simpa using hlo); simpa using this
  unfold binC
  rw [val_floorSearchC]
  refine Exact.floorSearch_log (fun b => ?_) _ 0 K hb0 ?_ ?_
  · rw [val_binTest O hD hmw]
    rcases le_or_gt 0 b with hb | hb
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
      rw [Int.toNat_natCast, le_floor_lg_iff hm h0]
    · rw [Int.toNat_of_nonpos hb.le, pow_zero, one_mul]
      exact ⟨fun _ => by omega, fun _ => hlo⟩
  · by_contra hc; push Not at hc
    have h1 : ((K + 1 : ℕ) : ℤ) ≤ ⌊Lin28.lg hmin (ev φ v)⌋ := by push_cast; omega
    rw [le_floor_lg_iff hm h0] at h1
    linarith
  · have := Nat.lt_size_self K
    have h2 : (K : ℤ) < 2 ^ Nat.size K := by exact_mod_cast this
    have : (2 : ℤ) ^ Nat.size K ≤ 2 ^ (Nat.size K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [sub_zero]; linarith

lemma cost_binC_le (O : RawO n) {D : ℕ} {w : Vec n} {K Co : ℕ} {v : Vec n}
    (hO : ∀ b : ℕ, b ≤ K → (O.lin ((D : ℤ) • v - (2 : ℤ) ^ b • w)).cost ≤ Co) :
    (binC O D w K v).cost ≤ (Nat.size K + 1) * (Co + 2 * n) := by
  unfold binC
  refine cost_floorSearchC_le' _ (lo0 := 0) (hi0 := K) (fun b hb0 hb1 => ?_) _ _ _ le_rfl le_rfl
  simp only [binTest, Costed.cost_bind, Costed.cost_pure, cost_tick]
  have := hO b.toNat (by omega)
  omega

/-- A costed table: the values of `f` at every position, at the sum of the costs. -/
def tabC {α : Type} (f : Fin n → Costed α) : Costed (Fin n → α) := ⟨fun k => (f k).val, ∑ k, (f k).cost⟩

@[simp] lemma val_tabC {α : Type} (f : Fin n → Costed α) : (tabC f).val = fun k => (f k).val := rfl

lemma cost_tabC_le {α : Type} (f : Fin n → Costed α) {c : ℕ} (h : ∀ k, (f k).cost ≤ c) :
    (tabC f).cost ≤ n * c := by
  show ∑ k, (f k).cost ≤ n * c
  calc ∑ k, (f k).cost ≤ ∑ _k : Fin n, c := Finset.sum_le_sum fun k _ => h k
    _ = n * c := by simp

/-- **All bins.** -/
def binsC (O : RawO n) (D : ℕ) (w : Vec n) (K : ℕ) (Γ : Fin n → Vec n) : Costed (Fin n → ℤ) :=
  tabC fun k => binC O D w K (Γ k)

theorem val_binsC (O : Oracle φ) {D : ℕ} (hD : 0 < D) {w : Vec n} {hmin : ℝ} (hmw : hmin = ev φ w / D)
    (hm : 0 < hmin) {K : ℕ} {Γ : Fin n → Vec n} (hlo : ∀ k, hmin ≤ ev φ (Γ k))
    (hhi : ∀ k, ev φ (Γ k) < hmin * 2 ^ (K + 1)) : (binsC O D w K Γ).val = gbin φ hmin Γ := by
  funext k
  exact val_binC O hD hmw hm (hlo k) (hhi k)

end Bins

/-! ### Predicates from the bins -/

section Preds

variable (A : Mat n) (bn : Fin n → ℤ) (Γ : Fin n → Vec n)

/-- `GBad` with given bins. -/
def BadB (k : Fin n) : Prop := ∃ j, bn j < bn k ∧ 0 < gpr A Γ k j
/-- `GWBad` with given bins. -/
def WBadB (k : Fin n) : Prop := ∃ j, j ≠ k ∧ bn j = bn k ∧ 0 < gpr A Γ k j
/-- `GClean` with given bins. -/
def CleanB (b : ℤ) : Prop := ∀ k, bn k < b → ¬ BadB A bn Γ k ∧ ¬ WBadB A bn Γ k
/-- `GFoldRoot` with given bins. -/
def FoldRootB (y : Fin n) : Prop :=
  BadB A bn Γ y ∧ CleanB A bn Γ (bn y) ∧ ∀ k, bn k = bn y → BadB A bn Γ k → y ≤ k
/-- `glow` with given bins. -/
def lowB (y : Fin n) : Finset (Fin n) := univ.filter fun k => bn k < bn y

instance (k : Fin n) : Decidable (BadB A bn Γ k) := by unfold BadB; infer_instance
instance (k : Fin n) : Decidable (WBadB A bn Γ k) := by unfold WBadB; infer_instance
instance (b : ℤ) : Decidable (CleanB A bn Γ b) := by unfold CleanB; infer_instance
instance (y : Fin n) : Decidable (FoldRootB A bn Γ y) := by unfold FoldRootB; infer_instance

variable {φ : Fin n → ℝ} {hmin : ℝ}

lemma gBad_iff (k : Fin n) : GBad A φ hmin Γ k ↔ BadB A (gbin φ hmin Γ) Γ k := Iff.rfl
lemma gClean_iff (b : ℤ) : GClean A φ hmin Γ b ↔ CleanB A (gbin φ hmin Γ) Γ b := Iff.rfl
lemma gFoldRoot_iff (y : Fin n) : GFoldRoot A φ hmin Γ y ↔ FoldRootB A (gbin φ hmin Γ) Γ y := Iff.rfl
lemma glow_eq (y : Fin n) : glow φ hmin Γ y = lowB (gbin φ hmin Γ) y := rfl

/-- **The fold root from the bins** (no oracle call; `n³` comparisons of integer pairings). -/
def foldRootC (bn : Fin n → ℤ) (Γ : Fin n → Vec n) : Costed (Option (Fin n)) := do
  tick (4 * n ^ 3 * (n * n + 1))
  pure ((List.finRange n).find? fun y => decide (FoldRootB A bn Γ y))

open Classical in
lemma val_foldRootC : (foldRootC A (gbin φ hmin Γ) Γ).val = firstOf (GFoldRoot A φ hmin Γ) := by
  simp only [foldRootC, Costed.val_bind, Costed.val_pure, firstOf]
  congr 1
  funext y
  exact decide_eq_decide.2 (gFoldRoot_iff A Γ y).symm

@[simp] lemma cost_foldRootC : (foldRootC A bn Γ).cost = 4 * n ^ 3 * (n * n + 1) := by
  simp [foldRootC]

end Preds

/-! ### Height tests -/

section Heights

variable {φ : Fin n → ℝ} (A : Mat n) (O : RawO n)

/-- **The blocked test** of `(y, σ)` with given bins: integer conditions and one sign query
`ψ(p γ_σ − γ_y) ≥ 0`. -/
def blockedC (bn : Fin n → ℤ) (Γ : Fin n → Vec n) (y σ : Fin n) : Costed Bool :=
  if bn σ < bn y ∧ 0 < gpr A Γ y σ then do
    let s ← O.lin (gpr A Γ y σ • Γ σ - Γ y)
    tick (2 * n)
    pure (decide (s ≠ SignType.neg))
  else pure false

open Classical in
lemma val_blockedC (O : Oracle φ) {hmin : ℝ} (Γ : Fin n → Vec n) (y σ : Fin n) :
    (blockedC A O (gbin φ hmin Γ) Γ y σ).val = decide (GBlocked A φ hmin Γ y σ) := by
  unfold blockedC GBlocked
  by_cases h : gbin φ hmin Γ σ < gbin φ hmin Γ y ∧ 0 < gpr A Γ y σ
  · rw [if_pos h]
    simp only [Costed.val_bind, Costed.val_pure, O.lin_spec, ne_eq, sign_eq_neg_iff', not_lt, ev_sub', ev_smul,
      sub_nonneg]
    exact decide_eq_decide.2 ⟨fun h' => ⟨h.1, h.2, h'⟩, fun h' => h'.2.2⟩
  · rw [if_neg h]
    simp only [Costed.val_pure]
    symm; rw [decide_eq_false_iff_not]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

lemma cost_blockedC_le {Co : ℕ} (bn : Fin n → ℤ) (Γ : Fin n → Vec n) (y σ : Fin n)
    (hO : (O.lin (gpr A Γ y σ • Γ σ - Γ y)).cost ≤ Co) : (blockedC A O bn Γ y σ).cost ≤ Co + 2 * n := by
  unfold blockedC
  split_ifs
  · simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]; omega
  · simp

end Heights

/-! ### The fold Gram matrix, pairings and the PSD test from the bins -/

section Gram

variable (A : Mat n) (bn : Fin n → ℤ) (Γ : Fin n → Vec n)

/-- `gAS` with given bins. -/
def ASB (y : Fin n) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i ∈ lowB bn y ∧ j ∈ lowB bn y then gpr A Γ i j else if i = j then 2 else 0

/-- `gpS` with given bins. -/
def pSB (y : Fin n) : Fin n → ℤ := fun σ => if σ ∈ lowB bn y then gpr A Γ y σ else 0

variable {φ : Fin n → ℝ} {hmin : ℝ}

lemma gAS_eq (y : Fin n) : gAS A φ hmin Γ y = ASB A (gbin φ hmin Γ) Γ y := rfl
lemma gpS_eq (y : Fin n) : gpS A φ hmin Γ y = pSB A (gbin φ hmin Γ) Γ y := rfl

/-- **The PSD test of a round** (`I ∪ J`, or any set) is exact on the fold Gram matrix: it is a generalized
Cartan matrix at a fold root (`gcm_gAS`). Cost: `Accel.psdCost n`. -/
lemma psdTest_gAS (hsym : ∀ x z : Vec n, bil A x z = bil A z x) (hdiag : ∀ k, bil A (Γ k) (Γ k) = 2) {y : Fin n}
    (hcl : GClean A φ hmin Γ (gbin φ hmin Γ y)) (P : Finset (Fin n)) :
    UGTest.psdTest (ASB A (gbin φ hmin Γ) Γ y) P = true ↔ UGStrategy.PSDon (gAS A φ hmin Γ y) P :=
  UGTest.psdTest_iff (gcm_gAS hsym hdiag hcl) P

end Gram

end QuiverMutation.E2E.A
