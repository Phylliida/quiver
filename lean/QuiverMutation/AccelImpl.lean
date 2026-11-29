import QuiverMutation.AccelRel
import QuiverMutation.ExactSearch
import QuiverMutation.DecideCost

/-!
# Computable ACCEL-R, stage A: the oracle and the basic queries

The descent compares real heights `φ(v)`. Here every decision goes through an exact oracle (`Oracle`):
the sign of `φ(v)`, and the sign of `φ(x)φ(y) − 2φ(a)φ(b)` for the thick test. The oracle is instantiated
later by the exact sign oracle (`ExactSign.sign_oracle`). The computable functions take only the two costed
procedures (`RawO`), so they run on every input; the specifications (`Oracle φ extends RawO n`, coerced to its
`toRawO`) are only used in the proofs.

* `normPosC`, `ltC`: normalization and comparison (`val_normPosC`, `val_ltC`).
* `floorSearchC`: a costed binary search (`val_floorSearchC`, `cost_floorSearchC_le`).
* `divKC`: the Euclidean quotient `⌊φ(x)/φ(y − x)⌋` by a search on `[0, 2E+1]` (`val_divKC`).
* `macroNewC`, `thickC`: the macro-move and the thick test (`val_macroNewC`, `val_thickC`).
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

/-- A raw (spec-free) oracle: two costed sign procedures. The computable algorithm only uses these. -/
structure RawO (n : ℕ) where
  lin : Vec n → Costed SignType
  quad : Vec n → Vec n → Vec n → Vec n → Costed SignType

/-- An exact oracle for the functional `φ`: a raw oracle whose answers are the signs of `φ(v)` and of
`φ(x)φ(y) − 2φ(a)φ(b)`. -/
structure Oracle (φ : Fin n → ℝ) extends RawO n where
  lin_spec : ∀ v, (lin v).val = SignType.sign (ev φ v)
  quad_spec : ∀ x y a b, (quad x y a b).val = SignType.sign (ev φ x * ev φ y - 2 * (ev φ a * ev φ b))

instance {φ : Fin n → ℝ} : CoeOut (Oracle φ) (RawO n) := ⟨Oracle.toRawO⟩

variable {φ : Fin n → ℝ} (O : Oracle φ)

lemma sign_eq_neg_iff' {x : ℝ} : SignType.sign x = SignType.neg ↔ x < 0 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sign_neg h, h]
  · simp [h]
  · simp [sign_pos h, h.not_gt]

lemma sign_eq_pos_iff' {x : ℝ} : SignType.sign x = SignType.pos ↔ 0 < x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sign_neg h, h.not_gt]
  · simp [h]
  · simp [sign_pos h, h]

/-- `normPos`, with one oracle call. -/
def normPosC (O : RawO n) (v : Vec n) : Costed (Vec n) := do
  let s ← O.lin v
  tick n
  pure (if s = SignType.neg then -v else v)

lemma val_normPosC (v : Vec n) : (normPosC O v).val = normPos φ v := by
  simp only [normPosC, Costed.val_bind, Costed.val_pure, O.lin_spec, sign_eq_neg_iff', normPos]

/-- `φ(x) < φ(y)`. -/
def ltC (O : RawO n) (x y : Vec n) : Costed Bool := do
  let s ← O.lin (y - x)
  tick n
  pure (decide (s = SignType.pos))

lemma val_ltC (x y : Vec n) : (ltC O x y).val = decide (ev φ x < ev φ y) := by
  simp only [ltC, Costed.val_bind, Costed.val_pure, O.lin_spec, sign_eq_pos_iff', ev_sub', sub_pos]

/-! ### A costed binary search -/

/-- `Exact.floorSearch` with a costed predicate. -/
def floorSearchC (P : ℤ → Costed Bool) : ℤ → ℤ → ℕ → Costed ℤ
  | lo, _, 0 => pure lo
  | lo, hi, fuel + 1 =>
    if hi ≤ lo then pure lo
    else do
      let m := (lo + hi + 1) / 2
      let b ← P m
      if b then floorSearchC P m hi fuel else floorSearchC P lo (m - 1) fuel

lemma val_floorSearchC (P : ℤ → Costed Bool) :
    ∀ fuel lo hi, (floorSearchC P lo hi fuel).val = Exact.floorSearch (fun b => (P b).val) lo hi fuel := by
  intro fuel
  induction fuel with
  | zero => intro lo hi; rfl
  | succ f ih =>
    intro lo hi
    by_cases h : hi ≤ lo
    · simp [floorSearchC, Exact.floorSearch, h]
    · simp only [floorSearchC, Exact.floorSearch, if_neg h, Costed.val_bind]
      split_ifs <;> exact ih _ _

lemma cost_floorSearchC_le (P : ℤ → Costed Bool) {c : ℕ} (hc : ∀ b, (P b).cost ≤ c) :
    ∀ fuel lo hi, (floorSearchC P lo hi fuel).cost ≤ fuel * c := by
  intro fuel
  induction fuel with
  | zero => intro lo hi; simp [floorSearchC]
  | succ f ih =>
    intro lo hi
    simp only [floorSearchC]
    split_ifs with h
    · simp
    · simp only [Costed.cost_bind]
      have h1 := hc ((lo + hi + 1) / 2)
      split_ifs
      · have := ih ((lo + hi + 1) / 2) hi; rw [Nat.succ_mul]; omega
      · have := ih lo ((lo + hi + 1) / 2 - 1); rw [Nat.succ_mul]; omega

/-! ### The Euclidean quotient -/

/-- The fuel for a search on `[0, 2E+1]`. -/
def divFuel (E : ℕ) : ℕ := Nat.log 2 (2 * E + 1) + 1

/-- `⌊φ(x)/φ(y − x)⌋` by a search on `[0, 2E+1]`. -/
def divKC (O : RawO n) (E : ℕ) (x y : Vec n) : Costed ℤ :=
  floorSearchC (fun b => do
    let s ← O.lin (x - b • (y - x))
    tick (2 * n)
    pure (decide (s ≠ SignType.neg))) 0 (2 * E + 1) (divFuel E)

/-- **The quotient is exact** when it lies in `[0, 2E+1]`. -/
lemma val_divKC (E : ℕ) {x y : Vec n} (hd : 0 < ev φ (y - x))
    (h0 : 0 ≤ divK φ x y) (hE : divK φ x y ≤ 2 * E + 1) : (divKC O E x y).val = divK φ x y := by
  unfold divKC
  rw [val_floorSearchC]
  refine Exact.floorSearch_log (bstar := divK φ x y) (fun b => ?_) _ 0 (2 * E + 1) h0 hE ?_
  · simp only [Costed.val_bind, Costed.val_pure, O.lin_spec, ne_eq, sign_eq_neg_iff', not_lt,
      decide_eq_true_eq]
    rw [show x - b • (y - x) = x + (-b) • (y - x) by rw [neg_smul, ← sub_eq_add_neg], ev_add, ev_smul]
    unfold divK
    rw [Int.le_floor, le_div_iff₀ hd]
    push_cast
    constructor <;> intro h <;> linarith
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * E + 1)
    have : ((2 * E + 1 : ℕ) : ℤ) < (2 : ℤ) ^ divFuel E := by unfold divFuel; exact_mod_cast h
    push_cast at this
    linarith

/-! ### The macro-move and the thick test -/

/-- The macro-move of a positive pair `(x, y)`. -/
def macroNewC (O : RawO n) (A : Mat n) (E : ℕ) (x y : Vec n) : Costed (Vec n × Vec n) := do
  tick (2 * n * n)
  let α := bil A y x
  let s ← O.lin ((2 : ℤ) • x - y)
  if α = 2 ∧ s = SignType.pos then do
    let k ← divKC O E x y
    tick (4 * n)
    pure (x - k • (y - x), (y - x) - (x - k • (y - x)))
  else do
    tick (2 * n)
    let w ← normPosC O (y - α • x)
    pure (x, w)

/-- **The macro-move is exact** when the Euclidean quotient lies in `[0, 2E+1]`. -/
lemma val_macroNewC (B : Mat n) (E : ℕ) {x y : Vec n} (hd : 0 < ev φ (y - x))
    (hk : bil (cartan B) y x = 2 ∧ ev φ y < 2 * ev φ x → 0 ≤ divK φ x y ∧ divK φ x y ≤ 2 * E + 1) :
    (macroNewC O (cartan B) E x y).val = macroNew B φ x y := by
  have hs : (O.lin ((2 : ℤ) • x - y)).val = SignType.pos ↔ ev φ y < 2 * ev φ x := by
    rw [O.lin_spec, sign_eq_pos_iff', ev_sub', ev_smul]; push_cast; constructor <;> intro h <;> linarith
  unfold macroNewC macroNew
  simp only [Costed.val_bind]
  by_cases hc : bil (cartan B) y x = 2 ∧ ev φ y < 2 * ev φ x
  · have hc' : bil (cartan B) y x = 2 ∧ (O.lin ((2 : ℤ) • x - y)).val = SignType.pos :=
      ⟨hc.1, hs.2 hc.2⟩
    rw [if_pos hc', if_pos hc]
    simp only [Costed.val_bind, Costed.val_pure]
    obtain ⟨h0, hE⟩ := hk hc
    rw [val_divKC O E hd h0 hE]
  · have hc' : ¬ (bil (cartan B) y x = 2 ∧ (O.lin ((2 : ℤ) • x - y)).val = SignType.pos) :=
      fun h => hc ⟨h.1, hs.1 h.2⟩
    rw [if_neg hc', if_neg hc]
    simp only [Costed.val_bind, Costed.val_pure, val_normPosC]

/-- The thick test. -/
def thickC (O : RawO n) (A : Mat n) (E : ℕ) (x y : Vec n) : Costed Bool := do
  let p ← macroNewC O A E x y
  let s ← O.quad x y p.1 p.2
  pure (decide (s ≠ SignType.neg))

open Classical in
lemma val_thickC (B : Mat n) (E : ℕ) {x y : Vec n} (hd : 0 < ev φ (y - x))
    (hk : bil (cartan B) y x = 2 ∧ ev φ y < 2 * ev φ x → 0 ≤ divK φ x y ∧ divK φ x y ≤ 2 * E + 1) :
    (thickC O (cartan B) E x y).val = decide (IsThick B φ x y) := by
  unfold thickC IsThick
  simp only [Costed.val_bind, Costed.val_pure, O.quad_spec, val_macroNewC O B E hd hk, ne_eq,
    sign_eq_neg_iff', not_lt]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

end Accel

end QuiverMutation
