import QuiverMutation.AccelPoly
import QuiverMutation.Lin28.Causal
import QuiverMutation.Lin28.LocalHeights

/-!
# Lin28 §1: the bin-ordered witnessed descent strategy

Prover log 28, §1–§2. States are `Accel.St B φ` (bases of roots of `P = P_φ`); heights are `h = ev φ`. Fix
`h_min > 0` (in the application, `h_min = min φ(Π_φ)`). The **bin** of a position is
`B_k = ⌊log₂(h(γ_k)/h_min)⌋`.

* A position `k` is **bad** (`Bad`) if it pairs positively with a position of a strictly lower bin, and
  **within-bad** (`WBad`) if it pairs positively with another position of its own bin.
* Bins below `b` are **clean** (`Clean Γ b`) if no position of a bin `< b` is bad or within-bad; then the
  positions of the bins `< b` are pairwise obtuse (`clean_obtuse`).
* The strategy processes the lowest bin `b` that is not clean. If some root of bin `b` is bad, it folds the
  least such root `y` (`FoldRoot`) over `S = low y` (the bins `< b`), by the witnessed folding of log 28 §2;
  otherwise it performs the Euclidean macro-move on a positively paired pair of bin `b` (within-bin moves are
  delayed until every root of the bin is obtuse to the lower bins).

The configuration (`Cfg`) carries the PSD set `I` of the current phase and the root `cur` it belongs to.
One step (`LStep`) is one of:
* `blocked`: the fold of `y` is blocked at `σ ∈ S` (`p_σ h(σ) ≥ h(y)`); Euclidean macro-move on `(σ, y)`;
* `macroFire`: a firing of `y` at a positive node of the current PSD set `I` (the PSD macro of (F));
* `select`: otherwise, fire `y` at the least positive `σ ∈ S`; if `I ∪ {σ}` is PSD it becomes the new `I`,
  otherwise the phase ends with a **reset** (`I := ∅`); a bin change also clears `I` (a new epoch);
* `within`: no root of the lowest non-clean bin is bad; Euclidean macro-move on a within-bin positive pair.

Macro-steps (log 28's count) are the `select`, `blocked` and `within` steps: a `select` step together with the
following `macroFire` steps is one PSD macro (`Accel.MacroUG`), which (F) executes with at most `(|S|+1)³`
firings and affine macro-firings.

Per-step facts proved here: heights never increase (`step_ht_le`), the partner property of the causal-chain
lemma (`step_partner`), bins never increase (`step_bin_le`), and every Euclidean step lowers the bin sum
(`blocked_binsum_lt`, `within_binsum_lt`).
-/

namespace QuiverMutation.Lin28

open Matrix Kac Accel Finset

set_option linter.unusedSectionVars false

variable {n : ℕ}

section Defs

variable {B : Mat n} {φ : Fin n → ℝ}

/-- The pairing of two positions. -/
def pr (Γ : St B φ) (i j : Fin n) : ℤ := bil (cartan B) (Γ.1 i) (Γ.1 j)

variable (hmin : ℝ)

/-- `log₂ (t / h_min)`. -/
noncomputable def lg (t : ℝ) : ℝ := Real.logb 2 (t / hmin)

/-- The height bin `⌊log₂(h(γ_k)/h_min)⌋`. -/
noncomputable def bin (Γ : St B φ) (k : Fin n) : ℤ := ⌊lg hmin (ev φ (Γ.1 k))⌋

/-- `k` pairs positively with a position of a strictly lower bin. -/
def Bad (Γ : St B φ) (k : Fin n) : Prop := ∃ j, bin hmin Γ j < bin hmin Γ k ∧ 0 < pr Γ k j

/-- `k` pairs positively with another position of its own bin. -/
def WBad (Γ : St B φ) (k : Fin n) : Prop := ∃ j, j ≠ k ∧ bin hmin Γ j = bin hmin Γ k ∧ 0 < pr Γ k j

/-- The bins below `b` are processed: no position there is bad or within-bad. -/
def Clean (Γ : St B φ) (b : ℤ) : Prop := ∀ k, bin hmin Γ k < b → ¬ Bad hmin Γ k ∧ ¬ WBad hmin Γ k

/-- `y` is the root being folded: it is bad, the lower bins are clean, and it is the least bad root of its
bin. -/
def FoldRoot (Γ : St B φ) (y : Fin n) : Prop :=
  Bad hmin Γ y ∧ Clean hmin Γ (bin hmin Γ y) ∧ ∀ k, bin hmin Γ k = bin hmin Γ y → Bad hmin Γ k → y ≤ k

/-- The fold of `y` is blocked at `σ`. -/
def Blocked (Γ : St B φ) (y σ : Fin n) : Prop :=
  bin hmin Γ σ < bin hmin Γ y ∧ 0 < pr Γ y σ ∧ ev φ (Γ.1 y) ≤ (pr Γ y σ : ℝ) * ev φ (Γ.1 σ)

/-- The lower set `S` of `y`: the positions of strictly lower bins. -/
noncomputable def low (Γ : St B φ) (y : Fin n) : Finset (Fin n) :=
  univ.filter fun k => bin hmin Γ k < bin hmin Γ y

/-- The PSD test of the witnessed folding of `y`, on the Gram matrix of `S = low y`. -/
def PSDsel (Γ : St B φ) (y : Fin n) (P : Finset (Fin n)) : Prop :=
  UGStrategy.PSDon (gram Γ (low hmin Γ y)) (P.subtype (· ∈ low hmin Γ y))

end Defs

/-- The firing of `y` at `σ`. -/
def fireV {B : Mat n} {φ : Fin n → ℝ} (Γ : St B φ) (y σ : Fin n) : Fin n → Vec n :=
  Function.update Γ.1 y (Γ.1 y - pr Γ y σ • Γ.1 σ)

/-- The Euclidean macro-move on the pair `(i, j)` (`h(γ_i) < h(γ_j)`). -/
noncomputable def moveV {B : Mat n} {φ : Fin n → ℝ} (Γ : St B φ) (i j : Fin n) : Fin n → Vec n :=
  Function.update (Function.update Γ.1 i (macroNew B φ (Γ.1 i) (Γ.1 j)).1) j (macroNew B φ (Γ.1 i) (Γ.1 j)).2

/-- Configurations: the state, the root `cur` of the current phase and its PSD set `I`. -/
structure Cfg (B : Mat n) (φ : Fin n → ℝ) where
  st : St B φ
  cur : Option (Fin n)
  I : Finset (Fin n)

section Step

variable {B : Mat n} {φ : Fin n → ℝ} (hmin : ℝ)

open Classical in
/-- The control after a selection of `σ` for `y`: a bin change clears it; otherwise `I ∪ {σ}` is kept if PSD,
and a failed PSD test is a reset. -/
noncomputable def selNext (Γ Γ' : St B φ) (cur : Option (Fin n)) (I : Finset (Fin n)) (y σ : Fin n) :
    Option (Fin n) × Finset (Fin n) :=
  if bin hmin Γ' y ≠ bin hmin Γ y then (none, ∅)
  else if PSDsel hmin Γ y (insert σ (if cur = some y then I else ∅)) then
    (some y, insert σ (if cur = some y then I else ∅))
  else (some y, ∅)

open Classical in
/-- The control after a macro firing. -/
noncomputable def macNext (Γ Γ' : St B φ) (I : Finset (Fin n)) (y : Fin n) : Option (Fin n) × Finset (Fin n) :=
  if bin hmin Γ' y = bin hmin Γ y then (some y, I) else (none, ∅)

/-- **One step of the strategy** (log 28 §1–§2). -/
inductive LStep : Cfg B φ → Cfg B φ → Prop
  | blocked {c c' : Cfg B φ} {y σ : Fin n} :
      FoldRoot hmin c.st y → Blocked hmin c.st y σ → IsThick B φ (c.st.1 σ) (c.st.1 y) →
      c'.st.1 = moveV c.st σ y → c'.cur = none → c'.I = ∅ → LStep c c'
  | macroFire {c c' : Cfg B φ} {y σ : Fin n} :
      FoldRoot hmin c.st y → (∀ τ, ¬ Blocked hmin c.st y τ) → c.cur = some y → σ ∈ c.I →
      bin hmin c.st σ < bin hmin c.st y → 0 < pr c.st y σ →
      c'.st.1 = fireV c.st y σ → (c'.cur, c'.I) = macNext hmin c.st c'.st c.I y → LStep c c'
  | select {c c' : Cfg B φ} {y σ : Fin n} :
      FoldRoot hmin c.st y → (∀ τ, ¬ Blocked hmin c.st y τ) →
      ¬ (c.cur = some y ∧ ∃ τ ∈ c.I, bin hmin c.st τ < bin hmin c.st y ∧ 0 < pr c.st y τ) →
      bin hmin c.st σ < bin hmin c.st y → 0 < pr c.st y σ →
      (∀ τ, bin hmin c.st τ < bin hmin c.st y → 0 < pr c.st y τ → σ ≤ τ) →
      c'.st.1 = fireV c.st y σ → (c'.cur, c'.I) = selNext hmin c.st c'.st c.cur c.I y σ → LStep c c'
  | within {c c' : Cfg B φ} {i j : Fin n} :
      Clean hmin c.st (bin hmin c.st j) → (∀ k, bin hmin c.st k = bin hmin c.st j → ¬ Bad hmin c.st k) →
      i ≠ j → bin hmin c.st i = bin hmin c.st j → 0 < pr c.st i j → ev φ (c.st.1 i) < ev φ (c.st.1 j) →
      IsThick B φ (c.st.1 i) (c.st.1 j) → c'.st.1 = moveV c.st i j → c'.cur = none → c'.I = ∅ → LStep c c'

/-- A step is a macro-step of log 28 (a PSD-macro selection or a Euclidean macro-move). -/
inductive IsMacro : Cfg B φ → Cfg B φ → Prop
  | blocked {c c' : Cfg B φ} {y σ : Fin n} :
      FoldRoot hmin c.st y → Blocked hmin c.st y σ → IsThick B φ (c.st.1 σ) (c.st.1 y) →
      c'.st.1 = moveV c.st σ y → c'.cur = none → c'.I = ∅ → IsMacro c c'
  | select {c c' : Cfg B φ} {y σ : Fin n} :
      FoldRoot hmin c.st y → (∀ τ, ¬ Blocked hmin c.st y τ) →
      ¬ (c.cur = some y ∧ ∃ τ ∈ c.I, bin hmin c.st τ < bin hmin c.st y ∧ 0 < pr c.st y τ) →
      bin hmin c.st σ < bin hmin c.st y → 0 < pr c.st y σ →
      (∀ τ, bin hmin c.st τ < bin hmin c.st y → 0 < pr c.st y τ → σ ≤ τ) →
      c'.st.1 = fireV c.st y σ → (c'.cur, c'.I) = selNext hmin c.st c'.st c.cur c.I y σ → IsMacro c c'
  | within {c c' : Cfg B φ} {i j : Fin n} :
      Clean hmin c.st (bin hmin c.st j) → (∀ k, bin hmin c.st k = bin hmin c.st j → ¬ Bad hmin c.st k) →
      i ≠ j → bin hmin c.st i = bin hmin c.st j → 0 < pr c.st i j → ev φ (c.st.1 i) < ev φ (c.st.1 j) →
      IsThick B φ (c.st.1 i) (c.st.1 j) → c'.st.1 = moveV c.st i j → c'.cur = none → c'.I = ∅ → IsMacro c c'

end Step

/-! ### Bins -/

section Bins

variable {hmin : ℝ}

lemma lg_le_lg (hm : 0 < hmin) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : lg hmin a ≤ lg hmin b :=
  Real.logb_le_logb_of_le one_lt_two (div_pos ha hm) (div_le_div_of_nonneg_right hab hm.le)

lemma lg_mul (hm : 0 < hmin) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : lg hmin (c * a) = Real.logb 2 c + lg hmin a := by
  unfold lg
  rw [mul_div_assoc, Real.logb_mul hc.ne' (div_pos ha hm).ne']

lemma lg_half (hm : 0 < hmin) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b / 2) : lg hmin a ≤ lg hmin b - 1 := by
  have hb : 0 < b := by linarith
  have h1 : lg hmin a ≤ lg hmin (b / 2) := lg_le_lg hm ha hab
  have h2 : lg hmin b = Real.logb 2 2 + lg hmin (b / 2) := by
    rw [← lg_mul hm (by linarith) two_pos]; congr 1; ring
  rw [Real.logb_self_eq_one one_lt_two] at h2
  linarith

lemma lg_nonneg (hm : 0 < hmin) {a : ℝ} (ha : hmin ≤ a) : 0 ≤ lg hmin a :=
  Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hm]; linarith)

lemma floor_le_floor_of_le {a b : ℝ} (h : a ≤ b) : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_le_floor h

/-- A lower bin means a lower height. -/
lemma lt_of_floor_lt (hm : 0 < hmin) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ⌊lg hmin a⌋ < ⌊lg hmin b⌋) :
    a < b := by
  by_contra hc; push Not at hc
  have := Int.floor_le_floor (lg_le_lg hm hb hc)
  omega

/-- A bin at least as high means more than half the height. -/
lemma half_lt_of_floor_le (hm : 0 < hmin) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ⌊lg hmin a⌋ ≤ ⌊lg hmin b⌋) :
    a / 2 < b := by
  by_contra hc; push Not at hc
  have h1 := lg_half hm hb hc
  have h2 := Int.floor_le (lg hmin b)
  have h3 := Int.lt_floor_add_one (lg hmin a)
  have h4 : (⌊lg hmin a⌋ : ℝ) ≤ ⌊lg hmin b⌋ := by exact_mod_cast h
  linarith

/-- Halving the height lowers the bin. -/
lemma floor_lt_of_half (hm : 0 < hmin) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b / 2) :
    ⌊lg hmin a⌋ < ⌊lg hmin b⌋ := by
  have h1 := lg_half hm ha hab
  have h2 : ⌊lg hmin a⌋ ≤ ⌊lg hmin b - 1⌋ := Int.floor_le_floor h1
  rw [Int.floor_sub_one] at h2
  omega

/-- Dividing a product of two heights by more than four lowers the sum of their bins. -/
lemma floor_sum_lt (hm : 0 < hmin) {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hax : a ≤ x) (hby : b ≤ y)
    (h4 : 4 * a * b < x * y) : ⌊lg hmin a⌋ + ⌊lg hmin b⌋ < ⌊lg hmin x⌋ + ⌊lg hmin y⌋ := by
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  have hsum : lg hmin a + lg hmin b + 2 < lg hmin x + lg hmin y := by
    unfold lg
    rw [← Real.logb_mul (div_pos ha hm).ne' (div_pos hb hm).ne',
      ← Real.logb_mul (div_pos hx hm).ne' (div_pos hy hm).ne']
    have e4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
    have e : Real.logb 2 (4 * (a / hmin * (b / hmin))) = Real.logb 2 4 + Real.logb 2 (a / hmin * (b / hmin)) :=
      Real.logb_mul (by norm_num) (by positivity)
    have hlt : Real.logb 2 (4 * (a / hmin * (b / hmin))) < Real.logb 2 (x / hmin * (y / hmin)) := by
      apply Real.logb_lt_logb one_lt_two (by positivity)
      rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
      linarith
    linarith
  have e1 := Int.floor_le (lg hmin a)
  have e2 := Int.floor_le (lg hmin b)
  have e3 := Int.lt_floor_add_one (lg hmin x)
  have e4 := Int.lt_floor_add_one (lg hmin y)
  have : ((⌊lg hmin a⌋ + ⌊lg hmin b⌋ : ℤ) : ℝ) < ((⌊lg hmin x⌋ + ⌊lg hmin y⌋ : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

end Bins

/-! ### Per-step facts -/

section Facts

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-- The descent setting: `B` skew, `φ` generic with positive system `P = w₀Δ⁺`, and `0 < h_min ≤ h` on `P`. -/
structure Setting (B : Mat n) (φ : Fin n → ℝ) (w0 : Mat n) (hmin : ℝ) : Prop where
  skew : IsSkew B
  gen : Generic B φ
  w : IsW (cartan B) w0
  pos : PosSys B φ = WPos B w0
  hm : 0 < hmin
  hle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β

lemma ev_pos (Γ : St B φ) (k : Fin n) : 0 < ev φ (Γ.1 k) := (Γ.2.pos k).2

variable (hs : Setting B φ w0 hmin)
include hs

lemma hmin_le (Γ : St B φ) (k : Fin n) : hmin ≤ ev φ (Γ.1 k) := hs.hle _ (Γ.2.pos k)

lemma pr_comm (Γ : St B φ) (i j : Fin n) : pr Γ i j = pr Γ j i :=
  bil_comm (isCartanLike_cartan hs.skew) _ _

lemma bin_lt_ht (Γ : St B φ) {j k : Fin n} (h : bin hmin Γ j < bin hmin Γ k) :
    ev φ (Γ.1 j) < ev φ (Γ.1 k) :=
  lt_of_floor_lt hs.hm (ev_pos Γ j) (ev_pos Γ k) h

lemma bin_ge_half (Γ : St B φ) {j k : Fin n} (h : bin hmin Γ j ≤ bin hmin Γ k) :
    ev φ (Γ.1 j) / 2 < ev φ (Γ.1 k) :=
  half_lt_of_floor_le hs.hm (ev_pos Γ j) (ev_pos Γ k) h

lemma bin_nonneg (Γ : St B φ) (k : Fin n) : 0 ≤ bin hmin Γ k :=
  Int.floor_nonneg.2 (lg_nonneg hs.hm (hmin_le hs Γ k))

omit hs in
/-- A firing step of `y` at `σ`. -/
def FireStep (c c' : Cfg B φ) (y σ : Fin n) : Prop :=
  σ ≠ y ∧ 0 < pr c.st y σ ∧ (pr c.st y σ : ℝ) * ev φ (c.st.1 σ) < ev φ (c.st.1 y) ∧ c'.st.1 = fireV c.st y σ

omit hs in
/-- A Euclidean step on the pair `(i, j)`. -/
def MoveStep (c c' : Cfg B φ) (i j : Fin n) : Prop :=
  PosPair B φ c.st.1 i j ∧ IsThick B φ (c.st.1 i) (c.st.1 j) ∧ c'.st.1 = moveV c.st i j

lemma blocked_move {c c' : Cfg B φ} {y σ : Fin n} (hb : Blocked hmin c.st y σ)
    (hth : IsThick B φ (c.st.1 σ) (c.st.1 y)) (hst : c'.st.1 = moveV c.st σ y) : MoveStep c c' σ y := by
  obtain ⟨hbin, hp, -⟩ := hb
  refine ⟨⟨fun h => by rw [h] at hbin; exact lt_irrefl _ hbin, ?_, bin_lt_ht hs c.st hbin⟩, hth, hst⟩
  have := pr_comm hs c.st y σ
  unfold pr at this hp; omega

lemma fire_of_noblock {c c' : Cfg B φ} {y σ : Fin n} (hnb : ∀ τ, ¬ Blocked hmin c.st y τ)
    (hbin : bin hmin c.st σ < bin hmin c.st y) (hp : 0 < pr c.st y σ) (hst : c'.st.1 = fireV c.st y σ) :
    FireStep c c' y σ := by
  refine ⟨fun h => by rw [h] at hbin; exact lt_irrefl _ hbin, hp, ?_, hst⟩
  by_contra hc; push Not at hc
  exact hnb σ ⟨hbin, hp, hc⟩

/-- Every step is a firing of a fold root at a lower position, or a Euclidean step. -/
lemma step_shape {c c' : Cfg B φ} (h : LStep hmin c c') :
    (∃ y σ, FoldRoot hmin c.st y ∧ bin hmin c.st σ < bin hmin c.st y ∧ FireStep c c' y σ) ∨
      ∃ i j, MoveStep c c' i j := by
  rcases h with ⟨hfr, hb, hth, hst, -, -⟩ | ⟨hfr, hnb, -, -, hbin, hp, hst, -⟩ |
    ⟨hfr, hnb, -, hbin, hp, -, hst, -⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -, -⟩
  · exact Or.inr ⟨_, _, blocked_move hs hb hth hst⟩
  · exact Or.inl ⟨_, _, hfr, hbin, fire_of_noblock hs hnb hbin hp hst⟩
  · exact Or.inl ⟨_, _, hfr, hbin, fire_of_noblock hs hnb hbin hp hst⟩
  · exact Or.inr ⟨_, _, ⟨hij, hp, hlt⟩, hth, hst⟩

omit hs in
lemma fireV_self (Γ : St B φ) (y σ : Fin n) : fireV Γ y σ y = Γ.1 y - pr Γ y σ • Γ.1 σ := by
  simp [fireV]

omit hs in
lemma fireV_of_ne (Γ : St B φ) {y σ k : Fin n} (hk : k ≠ y) : fireV Γ y σ k = Γ.1 k := by
  simp [fireV, Function.update_of_ne hk]

omit hs in
lemma ev_fire_self (Γ : St B φ) (y σ : Fin n) :
    ev φ (fireV Γ y σ y) = ev φ (Γ.1 y) - pr Γ y σ * ev φ (Γ.1 σ) := by
  rw [fireV_self]; simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]

omit hs in
lemma moveV_of_ne (Γ : St B φ) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) : moveV Γ i j k = Γ.1 k := by
  simp [moveV, Function.update_of_ne hki, Function.update_of_ne hkj]

omit hs in
lemma moveV_snd (Γ : St B φ) (i j : Fin n) : moveV Γ i j j = (macroNew B φ (Γ.1 i) (Γ.1 j)).2 := by
  simp [moveV]

omit hs in
lemma moveV_fst (Γ : St B φ) {i j : Fin n} (hij : i ≠ j) :
    moveV Γ i j i = (macroNew B φ (Γ.1 i) (Γ.1 j)).1 := by
  simp [moveV, Function.update_of_ne hij]

omit hs in
lemma fire_ht_le {c c' : Cfg B φ} {y σ : Fin n} (hf : FireStep c c' y σ) (k : Fin n) :
    ev φ (c'.st.1 k) ≤ ev φ (c.st.1 k) := by
  obtain ⟨-, hp, -, hst⟩ := hf
  rw [hst]
  by_cases hk : k = y
  · subst hk
    rw [ev_fire_self]
    have : (0 : ℝ) < pr c.st k σ := by exact_mod_cast hp
    nlinarith [ev_pos c.st σ]
  · rw [fireV_of_ne _ hk]

omit hs in
lemma fire_ht_lt {c c' : Cfg B φ} {y σ : Fin n} (hf : FireStep c c' y σ) :
    ev φ (c'.st.1 y) < ev φ (c.st.1 y) := by
  obtain ⟨-, hp, -, hst⟩ := hf
  rw [hst, ev_fire_self]
  have : (0 : ℝ) < pr c.st y σ := by exact_mod_cast hp
  nlinarith [ev_pos c.st σ]

lemma move_macro_le {c c' : Cfg B φ} {i j : Fin n} (hmv : MoveStep c c' i j) :
    ev φ (macroNew B φ (c.st.1 i) (c.st.1 j)).1 ≤ ev φ (c.st.1 i) ∧
      ev φ (macroNew B φ (c.st.1 i) (c.st.1 j)).2 ≤ ev φ (c.st.1 j) := by
  obtain ⟨⟨hij, hp, hlt⟩, -, -⟩ := hmv
  refine macro_le hs.skew hs.gen hs.w hs.pos (c.st.2.pos i) (c.st.2.pos j) (ne_of_unimod c.st.2.unimod hij)
    ?_ hlt
  rw [bil_comm (isCartanLike_cartan hs.skew)]; exact hp

lemma move_ht_le {c c' : Cfg B φ} {i j : Fin n} (hmv : MoveStep c c' i j) (k : Fin n) :
    ev φ (c'.st.1 k) ≤ ev φ (c.st.1 k) := by
  have hle := move_macro_le hs hmv
  obtain ⟨⟨hij, -, -⟩, -, hst⟩ := hmv
  rw [hst]
  by_cases hkj : k = j
  · subst hkj; rw [moveV_snd]; exact hle.2
  · by_cases hki : k = i
    · subst hki; rw [moveV_fst _ hij]; exact hle.1
    · rw [moveV_of_ne _ hki hkj]

/-- **Heights never increase.** -/
lemma step_ht_le {c c' : Cfg B φ} (h : LStep hmin c c') (k : Fin n) : ev φ (c'.st.1 k) ≤ ev φ (c.st.1 k) := by
  rcases step_shape hs h with ⟨y, σ, -, -, hf⟩ | ⟨i, j, hmv⟩
  · exact fire_ht_le hf k
  · exact move_ht_le hs hmv k

/-- **Bins never increase.** -/
lemma step_bin_le {c c' : Cfg B φ} (h : LStep hmin c c') (k : Fin n) : bin hmin c'.st k ≤ bin hmin c.st k :=
  Int.floor_le_floor (lg_le_lg hs.hm (ev_pos _ k) (step_ht_le hs h k))

/-- **The partner property** (log 28 §6): a changed position has a positively paired partner of at most twice
its height. -/
lemma step_partner {c c' : Cfg B φ} (h : LStep hmin c c') (k : Fin n) (hk : c'.st.1 k ≠ c.st.1 k) :
    ∃ j, j ≠ k ∧ 0 < bil (cartan B) (c.st.1 k) (c.st.1 j) ∧ ev φ (c.st.1 j) ≤ 2 * ev φ (c.st.1 k) := by
  have hS := isCartanLike_cartan hs.skew
  rcases step_shape hs h with ⟨y, σ, -, -, hf⟩ | ⟨i, j, hmv⟩
  · obtain ⟨hσy, hp, hall, hst⟩ := hf
    have hky : k = y := by
      by_contra hne; rw [hst, fireV_of_ne _ hne] at hk; exact hk rfl
    subst hky
    refine ⟨σ, hσy, hp, ?_⟩
    have h1 : (1 : ℝ) ≤ pr c.st k σ := by exact_mod_cast hp
    nlinarith [ev_pos c.st σ, ev_pos c.st k]
  · obtain ⟨⟨hij, hp, hlt⟩, hth, hst⟩ := hmv
    by_cases hkj : k = j
    · subst hkj
      refine ⟨i, hij, ?_, by linarith [ev_pos c.st i]⟩
      rw [bil_comm hS]; exact hp
    · by_cases hki : k = i
      · subst hki
        refine ⟨j, Ne.symm hkj, hp, ?_⟩
        rw [hst, moveV_fst _ hij] at hk
        unfold macroNew at hk
        split_ifs at hk with hd
        · linarith [hd.2]
        · exact absurd rfl hk
      · rw [hst, moveV_of_ne _ hki hkj] at hk; exact absurd rfl hk

/-! ### The bin sum -/

omit hs in
/-- The bin sum `Σ_k B_k`. -/
noncomputable def binsum (hmin : ℝ) (Γ : St B φ) : ℤ := ∑ k, bin hmin Γ k

lemma binsum_nonneg (Γ : St B φ) : 0 ≤ binsum hmin Γ :=
  Finset.sum_nonneg fun k _ => bin_nonneg hs Γ k

lemma step_binsum_le {c c' : Cfg B φ} (h : LStep hmin c c') : binsum hmin c'.st ≤ binsum hmin c.st :=
  Finset.sum_le_sum fun k _ => step_bin_le hs h k

omit hs in
lemma sum_lt_of_pair {f g : Fin n → ℤ} (hle : ∀ k, f k ≤ g k) {i j : Fin n} (hij : i ≠ j)
    (h : f i + f j < g i + g j) : ∑ k, f k < ∑ k, g k := by
  have e : ∀ u : Fin n → ℤ, ∑ k, u k = u i + u j + ∑ k ∈ (univ.erase i).erase j, u k := by
    intro u
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
    ring
  rw [e f, e g]
  have := Finset.sum_le_sum fun k (_ : k ∈ (univ.erase i).erase j) => hle k
  linarith

/-- **A Euclidean step lowers the bin sum.** -/
lemma move_binsum_lt {c c' : Cfg B φ} {i j : Fin n} (hmv : MoveStep c c' i j) :
    binsum hmin c'.st < binsum hmin c.st := by
  have hle := move_macro_le hs hmv
  have hmono : ∀ k, bin hmin c'.st k ≤ bin hmin c.st k := fun k =>
    Int.floor_le_floor (lg_le_lg hs.hm (ev_pos _ k) (move_ht_le hs hmv k))
  obtain ⟨⟨hij, hp, hlt⟩, hth, hst⟩ := hmv
  have hi' : c'.st.1 i = (macroNew B φ (c.st.1 i) (c.st.1 j)).1 := by rw [hst, moveV_fst _ hij]
  have hj' : c'.st.1 j = (macroNew B φ (c.st.1 i) (c.st.1 j)).2 := by rw [hst, moveV_snd]
  have hpi := ev_pos c'.st i
  have hpj := ev_pos c'.st j
  rw [hi'] at hpi
  rw [hj'] at hpj
  by_cases hd : bil (cartan B) (c.st.1 j) (c.st.1 i) = 2 ∧ ev φ (c.st.1 j) < 2 * ev φ (c.st.1 i)
  · -- the dihedral compression
    apply sum_lt_of_pair hmono hij
    have e := ev_macro_div (φ := φ) (x := c.st.1 i) (y := c.st.1 j)
    have hm : macroNew B φ (c.st.1 i) (c.st.1 j) =
        (c.st.1 i - divK φ (c.st.1 i) (c.st.1 j) • (c.st.1 j - c.st.1 i),
          (c.st.1 j - c.st.1 i) - (c.st.1 i - divK φ (c.st.1 i) (c.st.1 j) • (c.st.1 j - c.st.1 i))) := by
      unfold macroNew; rw [if_pos hd]
    have hc := compression_height (ev_pos c.st i) hlt hd.2
    simp only at hc
    obtain ⟨-, -, h4, -, -⟩ := hc
    unfold bin
    rw [hi', hj']
    apply floor_sum_lt hs.hm hpi hpj hle.1 hle.2
    rw [hm, e.1, e.2]
    unfold divK
    rw [ev_sub']
    linarith
  · -- a single moved root, at least halved
    have hm : (macroNew B φ (c.st.1 i) (c.st.1 j)).1 = c.st.1 i := by
      unfold macroNew; rw [if_neg hd]
    have hthick : ev φ (macroNew B φ (c.st.1 i) (c.st.1 j)).2 ≤ ev φ (c.st.1 j) / 2 := by
      have := hth; unfold IsThick at this; rw [hm] at this
      have hx := ev_pos c.st i
      by_contra hc; push Not at hc
      nlinarith
    apply Finset.sum_lt_sum (fun k _ => hmono k) ⟨j, mem_univ _, ?_⟩
    unfold bin
    rw [hj']
    exact floor_lt_of_half hs.hm hpj hthick

/-- **Clean bins are pairwise obtuse.** -/
lemma clean_obtuse (Γ : St B φ) {b : ℤ} (hc : Clean hmin Γ b) {j k : Fin n} (hj : bin hmin Γ j < b)
    (hk : bin hmin Γ k < b) (hjk : j ≠ k) : pr Γ j k ≤ 0 := by
  rcases lt_trichotomy (bin hmin Γ j) (bin hmin Γ k) with hlt | heq | hgt
  · by_contra hpos; push Not at hpos
    rw [pr_comm hs] at hpos
    exact (hc k hk).1 ⟨j, hlt, hpos⟩
  · by_contra hpos; push Not at hpos
    exact (hc j hj).2 ⟨k, Ne.symm hjk, heq.symm, hpos⟩
  · by_contra hpos; push Not at hpos
    exact (hc j hj).1 ⟨k, hgt, hpos⟩

end Facts

end QuiverMutation.Lin28
