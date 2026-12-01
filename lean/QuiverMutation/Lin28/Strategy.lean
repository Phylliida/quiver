import QuiverMutation.AccelPoly
import QuiverMutation.Lin28.Causal
import QuiverMutation.Lin28.LocalHeights
import QuiverMutation.Lin28.LocalPE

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
  UGStrategy.PSDon (Accel.gram Γ (low hmin Γ y)) (P.subtype (· ∈ low hmin Γ y))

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

/-- The descent setting: `B` skew, a target chamber `w₀` with positive system `P_φ = w₀Δ⁺`, and
`0 < h_min ≤ h` on `P_φ`. (Genericity of `φ` follows, `Setting.gen`.) -/
structure Setting (B : Mat n) (φ : Fin n → ℝ) (w0 : Mat n) (hmin : ℝ) : Prop where
  skew : IsSkew B
  w : IsW (cartan B) w0
  pos : PosSys B φ = WPos B w0
  hm : 0 < hmin
  hle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β

/-- A functional with a target chamber is generic. -/
lemma Setting.gen (hs : Setting B φ w0 hmin) : Generic B φ := generic_of_chamber hs.skew hs.w hs.pos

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

/-! ### Progress, termination, and the end state -/

section Term

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ} (hs : Setting B φ w0 hmin)
include hs

/-- Some position strictly drops at every step. -/
lemma step_ht_lt {c c' : Cfg B φ} (h : LStep hmin c c') : ∃ k, ev φ (c'.st.1 k) < ev φ (c.st.1 k) := by
  rcases step_shape hs h with ⟨y, σ, -, -, hf⟩ | ⟨i, j, hmv⟩
  · exact ⟨y, fire_ht_lt hf⟩
  · by_contra hc; push Not at hc
    have heq : ∀ k, bin hmin c'.st k = bin hmin c.st k := fun k => by
      have := le_antisymm (move_ht_le hs hmv k) (hc k)
      unfold bin; rw [this]
    have := move_binsum_lt hs hmv
    unfold binsum at this
    simp only [heq] at this
    exact lt_irrefl _ this

open Classical in
/-- **Progress**: if two positions pair positively, the strategy can make a step. -/
theorem progress (c : Cfg B φ) (hpos : ∃ i j, i ≠ j ∧ 0 < pr c.st i j) : ∃ c', LStep hmin c c' := by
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
        exact Or.inl ⟨i, h, by rw [pr_comm hs]; exact hp⟩⟩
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
      have hlt : ev φ (Γ.1 σ) < ev φ (Γ.1 y) := bin_lt_ht hs Γ hσb
      have hpp : PosPair B φ Γ.1 σ y := ⟨hσy, by rw [← pr, pr_comm hs]; exact hσp, hlt⟩
      have hth : IsThick B φ (Γ.1 σ) (Γ.1 y) := by
        by_contra hnt
        have := f3 hs.skew hs.gen hs.w hs.pos (Γ.2.pos σ) (Γ.2.pos y) (ne_of_unimod Γ.2.unimod hσy) hσp hlt hnt
        unfold pr at hσh
        linarith [ev_pos Γ y]
      exact ⟨⟨⟨moveV Γ σ y, macro_valid hs.skew hs.gen Γ.2 hpp hth⟩, none, ∅⟩,
        LStep.blocked hfr ⟨hσb, hσp, hσh⟩ hth rfl rfl rfl⟩
    · push Not at hbl
      by_cases hmac : c.cur = some y ∧ ∃ τ ∈ c.I, bin hmin Γ τ < bin hmin Γ y ∧ 0 < pr Γ y τ
      · obtain ⟨hcur, τ, hτI, hτb, hτp⟩ := hmac
        have hτy : τ ≠ y := fun h => by rw [h] at hτb; exact lt_irrefl _ hτb
        have hall : (pr Γ y τ : ℝ) * ev φ (Γ.1 τ) < ev φ (Γ.1 y) := by
          by_contra hcon; push Not at hcon; exact hbl τ ⟨hτb, hτp, hcon⟩
        let Γ' : St B φ := ⟨fireV Γ y τ, fire_valid hs.skew hs.gen Γ.2 hτy hτp hall⟩
        exact ⟨⟨Γ', (macNext hmin Γ Γ' c.I y).1, (macNext hmin Γ Γ' c.I y).2⟩,
          LStep.macroFire hfr hbl hcur hτI hτb hτp rfl rfl⟩
      · set R := univ.filter fun τ => bin hmin Γ τ < bin hmin Γ y ∧ 0 < pr Γ y τ with hRdef
        have hR : R.Nonempty := by
          obtain ⟨j, hj1, hj2⟩ := hy.2
          exact ⟨j, by simp only [hRdef, mem_filter, mem_univ, true_and]; exact ⟨hj1, hj2⟩⟩
        set σ := R.min' hR with hσdef
        have hσ : bin hmin Γ σ < bin hmin Γ y ∧ 0 < pr Γ y σ := by
          have := min'_mem R hR; rw [← hσdef] at this
          simpa only [hRdef, mem_filter, mem_univ, true_and] using this
        have hσmin : ∀ τ, bin hmin Γ τ < bin hmin Γ y → 0 < pr Γ y τ → σ ≤ τ := fun τ h1 h2 =>
          min'_le R τ (by simp only [hRdef, mem_filter, mem_univ, true_and]; exact ⟨h1, h2⟩)
        have hσy : σ ≠ y := fun h => by rw [h] at hσ; exact lt_irrefl _ hσ.1
        have hall : (pr Γ y σ : ℝ) * ev φ (Γ.1 σ) < ev φ (Γ.1 y) := by
          by_contra hcon; push Not at hcon; exact hbl σ ⟨hσ.1, hσ.2, hcon⟩
        let Γ' : St B φ := ⟨fireV Γ y σ, fire_valid hs.skew hs.gen Γ.2 hσy hσ.2 hall⟩
        exact ⟨⟨Γ', (selNext hmin Γ Γ' c.cur c.I y σ).1, (selNext hmin Γ Γ' c.cur c.I y σ).2⟩,
          LStep.select hfr hbl hmac hσ.1 hσ.2 hσmin rfl rfl⟩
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
    -- thickness of a within-bin pair
    have hthick : ∀ i j', bin hmin Γ i = bin hmin Γ j' → i ≠ j' → 0 < pr Γ i j' →
        ev φ (Γ.1 i) < ev φ (Γ.1 j') → IsThick B φ (Γ.1 i) (Γ.1 j') := by
      intro i j' hb hij' hp' hlt'
      by_contra hnt
      have hp'' : 0 < bil (cartan B) (Γ.1 j') (Γ.1 i) := by rw [bil_comm hS]; exact hp'
      have := f3 hs.skew hs.gen hs.w hs.pos (Γ.2.pos i) (Γ.2.pos j') (ne_of_unimod Γ.2.unimod hij') hp''
        hlt' hnt
      have hhalf := bin_ge_half hs Γ (show bin hmin Γ j' ≤ bin hmin Γ i from hb.symm.le)
      have h1 : (1 : ℝ) ≤ bil (cartan B) (Γ.1 j') (Γ.1 i) := by exact_mod_cast hp''
      nlinarith [ev_pos Γ i]
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hpp : PosPair B φ Γ.1 k0 j := ⟨Ne.symm hjk, hp, hlt⟩
      have hth := hthick k0 j hbj.symm (Ne.symm hjk) hp hlt
      exact ⟨⟨⟨moveV Γ k0 j, macro_valid hs.skew hs.gen Γ.2 hpp hth⟩, none, ∅⟩,
        LStep.within hcl hnoBad (Ne.symm hjk) hbj.symm hp hlt hth rfl rfl rfl⟩
    · have hp2 : 0 < pr Γ j k0 := by rw [pr_comm hs]; exact hp
      have hpp : PosPair B φ Γ.1 j k0 := ⟨hjk, hp2, hgt⟩
      have hth := hthick j k0 hbj hjk hp2 hgt
      have hcl' : Clean hmin Γ (bin hmin Γ k0) := by rw [hk0b]; exact hclean
      have hnoBad' : ∀ k, bin hmin Γ k = bin hmin Γ k0 → ¬ Bad hmin Γ k := fun k hk => hbad k (hk.trans hk0b)
      exact ⟨⟨⟨moveV Γ j k0, macro_valid hs.skew hs.gen Γ.2 hpp hth⟩, none, ∅⟩,
        LStep.within hcl' hnoBad' hjk hbj hp2 hgt hth rfl rfl rfl⟩

/-- **A halted configuration is at `Π_φ`.** -/
theorem halt_pi (c : Cfg B φ) (hstop : ∀ c', ¬ LStep hmin c c') :
    ∃ π : Equiv.Perm (Fin n), ∀ i, c.st.1 i = w0 *ᵥ simple (π i) := by
  have hobt : ∀ i j, i ≠ j → bil (cartan B) (c.st.1 i) (c.st.1 j) ≤ 0 := by
    intro i j hij
    by_contra hc; push Not at hc
    obtain ⟨c', hc'⟩ := progress hs c ⟨i, j, hij, hc⟩
    exact hstop c' hc'
  exact dyer_simple_system hs.skew hs.w c.st.1 (fun i => (c.st.2.pos i).1) (fun i => hs.pos ▸ c.st.2.pos i)
    hobt c.st.2.gen c.st.2.unimod

omit hs in
/-- A run of `T` steps. -/
def Run (hmin : ℝ) (g : ℕ → Cfg B φ) (T : ℕ) : Prop := ∀ t < T, LStep hmin (g t) (g (t + 1))

/-- **Termination**: from every configuration there is a run to a halted configuration. -/
theorem exists_halt (H0 : ℝ) :
    ∀ (m : ℕ) (c : Cfg B φ), (∀ k, ev φ (c.st.1 k) ≤ H0) →
      meas H0 (finite_low hs.w hs.pos H0) c.st = m →
      ∃ (T : ℕ) (g : ℕ → Cfg B φ), g 0 = c ∧ Run hmin g T ∧ ∀ c', ¬ LStep hmin (g T) c' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c hH hm
  by_cases hex : ∃ c', LStep hmin c c'
  · obtain ⟨c', hc'⟩ := hex
    have hH' : ∀ k, ev φ (c'.st.1 k) ≤ H0 := fun k => (step_ht_le hs hc' k).trans (hH k)
    obtain ⟨k, hk⟩ := step_ht_lt hs hc'
    have hlt := meas_lt H0 (finite_low hs.w hs.pos H0) (step_ht_le hs hc') hH hk
    obtain ⟨T, g, hg0, hrun, hstop⟩ := ih _ (hm ▸ hlt) c' hH' rfl
    refine ⟨T + 1, fun t => Nat.casesOn t c g, rfl, fun t ht => ?_, hstop⟩
    cases t with
    | zero => simpa [hg0] using hc'
    | succ t => exact hrun t (by omega)
  · push Not at hex
    exact ⟨0, fun _ => c, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), hex⟩

end Term

/-! ### Runs: monotonicity, calm steps, frozen lower bins -/

section Runs

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-- A step is *calm* if no bin changes (it lies inside an epoch). -/
def Calm (hmin : ℝ) (g : ℕ → Cfg B φ) (t : ℕ) : Prop := ∀ k, bin hmin (g (t + 1)).st k = bin hmin (g t).st k

/-- **Separated sets are small**: if any two elements of `A` are separated by an element of `C`, then
`|A| ≤ |C ∩ [0, max A)| + 1`. -/
lemma sep_card (A C : Finset ℕ) (hsep : ∀ a ∈ A, ∀ a' ∈ A, a < a' → ∃ c ∈ C, a ≤ c ∧ c < a')
    (hA : A.Nonempty) : A.card ≤ (C.filter (· < A.max' hA)).card + 1 := by
  induction A using Finset.strongInduction with
  | H A ih =>
  set m := A.max' hA with hm
  by_cases h1 : (A.erase m).Nonempty
  · have hsub : A.erase m ⊂ A := erase_ssubset (max'_mem A hA)
    set a2 := (A.erase m).max' h1 with ha2
    have ha2A : a2 ∈ A := mem_of_mem_erase (max'_mem _ h1)
    have ha2m : a2 < m := by
      have hne : a2 ≠ m := ne_of_mem_erase (max'_mem _ h1)
      exact lt_of_le_of_ne (le_max' A a2 ha2A) hne
    have hih := ih (A.erase m) hsub (fun a ha a' ha' h => hsep a (mem_of_mem_erase ha) a'
      (mem_of_mem_erase ha') h) h1
    rw [← ha2] at hih
    obtain ⟨c, hcC, hc1, hc2⟩ := hsep a2 ha2A m (max'_mem A hA) ha2m
    have hcard : (C.filter (· < a2)).card + 1 ≤ (C.filter (· < m)).card := by
      have hss : insert c (C.filter (· < a2)) ⊆ C.filter (· < m) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_filter.2 ⟨hcC, hc2⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans ha2m⟩
      have hnot : c ∉ C.filter (· < a2) := fun h => by have := (mem_filter.1 h).2; omega
      have := card_le_card hss
      rw [card_insert_of_notMem hnot] at this
      exact this
    have hA' : A.card = (A.erase m).card + 1 := (card_erase_add_one (max'_mem A hA)).symm
    rw [hA']
    show (A.erase m).card + 1 ≤ (C.filter (· < m)).card + 1
    omega
  · have : A.card = 1 := by
      rw [not_nonempty_iff_eq_empty] at h1
      have := card_erase_add_one (max'_mem A hA)
      rw [h1, card_empty] at this; omega
    omega

variable (hs : Setting B φ w0 hmin)
include hs

lemma run_ht_anti {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {t t' : ℕ} (htt : t ≤ t') (hT : t' ≤ T)
    (k : Fin n) : ev φ ((g t').st.1 k) ≤ ev φ ((g t).st.1 k) := by
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs' ih => exact (step_ht_le hs (hrun s (by omega)) k).trans (ih (by omega))

lemma run_bin_anti {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {t t' : ℕ} (htt : t ≤ t') (hT : t' ≤ T)
    (k : Fin n) : bin hmin (g t').st k ≤ bin hmin (g t).st k :=
  Int.floor_le_floor (lg_le_lg hs.hm (ev_pos _ k) (run_ht_anti hs hrun htt hT k))

lemma move_not_calm {g : ℕ → Cfg B φ} {t : ℕ} {i j : Fin n} (hmv : MoveStep (g t) (g (t + 1)) i j) :
    ¬ Calm hmin g t := by
  intro hc
  have hc' : ∀ k, bin hmin (g (t + 1)).st k = bin hmin (g t).st k := hc
  have := move_binsum_lt hs hmv
  unfold binsum at this
  simp only [hc'] at this
  exact lt_irrefl _ this

lemma noncalm_binsum {g : ℕ → Cfg B φ} {t : ℕ} (h : LStep hmin (g t) (g (t + 1))) (hnc : ¬ Calm hmin g t) :
    binsum hmin (g (t + 1)).st < binsum hmin (g t).st := by
  unfold Calm at hnc; push Not at hnc
  obtain ⟨k, hk⟩ := hnc
  exact Finset.sum_lt_sum (fun j _ => step_bin_le hs h j) ⟨k, mem_univ _, lt_of_le_of_ne (step_bin_le hs h k) hk⟩

open Classical in
/-- **At most `binsum(0)` steps change a bin.** -/
theorem noncalm_card {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) :
    (((range T).filter fun t => ¬ Calm hmin g t).card : ℤ) ≤ binsum hmin (g 0).st - binsum hmin (g T).st := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih (fun t ht => hrun t (by omega))
    rw [range_add_one, filter_insert]
    have hle := step_binsum_le hs (hrun T (by omega))
    split_ifs with hc
    · linarith
    · have hlt := noncalm_binsum hs (hrun T (by omega)) hc
      have hnot : T ∉ (range T).filter fun t => ¬ Calm hmin g t := by simp
      rw [card_insert_of_notMem hnot]; push_cast; linarith

/-- **Frozen lower bins.** Inside an epoch (calm steps), once the bins below `b` are clean they stay clean,
and their roots never change. -/
theorem frozen {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (hT : t₂ ≤ T)
    {b : ℤ} (hcl : Clean hmin (g t₁).st b) (hcalm : ∀ t, t₁ ≤ t → t < t₂ → Calm hmin g t) :
    ∀ t, t₁ ≤ t → t ≤ t₂ → (∀ k, bin hmin (g t).st k = bin hmin (g t₁).st k) ∧
      (∀ k, bin hmin (g t₁).st k < b → (g t).st.1 k = (g t₁).st.1 k) ∧ Clean hmin (g t).st b := by
  intro t ht1 ht2
  induction t, ht1 using Nat.le_induction with
  | base => exact ⟨fun _ => rfl, fun _ _ => rfl, hcl⟩
  | succ t ht ih =>
    obtain ⟨hbin, hfix, hcl'⟩ := ih (by omega)
    have hc := hcalm t ht (by omega)
    have hstep := hrun t (by omega)
    rcases step_shape hs hstep with ⟨y, σ, hfr, -, hf⟩ | ⟨i, j, hmv⟩
    · have hyb : b ≤ bin hmin (g t).st y := by
        by_contra hlt; push Not at hlt; exact (hcl' y hlt).1 hfr.1
      have hunch : ∀ k, bin hmin (g t).st k < b → (g (t + 1)).st.1 k = (g t).st.1 k := by
        intro k hk
        have hky : k ≠ y := fun h => by rw [h] at hk; omega
        rw [hf.2.2.2, fireV_of_ne _ hky]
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
    · exact absurd hc (move_not_calm hs hmv)

/-- The initial bin sum is at most `n·X`, `X = log₂(H₀/h_min)`. -/
lemma binsum_le (Γ : St B φ) {H0 : ℝ} (hH : ∀ k, ev φ (Γ.1 k) ≤ H0) :
    (binsum hmin Γ : ℝ) ≤ n * Real.logb 2 (H0 / hmin) := by
  unfold binsum
  push_cast
  calc ∑ k, (bin hmin Γ k : ℝ) ≤ ∑ _k : Fin n, Real.logb 2 (H0 / hmin) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact (Int.floor_le _).trans (lg_le_lg hs.hm (ev_pos Γ k) (hH k))
    _ = n * Real.logb 2 (H0 / hmin) := by simp

end Runs

/-! ### Connected patterns (log 28 §2: "we may require `K` to be connected") -/

section Conn

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The nodes of `K` within `m` steps of `i0` (steps along entries `≤ -1`). -/
def reachSet (G : Matrix κ κ ℤ) (K : Finset κ) (i0 : κ) : ℕ → Finset κ
  | 0 => {i0}
  | m + 1 => reachSet G K i0 m ∪ K.filter fun i => ∃ j ∈ reachSet G K i0 m, G j i ≤ -1

lemma reach_succ_sub (G : Matrix κ κ ℤ) (K : Finset κ) (i0 : κ) (m : ℕ) :
    reachSet G K i0 m ⊆ reachSet G K i0 (m + 1) := subset_union_left

lemma reach_succ_eq (G : Matrix κ κ ℤ) (K : Finset κ) (i0 : κ) (m : ℕ) :
    reachSet G K i0 (m + 1) = reachSet G K i0 m ∪ K.filter fun i => ∃ j ∈ reachSet G K i0 m, G j i ≤ -1 := rfl

lemma reach_stable (G : Matrix κ κ ℤ) (K : Finset κ) (i0 : κ) {m : ℕ}
    (h : reachSet G K i0 (m + 1) = reachSet G K i0 m) : ∀ m', m ≤ m' → reachSet G K i0 m' = reachSet G K i0 m := by
  intro m' hm'
  induction m', hm' using Nat.le_induction with
  | base => rfl
  | succ m' _ ih => rw [reach_succ_eq, ih, ← reach_succ_eq, h]

lemma reach_mono (G : Matrix κ κ ℤ) (K : Finset κ) (i0 : κ) {m m' : ℕ} (h : m ≤ m') :
    reachSet G K i0 m ⊆ reachSet G K i0 m' := by
  induction m', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ m' _ ih => exact ih.trans (reach_succ_sub G K i0 m')

lemma reach_sub (G : Matrix κ κ ℤ) {K : Finset κ} {i0 : κ} (hi0 : i0 ∈ K) (m : ℕ) : reachSet G K i0 m ⊆ K := by
  induction m with
  | zero => simpa [reachSet] using hi0
  | succ m ih => exact union_subset ih (filter_subset _ _)

/-- The distance data required by the amplitude propagation lemma (`Local.PropData`). -/
structure ConnData (G : Matrix κ κ ℤ) (K : Finset κ) (istar : κ) (d : κ → ℕ) (nb : κ → κ) : Prop where
  d0 : ∀ i ∈ K, d i = 0 → i = istar
  dR : ∀ i ∈ K, d i ≤ K.card - 1
  nbr : ∀ i ∈ K, 0 < d i → nb i ∈ K ∧ nb i ≠ i ∧ d (nb i) + 1 = d i ∧ G (nb i) i ≤ -1

/-- If the reach set covers `K`, the BFS distance gives `ConnData`. -/
lemma connData_of_cover (G : Matrix κ κ ℤ) {K : Finset κ} {istar : κ} (hist : istar ∈ K)
    (hcov : reachSet G K istar (K.card - 1) = K) : ∃ d nb, ConnData G K istar d nb := by
  classical
  have hex : ∀ i ∈ K, ∃ m, i ∈ reachSet G K istar m := fun i hi => ⟨K.card - 1, by rw [hcov]; exact hi⟩
  let d : κ → ℕ := fun i => if h : ∃ m, i ∈ reachSet G K istar m then Nat.find h else 0
  have hd : ∀ i ∈ K, i ∈ reachSet G K istar (d i) := by
    intro i hi; simp only [d, dif_pos (hex i hi)]; exact Nat.find_spec (hex i hi)
  have hdmin : ∀ i ∈ K, ∀ m < d i, i ∉ reachSet G K istar m := by
    intro i hi m hm
    simp only [d, dif_pos (hex i hi)] at hm
    exact Nat.find_min (hex i hi) hm
  have hdle : ∀ i ∈ K, ∀ m, i ∈ reachSet G K istar m → d i ≤ m := by
    intro i hi m hm
    by_contra hc; push Not at hc
    exact hdmin i hi m hc hm
  let nb : κ → κ := fun i =>
    if h : ∃ j ∈ reachSet G K istar (d i - 1), G j i ≤ -1 then Classical.choose h else i
  refine ⟨d, nb, ⟨fun i hi h0 => ?_, fun i hi => ?_, fun i hi hpos => ?_⟩⟩
  · have := hd i hi; rw [h0] at this; simpa [reachSet] using this
  · have : i ∈ reachSet G K istar (K.card - 1) := by rw [hcov]; exact hi
    exact hdle i hi _ this
  · have hi1 := hd i hi
    have hi0 := hdmin i hi (d i - 1) (by omega)
    have hsucc : d i = (d i - 1) + 1 := by omega
    rw [hsucc] at hi1
    simp only [reachSet, mem_union, mem_filter] at hi1
    rcases hi1 with h | ⟨-, hex'⟩
    · exact absurd h hi0
    · have hnb : nb i = Classical.choose hex' := by simp only [nb, dif_pos hex']
      obtain ⟨hjR, hG⟩ := Classical.choose_spec hex'
      rw [← hnb] at hjR hG
      have hjK : nb i ∈ K := reach_sub G hist _ hjR
      refine ⟨hjK, fun h => by have h' := hjR; rw [h] at h'; exact hi0 h', ?_, hG⟩
      -- `d (nb i) = d i - 1`
      have hle : d (nb i) ≤ d i - 1 := hdle _ hjK _ hjR
      by_contra hne
      have hlt : d (nb i) + 1 ≤ d i - 1 := by omega
      have h1 : i ∈ reachSet G K istar (d (nb i) + 1) := by
        simp only [reachSet, mem_union, mem_filter]
        exact Or.inr ⟨hi, nb i, hd _ hjK, hG⟩
      exact hi0 (reach_mono G K istar hlt h1)

/-- **Connected witnesses.** A witness `(K, v)` contains a nonempty connected witness `(K', v)`: take one of
least cardinality; the reach set of any of its nodes is again a witness, hence all of `K'`. -/
theorem exists_conn_witness (G : Matrix κ κ ℤ) {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hsym : ∀ i ∈ K, ∀ j ∈ K, G i j = G j i) (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0)
    (hw : UGCharge.Witness G K v M) (hne : K.Nonempty) :
    ∃ K' ⊆ K, K'.Nonempty ∧ UGCharge.Witness G K' v M ∧ ∀ istar ∈ K', ∃ d nb, ConnData G K' istar d nb := by
  classical
  set 𝒮 := K.powerset.filter fun S => S.Nonempty ∧ UGCharge.Witness G S v M with h𝒮
  have h𝒮ne : 𝒮.Nonempty := ⟨K, mem_filter.2 ⟨mem_powerset_self K, hne, hw⟩⟩
  obtain ⟨K', hK'mem, hmin⟩ := 𝒮.exists_min_image Finset.card h𝒮ne
  obtain ⟨hK'sub, hK'ne, hK'w⟩ := by simpa only [h𝒮, mem_filter, mem_powerset] using hK'mem
  refine ⟨K', hK'sub, hK'ne, hK'w, fun istar hist => connData_of_cover G hist ?_⟩
  -- the union of the reach sets
  set U := K'.filter fun i => ∃ m, i ∈ reachSet G K' istar m with hU
  have hUsub : U ⊆ K' := filter_subset _ _
  have hclosed : ∀ j ∈ U, ∀ i ∈ K', G j i ≤ -1 → i ∈ U := by
    intro j hj i hi hG
    obtain ⟨m, hm⟩ := (mem_filter.1 hj).2
    exact mem_filter.2 ⟨hi, m + 1, by
      rw [reach_succ_eq, mem_union, mem_filter]; exact Or.inr ⟨hi, j, hm, hG⟩⟩
  have hUw : UGCharge.Witness G U v M := by
    refine ⟨fun i hi => hK'w.pos i (hUsub hi), fun i hi => hK'w.le i (hUsub hi), fun j hj => ?_⟩
    have hjK : j ∈ K' := hUsub hj
    have hsum : ∑ i ∈ U, v i * G i j = ∑ i ∈ K', v i * G i j := by
      refine sum_subset hUsub fun i hi hiU => ?_
      have hij : i ≠ j := fun h => hiU (h ▸ hj)
      have h1 : G i j ≤ 0 := hoff i (hK'sub hi) j (hK'sub hjK) hij
      have h2 : ¬ G j i ≤ -1 := fun h => hiU (hclosed j hj i hi h)
      have : G i j = 0 := by rw [hsym i (hK'sub hi) j (hK'sub hjK)] at h1 ⊢; omega
      rw [this, mul_zero]
    rw [hsum]; exact hK'w.col j hjK
  have hUne : U.Nonempty := ⟨istar, mem_filter.2 ⟨hist, 0, by simp [reachSet]⟩⟩
  have hUeq : U = K' := by
    refine eq_of_subset_of_card_le hUsub ?_
    exact hmin U (mem_filter.2 ⟨mem_powerset.2 (hUsub.trans hK'sub), hUne, hUw⟩)
  -- the reach sets grow until they cover `K'`
  have hgrow : ∀ m, reachSet G K' istar m = K' ∨ m + 1 ≤ (reachSet G K' istar m).card := by
    intro m
    induction m with
    | zero => right; simp [reachSet]
    | succ m ih =>
      by_cases hfull : reachSet G K' istar (m + 1) = K'
      · exact Or.inl hfull
      right
      rcases ih with h | h
      · exfalso; apply hfull
        exact subset_antisymm (reach_sub G hist _) ((Eq.subset h.symm).trans (reach_succ_sub G K' istar m))
      · by_cases hst : reachSet G K' istar (m + 1) = reachSet G K' istar m
        · exfalso; apply hfull
          have hcl := reach_stable G K' istar hst
          apply subset_antisymm (reach_sub G hist _)
          intro i hi
          have hiU : i ∈ U := by rw [hUeq]; exact hi
          obtain ⟨m', hm'⟩ := (mem_filter.1 hiU).2
          rw [hst]
          rcases le_total m' m with h' | h'
          · exact reach_mono G K' istar h' hm'
          · rw [← hcl m' h']; exact hm'
        · have hss : reachSet G K' istar m ⊂ reachSet G K' istar (m + 1) :=
            ssubset_of_subset_of_ne (reach_succ_sub G K' istar m) (Ne.symm hst)
          have := card_lt_card hss
          omega
  rcases hgrow (K'.card - 1) with h | h
  · exact h
  · exact eq_of_subset_of_card_le (reach_sub G hist _) (by have := card_pos.2 hK'ne; omega)

end Conn

/-! ### Phases and resets -/

section Phase

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-- The PSD set inherited by a selection for `y`. -/
def I0 (c : Cfg B φ) (y : Fin n) : Finset (Fin n) := if c.cur = some y then c.I else ∅

/-- Step `u` fires the fold root `y` at the lower position `σ`. -/
def FireAt (hmin : ℝ) (g : ℕ → Cfg B φ) (u : ℕ) (y σ : Fin n) : Prop :=
  FoldRoot hmin (g u).st y ∧ bin hmin (g u).st σ < bin hmin (g u).st y ∧ FireStep (g u) (g (u + 1)) y σ

/-- `[s, t)` is part of one phase of `y`: calm firings of `y` that keep a nonempty PSD set of `y`. -/
def InPhase (hmin : ℝ) (g : ℕ → Cfg B φ) (y : Fin n) (s t : ℕ) : Prop :=
  s ≤ t ∧ ∀ u, s ≤ u → u < t → (∃ σ, FireAt hmin g u y σ) ∧ Calm hmin g u ∧ (g (u + 1)).cur = some y ∧
    (g (u + 1)).I.Nonempty

/-- **A completed reset** at step `t`: a calm selection for `y` at `σ` whose PSD test on `I₀ ∪ {σ}` fails. -/
def ResetAt (hmin : ℝ) (g : ℕ → Cfg B φ) (t : ℕ) (y σ : Fin n) : Prop :=
  FireAt hmin g t y σ ∧ Calm hmin g t ∧ ¬ PSDsel hmin (g t).st y (insert σ (I0 (g t) y)) ∧
    (g (t + 1)).cur = some y ∧ (g (t + 1)).I = ∅

variable (hs : Setting B φ w0 hmin)
include hs

/-- A firing that keeps the bin of the fired root is calm. -/
lemma calm_of_fire {g : ℕ → Cfg B φ} {t : ℕ} {y σ : Fin n} (hf : FireStep (g t) (g (t + 1)) y σ)
    (hb : bin hmin (g (t + 1)).st y = bin hmin (g t).st y) : Calm hmin g t := by
  intro k
  by_cases hk : k = y
  · rw [hk, hb]
  · unfold bin; rw [hf.2.2.2, fireV_of_ne _ hk]

/-- **The phase invariant**: whenever the PSD set belongs to `y`, it was built in a phase of `y`, every node of
it having been fired in that phase. -/
theorem phase_inv {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) (h0 : (g 0).cur = none) :
    ∀ t ≤ T, ∀ y, (g t).cur = some y →
      ∃ s, InPhase hmin g y s t ∧ ∀ σ ∈ (g t).I, ∃ u, s ≤ u ∧ u < t ∧ FireAt hmin g u y σ := by
  intro t
  induction t with
  | zero => intro _ y hy; rw [h0] at hy; exact absurd hy (by simp)
  | succ t ih =>
    intro ht y hy
    have hstep := hrun t (by omega)
    rcases hstep with ⟨-, -, -, -, hcur, -⟩ | ⟨hfr, hnb, hcur, hσI, hbin, hp, hst, hctl⟩ |
      ⟨hfr, hnb, hsel, hbin, hp, hmin', hst, hctl⟩ | ⟨-, -, -, -, -, -, -, -, hcur, -⟩
    · rw [hcur] at hy; exact absurd hy (by simp)
    · -- macro firing
      rename_i y' σ
      have hf := fire_of_noblock hs hnb hbin hp hst
      unfold macNext at hctl
      split_ifs at hctl with hb
      · obtain ⟨hc1, hc2⟩ := Prod.mk.inj hctl
        rw [hc1] at hy; cases hy
        obtain ⟨s, ⟨hst', hph⟩, hfired⟩ := ih (by omega) y hcur
        refine ⟨s, ⟨by omega, fun u hu1 hu2 => ?_⟩, fun τ hτ => ?_⟩
        · rcases Nat.lt_or_ge u t with hlt | hge
          · exact hph u hu1 hlt
          · have hut : u = t := by omega
            subst hut
            exact ⟨⟨σ, hfr, hbin, hf⟩, calm_of_fire hs hf hb, hc1, by rw [hc2]; exact ⟨σ, hσI⟩⟩
        · rw [hc2] at hτ
          obtain ⟨u, hu1, hu2, hu3⟩ := hfired τ hτ
          exact ⟨u, hu1, by omega, hu3⟩
      · obtain ⟨hc1, -⟩ := Prod.mk.inj hctl
        rw [hc1] at hy; exact absurd hy (by simp)
    · -- selection
      rename_i y' σ
      have hf := fire_of_noblock hs hnb hbin hp hst
      unfold selNext at hctl
      by_cases hb : bin hmin (g (t + 1)).st y' = bin hmin (g t).st y'
      · rw [if_neg (not_not.mpr hb)] at hctl
        have hcalm := calm_of_fire hs hf hb
        by_cases hpsd : PSDsel hmin (g t).st y' (insert σ (if (g t).cur = some y' then (g t).I else ∅))
        · rw [if_pos hpsd] at hctl
          obtain ⟨hc1, hc2⟩ := Prod.mk.inj hctl
          rw [hc1] at hy; cases hy
          by_cases hcy : (g t).cur = some y
          · obtain ⟨s, ⟨hst', hph⟩, hfired⟩ := ih (by omega) y hcy
            refine ⟨s, ⟨by omega, fun u hu1 hu2 => ?_⟩, fun τ hτ => ?_⟩
            · rcases Nat.lt_or_ge u t with hlt | hge
              · exact hph u hu1 hlt
              · have hut : u = t := by omega
                subst hut
                exact ⟨⟨σ, hfr, hbin, hf⟩, hcalm, hc1, by rw [hc2]; exact insert_nonempty _ _⟩
            · rw [hc2, mem_insert] at hτ
              rcases hτ with rfl | hτ
              · exact ⟨t, by omega, by omega, hfr, hbin, hf⟩
              · rw [if_pos hcy] at hτ
                obtain ⟨u, hu1, hu2, hu3⟩ := hfired τ hτ
                exact ⟨u, hu1, by omega, hu3⟩
          · refine ⟨t, ⟨by omega, fun u hu1 hu2 => ?_⟩, fun τ hτ => ?_⟩
            · have hut : u = t := by omega
              subst hut
              exact ⟨⟨σ, hfr, hbin, hf⟩, hcalm, hc1, by rw [hc2]; exact insert_nonempty _ _⟩
            · rw [hc2, mem_insert] at hτ
              rcases hτ with rfl | hτ
              · exact ⟨t, le_rfl, by omega, hfr, hbin, hf⟩
              · rw [if_neg hcy] at hτ; simp at hτ
        · rw [if_neg hpsd] at hctl
          obtain ⟨hc1, hc2⟩ := Prod.mk.inj hctl
          rw [hc1] at hy; cases hy
          refine ⟨t + 1, ⟨le_rfl, fun u hu1 hu2 => absurd hu2 (by omega)⟩, fun τ hτ => ?_⟩
          rw [hc2] at hτ; simp at hτ
      · rw [if_pos hb] at hctl
        obtain ⟨hc1, -⟩ := Prod.mk.inj hctl
        rw [hc1] at hy; exact absurd hy (by simp)
    · rw [hcur] at hy; exact absurd hy (by simp)

/-- **Every selection with a failed PSD test and no bin change is a completed reset.** -/
lemma select_reset {g : ℕ → Cfg B φ} {t : ℕ} {y σ : Fin n} (hfr : FoldRoot hmin (g t).st y)
    (hnb : ∀ τ, ¬ Blocked hmin (g t).st y τ) (hbin : bin hmin (g t).st σ < bin hmin (g t).st y)
    (hp : 0 < pr (g t).st y σ) (hst : (g (t + 1)).st.1 = fireV (g t).st y σ)
    (hctl : ((g (t + 1)).cur, (g (t + 1)).I) = selNext hmin (g t).st (g (t + 1)).st (g t).cur (g t).I y σ)
    (hb : bin hmin (g (t + 1)).st y = bin hmin (g t).st y)
    (hpsd : ¬ PSDsel hmin (g t).st y (insert σ (I0 (g t) y))) : ResetAt hmin g t y σ := by
  have hf := fire_of_noblock hs hnb hbin hp hst
  unfold selNext at hctl
  rw [if_neg (by simp [hb]), if_neg (by unfold I0 at hpsd; exact hpsd)] at hctl
  obtain ⟨hc1, hc2⟩ := Prod.mk.inj hctl
  exact ⟨⟨hfr, hbin, hf⟩, calm_of_fire hs hf hb, hpsd, hc1, hc2⟩

/-- **The phase of a reset**: a completed reset at `t` ends a phase `[s, t+1)` of calm firings of `y`, during
which every node of the tested set `I₀ ∪ {σ}` fired, and which contains no earlier reset. -/
theorem reset_phase {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) (h0 : (g 0).cur = none) {t : ℕ}
    (ht : t < T) {y σ : Fin n} (hr : ResetAt hmin g t y σ) :
    ∃ s ≤ t, (∀ u, s ≤ u → u < t + 1 → (∃ τ, FireAt hmin g u y τ) ∧ Calm hmin g u) ∧
      (∀ u, s ≤ u → u < t → (g (u + 1)).I.Nonempty) ∧
      ∀ τ ∈ insert σ (I0 (g t) y), ∃ u, s ≤ u ∧ u < t + 1 ∧ FireAt hmin g u y τ := by
  obtain ⟨hfa, hcalm, -, -, -⟩ := hr
  by_cases hcy : (g t).cur = some y
  · obtain ⟨s, ⟨hst, hph⟩, hfired⟩ := phase_inv hs hrun h0 t ht.le y hcy
    refine ⟨s, hst, fun u hu1 hu2 => ?_, fun u hu1 hu2 => (hph u hu1 hu2).2.2.2, fun τ hτ => ?_⟩
    · rcases Nat.lt_or_ge u t with hlt | hge
      · exact ⟨(hph u hu1 hlt).1, (hph u hu1 hlt).2.1⟩
      · have : u = t := by omega
        subst this; exact ⟨⟨σ, hfa⟩, hcalm⟩
    · rw [mem_insert] at hτ
      rcases hτ with rfl | hτ
      · exact ⟨t, hst, by omega, hfa⟩
      · unfold I0 at hτ; rw [if_pos hcy] at hτ
        obtain ⟨u, hu1, hu2, hu3⟩ := hfired τ hτ
        exact ⟨u, hu1, by omega, hu3⟩
  · refine ⟨t, le_rfl, fun u hu1 hu2 => ?_, fun u hu1 hu2 => absurd hu2 (by omega), fun τ hτ => ?_⟩
    · have : u = t := by omega
      subst this; exact ⟨⟨σ, hfa⟩, hcalm⟩
    · unfold I0 at hτ; rw [if_neg hcy, insert_empty, mem_singleton] at hτ
      subst hτ; exact ⟨t, le_rfl, by omega, hfa⟩

end Phase

/-! ### Fold roots inside an epoch -/

section FoldOrder

variable {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ} (hs : Setting B φ w0 hmin)
include hs

/-- **Inside an epoch the fold never returns to a root it has left.** -/
theorem never_return {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {t₁ t₂ t₃ : ℕ} (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h3T : t₃ ≤ T) (hcalm : ∀ u, t₁ ≤ u → u < t₃ → Calm hmin g u) {y y'' : Fin n}
    (hy1 : FoldRoot hmin (g t₁).st y) (hy2 : FoldRoot hmin (g t₂).st y'') (hy3 : FoldRoot hmin (g t₃).st y)
    (hne : y'' ≠ y) : False := by
  set b := bin hmin (g t₁).st y with hb
  have hfz := frozen hs hrun (by omega) h3T hy1.2.1 hcalm
  have hbin : ∀ u, t₁ ≤ u → u ≤ t₃ → ∀ k, bin hmin (g u).st k = bin hmin (g t₁).st k := fun u h1 h2 =>
    (hfz u h1 h2).1
  -- `Bad` of a position of bin `b` depends only on its own root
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
  -- a position of bin `b` that is not bad stays so, and does not move
  have hpersist : ∀ k, bin hmin (g t₁).st k = b → ∀ u, t₁ ≤ u → u ≤ t₃ → ¬ Bad hmin (g u).st k →
      ∀ u', u ≤ u' → u' ≤ t₃ → ¬ Bad hmin (g u').st k ∧ (g u').st.1 k = (g u).st.1 k := by
    intro k hkb u hu1 hu2 hnb u' huu hu'
    induction u', huu using Nat.le_induction with
    | base => exact ⟨hnb, rfl⟩
    | succ v hv ih =>
      obtain ⟨ihb, ihf⟩ := ih (by omega)
      have hstep := hrun v (by omega)
      rcases step_shape hs hstep with ⟨y', σ, hfr, -, hf⟩ | ⟨i, j, hmv⟩
      · have hky : k ≠ y' := fun h => ihb (h ▸ hfr.1)
        have hfix : (g (v + 1)).st.1 k = (g v).st.1 k := by rw [hf.2.2.2, fireV_of_ne _ hky]
        refine ⟨fun hbad => ihb ((hbad_iff (v + 1) v (by omega) (by omega) (by omega) (by omega) k hfix hkb).1
          hbad), hfix.trans ihf⟩
      · exact absurd (hcalm v (by omega) (by omega)) (move_not_calm hs hmv)
  have hb2 : bin hmin (g t₂).st y'' = bin hmin (g t₁).st y'' := hbin t₂ (by omega) (by omega) y''
  have hb2y : bin hmin (g t₂).st y = b := hbin t₂ (by omega) (by omega) y
  have hb3y : bin hmin (g t₃).st y = b := hbin t₃ (by omega) le_rfl y
  rcases lt_trichotomy (bin hmin (g t₁).st y'') b with hlt | heq | hgt
  · exact ((hfz t₂ (by omega) (by omega)).2.2 y'' (by rw [hb2]; exact hlt)).1 hy2.1
  · -- the same bin
    have hyBad2 : Bad hmin (g t₂).st y := by
      by_contra hnb
      exact (hpersist y rfl t₂ (by omega) (by omega) hnb t₃ (by omega) le_rfl).1 hy3.1
    have hle1 : y'' ≤ y := hy2.2.2 y (by rw [hb2y, hb2, heq]) hyBad2
    have hy''Bad1 : Bad hmin (g t₁).st y'' := by
      by_contra hnb
      exact (hpersist y'' heq t₁ le_rfl (by omega) hnb t₂ (by omega) (by omega)).1 hy2.1
    have hle2 : y ≤ y'' := hy1.2.2 y'' heq hy''Bad1
    exact hne (le_antisymm hle1 hle2)
  · -- a higher bin
    have hnb : ¬ Bad hmin (g t₂).st y := (hy2.2.1 y (by rw [hb2y, hb2]; exact hgt)).1
    exact (hpersist y rfl t₂ (by omega) (by omega) hnb t₃ (by omega) le_rfl).1 hy3.1

/-- A *fresh* selection for `y` at `t`: the PSD set does not belong to `y`. -/
def FreshSel (hmin : ℝ) (g : ℕ → Cfg B φ) (t : ℕ) (y : Fin n) : Prop :=
  FoldRoot hmin (g t).st y ∧ (g t).cur ≠ some y ∧ (Calm hmin g t → (g (t + 1)).cur = some y)

/-- **Two fresh selections for the same root are separated by a bin change.** -/
theorem fresh_sep {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {y : Fin n} {t t' : ℕ} (htt : t < t')
    (ht'T : t' < T) (h1 : FreshSel hmin g t y) (h2 : FreshSel hmin g t' y) :
    ∃ u, t ≤ u ∧ u < t' ∧ ¬ Calm hmin g u := by
  classical
  by_contra hno
  push Not at hno
  have hcur1 : (g (t + 1)).cur = some y := h1.2.2 (hno t le_rfl htt)
  have hex : ∃ u, t + 1 ≤ u ∧ u ≤ t' ∧ (g u).cur ≠ some y := ⟨t', htt, le_rfl, h2.2.1⟩
  let u0 := Nat.find hex
  have hu0 : t + 1 ≤ u0 ∧ u0 ≤ t' ∧ (g u0).cur ≠ some y := Nat.find_spec hex
  have hu0t : t + 1 < u0 := by
    rcases eq_or_lt_of_le hu0.1 with h | h
    · exact absurd (h ▸ hcur1) hu0.2.2
    · exact h
  have hprev : (g (u0 - 1)).cur = some y := by
    by_contra hc
    exact Nat.find_min hex (show u0 - 1 < u0 by omega) ⟨by omega, by omega, hc⟩
  have hstep := hrun (u0 - 1) (by omega)
  rw [show u0 - 1 + 1 = u0 by omega] at hstep
  have hcalm : Calm hmin g (u0 - 1) := hno (u0 - 1) (by omega) (by omega)
  have hcalm' : ∀ k, bin hmin (g u0).st k = bin hmin (g (u0 - 1)).st k := by
    intro k; have := hcalm k; rwa [show u0 - 1 + 1 = u0 by omega] at this
  -- the step `u0 - 1` is a selection for another root
  rcases hstep with ⟨-, hb, hth, hst, -, -⟩ | ⟨hfr, -, hcur0, -, -, -, -, hctl⟩ |
    ⟨hfr, -, -, hbin, hp, -, hst, hctl⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -, -⟩
  · exact absurd hcalm (move_not_calm hs (g := g) (t := u0 - 1)
      (by rw [show u0 - 1 + 1 = u0 by omega]; exact blocked_move hs hb hth hst))
  · rename_i y' σ
    rw [hprev] at hcur0
    cases hcur0
    unfold macNext at hctl
    rw [if_pos (hcalm' y)] at hctl
    exact hu0.2.2 (Prod.mk.inj hctl).1
  · rename_i y' σ
    unfold selNext at hctl
    rw [if_neg (not_not.mpr (hcalm' y'))] at hctl
    have hcur' : (g u0).cur = some y' := by
      by_cases hpsd : PSDsel hmin (g (u0 - 1)).st y'
          (insert σ (if (g (u0 - 1)).cur = some y' then (g (u0 - 1)).I else ∅))
      · rw [if_pos hpsd] at hctl; exact (Prod.mk.inj hctl).1
      · rw [if_neg hpsd] at hctl; exact (Prod.mk.inj hctl).1
    have hy' : y' ≠ y := fun h => hu0.2.2 (h ▸ hcur')
    exact never_return hs hrun (t₁ := t) (t₂ := u0 - 1) (t₃ := t') (by omega) (by omega) ht'T.le
      (fun u h1 h2 => hno u h1 h2) h1.1 hfr h2.1 hy'
  · exact absurd hcalm (move_not_calm hs (g := g) (t := u0 - 1)
      (by rw [show u0 - 1 + 1 = u0 by omega]; exact ⟨⟨hij, hp, hlt⟩, hth, hst⟩))

end FoldOrder

end QuiverMutation.Lin28
