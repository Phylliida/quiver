import QuiverMutation.LinN.EveryRun

/-!
# E2E-LINN, part 1: the batched strategy over an arbitrary form, on raw tuples

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §1. The batched witnessed descent strategy of `LinN/StrategyN.lean` depends on
the state only through the pairing `bil (cartan B)`, the heights `ev φ` and `h_min`. Here it is restated verbatim
for an arbitrary integer form `A` (in the application, `A = U + Uᵀ` in the input frame) on raw configurations
`GCfg n` (no validity proof attached): `GStep A φ hmin`, `GCounted A φ hmin`, `GRun`, `GHalted`.

* `raw c`: the raw configuration of a `CfgN B φ`;
* `gstep_raw_iff`, `gcounted_raw_iff`: at `A = cartan B` the generic relations on raw configurations are
  `LinN.LStepN` / `LinN.CountedN`;
* `gstep_lift`: in the descent setting, a generic step from a valid configuration leads to a valid one (the target
  of the step is again a `CfgN`), as in `LinN.progressN`.
-/

namespace QuiverMutation.E2E

open Matrix Kac Accel Finset LinN

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Definitions -/

section Defs

variable (A : Mat n) (φ : Fin n → ℝ) (hmin : ℝ)

/-- The pairing of two positions for the form `A`. -/
def gpr (Γ : Fin n → Vec n) (i j : Fin n) : ℤ := bil A (Γ i) (Γ j)

/-- The height bin `⌊log₂(h(γ_k)/h_min)⌋`. -/
noncomputable def gbin (Γ : Fin n → Vec n) (k : Fin n) : ℤ := ⌊Lin28.lg hmin (ev φ (Γ k))⌋

/-- `k` pairs positively with a position of a strictly lower bin. -/
def GBad (Γ : Fin n → Vec n) (k : Fin n) : Prop := ∃ j, gbin φ hmin Γ j < gbin φ hmin Γ k ∧ 0 < gpr A Γ k j

/-- `k` pairs positively with another position of its own bin. -/
def GWBad (Γ : Fin n → Vec n) (k : Fin n) : Prop :=
  ∃ j, j ≠ k ∧ gbin φ hmin Γ j = gbin φ hmin Γ k ∧ 0 < gpr A Γ k j

/-- The bins below `b` are processed. -/
def GClean (Γ : Fin n → Vec n) (b : ℤ) : Prop :=
  ∀ k, gbin φ hmin Γ k < b → ¬ GBad A φ hmin Γ k ∧ ¬ GWBad A φ hmin Γ k

/-- `y` is the root being folded. -/
def GFoldRoot (Γ : Fin n → Vec n) (y : Fin n) : Prop :=
  GBad A φ hmin Γ y ∧ GClean A φ hmin Γ (gbin φ hmin Γ y) ∧
    ∀ k, gbin φ hmin Γ k = gbin φ hmin Γ y → GBad A φ hmin Γ k → y ≤ k

/-- The fold of `y` is blocked at `σ`. -/
def GBlocked (Γ : Fin n → Vec n) (y σ : Fin n) : Prop :=
  gbin φ hmin Γ σ < gbin φ hmin Γ y ∧ 0 < gpr A Γ y σ ∧ ev φ (Γ y) ≤ (gpr A Γ y σ : ℝ) * ev φ (Γ σ)

/-- The lower set of `y`. -/
noncomputable def glow (Γ : Fin n → Vec n) (y : Fin n) : Finset (Fin n) :=
  univ.filter fun k => gbin φ hmin Γ k < gbin φ hmin Γ y

/-- The firing of `y` at `σ`. -/
def gfireV (Γ : Fin n → Vec n) (y σ : Fin n) : Fin n → Vec n :=
  Function.update Γ y (Γ y - gpr A Γ y σ • Γ σ)

/-- The macro-move of a positive pair for the form `A`. -/
noncomputable def gmacroNew (x y : Vec n) : Vec n × Vec n :=
  if bil A y x = 2 ∧ ev φ y < 2 * ev φ x then
    (x - divK φ x y • (y - x), (y - x) - (x - divK φ x y • (y - x)))
  else (x, normPos φ (y - bil A y x • x))

/-- Thick: the product of the moved heights at least halves. -/
def GIsThick (x y : Vec n) : Prop :=
  ev φ (gmacroNew A φ x y).1 * ev φ (gmacroNew A φ x y).2 ≤ ev φ x * ev φ y / 2

/-- The Euclidean macro-move on the pair `(i, j)`. -/
noncomputable def gmoveV (Γ : Fin n → Vec n) (i j : Fin n) : Fin n → Vec n :=
  Function.update (Function.update Γ i (gmacroNew A φ (Γ i) (Γ j)).1) j (gmacroNew A φ (Γ i) (Γ j)).2

/-- The Gram matrix of the fold of `y`. -/
noncomputable def gAS (Γ : Fin n → Vec n) (y : Fin n) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i ∈ glow φ hmin Γ y ∧ j ∈ glow φ hmin Γ y then gpr A Γ i j else if i = j then 2 else 0

/-- The pairings of `y` with the lower set. -/
noncomputable def gpS (Γ : Fin n → Vec n) (y : Fin n) : Fin n → ℤ := fun σ =>
  if σ ∈ glow φ hmin Γ y then gpr A Γ y σ else 0

/-- The heights of the lower set. -/
noncomputable def ghαS (Γ : Fin n → Vec n) (y : Fin n) : Fin n → ℝ := fun σ =>
  if σ ∈ glow φ hmin Γ y then ev φ (Γ σ) else 1

end Defs

/-- **Raw configurations**: a tuple of integer vectors and the control of batched folding. -/
structure GCfg (n : ℕ) where
  st : Fin n → Vec n
  cur : Option (Fin n)
  I : Finset (Fin n)
  bat : Finset (Fin n)
  rst : Bool
  aff : Option (Finset (Fin n))

/-- The initial raw configuration of a tuple. -/
def ginit (Γ : Fin n → Vec n) : GCfg n := ⟨Γ, none, ∅, ∅, false, none⟩

/-- The control is cleared. -/
def GCleared (c : GCfg n) : Prop := c.cur = none ∧ c.I = ∅ ∧ c.bat = ∅ ∧ c.rst = false ∧ c.aff = none

section Step

variable (A : Mat n) (φ : Fin n → ℝ) (hmin : ℝ)

/-- The pairing-level view with the control of `c`. -/
noncomputable def gview (c : GCfg n) (y : Fin n) : BCfg (Fin n) :=
  ⟨gpS A φ hmin c.st y, ev φ (c.st y), c.I, c.bat, c.rst, c.aff⟩

/-- The pairing-level view with fresh control. -/
noncomputable def gfresh (c : GCfg n) (y : Fin n) : BCfg (Fin n) :=
  ⟨gpS A φ hmin c.st y, ev φ (c.st y), ∅, ∅, false, none⟩

open Classical in
/-- The view used by the strategy. -/
noncomputable def gbcfg (c : GCfg n) (y : Fin n) : BCfg (Fin n) :=
  if c.cur = some y ∧ GoodN (gAS A φ hmin c.st y) (gview A φ hmin c y) then gview A φ hmin c y
  else gfresh A φ hmin c y

/-- A fold step of `y`, of kind `k` at the node `σ`. -/
def GFoldStep (c c' : GCfg n) (y : Fin n) (k : Kind) (σ : Fin n) : Prop :=
  GFoldRoot A φ hmin c.st y ∧ (∀ τ, ¬ GBlocked A φ hmin c.st y τ) ∧
    ∃ d' : BCfg (Fin n), BStep (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) k σ d' ∧
      (k = .round → c'.st = c.st) ∧ (k ≠ .round → c'.st = gfireV A c.st y σ) ∧
      (gbin φ hmin c'.st y = gbin φ hmin c.st y →
        c'.cur = some y ∧ c'.I = d'.I ∧ c'.bat = d'.B ∧ c'.rst = d'.rst ∧ c'.aff = d'.aff) ∧
      (gbin φ hmin c'.st y ≠ gbin φ hmin c.st y → GCleared c')

/-- **One step of the batched strategy for the form `A`.** -/
inductive GStep : GCfg n → GCfg n → Prop
  | blocked {c c' : GCfg n} {y σ : Fin n} :
      GFoldRoot A φ hmin c.st y → GBlocked A φ hmin c.st y σ → GIsThick A φ (c.st σ) (c.st y) →
      c'.st = gmoveV A φ c.st σ y → GCleared c' → GStep c c'
  | within {c c' : GCfg n} {i j : Fin n} :
      GClean A φ hmin c.st (gbin φ hmin c.st j) →
      (∀ k, gbin φ hmin c.st k = gbin φ hmin c.st j → ¬ GBad A φ hmin c.st k) →
      i ≠ j → gbin φ hmin c.st i = gbin φ hmin c.st j → 0 < gpr A c.st i j → ev φ (c.st i) < ev φ (c.st j) →
      GIsThick A φ (c.st i) (c.st j) → c'.st = gmoveV A φ c.st i j → GCleared c' → GStep c c'
  | fold {c c' : GCfg n} {y σ : Fin n} {k : Kind} : GFoldStep A φ hmin c c' y k σ → GStep c c'

/-- **Counted steps**: Euclidean steps and fold steps of a macro kind. -/
inductive GCounted : GCfg n → GCfg n → Prop
  | blocked {c c' : GCfg n} {y σ : Fin n} :
      GFoldRoot A φ hmin c.st y → GBlocked A φ hmin c.st y σ → GIsThick A φ (c.st σ) (c.st y) →
      c'.st = gmoveV A φ c.st σ y → GCleared c' → GCounted c c'
  | within {c c' : GCfg n} {i j : Fin n} :
      GClean A φ hmin c.st (gbin φ hmin c.st j) →
      (∀ k, gbin φ hmin c.st k = gbin φ hmin c.st j → ¬ GBad A φ hmin c.st k) →
      i ≠ j → gbin φ hmin c.st i = gbin φ hmin c.st j → 0 < gpr A c.st i j → ev φ (c.st i) < ev φ (c.st j) →
      GIsThick A φ (c.st i) (c.st j) → c'.st = gmoveV A φ c.st i j → GCleared c' → GCounted c c'
  | fold {c c' : GCfg n} {y σ : Fin n} {k : Kind} : GFoldStep A φ hmin c c' y k σ → IsMacro k → GCounted c c'

/-- A run of `T` steps. -/
def GRun (g : ℕ → GCfg n) (T : ℕ) : Prop := ∀ t < T, GStep A φ hmin (g t) (g (t + 1))

/-- No step is possible. -/
def GHalted (c : GCfg n) : Prop := ∀ c', ¬ GStep A φ hmin c c'

open Classical in
/-- The number of counted steps of a run of `T` steps. -/
noncomputable def gcount (g : ℕ → GCfg n) (T : ℕ) : ℕ :=
  ((range T).filter fun t => GCounted A φ hmin (g t) (g (t + 1))).card

/-! ### Deterministic implementations

A deterministic implementation is a next-step function `next : GCfg n → Option (GCfg n)` that only makes `GStep`
steps (`StepSpec`) and stops only at halted configurations (`HaltSpec`). Its trace `gtrace next c` is a `GRun` as
long as `next` answers; so every theorem about all runs (`E2E.wild_every_run`) applies to it. -/

/-- The trace of a next-step function (it stays put once `next` answers `none`). -/
def gtrace (next : GCfg n → Option (GCfg n)) (c : GCfg n) : ℕ → GCfg n
  | 0 => c
  | t + 1 => (next (gtrace next c t)).getD (gtrace next c t)

/-- `next` only makes steps of the strategy. -/
def StepSpec (next : GCfg n → Option (GCfg n)) : Prop := ∀ c c', next c = some c' → GStep A φ hmin c c'

/-- `next` stops only at halted configurations. -/
def HaltSpec (next : GCfg n → Option (GCfg n)) : Prop := ∀ c, next c = none → GHalted A φ hmin c

variable {A φ hmin} in
/-- **The trace of an implementation is a run** for as long as it answers. -/
theorem gtrace_run {next : GCfg n → Option (GCfg n)} (hspec : StepSpec A φ hmin next) (c : GCfg n) {T : ℕ}
    (hsome : ∀ t < T, (next (gtrace next c t)).isSome) : GRun A φ hmin (gtrace next c) T := by
  intro t ht
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (hsome t ht)
  have e : gtrace next c (t + 1) = c' := by simp only [gtrace, hc', Option.getD_some]
  rw [e]; exact hspec _ _ hc'

variable {A φ hmin} in
/-- When an implementation stops, the trace has reached a halted configuration. -/
theorem gtrace_halted {next : GCfg n → Option (GCfg n)} (hhalt : HaltSpec A φ hmin next) (c : GCfg n) {T : ℕ}
    (hnone : next (gtrace next c T) = none) : GHalted A φ hmin (gtrace next c T) :=
  hhalt _ hnone

end Step

/-! ### The bridge to `LinN` at `A = cartan B` -/

section Bridge

variable {B : Mat n} {φ : Fin n → ℝ} {hmin : ℝ}

/-- The raw configuration of a configuration of `LinN`. -/
def raw (c : CfgN B φ) : GCfg n := ⟨c.st.1, c.cur, c.I, c.bat, c.rst, c.aff⟩

@[simp] lemma raw_st (c : CfgN B φ) : (raw c).st = c.st.1 := rfl

lemma raw_initN (Γ : St B φ) : raw (initN Γ) = ginit Γ.1 := rfl

lemma gbcfg_raw (c : CfgN B φ) (y : Fin n) : gbcfg (cartan B) φ hmin (raw c) y = bcfg hmin c y := rfl

lemma gfoldStep_raw_iff (c c' : CfgN B φ) (y : Fin n) (k : Kind) (σ : Fin n) :
    GFoldStep (cartan B) φ hmin (raw c) (raw c') y k σ ↔ FoldStep hmin c c' y k σ := by
  unfold GFoldStep FoldStep
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun d' => and_congr Iff.rfl ?_))
  refine and_congr ?_ (and_congr Iff.rfl Iff.rfl)
  refine imp_congr Iff.rfl ?_
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- **At `A = cartan B`, the generic step on raw configurations is `LinN.LStepN`.** -/
theorem gstep_raw_iff (c c' : CfgN B φ) : GStep (cartan B) φ hmin (raw c) (raw c') ↔ LStepN hmin c c' := by
  constructor
  · intro h
    cases h with
    | blocked h1 h2 h3 h4 h5 => exact LStepN.blocked h1 h2 h3 h4 h5
    | within h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact LStepN.within h1 h2 h3 h4 h5 h6 h7 h8 h9
    | fold h => exact LStepN.fold ((gfoldStep_raw_iff c c' _ _ _).1 h)
  · intro h
    cases h with
    | blocked h1 h2 h3 h4 h5 => exact GStep.blocked h1 h2 h3 h4 h5
    | within h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact GStep.within h1 h2 h3 h4 h5 h6 h7 h8 h9
    | fold h => exact GStep.fold ((gfoldStep_raw_iff c c' _ _ _).2 h)

/-- **At `A = cartan B`, the generic counted steps on raw configurations are `LinN.CountedN`.** -/
theorem gcounted_raw_iff (c c' : CfgN B φ) :
    GCounted (cartan B) φ hmin (raw c) (raw c') ↔ CountedN hmin c c' := by
  constructor
  · intro h
    cases h with
    | blocked h1 h2 h3 h4 h5 => exact CountedN.blocked h1 h2 h3 h4 h5
    | within h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact CountedN.within h1 h2 h3 h4 h5 h6 h7 h8 h9
    | fold h hk => exact CountedN.fold ((gfoldStep_raw_iff c c' _ _ _).1 h) hk
  · intro h
    cases h with
    | blocked h1 h2 h3 h4 h5 => exact GCounted.blocked h1 h2 h3 h4 h5
    | within h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact GCounted.within h1 h2 h3 h4 h5 h6 h7 h8 h9
    | fold h hk => exact GCounted.fold ((gfoldStep_raw_iff c c' _ _ _).2 h) hk

/-- A valid raw configuration as a configuration of `LinN`. -/
def mkCfg (c : GCfg n) (h : DInv B φ c.st) : CfgN B φ := ⟨⟨c.st, h⟩, c.cur, c.I, c.bat, c.rst, c.aff⟩

@[simp] lemma raw_mkCfg (c : GCfg n) (h : DInv B φ c.st) : raw (mkCfg c h) = c := rfl

variable {w0 : Mat n}

/-- **Validity of generic steps** in the descent setting: a generic step from a valid configuration leads to a
valid tuple (the argument of `LinN.progressN`). -/
theorem gstep_valid (hs : Lin28.Setting B φ w0 hmin) (c : CfgN B φ) {c' : GCfg n}
    (h : GStep (cartan B) φ hmin (raw c) c') : DInv B φ c'.st := by
  have hS := isCartanLike_cartan hs.skew
  set Γ := c.st with hΓ
  cases h with
  | blocked hfr hbl hth hst hcl =>
    rename_i y σ
    obtain ⟨hσb, hσp, -⟩ := hbl
    have hσy : σ ≠ y := fun e => by rw [e] at hσb; exact lt_irrefl _ hσb
    have hlt : ev φ (Γ.1 σ) < ev φ (Γ.1 y) := Lin28.bin_lt_ht hs Γ hσb
    have hpp : PosPair B φ Γ.1 σ y := ⟨hσy, by rw [bil_comm hS]; exact hσp, hlt⟩
    rw [hst]
    exact macro_valid hs.skew hs.gen Γ.2 hpp hth
  | within _ _ hij _ hp hlt hth hst _ =>
    rw [hst]
    exact macro_valid hs.skew hs.gen Γ.2 ⟨hij, hp, hlt⟩ hth
  | fold hf =>
    rename_i y σ k
    obtain ⟨-, -, d', hbs, hr, hnr, -, -⟩ := hf
    by_cases hk : k = .round
    · rw [hr hk]; exact Γ.2
    · have hpos := step_pos (bcfg_goodN c y).good (by rw [← gbcfg_raw]; exact hbs) hk
      rw [bcfg_p, bcfg_h] at hpos
      obtain ⟨hm, hp⟩ := pS_pos hpos.1
      have h2 := hpos.2
      rw [pS_of_mem hm] at h2
      have hm' : σ ∈ glow φ hmin c.st.1 y := hm
      have hαS_eq : ghαS φ hmin (raw c).st y σ = ev φ (Γ.1 σ) := by
        show (if σ ∈ glow φ hmin c.st.1 y then ev φ (c.st.1 σ) else 1) = _
        rw [if_pos hm']
      have h2' : (Lin28.pr Γ y σ : ℝ) * ev φ (Γ.1 σ) < ev φ (Γ.1 y) := by
        rw [hαS_eq] at h2; exact h2
      have hσy : σ ≠ y := fun e => not_mem_low_self Γ y (e ▸ hm)
      rw [hnr hk]
      exact fire_valid hs.skew hs.gen Γ.2 hσy hp h2'

/-- **Lifting generic steps** in the descent setting: a generic step from `raw c` is `raw` of a `LinN` step. -/
theorem gstep_lift (hs : Lin28.Setting B φ w0 hmin) (c : CfgN B φ) {c' : GCfg n}
    (h : GStep (cartan B) φ hmin (raw c) c') : ∃ c'' : CfgN B φ, raw c'' = c' ∧ LStepN hmin c c'' :=
  ⟨mkCfg c' (gstep_valid hs c h), rfl, (gstep_raw_iff c _).1 (by rw [raw_mkCfg]; exact h)⟩

end Bridge

end QuiverMutation.E2E
