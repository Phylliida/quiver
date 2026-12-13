import QuiverMutation.BooneDeg.Machine
import QuiverMutation.BooneDeg.CRule

/-!
# BOONEDEG, part B2: the tame affine system on `ℤ⁹`

`docs/formalization-survey/boonedeg/BLUEPRINT.md`, §2 (B). Coordinates
`(ph, α, β, E, Ē, P, P̄, τ, τ̄)`: phase, the configuration `(α, β)` of the modular machine `U`, three base-3
counters `E, P, τ` (consumed) and their inert copies `Ē, P̄, τ̄`.

* `rulesC`: the coordinate rules (`link`, `start`, the two build phases, one `run` rule per quadruple of `U`,
  `accept`, the two erase rules); `rules := rulesC.map CRule.toRule` (an `AffineReach` rule list).
* `F`: the partial step function; `F_rule`: every non-link rule step is an `F`-step, `step_of_F`: every
  `F`-step is a rule step.
* `goal e`, `σ Ē P̄ τ̄`, `un n = (3ⁿ - 1)/2`.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach

/-! ### Constants -/

/-- The modulus of `U`. -/
noncomputable def Mz : ℤ := (M T : ℕ)
/-- The digit of the start state. -/
noncomputable def s0 : ℤ := (stD T 0 : ℕ)
/-- The bottom digit of every input tape (`d₀ + 1`). -/
noncomputable def c0 : ℤ := (T.d₀ : ℤ) + 1
/-- Digits of the input bits. -/
noncomputable def b0 : ℤ := (T.dBit0 : ℤ) + 1
noncomputable def b1 : ℤ := (T.dBit1 : ℤ) + 1

theorem Mz_pos : 0 < Mz := by unfold Mz; exact_mod_cast M_pos T
theorem Mz_ne : Mz ≠ 0 := Mz_pos.ne'
theorem c0_nonneg : 0 ≤ c0 := by unfold c0; positivity
theorem c0_lt : c0 < Mz := by
  unfold c0 Mz
  have h1 := T.d₀_lt
  have h2 := nS_lt_M T
  omega
theorem U_M : (U.M : ℤ) = Mz := rfl

theorem emod_c0 (ρ : ℤ) : (Mz * ρ + c0) % Mz = c0 := by
  rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt c0_nonneg c0_lt]

theorem ediv_c0 (ρ : ℤ) : (Mz * ρ + c0) / Mz = ρ := by
  rw [add_comm, Int.add_mul_ediv_left _ _ Mz_ne, Int.ediv_eq_zero_of_lt c0_nonneg c0_lt, zero_add]

theorem eq_of_emod_c0 {β : ℤ} (h : β % Mz = c0) : β = Mz * (β / Mz) + c0 := by
  have := Int.mul_ediv_add_emod β Mz
  rw [h] at this
  linarith

theorem emod3 (ρ : ℤ) : (3 * ρ + 1) % 3 = 1 := by omega
theorem ediv3 (ρ : ℤ) : (3 * ρ + 1) / 3 = ρ := by omega
theorem eq_of_emod3 {x : ℤ} (h : x % 3 = 1) : x = 3 * (x / 3) + 1 := by omega

/-! ### Vectors -/

/-- A point of `ℤ⁹` from its coordinates. -/
def mk9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℤ) : Vec 9 := ![a0, a1, a2, a3, a4, a5, a6, a7, a8]

section Mk9
variable (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℤ)
@[simp] theorem mk9_0 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 0 = a0 := rfl
@[simp] theorem mk9_1 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 1 = a1 := rfl
@[simp] theorem mk9_2 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 2 = a2 := rfl
@[simp] theorem mk9_3 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 3 = a3 := rfl
@[simp] theorem mk9_4 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 4 = a4 := rfl
@[simp] theorem mk9_5 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 5 = a5 := rfl
@[simp] theorem mk9_6 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 6 = a6 := rfl
@[simp] theorem mk9_7 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 7 = a7 := rfl
@[simp] theorem mk9_8 : mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 8 = a8 := rfl
end Mk9

theorem eta9 (x : Vec 9) : x = mk9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) := by
  funext j; fin_cases j <;> rfl

theorem mk9_inj {a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℤ} :
    mk9 a0 a1 a2 a3 a4 a5 a6 a7 a8 = mk9 b0 b1 b2 b3 b4 b5 b6 b7 b8 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4, congrFun h 5,
      congrFun h 6, congrFun h 7, congrFun h 8⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-! ### Counters -/

/-- `un n = (3ⁿ - 1) / 2`, i.e. `n` base-3 digits `1`. -/
def un : ℕ → ℤ
  | 0 => 0
  | n + 1 => 3 * un n + 1

theorem un_nonneg (n : ℕ) : 0 ≤ un n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [un]; omega

theorem le_un (n : ℕ) : (n : ℤ) ≤ un n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [un]; push_cast; omega

theorem un_inj {m n : ℕ} (h : un m = un n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => simp only [un] at h; have := un_nonneg n; omega
  | succ m ih =>
    cases n with
    | zero => simp only [un] at h; have := un_nonneg m; omega
    | succ n =>
      simp only [un] at h
      have h' : un m = un n := by omega
      rw [ih h']

/-! ### The rules -/

/-- `σ Ē P̄ τ̄ = (0, 0, 0, Ē, Ē, P̄, P̄, τ̄, τ̄)`: the start points. -/
def σ (a b c : ℤ) : Vec 9 := mk9 0 0 0 a a b b c c

/-- The goal of index `e`. -/
def goal (e : ℕ) : Vec 9 := mk9 4 0 0 0 (un e) 0 0 0 0

/-- Source of `link` and `start`: `(0,0,0,a,a,b,b,c,c)`. -/
def sigSrc : CEmb 3 9 where
  sel := ![none, none, none, some 0, some 0, some 1, some 1, some 2, some 2]
  scale := ![0, 0, 0, 1, 1, 1, 1, 1, 1]
  off := 0
  piv := ![3, 5, 7]
  piv_sel := by decide
  piv_scale := by decide

def linkDst : CEmb 3 9 where
  sel := ![none, none, none, some 0, some 0, some 1, some 1, some 2, some 2]
  scale := ![0, 0, 0, 1, 1, 1, 1, 3, 3]
  off := ![0, 0, 0, 0, 0, 0, 0, 1, 1]
  piv := ![3, 5, 7]
  piv_sel := by decide
  piv_scale := by decide

noncomputable def startDst : CEmb 3 9 where
  sel := ![none, none, none, some 0, some 0, some 1, some 1, some 2, some 2]
  scale := ![0, 0, 0, 1, 1, 1, 1, 1, 1]
  off := ![1, s0, c0, 0, 0, 0, 0, 0, 0]
  piv := ![3, 5, 7]
  piv_sel := by decide
  piv_scale := by decide

/-- Build-E pop, parameters `(α, ρ, e', Ē, P, P̄, τ, τ̄)`. -/
noncomputable def bePopSrc : CEmb 8 9 where
  sel := ![none, some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7]
  scale := ![0, 1, Mz, 3, 1, 1, 1, 1, 1]
  off := ![1, 0, c0, 1, 0, 0, 0, 0, 0]
  piv := ![1, 2, 3, 4, 5, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by intro i; fin_cases i <;> simp [Mz_ne]

noncomputable def bePopDst : CEmb 8 9 where
  sel := ![none, some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7]
  scale := ![0, 1, Mz ^ 2, 1, 1, 1, 1, 1, 1]
  off := ![1, 0, Mz * b1 + c0, 0, 0, 0, 0, 0, 0]
  piv := ![1, 2, 3, 4, 5, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by intro i; fin_cases i <;> simp [Mz_ne]

/-- Build-E end, parameters `(α, ρ, Ē, P, P̄, τ, τ̄)`. -/
noncomputable def beEndSrc : CEmb 7 9 where
  sel := ![none, some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]
  scale := ![0, 1, Mz, 0, 1, 1, 1, 1, 1]
  off := ![1, 0, c0, 0, 0, 0, 0, 0, 0]
  piv := ![1, 2, 4, 5, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by intro i; fin_cases i <;> simp [Mz_ne]

noncomputable def beEndDst : CEmb 7 9 where
  sel := ![none, some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]
  scale := ![0, 1, Mz ^ 3, 0, 1, 1, 1, 1, 1]
  off := ![2, 0, Mz ^ 2 * b0 + Mz * b1 + c0, 0, 0, 0, 0, 0, 0]
  piv := ![1, 2, 4, 5, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by intro i; fin_cases i <;> simp [Mz_ne]

/-- Build-P pop, parameters `(α, ρ, Ē, p', P̄, τ, τ̄)`. -/
noncomputable def bpPopSrc : CEmb 7 9 where
  sel := ![none, some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]
  scale := ![0, 1, Mz, 0, 1, 3, 1, 1, 1]
  off := ![2, 0, c0, 0, 0, 1, 0, 0, 0]
  piv := ![1, 2, 4, 5, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by intro i; fin_cases i <;> simp [Mz_ne]

noncomputable def bpPopDst : CEmb 7 9 where
  sel := ![none, some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]
  scale := ![0, 1, Mz ^ 2, 0, 1, 1, 1, 1, 1]
  off := ![2, 0, Mz * b1 + c0, 0, 0, 0, 0, 0, 0]
  piv := ![1, 2, 4, 5, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by intro i; fin_cases i <;> simp [Mz_ne]

/-- Build-P end, parameters `(α, β, Ē, P̄, τ, τ̄)`. -/
def bpEndSrc : CEmb 6 9 where
  sel := ![none, some 0, some 1, none, some 2, none, some 3, some 4, some 5]
  scale := ![0, 1, 1, 0, 1, 0, 1, 1, 1]
  off := ![2, 0, 0, 0, 0, 0, 0, 0, 0]
  piv := ![1, 2, 4, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by decide

def bpEndDst : CEmb 6 9 where
  sel := ![none, some 0, some 1, none, some 2, none, some 3, some 4, some 5]
  scale := ![0, 1, 1, 0, 1, 0, 1, 1, 1]
  off := ![3, 0, 0, 0, 0, 0, 0, 0, 0]
  piv := ![1, 2, 4, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by decide

/-- Run rule of quadruple `q = (a, b, c, D)`, parameters `(u, v, Ē, P̄, τ', τ̄)`. -/
noncomputable def runSrc (q : ℕ × ℕ × ℕ × Turing.Dir) : CEmb 6 9 where
  sel := ![none, some 0, some 1, none, some 2, none, some 3, some 4, some 5]
  scale := ![0, Mz, Mz, 0, 1, 0, 1, 3, 1]
  off := ![3, (q.1 : ℤ), (q.2.1 : ℤ), 0, 0, 0, 0, 1, 0]
  piv := ![1, 2, 4, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by intro i; fin_cases i <;> simp [Mz_ne]

noncomputable def runDst (q : ℕ × ℕ × ℕ × Turing.Dir) : CEmb 6 9 where
  sel := ![none, some 0, some 1, none, some 2, none, some 3, some 4, some 5]
  scale := match q.2.2.2 with
    | .right => ![0, Mz ^ 2, 1, 0, 1, 0, 1, 1, 1]
    | .left => ![0, 1, Mz ^ 2, 0, 1, 0, 1, 1, 1]
  off := match q.2.2.2 with
    | .right => ![3, (q.2.2.1 : ℤ), 0, 0, 0, 0, 0, 0, 0]
    | .left => ![3, 0, (q.2.2.1 : ℤ), 0, 0, 0, 0, 0, 0]
  piv := ![1, 2, 4, 6, 7, 8]
  piv_sel := by decide
  piv_scale := by
    intro i
    cases q.2.2.2 <;> fin_cases i <;> simp [Mz_ne]

/-- Accept, parameters `(Ē, P̄, τ̄)`. -/
def accSrc : CEmb 3 9 where
  sel := ![none, none, none, none, some 0, none, some 1, none, some 2]
  scale := ![0, 0, 0, 0, 1, 0, 1, 0, 1]
  off := ![3, 0, 0, 0, 0, 0, 0, 0, 0]
  piv := ![4, 6, 8]
  piv_sel := by decide
  piv_scale := by decide

def accDst : CEmb 3 9 where
  sel := ![none, none, none, none, some 0, none, some 1, none, some 2]
  scale := ![0, 0, 0, 0, 1, 0, 1, 0, 1]
  off := ![4, 0, 0, 0, 0, 0, 0, 0, 0]
  piv := ![4, 6, 8]
  piv_sel := by decide
  piv_scale := by decide

/-- Erase `P̄`, parameters `(Ē, p, τ̄)`. -/
def erPSrc : CEmb 3 9 where
  sel := ![none, none, none, none, some 0, none, some 1, none, some 2]
  scale := ![0, 0, 0, 0, 1, 0, 3, 0, 1]
  off := ![4, 0, 0, 0, 0, 0, 1, 0, 0]
  piv := ![4, 6, 8]
  piv_sel := by decide
  piv_scale := by decide

def erPDst : CEmb 3 9 where
  sel := ![none, none, none, none, some 0, none, some 1, none, some 2]
  scale := ![0, 0, 0, 0, 1, 0, 1, 0, 1]
  off := ![4, 0, 0, 0, 0, 0, 0, 0, 0]
  piv := ![4, 6, 8]
  piv_sel := by decide
  piv_scale := by decide

/-- Erase `τ̄`, parameters `(Ē, t)`. -/
def erTSrc : CEmb 2 9 where
  sel := ![none, none, none, none, some 0, none, none, none, some 1]
  scale := ![0, 0, 0, 0, 1, 0, 0, 0, 3]
  off := ![4, 0, 0, 0, 0, 0, 0, 0, 1]
  piv := ![4, 8]
  piv_sel := by decide
  piv_scale := by decide

def erTDst : CEmb 2 9 where
  sel := ![none, none, none, none, some 0, none, none, none, some 1]
  scale := ![0, 0, 0, 0, 1, 0, 0, 0, 1]
  off := ![4, 0, 0, 0, 0, 0, 0, 0, 0]
  piv := ![4, 8]
  piv_sel := by decide
  piv_scale := by decide

def linkC : CRule 9 := ⟨3, sigSrc, linkDst⟩
noncomputable def startC : CRule 9 := ⟨3, sigSrc, startDst⟩
noncomputable def bePopC : CRule 9 := ⟨8, bePopSrc, bePopDst⟩
noncomputable def beEndC : CRule 9 := ⟨7, beEndSrc, beEndDst⟩
noncomputable def bpPopC : CRule 9 := ⟨7, bpPopSrc, bpPopDst⟩
def bpEndC : CRule 9 := ⟨6, bpEndSrc, bpEndDst⟩
noncomputable def runC (q : ℕ × ℕ × ℕ × Turing.Dir) : CRule 9 := ⟨6, runSrc q, runDst q⟩
def accC : CRule 9 := ⟨3, accSrc, accDst⟩
def erPC : CRule 9 := ⟨3, erPSrc, erPDst⟩
def erTC : CRule 9 := ⟨2, erTSrc, erTDst⟩

/-- The functional rules (all but `link`). -/
noncomputable def fRules : List (CRule 9) :=
  [startC, bePopC, beEndC, bpPopC, bpEndC, accC, erPC, erTC] ++ U.quads.map runC

/-- All coordinate rules. -/
noncomputable def rulesC : List (CRule 9) := linkC :: fRules

/-- The `AffineReach` rule list. -/
noncomputable def rules : List (Rule 9) := rulesC.map CRule.toRule

/-! ### Points of the rules -/

theorem sigSrc_point (v : Vec 3) : sigSrc.toEmb.point v = σ (v 0) (v 1) (v 2) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, sigSrc, σ, mk9]

theorem linkDst_point (v : Vec 3) :
    linkDst.toEmb.point v = σ (v 0) (v 1) (3 * v 2 + 1) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, linkDst, σ, mk9]

theorem startDst_point (v : Vec 3) :
    startDst.toEmb.point v = mk9 1 s0 c0 (v 0) (v 0) (v 1) (v 1) (v 2) (v 2) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, startDst, mk9]

theorem bePopSrc_point (v : Vec 8) : bePopSrc.toEmb.point v =
    mk9 1 (v 0) (Mz * v 1 + c0) (3 * v 2 + 1) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, bePopSrc, mk9]

theorem bePopDst_point (v : Vec 8) : bePopDst.toEmb.point v =
    mk9 1 (v 0) (Mz ^ 2 * v 1 + (Mz * b1 + c0)) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, bePopDst, mk9]

theorem beEndSrc_point (v : Vec 7) : beEndSrc.toEmb.point v =
    mk9 1 (v 0) (Mz * v 1 + c0) 0 (v 2) (v 3) (v 4) (v 5) (v 6) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, beEndSrc, mk9]

theorem beEndDst_point (v : Vec 7) : beEndDst.toEmb.point v =
    mk9 2 (v 0) (Mz ^ 3 * v 1 + (Mz ^ 2 * b0 + Mz * b1 + c0)) 0 (v 2) (v 3) (v 4) (v 5) (v 6) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, beEndDst, mk9]

theorem bpPopSrc_point (v : Vec 7) : bpPopSrc.toEmb.point v =
    mk9 2 (v 0) (Mz * v 1 + c0) 0 (v 2) (3 * v 3 + 1) (v 4) (v 5) (v 6) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, bpPopSrc, mk9]

theorem bpPopDst_point (v : Vec 7) : bpPopDst.toEmb.point v =
    mk9 2 (v 0) (Mz ^ 2 * v 1 + (Mz * b1 + c0)) 0 (v 2) (v 3) (v 4) (v 5) (v 6) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, bpPopDst, mk9]

theorem bpEndSrc_point (v : Vec 6) : bpEndSrc.toEmb.point v =
    mk9 2 (v 0) (v 1) 0 (v 2) 0 (v 3) (v 4) (v 5) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, bpEndSrc, mk9]

theorem bpEndDst_point (v : Vec 6) : bpEndDst.toEmb.point v =
    mk9 3 (v 0) (v 1) 0 (v 2) 0 (v 3) (v 4) (v 5) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, bpEndDst, mk9]

theorem runSrc_point (q : ℕ × ℕ × ℕ × Turing.Dir) (v : Vec 6) : (runSrc q).toEmb.point v =
    mk9 3 (U.src q (v 0, v 1)).1 (U.src q (v 0, v 1)).2 0 (v 2) 0 (v 3) (3 * v 4 + 1) (v 5) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, runSrc, mk9, ModMachine.src, U_M]

theorem runDst_point (q : ℕ × ℕ × ℕ × Turing.Dir) (v : Vec 6) : (runDst q).toEmb.point v =
    mk9 3 (U.tgt q (v 0, v 1)).1 (U.tgt q (v 0, v 1)).2 0 (v 2) 0 (v 3) (v 4) (v 5) := by
  obtain ⟨a, b, c, D⟩ := q
  cases D <;> funext j <;> fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, runDst, mk9, U_M]

theorem accSrc_point (v : Vec 3) : accSrc.toEmb.point v = mk9 3 0 0 0 (v 0) 0 (v 1) 0 (v 2) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, accSrc, mk9]

theorem accDst_point (v : Vec 3) : accDst.toEmb.point v = mk9 4 0 0 0 (v 0) 0 (v 1) 0 (v 2) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, accDst, mk9]

theorem erPSrc_point (v : Vec 3) : erPSrc.toEmb.point v = mk9 4 0 0 0 (v 0) 0 (3 * v 1 + 1) 0 (v 2) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, erPSrc, mk9]

theorem erPDst_point (v : Vec 3) : erPDst.toEmb.point v = mk9 4 0 0 0 (v 0) 0 (v 1) 0 (v 2) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, erPDst, mk9]

theorem erTSrc_point (v : Vec 2) : erTSrc.toEmb.point v = mk9 4 0 0 0 (v 0) 0 0 0 (3 * v 1 + 1) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, erTSrc, mk9]

theorem erTDst_point (v : Vec 2) : erTDst.toEmb.point v = mk9 4 0 0 0 (v 0) 0 0 0 (v 1) := by
  funext j; fin_cases j <;> simp [CEmb.point_eq, CEmb.lin, erTDst, mk9]

end BooneDeg
