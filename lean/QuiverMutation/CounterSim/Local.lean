import Mathlib

/-!
# Local constants of a gate (P6 proof, §2.1–2.3)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §2.

A gate has 23 local sites, `LSite = Fin 3 × Fin 4 ⊕ Fin 11`: the signal site at position `p` of
group `g` is `inl (g, p)`; `inr k` is the paper's site `13 + k` (aux sites `k = 0, 1`, phase groups
`{2,3}` never, `{4,5}` same type, `{6,7}` partners, `{8,9}` always, and the last site `k = 10`).

* `hl, cl, vl, ll`: the columns `h, c, v, l_i`; `fv, wv`: `f, w`; `Dl`, `Rl`: (3).
* `Umat`: the sign matrices `U(α, β)` with (4).
* The identities used in Lemmas 3, 5, 9: `hc_zero`, `hv_zero`, `hl_eq`, `R_c`, `R_v`, `R_l`,
  `abs_Rl_le`, `Umat_col`, `Umat_row`, …
-/

namespace CounterSim

/-- Local sites of a gate. -/
abbrev LSite := Fin 3 × Fin 4 ⊕ Fin 11

/-- `H = 1024`. -/
def H : ℤ := 1024

/-- `f = (1, 1, -1, -1)`. -/
def fv (p : Fin 4) : ℤ := if p.val < 2 then 1 else -1

/-- `w = (1, 1, -1, 1)`. -/
def wv (p : Fin 4) : ℤ := if p.val = 2 then -1 else 1

/-- Alternating signs `(1, -1, 1, -1)` by position. -/
def alt (p : Fin 4) : ℤ := if p.val % 2 = 0 then 1 else -1

/-- The column `h = (1_14, 2, 1, 1, 2, 2, 1, 1, 2, 26)`. -/
def hl : LSite → ℤ
  | .inl _ => 1
  | .inr k => match k with
    | 2 => 2 | 5 => 2 | 6 => 2 | 9 => 2 | 10 => 26 | _ => 1

/-- The control column `c = (1_22, -1)`. -/
def cl : LSite → ℤ
  | .inl _ => 1
  | .inr k => if k = 10 then -1 else 1

/-- The data average column `v = (F, 1, -1, 0_9)`. -/
def vl : LSite → ℤ
  | .inl (_, p) => fv p
  | .inr k => if k = 0 then 1 else if k = 1 then -1 else 0

/-- The phase column `l = (0_14, χη, τη, 2ρη, 2εη, 0)`. -/
def ll (χ τ ρ ε : ℤ) : LSite → ℤ
  | .inl _ => 0
  | .inr k => match k with
    | 2 => χ | 3 => -χ | 4 => τ | 5 => -τ | 6 => 2 * ρ | 7 => -(2 * ρ) | 8 => 2 * ε | 9 => -(2 * ε)
    | _ => 0

/-- The diagonal entry of `D` at the phase site `k`, given the flags *same type* and *partners*. -/
def phD (same part : Bool) (k : Fin 11) : ℤ :=
  if k = 4 ∨ k = 5 then (if same then -2 else 0)
  else if k = 6 ∨ k = 7 then (if part then -2 else 0)
  else if k = 8 ∨ k = 9 then -2 else 0

/-- The symmetric matrix `D` (extended by zero to the last site). -/
def Dl (same part : Bool) : LSite → LSite → ℤ
  | .inl (_, p), .inr k => if k = 0 then -2 * fv p else 0
  | .inr k, .inl (_, p) => if k = 0 then -2 * fv p else 0
  | .inl _, .inl _ => 0
  | .inr k, .inr k' =>
    if k = k' then (if k = 0 then 22 else if k = 1 then -2 else phD same part k) else 0

/-- Row sums of `D`. -/
def rsD (same part : Bool) : LSite → ℤ
  | .inl (_, p) => -2 * fv p
  | .inr k => if k = 0 then 22 else if k = 1 then -2 else if k = 10 then 0 else phD same part k

/-- Total sum of `D`. -/
def totD (same part : Bool) : ℤ := 20 - 4 * (1 + (if same then 1 else 0) + (if part then 1 else 0))

/-- The bordered matrix `R` of (3). -/
def Rl (same part : Bool) (x y : LSite) : ℤ :=
  if x = .inr 10 then (if y = .inr 10 then totD same part else rsD same part y)
  else if y = .inr 10 then rsD same part x else Dl same part x y

/-- The sign matrix `U(α, β)` (entries for `α, β ∈ {-1, 0, 1}`). -/
def Umat (α β : ℤ) (p q : Fin 4) : ℤ :=
  if α = 0 then (if β = 0 then 1 else β * wv q)
  else if β = 0 then α * wv p
  else
    let p' : Fin 4 := if α < 0 then p + 2 else p
    let q' : Fin 4 := if β < 0 then q + 2 else q
    ![![1, 1, -1, 1], ![1, 1, 1, -1], ![-1, 1, -1, -1], ![1, -1, -1, -1]] p' q'

/-! ### Finite identities -/

lemma sum_LSite (F : LSite → ℤ) :
    ∑ x, F x = ∑ g : Fin 3, ∑ p : Fin 4, F (.inl (g, p)) + ∑ k : Fin 11, F (.inr k) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]

theorem R_c (same part : Bool) (y : LSite) : ∑ x, Rl same part x y * cl x = 0 := by
  revert same part y; decide

theorem R_v (same part : Bool) (y : LSite) : ∑ x, Rl same part x y * vl x = -2 * vl y := by
  revert same part y; decide

end CounterSim
