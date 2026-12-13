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

lemma ll_lin (χ τ ρ ε : ℤ) (x : LSite) :
    ll χ τ ρ ε x = χ * ll 1 0 0 0 x + τ * ll 0 1 0 0 x + ρ * ll 0 0 1 0 x + ε * ll 0 0 0 1 x := by
  rcases x with _ | k
  · simp [ll]
  · fin_cases k <;> simp [ll] <;> ring

lemma sum_mul_ll (F : LSite → ℤ) (χ τ ρ ε : ℤ) :
    ∑ x, F x * ll χ τ ρ ε x = χ * ∑ x, F x * ll 1 0 0 0 x + τ * ∑ x, F x * ll 0 1 0 0 x +
      ρ * ∑ x, F x * ll 0 0 1 0 x + ε * ∑ x, F x * ll 0 0 0 1 x := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [ll_lin]; ring

theorem R_l (same part : Bool) (χ τ ρ ε : ℤ) (y : LSite) :
    ∑ x, Rl same part x y * ll χ τ ρ ε x = Dl same part y y * ll χ τ ρ ε y := by
  rw [sum_mul_ll, ll_lin χ τ ρ ε y]
  have h1 : ∀ y, ∑ x, Rl same part x y * ll 1 0 0 0 x = Dl same part y y * ll 1 0 0 0 y := by
    clear y; revert same part; decide
  have h2 : ∀ y, ∑ x, Rl same part x y * ll 0 1 0 0 x = Dl same part y y * ll 0 1 0 0 y := by
    clear y; revert same part; decide
  have h3 : ∀ y, ∑ x, Rl same part x y * ll 0 0 1 0 x = Dl same part y y * ll 0 0 1 0 y := by
    clear y; revert same part; decide
  have h4 : ∀ y, ∑ x, Rl same part x y * ll 0 0 0 1 x = Dl same part y y * ll 0 0 0 1 y := by
    clear y; revert same part; decide
  rw [h1, h2, h3, h4]; ring

theorem hc_zero : ∑ x, hl x * cl x = 0 := by decide

theorem hv_zero : ∑ x, hl x * vl x = 0 := by decide

theorem hl_eq (χ τ ρ ε : ℤ) : ∑ x, hl x * ll χ τ ρ ε x = χ - τ + 2 * ρ - 2 * ε := by
  rw [sum_mul_ll]
  have h1 : ∑ x, hl x * ll 1 0 0 0 x = 1 := by decide
  have h2 : ∑ x, hl x * ll 0 1 0 0 x = -1 := by decide
  have h3 : ∑ x, hl x * ll 0 0 1 0 x = 2 := by decide
  have h4 : ∑ x, hl x * ll 0 0 0 1 x = -2 := by decide
  rw [h1, h2, h3, h4]; ring

theorem abs_Rl_le (same part : Bool) (x y : LSite) : |Rl same part x y| ≤ 22 := by
  revert same part x y; decide

theorem Rl_symm (same part : Bool) (x y : LSite) : Rl same part x y = Rl same part y x := by
  revert same part x y; decide

theorem hl_pos (x : LSite) : 1 ≤ hl x ∧ hl x ≤ 26 := by revert x; decide

theorem Dl_diag_ll (same part : Bool) (y : LSite) (χ τ ρ ε : ℤ) :
    Dl same part y y * ll χ τ ρ ε y =
      match y with
      | .inl _ => 0
      | .inr k => phD same part k * ll χ τ ρ ε (.inr k) := by
  rcases y with _ | k
  · simp [ll]
  · fin_cases k <;> simp [Dl, ll, phD]

/-- (4), first identity: `U^T f = 2 α e`. -/
theorem Umat_col (α β : ℤ) (hα : α = -1 ∨ α = 0 ∨ α = 1) (hβ : β = -1 ∨ β = 0 ∨ β = 1) (q : Fin 4) :
    ∑ p, Umat α β p q * fv p = 2 * α := by
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;> revert q <;> decide

/-- (4), second identity: `U f = 2 β e`. -/
theorem Umat_row (α β : ℤ) (hα : α = -1 ∨ α = 0 ∨ α = 1) (hβ : β = -1 ∨ β = 0 ∨ β = 1) (p : Fin 4) :
    ∑ q, Umat α β p q * fv q = 2 * β := by
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;> revert p <;> decide

theorem abs_Umat (α β : ℤ) (hα : α = -1 ∨ α = 0 ∨ α = 1) (hβ : β = -1 ∨ β = 0 ∨ β = 1) (p q : Fin 4) :
    |Umat α β p q| = 1 := by
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;> revert p q <;> decide

theorem sum_fv : ∑ p, fv p = 0 := by decide

theorem sum_wv_fv : ∑ p, wv p * fv p = 2 := by decide

/-- A signal group contributes zero to each non-signal site of another gate. -/
theorem alt_group_zero (same part : Bool) (g : Fin 3) (k : Fin 11) :
    ∑ p, alt p * (H * hl (.inl (g, p)) * hl (.inr k) + Rl same part (.inl (g, p)) (.inr k)) * fv p = 0 := by
  revert same part g k; decide

end CounterSim
