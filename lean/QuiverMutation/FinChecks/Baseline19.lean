import QuiverMutation.FinChecks.LinCert

/-!
# Static checks of the four-batch 19-vertex baseline (wiki CONSTRUCTIONS "four-batch baseline")

`docs/kernel-descent/baseline19_check.py` (`prover-logs/improved-gadget-3.txt` lines 18326–18890).

* `baseline_states`: the selector covector `(0, 1, −372, 0)` under the hidden reflections (Coxeter weights
  `Ch`) has exactly 4 non-escaping states; `baseline_table` gives the full transition table (each
  move either leads to a listed state or escapes); `baseline_closed`.
* `G_eq`, `L_normal`, `M_normal`, `Gamma_eq`, `det_Gamma`: the visible side (`G = J T J⁻¹ T⁻¹ = [[1,4],[4,17]]`,
  the normals of `BACAB`, `BDCDB`, the Gram matrix `Γ`, `det Γ = 4096`).
* `E19_skew`, `det_E19`, `E19_blocks`: `det E = 1534132224` and `|E_ij| = ½[[c−Γ, c+Γ],[c+Γ, c−Γ]]`.
* `selector_charge`: `h · v = 0`.
-/

namespace FinChecks

open QuiverMutation Matrix

/-- The hidden Coxeter weights. -/
def Ch : Matrix (Fin 4) (Fin 4) ℤ := !![0, 12, 30, 14;
    12, 0, 12, 12;
    30, 12, 0, 30;
    14, 12, 30, 0]

/-- Reflection of a covector at `i`: `q_i ↦ −q_i`, `q_j ↦ q_j + Ch_ij q_i`. -/
def bRefl (q : Fin 4 → ℤ) (i : Fin 4) : Fin 4 → ℤ := fun j => if j = i then -q i else q j + Ch i j * q i

/-- Escape: some `q_i ≠ 0` with every other `q_j` of opposite sign and larger absolute value. -/
def bEscape (q : Fin 4 → ℤ) : Prop :=
  ∃ i, q i ≠ 0 ∧ ∀ j, j ≠ i → q j * q i < 0 ∧ |q i| < |q j|

instance (q : Fin 4 → ℤ) : Decidable (bEscape q) := by unfold bEscape; infer_instance

def bs0 : Fin 4 → ℤ := ![0, 1, -372, 0]
def bs1 : Fin 4 → ℤ := ![12, -1, -360, 12]
def bs2 : Fin 4 → ℤ := ![-12, 143, 0, 180]
def bs3 : Fin 4 → ℤ := ![180, 143, 0, -12]

/-- The transition table. -/
theorem baseline_table :
  bRefl bs0 0 = bs0 ∧
  bRefl bs0 1 = bs1 ∧
  bEscape (bRefl bs0 2) ∧
  bRefl bs0 3 = bs0 ∧
  bRefl bs1 0 = bs2 ∧
  bRefl bs1 1 = bs0 ∧
  bEscape (bRefl bs1 2) ∧
  bRefl bs1 3 = bs3 ∧
  bRefl bs2 0 = bs1 ∧
  bEscape (bRefl bs2 1) ∧
  bRefl bs2 2 = bs2 ∧
  bEscape (bRefl bs2 3) ∧
  bEscape (bRefl bs3 0) ∧
  bEscape (bRefl bs3 1) ∧
  bRefl bs3 2 = bs3 ∧
  bRefl bs3 3 = bs1 := by
  decide +kernel

def bStates : List (Fin 4 → ℤ) := [bs0, bs1, bs2, bs3]

/-- The non-escaping states are closed under the four reflections. -/
theorem baseline_closed : ∀ q ∈ bStates, ∀ i : Fin 4, ¬ bEscape (bRefl q i) → bRefl q i ∈ bStates := by
  decide +kernel

theorem baseline_states : bStates.length = 4 ∧ bStates.Nodup ∧ bs0 = ![0, 1, -372, 0] := by
  decide +kernel

theorem min_hidden_weight : ∀ i j : Fin 4, i ≠ j → 12 ≤ Ch i j := by decide

/-! ### Visible side -/

def Jm2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]
def Tm2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -4; 0, 1]
def Gm2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 4; 4, 17]

theorem G_eq : Jm2 * Tm2 * Jm2.adjugate * Tm2.adjugate = Gm2 := by decide

/-- Reflection of a normal: `r_g(x) = −g x⁻¹ g`. -/
def rn (g x : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ := -(g * x.adjugate * g)

theorem L_normal : rn Jm2 (rn 1 Gm2.adjugate) = Gm2 ∨ rn Jm2 (rn 1 Gm2.adjugate) = -Gm2 := by decide
theorem M_normal : rn Jm2 (rn Tm2 Gm2.adjugate) = Tm2.adjugate * Tm2.adjugate * Gm2.adjugate ∨
    rn Jm2 (rn Tm2 Gm2.adjugate) = -(Tm2.adjugate * Tm2.adjugate * Gm2.adjugate) := by decide

def normals19 : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ := ![1, Jm2, Gm2.adjugate, Tm2]

def Gam19 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 18, 2; 0, 2, 0, -4; 18, 0, 2, 2; 2, -4, 2, 2]

theorem Gamma_eq : ∀ a b : Fin 4, Gam19 a b = ((normals19 a).adjugate * normals19 b).trace := by decide

theorem det_Gamma : Gam19.det = 4096 := by rw [det_eq_berk]; decide +kernel

def E19 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 6, 6, 6, 24, 6, -8;
    0, 0, -6, 6, 24, 6, -8, 6;
    -6, 6, 0, 0, -6, -6, 8, -4;
    -6, -6, 0, 0, 6, -6, -4, 8;
    -6, -24, 6, -6, 0, 0, 14, -16;
    -24, -6, 6, 6, 0, 0, 16, 14;
    -6, 8, -8, 4, -14, -16, 0, 0;
    8, -6, 4, -8, 16, -14, 0, 0]

theorem E19_skew : ∀ i j, E19 i j = -E19 j i := by decide
theorem det_E19 : E19.det = 1534132224 := by rw [det_eq_berk]; decide +kernel

theorem E19_blocks : ∀ a b : Fin 4, a ≠ b → ∀ x y : Fin 2,
    2 * |E19 ⟨2 * a + x, by omega⟩ ⟨2 * b + y, by omega⟩| =
      if x = y then Ch a b - Gam19 a b else Ch a b + Gam19 a b := by
  decide +kernel

theorem selector_charge : (![0, 2, -744, 0] : Fin 4 → ℤ) ⬝ᵥ ![40, 372, 1, 40] = 0 := by decide

end FinChecks
