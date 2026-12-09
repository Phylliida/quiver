import QuiverMutation.FinChecks.Transport
import QuiverMutation.FinChecks.TableTennis

/-!
# The five-vertex register `P₅` (wiki INVARIANTS C4, CONSTRUCTIONS "P₅")

`docs/kernel-descent/register5_check.py`; `prover-logs/improved-gadget-3.txt` lines 4301–4797.

* `ker_P5`: `P₅ v = 0 ⟺ v = (x,x,y,z,y+z)` (corank 3); `P5_v0`, `budget_v0`: the kernel vector
  `v₀ = (1,1,1,1,2)` with strict budgets.
* `opA_restores`, `opB_restores`, `opC_restores`: the operations `A = 12·(12)`, `B = 35·(35)`, `C = 45·(45)`
  restore `P₅`; `opA_kernel` etc.: their kernel actions `R_A, R_B, R_C`.
* `run_wU`, `run_wV`: the words `w_U = 12351235`, `w_V = 12451245` restore the labelled `P₅` and transport the
  kernel vector `(x,x,y,z,y+z)` by `R_U`, `R_V`, for **all** `x y z`; `run_wU_v0`: `v₀ ↦ (379,379,2209,1,2210)`.
* `Qform_RU`, `Qform_RV`, `Qform_one`, `Qform_eq`, `signature_D`: the Lorentzian form
  `Q = 2x²+2y²+2z²−12xy−12xz+2yz` (signature `(2,1)`) is invariant, value `−16` at `(1,1,1)`.
* `register5_free`: `R_U`, `R_V` generate a free group of rank two (table tennis with the three conjugate
  reflections `J₁ = R_A`, `J₂ = R_B R_A R_B`, `J₃ = R_C R_A R_C`, whose normals have Gram entries `−34`).
* `register5_faithful`: words in `w_U`, `w_V` and their reverses act on the kernel faithfully as `F₂`.
-/

namespace FinChecks

open QuiverMutation Matrix

/-- The register `P₅`. -/
def P5 : Mat 5 := !![0, 0, 6, 6, -6; 0, 0, -6, -6, 6; -6, 6, 0, 0, 0; -6, 6, 0, 0, 0; 6, -6, 0, 0, 0]

/-- The kernel coordinates: `(x,y,z) ↦ (x,x,y,z,y+z)`. -/
def E5 : Matrix (Fin 5) (Fin 3) ℤ := !![1, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1; 0, 1, 1]

def v0 : Vec 5 := ![1, 1, 1, 1, 2]

def wU : List (Fin 5) := [0, 1, 2, 4, 0, 1, 2, 4]
def wV : List (Fin 5) := [0, 1, 3, 4, 0, 1, 3, 4]

def RU : Matrix (Fin 3) (Fin 3) ℤ := !![-35, 204, 210; -204, 1189, 1224; 0, 0, 1]
def RV : Matrix (Fin 3) (Fin 3) ℤ := !![-35, 210, 204; 0, 1, 0; -204, 1224, 1189]

def RA : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 6, 6; 0, 1, 0; 0, 0, 1]
def RB : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 6, -1, -1; 0, 0, 1]
def RC : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 6, -1, -1]

/-- The Lorentzian form. -/
def D5 : Matrix (Fin 3) (Fin 3) ℤ := !![2, -6, -6; -6, 2, 1; -6, 1, 2]

lemma isSkew_P5 : IsSkew P5 := by decide

theorem P5_v0 : P5 *ᵥ v0 = 0 := by decide

theorem P5_E5 : P5 * E5 = 0 := by decide

/-- Corank three: the kernel of `P₅` is exactly `{(x,x,y,z,y+z)}`. -/
theorem ker_P5 (v : Vec 5) : P5 *ᵥ v = 0 ↔ ∃ t : Fin 3 → ℤ, v = E5 *ᵥ t := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp [P5, mulVec, dotProduct, Fin.sum_univ_five] at h0 h2
    refine ⟨![v 0, v 2, v 3], ?_⟩
    funext i
    fin_cases i <;> simp [E5, mulVec, dotProduct, Fin.sum_univ_three] <;> omega
  · rintro ⟨t, rfl⟩
    rw [mulVec_mulVec, P5_E5, zero_mulVec]

theorem E5_injective : Function.Injective (E5 *ᵥ ·) := by
  intro s t h
  have h0 := congrFun h 0; have h2 := congrFun h 2; have h3 := congrFun h 3
  simp [E5, mulVec, dotProduct, Fin.sum_univ_three] at h0 h2 h3
  funext i; fin_cases i <;> simp [h0, h2, h3]

/-- Every budget at `v₀` is strict: `S_k(P₅, v₀) > 2 v₀(k)` (budgets `(12,12,6,6,6)`). -/
theorem budget_v0 (k : Fin 5) : 2 * v0 k < Tang.budget P5 v0 k := by
  fin_cases k <;> decide

/-! ### The three operations -/

theorem opA_restores : relabel (Equiv.swap 0 1) (mutateSeq [0, 1] P5) = P5 := by decide
theorem opB_restores : relabel (Equiv.swap 2 4) (mutateSeq [2, 4] P5) = P5 := by decide
theorem opC_restores : relabel (Equiv.swap 3 4) (mutateSeq [3, 4] P5) = P5 := by decide

/-- Kernel action of `A`: transport along `12`, then relabel. -/
theorem opA_kernel (t : Fin 3 → ℤ) :
    (fun i => (Tang.St.run [0, 1] ⟨P5, E5 *ᵥ t⟩).v (Equiv.swap 0 1 i)) = E5 *ᵥ (RA *ᵥ t) := by
  rw [run_eq _ _ isSkew_P5, mulVec_mulVec, mulVec_mulVec]
  have : (TM [0, 1] P5 * E5).submatrix (Equiv.swap (0 : Fin 5) 1) id = E5 * RA := by decide +kernel
  rw [← this]; rfl

theorem opB_kernel (t : Fin 3 → ℤ) :
    (fun i => (Tang.St.run [2, 4] ⟨P5, E5 *ᵥ t⟩).v (Equiv.swap 2 4 i)) = E5 *ᵥ (RB *ᵥ t) := by
  rw [run_eq _ _ isSkew_P5, mulVec_mulVec, mulVec_mulVec]
  have : (TM [2, 4] P5 * E5).submatrix (Equiv.swap (2 : Fin 5) 4) id = E5 * RB := by decide +kernel
  rw [← this]; rfl

theorem opC_kernel (t : Fin 3 → ℤ) :
    (fun i => (Tang.St.run [3, 4] ⟨P5, E5 *ᵥ t⟩).v (Equiv.swap 3 4 i)) = E5 *ᵥ (RC *ᵥ t) := by
  rw [run_eq _ _ isSkew_P5, mulVec_mulVec, mulVec_mulVec]
  have : (TM [3, 4] P5 * E5).submatrix (Equiv.swap (3 : Fin 5) 4) id = E5 * RC := by decide +kernel
  rw [← this]; rfl

/-! ### The restoring words `w_U`, `w_V` -/

theorem TM_wU : TM wU P5 * E5 = E5 * RU := by decide +kernel
theorem TM_wV : TM wV P5 * E5 = E5 * RV := by decide +kernel
theorem mutateSeq_wU : mutateSeq wU P5 = P5 := by decide +kernel
theorem mutateSeq_wV : mutateSeq wV P5 = P5 := by decide +kernel

/-- `w_U` restores the labelled `P₅` and transports `(x,x,y,z,y+z)` by `R_U`, for all `x y z`. -/
theorem run_wU (t : Fin 3 → ℤ) : Tang.St.run wU ⟨P5, E5 *ᵥ t⟩ = ⟨P5, E5 *ᵥ (RU *ᵥ t)⟩ := by
  rw [run_eq _ _ isSkew_P5, mutateSeq_wU, mulVec_mulVec, TM_wU, ← mulVec_mulVec]

theorem run_wV (t : Fin 3 → ℤ) : Tang.St.run wV ⟨P5, E5 *ᵥ t⟩ = ⟨P5, E5 *ᵥ (RV *ᵥ t)⟩ := by
  rw [run_eq _ _ isSkew_P5, mutateSeq_wV, mulVec_mulVec, TM_wV, ← mulVec_mulVec]

theorem run_wU_v0 : Tang.St.run wU ⟨P5, v0⟩ = ⟨P5, ![379, 379, 2209, 1, 2210]⟩ := by
  have : v0 = E5 *ᵥ ![1, 1, 1] := by decide
  rw [this, run_wU]; congr 1; decide

theorem run_wV_v0 : Tang.St.run wV ⟨P5, v0⟩ = ⟨P5, ![379, 379, 1, 2209, 2210]⟩ := by
  have : v0 = E5 *ᵥ ![1, 1, 1] := by decide
  rw [this, run_wV]; congr 1; decide

/-- The reversed words transport by the inverse matrices. -/
theorem TM_wU_rev : TM wU.reverse P5 * E5 = E5 * RU.adjugate := by decide +kernel
theorem TM_wV_rev : TM wV.reverse P5 * E5 = E5 * RV.adjugate := by decide +kernel
theorem mutateSeq_wU_rev : mutateSeq wU.reverse P5 = P5 := by decide +kernel
theorem mutateSeq_wV_rev : mutateSeq wV.reverse P5 = P5 := by decide +kernel

/-! ### The Lorentzian form -/

/-- `Q(t) = tᵀ D t`. -/
def Qform (t : Fin 3 → ℤ) : ℤ := t ⬝ᵥ (D5 *ᵥ t)

theorem Qform_eq (t : Fin 3 → ℤ) :
    Qform t = 2 * t 0 ^ 2 + 2 * t 1 ^ 2 + 2 * t 2 ^ 2 - 12 * t 0 * t 1 - 12 * t 0 * t 2
      + 2 * t 1 * t 2 := by
  simp [Qform, D5, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem Qform_one : Qform ![1, 1, 1] = -16 := by decide

theorem D5_RU : RUᵀ * D5 * RU = D5 := by decide
theorem D5_RV : RVᵀ * D5 * RV = D5 := by decide

theorem Qform_RU (t : Fin 3 → ℤ) : Qform (RU *ᵥ t) = Qform t := by
  simp [Qform, RU, D5, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem Qform_RV (t : Fin 3 → ℤ) : Qform (RV *ᵥ t) = Qform t := by
  simp [Qform, RV, D5, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Signature `(2,1)`: an invertible change of basis diagonalizes `D` as `diag(2, −16, 528)`. -/
theorem signature_D : (!![1, 3, 3; 0, 1, 17; 0, 0, -16] : Matrix (Fin 3) (Fin 3) ℤ)ᵀ * D5 *
    !![1, 3, 3; 0, 1, 17; 0, 0, -16] = Matrix.diagonal ![2, -16, 528] ∧
    (!![1, 3, 3; 0, 1, 17; 0, 0, -16] : Matrix (Fin 3) (Fin 3) ℤ).det = -16 := by
  constructor
  · decide
  · simp [Matrix.det_fin_three]

/-! ### `R_U`, `R_V` generate a free group -/

/-- The three conjugate reflections `J₁ = R_A`, `J₂ = R_B R_A R_B`, `J₃ = R_C R_A R_C`. -/
def J1 : Matrix (Fin 3) (Fin 3) ℤ := RA
def J2 : Matrix (Fin 3) (Fin 3) ℤ := !![35, -6, 0; 204, -35, 0; 0, 0, 1]
def J3 : Matrix (Fin 3) (Fin 3) ℤ := !![35, 0, -6; 0, 1, 0; 204, 0, -35]

theorem J2_eq : J2 = RB * RA * RB := by decide
theorem J3_eq : J3 = RC * RA * RC := by decide
/-- `U = ABAB` (operations applied left to right): `R_U = J₂ J₁`. -/
theorem RU_eq : RU = J2 * J1 := by decide
theorem RV_eq : RV = J3 * J1 := by decide
theorem J1_sq : J1 * J1 = 1 := by decide

/-- The normals `α₁ = (1,0,0)`, `α₂ = (1,6,0)`, `α₃ = (1,0,6)` (rows). -/
def normals : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 1, 6, 0; 1, 0, 6]

/-- Their Gram matrix has off-diagonal entries `−34`. -/
theorem gram_normals : normals * D5 * normalsᵀ = !![2, -34, -34; -34, 2, -34; -34, -34, 2] := by
  decide

/-- Evaluation coordinates `p_i = α_iᵀ D t`. -/
def Amat : Matrix (Fin 3) (Fin 3) ℤ := normals * D5

/-- The action of a reflection `J_i` in evaluation coordinates: `p_i ↦ −p_i`, `p_j ↦ p_j + 34 p_i`. -/
def sig (i : Fin 3) (p : Fin 3 → ℤ) : Fin 3 → ℤ := fun j => if j = i then -p i else p j + 34 * p i

def sigM (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := fun j k =>
  if j = i then (if k = i then -1 else 0) else (if k = j then 1 else 0) + (if k = i then 34 else 0)

lemma sigM_mulVec (i : Fin 3) (p : Fin 3 → ℤ) : sigM i *ᵥ p = sig i p := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [sigM, sig, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

def Jm (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := ![J1, J2, J3] i

theorem Amat_J (i : Fin 3) : Amat * Jm i = sigM i * Amat := by
  fin_cases i <;> decide

lemma p_J (i : Fin 3) (t : Fin 3 → ℤ) : Amat *ᵥ (Jm i *ᵥ t) = sig i (Amat *ᵥ t) := by
  rw [mulVec_mulVec, Amat_J, ← mulVec_mulVec, sigM_mulVec]

/-- The ping-pong regions `S_i = {p_i < 0, p_j > −p_i (j ≠ i)}`. -/
def SS (p : Fin 3 → ℤ) : Fin 3 → Prop :=
  ![p 0 < 0 ∧ -p 0 < p 1 ∧ -p 0 < p 2, p 1 < 0 ∧ -p 1 < p 0 ∧ -p 1 < p 2,
    p 2 < 0 ∧ -p 2 < p 0 ∧ -p 2 < p 1]

/-- The action of `SL₃(ℤ)` on integer vectors. -/
instance slAct : MulAction (SpecialLinearGroup (Fin 3) ℤ) (Fin 3 → ℤ) where
  smul g v := (g : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
  one_smul v := by
    show ((1 : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v = v
    simp
  mul_smul g h v := by
    show ((g * h : SpecialLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v =
      (g : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ ((h : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v)
    rw [mulVec_mulVec]; rfl

lemma sl_smul (g : SpecialLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    g • v = (g : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v := rfl

def gU : SpecialLinearGroup (Fin 3) ℤ := ⟨RU, by decide⟩
def gV : SpecialLinearGroup (Fin 3) ℤ := ⟨RV, by decide⟩
def gUi : SpecialLinearGroup (Fin 3) ℤ := ⟨J1 * J2, by decide⟩
def gVi : SpecialLinearGroup (Fin 3) ℤ := ⟨J1 * J3, by decide⟩

lemma gU_inv : gU⁻¹ = gUi := inv_eq_of_mul_eq_one_right (Subtype.ext (by decide))
lemma gV_inv : gV⁻¹ = gVi := inv_eq_of_mul_eq_one_right (Subtype.ext (by decide))

/-- The representation of `F₂` on the kernel coordinates by `R_U`, `R_V`. -/
def regRep : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 3) ℤ := FreeGroup.lift ![gU, gV]

/-- Attracting sets: `P_U = S₂`, `P_V = S₃`, `N_U = J₁ S₂`, `N_V = J₁ S₃` (1-based indices). -/
def ppP : Fin 2 → Set (Fin 3 → ℤ) := ![{t | SS (Amat *ᵥ t) 1}, {t | SS (Amat *ᵥ t) 2}]
def ppN : Fin 2 → Set (Fin 3 → ℤ) :=
  ![{t | SS (Amat *ᵥ (J1 *ᵥ t)) 1}, {t | SS (Amat *ᵥ (J1 *ᵥ t)) 2}]

lemma pJ1 (t : Fin 3 → ℤ) : Amat *ᵥ (J1 *ᵥ t) = sig 0 (Amat *ᵥ t) := p_J 0 t
lemma pJ2 (t : Fin 3 → ℤ) : Amat *ᵥ (J2 *ᵥ t) = sig 1 (Amat *ᵥ t) := p_J 1 t
lemma pJ3 (t : Fin 3 → ℤ) : Amat *ᵥ (J3 *ᵥ t) = sig 2 (Amat *ᵥ t) := p_J 2 t

lemma smul_gU (t : Fin 3 → ℤ) : gU • t = J2 *ᵥ (J1 *ᵥ t) := by
  rw [sl_smul]; show RU *ᵥ t = _; rw [RU_eq, mulVec_mulVec]
lemma smul_gV (t : Fin 3 → ℤ) : gV • t = J3 *ᵥ (J1 *ᵥ t) := by
  rw [sl_smul]; show RV *ᵥ t = _; rw [RV_eq, mulVec_mulVec]
lemma J1_smul_gUi (t : Fin 3 → ℤ) : J1 *ᵥ (gU⁻¹ • t) = J2 *ᵥ t := by
  rw [gU_inv, sl_smul]; show J1 *ᵥ ((J1 * J2) *ᵥ t) = _
  rw [mulVec_mulVec, ← Matrix.mul_assoc, J1_sq, Matrix.one_mul]
lemma J1_smul_gVi (t : Fin 3 → ℤ) : J1 *ᵥ (gV⁻¹ • t) = J3 *ᵥ t := by
  rw [gV_inv, sl_smul]; show J1 *ᵥ ((J1 * J3) *ᵥ t) = _
  rw [mulVec_mulVec, ← Matrix.mul_assoc, J1_sq, Matrix.one_mul]

/-- **C4: the two restoring words generate `F₂`.** -/
theorem regRep_injective : Function.Injective regRep := by
  apply injective_lift_of_table_tennis ![gU, gV] ppP ppN
  · intro i
    fin_cases i
    · exact ⟨![-1, -8, -3], by
        simp [ppP, SS, Amat, normals, D5, mulVec, dotProduct, Fin.sum_univ_three]⟩
    · exact ⟨![-1, -5, -6], by
        simp [ppP, SS, Amat, normals, D5, mulVec, dotProduct, Fin.sum_univ_three]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      exact Set.disjoint_left.mpr fun v h1 h2 => by simp [ppP, SS] at h1 h2; omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      exact Set.disjoint_left.mpr fun v h1 h2 => by
        simp [ppN, SS] at h1 h2; omega
  · intro i j
    fin_cases i <;> fin_cases j <;>
      exact Set.disjoint_left.mpr fun v h1 h2 => by
        simp only [ppP, ppN, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Set.mem_setOf_eq, pJ1] at h1 h2
        simp [SS, sig] at h1 h2; omega
  · intro i v hv hvN
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_union, ppP, ppN, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_setOf_eq, pJ1] at hv
    fin_cases i
    · change ¬ SS (Amat *ᵥ (J1 *ᵥ v)) 1 at hvN
      change SS (Amat *ᵥ (gU • v)) 1
      rw [pJ1] at hvN
      rw [smul_gU, pJ2, pJ1]
      simp [SS, sig] at hv hvN ⊢; omega
    · change ¬ SS (Amat *ᵥ (J1 *ᵥ v)) 2 at hvN
      change SS (Amat *ᵥ (gV • v)) 2
      rw [pJ1] at hvN
      rw [smul_gV, pJ3, pJ1]
      simp [SS, sig] at hv hvN ⊢; omega
  · intro i v hv hvP
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_union, ppP, ppN, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_setOf_eq, pJ1] at hv
    fin_cases i
    · change ¬ SS (Amat *ᵥ v) 1 at hvP
      change SS (Amat *ᵥ (J1 *ᵥ (gU⁻¹ • v))) 1
      rw [J1_smul_gUi, pJ2]
      simp [SS, sig] at hv hvP ⊢; omega
    · change ¬ SS (Amat *ᵥ v) 2 at hvP
      change SS (Amat *ᵥ (J1 *ᵥ (gV⁻¹ • v))) 2
      rw [J1_smul_gVi, pJ3]
      simp [SS, sig] at hv hvP ⊢; omega

/-! ### The faithful `F₂` action of the restoring words on the kernel -/

/-- The mutation word of a letter: `w_U`, `w_U` reversed, `w_V`, `w_V` reversed. -/
def lw5 (l : Fin 2 × Bool) : List (Fin 5) :=
  if l.1 = 0 then (if l.2 then wU else wU.reverse) else (if l.2 then wV else wV.reverse)

/-- The mutation word of `g ∈ F₂` (last letter first, so that the induced map is `regRep g`). -/
def mword5 (g : FreeGroup (Fin 2)) : List (Fin 5) := ((FreeGroup.toWord g).reverse.map lw5).flatten

def lgen5 (l : Fin 2 × Bool) : SpecialLinearGroup (Fin 3) ℤ := cond l.2 (![gU, gV] l.1) (![gU, gV] l.1)⁻¹

lemma run_append {n : ℕ} (ks ls : List (Fin n)) (s : Tang.St (Fin n)) :
    Tang.St.run (ks ++ ls) s = Tang.St.run ls (Tang.St.run ks s) := by
  simp [Tang.St.run, List.foldl_append]

theorem run_wU_rev (t : Fin 3 → ℤ) :
    Tang.St.run wU.reverse ⟨P5, E5 *ᵥ t⟩ = ⟨P5, E5 *ᵥ (RU.adjugate *ᵥ t)⟩ := by
  rw [run_eq _ _ isSkew_P5, mutateSeq_wU_rev, mulVec_mulVec, TM_wU_rev, ← mulVec_mulVec]

theorem run_wV_rev (t : Fin 3 → ℤ) :
    Tang.St.run wV.reverse ⟨P5, E5 *ᵥ t⟩ = ⟨P5, E5 *ᵥ (RV.adjugate *ᵥ t)⟩ := by
  rw [run_eq _ _ isSkew_P5, mutateSeq_wV_rev, mulVec_mulVec, TM_wV_rev, ← mulVec_mulVec]

lemma run_lw5 (l : Fin 2 × Bool) (t : Fin 3 → ℤ) :
    Tang.St.run (lw5 l) ⟨P5, E5 *ᵥ t⟩ = ⟨P5, E5 *ᵥ ((lgen5 l : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ t)⟩ := by
  obtain ⟨i, b⟩ := l
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals cases b
  · rw [show lw5 (0, false) = wU.reverse from rfl, run_wU_rev]
    simp [lgen5, gU, Matrix.SpecialLinearGroup.coe_inv]
  · rw [show lw5 (0, true) = wU from rfl, run_wU]; rfl
  · rw [show lw5 (1, false) = wV.reverse from rfl, run_wV_rev]
    simp [lgen5, gV, Matrix.SpecialLinearGroup.coe_inv]
  · rw [show lw5 (1, true) = wV from rfl, run_wV]; rfl

lemma run_letters (L : List (Fin 2 × Bool)) (t : Fin 3 → ℤ) :
    Tang.St.run ((L.reverse.map lw5).flatten) ⟨P5, E5 *ᵥ t⟩ =
      ⟨P5, E5 *ᵥ (((L.map lgen5).prod : SpecialLinearGroup (Fin 3) ℤ) *ᵥ t)⟩ := by
  induction L with
  | nil => simp [Tang.St.run]
  | cons l L ih =>
    rw [List.reverse_cons, List.map_append, List.flatten_append, run_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
    exact run_lw5 l _

/-- The mutation word of `g` restores `P₅` and transports the kernel vector `(x,x,y,z,y+z)` by `regRep g`. -/
theorem run_mword5 (g : FreeGroup (Fin 2)) (t : Fin 3 → ℤ) :
    Tang.St.run (mword5 g) ⟨P5, E5 *ᵥ t⟩ =
      ⟨P5, E5 *ᵥ ((regRep g : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ t)⟩ := by
  rw [mword5, run_letters]
  congr 4
  conv_rhs => rw [← FreeGroup.mk_toWord (x := g)]
  rw [regRep, FreeGroup.lift_mk]
  rfl

/-- **P₅ register (C4).** Two elements of `F₂` give mutation words (built from `w_U`, `w_V` and their
reverses) with the same kernel transport on every kernel vector of `P₅` iff they are equal: the restoring
words act on `ker P₅` as a faithful free group of rank two. -/
theorem register5_faithful (g h : FreeGroup (Fin 2)) :
    (∀ v : Vec 5, P5 *ᵥ v = 0 → Tang.St.run (mword5 g) ⟨P5, v⟩ = Tang.St.run (mword5 h) ⟨P5, v⟩)
      ↔ g = h := by
  constructor
  · intro H
    apply regRep_injective
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro t
    have := H (E5 *ᵥ t) ((ker_P5 _).mpr ⟨t, rfl⟩)
    rw [run_mword5, run_mword5] at this
    simp only [Tang.St.mk.injEq, true_and] at this
    simpa [Matrix.toLin'_apply] using E5_injective this
  · rintro rfl _ _
    rfl

end FinChecks
