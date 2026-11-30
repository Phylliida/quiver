import QuiverMutation.Tang.Normalize
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open QuiverMutation Matrix Tang

#check @Matrix.adjugate_apply
#check @Matrix.exists_mulVec_eq_zero_iff
#check @finrank_eq_one_iff_of_nonzero'
#check @RingHom.map_adjugate
#check @Matrix.adjugate_submatrix_equiv_self
#check @LinearMap.finrank_le_finrank_of_injective
#check @Matrix.adjugate_transpose
#check @Matrix.adjugate_mul_distrib
#check @List.find?_some
#check @List.find?_eq_none
#check @List.mem_finRange
#check @Equiv.sum_comp
#check @Submodule.one_le_finrank_iff

namespace KDesc
variable {n : ℕ}

def AllEven (B : Mat n) : Prop := ∀ i j, Even (B i j)
instance (B : Mat n) : Decidable (AllEven B) := by unfold AllEven; infer_instance

structure IsStrictSource (B : Mat n) (v : Vec n) : Prop where
  skew : IsSkew B
  even : AllEven B
  ker : B *ᵥ v = 0
  pos : ∀ i, 0 < v i
  strict : ∀ k, 2 * v k < budget B v k

instance (B : Mat n) (v : Vec n) : Decidable (IsStrictSource B v) :=
  decidable_of_iff (IsSkew B ∧ AllEven B ∧ B *ᵥ v = 0 ∧ (∀ i, 0 < v i) ∧ ∀ k, 2 * v k < budget B v k)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

def KerDimOne (B : Mat n) : Prop :=
  Module.finrank ℚ (LinearMap.ker (B.map (Int.cast : ℤ → ℚ)).mulVecLin) = 1

def InKD (B : Mat n) : Prop := ∃ S v, IsStrictSource S v ∧ KerDimOne S ∧ MutEquiv S B

def IsDesc (s : St (Fin n)) (k : Fin n) : Prop := budget s.B s.v k < 2 * s.v k
instance (s : St (Fin n)) (k : Fin n) : Decidable (IsDesc s k) := by unfold IsDesc; infer_instance

def DescPath : List (Fin n) → St (Fin n) → Prop
  | [], _ => True
  | k :: ks, s => IsDesc s k ∧ DescPath ks (s.mut k)

def NoDesc (s : St (Fin n)) : Prop := ∀ k, ¬ IsDesc s k

def firstDesc (s : St (Fin n)) : Option (Fin n) := (List.finRange n).find? (fun k => decide (IsDesc s k))

def descend : ℕ → St (Fin n) → St (Fin n)
  | 0, s => s
  | f + 1, s => match firstDesc s with
    | none => s
    | some k => descend f (s.mut k)

def kerCol (B : Mat n) : Option (Vec n) :=
  ((List.finRange n).find? (fun i => decide (∃ j, adjugate B j i ≠ 0))).map (fun i j => adjugate B j i)

def posKer (B : Mat n) : Option (Vec n) :=
  match kerCol B with
  | none => none
  | some c => if ∀ i, 0 < c i then some c else if ∀ i, c i < 0 then some (-c) else none

def kdSource (B : Mat n) : Option (Mat n) :=
  if IsSkew B ∧ AllEven B then
    match posKer B with
    | none => none
    | some p =>
      let s := descend (∑ i, p i).toNat ⟨B, p⟩
      if IsStrictSource s.B s.v then some s.B else none
  else none

def kdMem (B : Mat n) : Bool := (kdSource B).isSome

def kdDecide (B B' : Mat n) : Bool :=
  match kdSource B, kdSource B' with
  | some S, some S' => decide (∃ π : Equiv.Perm (Fin n), relabel π S' = S)
  | _, _ => false

theorem kd_descent {S : St (Fin n)} (hS : IsStrictSource S.B S.v) (ws : List (Fin n)) :
    ∃ L : ℕ, (∀ ds, DescPath ds (S.run ws) → ds.length ≤ L) ∧
      (∀ ds, DescPath ds (S.run ws) → NoDesc ((S.run ws).run ds) →
        ds.length = L ∧ (S.run ws).run ds = S) ∧
      (∃ ds, DescPath ds (S.run ws) ∧ NoDesc ((S.run ws).run ds)) := sorry

theorem strictSource_unique_state {S : St (Fin n)} (hS : IsStrictSource S.B S.v) (ws : List (Fin n))
    (h : IsStrictSource (S.run ws).B (S.run ws).v) : S.run ws = S := sorry

theorem strictSource_unique {S S' : Mat n} {v v' : Vec n} (hS : IsStrictSource S v) (hk : KerDimOne S)
    (hS' : IsStrictSource S' v') (h : MutEquiv S S') : ∃ π : Equiv.Perm (Fin n), relabel π S' = S := sorry

theorem kdMem_iff (B : Mat n) : kdMem B = true ↔ InKD B := sorry
theorem kdDecide_iff (B B' : Mat n) : kdDecide B B' = true ↔ InKD B ∧ MutEquiv B B' := sorry

theorem kerDimOne_iff {B : Mat n} (hB : IsSkew B) {v : Vec n} (hv : B *ᵥ v = 0) (hv0 : v ≠ 0) :
    KerDimOne B ↔ adjugate B ≠ 0 := sorry

theorem adjugate_gmutate {B : Mat n} (hB : IsSkew B) (k : Fin n) :
    adjugate (mutate k B) = Fmat k B * adjugate B * (Fmat k B)ᵀ := sorry

def S4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 4, 2; 6, -4, 0, -2; 0, -2, 2, 0]
def T4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 8, -2; 6, -8, 0, 2; 0, 2, -2, 0]



def memoVec (v : Vec n) : Vec n :=
  let a : Array ℤ := Array.ofFn v
  fun i => a[i.val]'(by simp [a])
def memoMat (B : Mat n) : Mat n :=
  let a : Array (Array ℤ) := Array.ofFn fun i => Array.ofFn fun j => B i j
  fun i j => (a[i.val]'(by simp [a]))[j.val]'(by simp [a])
theorem memoVec_eq (v : Vec n) : memoVec v = v := by funext i; simp [memoVec]
theorem memoMat_eq (B : Mat n) : memoMat B = B := by funext i j; simp [memoMat]
def memoSt (s : St (Fin n)) : St (Fin n) := ⟨memoMat s.B, memoVec s.v⟩
def descendM : ℕ → St (Fin n) → St (Fin n)
  | 0, s => s
  | f + 1, s => match firstDesc s with
    | none => s
    | some k => descendM f (memoSt (s.mut k))
def detL : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detL m (memoMat (A.submatrix Fin.succ j.succAbove))
theorem detL_eq : ∀ (m : ℕ) (A : Mat m), detL m A = A.det
  | 0, A => by simp [detL]
  | m + 1, A => by
    rw [Matrix.det_succ_row_zero, detL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [memoMat_eq, detL_eq m]
def adjL (B : Mat n) : Mat n := fun i j => detL n (memoMat (B.updateRow j (Pi.single i 1)))
theorem adjL_eq (B : Mat n) : adjL B = adjugate B := by
  funext i j; rw [adjL, memoMat_eq, detL_eq, Matrix.adjugate_apply]
def kerColM (B : Mat n) : Option (Vec n) :=
  let A := memoMat (adjL B)
  ((List.finRange n).find? (fun i => decide (∃ j, A j i ≠ 0))).map (fun i => memoVec (fun j => A j i))
def posKerM (B : Mat n) : Option (Vec n) :=
  match kerColM B with
  | none => none
  | some c => if ∀ i, 0 < c i then some c else if ∀ i, c i < 0 then some (-c) else none
def kdSourceM (B : Mat n) : Option (Mat n) :=
  if IsSkew B ∧ AllEven B then
    match posKerM B with
    | none => none
    | some p =>
      let s := descendM (∑ i, p i).toNat ⟨B, p⟩
      if IsStrictSource s.B s.v then some s.B else none
  else none
def kdDecideM (B B' : Mat n) : Bool :=
  match kdSourceM B, kdSourceM B' with
  | some S, some S' => decide (∃ π : Equiv.Perm (Fin n), relabel π S' = S)
  | _, _ => false
end KDesc
open KDesc
def B7 : Mat 7 := !![0, -2, 4, 0, 2, -2, -4; 2, 0, -4, 2, -4, -4, 4; -4, 4, 0, 4, -4, -2, 2; 0, -2, -4, 0, 2, 4, 2; -2, 4, 4, -2, 0, 0, 0; 2, 4, 2, -4, 0, 0, -4; 4, -4, -2, -2, 0, 4, 0]
def T7 : Mat 7 := !![0, 322210, -4, 48, 3998, 34, 12377148; -322210, 0, 85548, -15222, -176043984, -204480, 192; 4, -85548, 0, -12, 1124, -6, -3286186; -48, 15222, 12, 0, -16534, -4, 584818; -3998, 176043984, -1124, 16534, 0, 7676, 6762521680; -34, 204480, 6, 4, -7676, 0, 7854900; -12377148, -192, 3286186, -584818, -6762521680, -7854900, 0]
set_option profiler true in
#eval detL 7 T7
set_option profiler true in
#eval posKerM T7
set_option profiler true in
#eval kdSourceM T7 == some B7
set_option profiler true in
#eval adjL T7 0 0
set_option profiler true in
#eval kdDecideM (relabel (Equiv.swap 0 3) T7) B7
