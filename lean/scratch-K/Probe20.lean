import QuiverMutation.Tang.Normalize
import Mathlib.LinearAlgebra.Matrix.Adjugate
open QuiverMutation Matrix Tang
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
def IsDesc (s : St (Fin n)) (k : Fin n) : Prop := budget s.B s.v k < 2 * s.v k
instance (s : St (Fin n)) (k : Fin n) : Decidable (IsDesc s k) := by unfold IsDesc; infer_instance
def firstDesc (s : St (Fin n)) : Option (Fin n) := (List.finRange n).find? (fun k => decide (IsDesc s k))
def descend : ℕ → St (Fin n) → St (Fin n)
  | 0, s => s
  | f + 1, s => match firstDesc s with
    | none => s
    | some k => descend f (s.mut k)

/-- Materialized states (data, not closures). -/
structure CSt (n : ℕ) where
  B : Vector (Vector ℤ n) n
  v : Vector ℤ n
def CSt.toSt (c : CSt n) : St (Fin n) := ⟨fun i j => (c.B.get i).get j, fun i => c.v.get i⟩
def CSt.ofSt (s : St (Fin n)) : CSt n := ⟨Vector.ofFn fun i => Vector.ofFn fun j => s.B i j, Vector.ofFn s.v⟩
@[simp] theorem CSt.toSt_ofSt (s : St (Fin n)) : (CSt.ofSt s).toSt = s := by
  cases s; simp [CSt.toSt, CSt.ofSt]
def cdescend : ℕ → CSt n → CSt n
  | 0, c => c
  | f + 1, c => match firstDesc c.toSt with
    | none => c
    | some k => cdescend f (CSt.ofSt (c.toSt.mut k))
theorem toSt_cdescend : ∀ (f : ℕ) (c : CSt n), (cdescend f c).toSt = descend f c.toSt
  | 0, c => rfl
  | f + 1, c => by
    simp only [cdescend, descend]
    split <;> simp_all [toSt_cdescend f]

def detN : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detN m (A.submatrix Fin.succ j.succAbove)
theorem detN_eq : ∀ (m : ℕ) (A : Mat m), detN m A = A.det
  | 0, A => by simp [detN]
  | m + 1, A => by
    rw [Matrix.det_succ_row_zero, detN]
    exact Finset.sum_congr rfl fun j _ => by rw [detN_eq m]
/-- `adjEntry B j i = adjugate B j i`. -/
def adjEntry (B : Mat n) (j i : Fin n) : ℤ := detN n (B.updateRow i (Pi.single j 1))
theorem adjEntry_eq (B : Mat n) (j i : Fin n) : adjEntry B j i = adjugate B j i := by
  rw [adjEntry, detN_eq, adjugate_apply]
def kerCol (B : Mat n) : Option (Vector ℤ n) :=
  (List.finRange n).findSome? fun i =>
    let c := Vector.ofFn fun j => adjEntry B j i
    if c.toArray.any (· ≠ 0) then some c else none
def posKer (B : Mat n) : Option (Vec n) :=
  match kerCol B with
  | none => none
  | some c =>
    if (∀ i, 0 < c.get i) ∧ B *ᵥ (fun i => c.get i) = 0 then some (fun i => c.get i)
    else if (∀ i, c.get i < 0) ∧ B *ᵥ (fun i => c.get i) = 0 then some (fun i => -c.get i) else none
def kdSource (B : Mat n) : Option (Mat n) :=
  if IsSkew B ∧ AllEven B then
    match posKer B with
    | none => none
    | some p =>
      let c := cdescend (∑ i, p i).toNat (CSt.ofSt ⟨B, p⟩)
      if IsStrictSource c.toSt.B c.toSt.v then some c.toSt.B else none
  else none
def kdMem (B : Mat n) : Bool := (kdSource B).isSome
def kdDecide (B B' : Mat n) : Bool :=
  match kdSource B, kdSource B' with
  | some S, some S' => decide (∃ π : Equiv.Perm (Fin n), relabel π S' = S)
  | _, _ => false
end KDesc
open KDesc
def B7 : Mat 7 := !![0, -2, 4, 0, 2, -2, -4; 2, 0, -4, 2, -4, -4, 4; -4, 4, 0, 4, -4, -2, 2; 0, -2, -4, 0, 2, 4, 2; -2, 4, 4, -2, 0, 0, 0; 2, 4, 2, -4, 0, 0, -4; 4, -4, -2, -2, 0, 4, 0]
def T7 : Mat 7 := !![0, 322210, -4, 48, 3998, 34, 12377148; -322210, 0, 85548, -15222, -176043984, -204480, 192; 4, -85548, 0, -12, 1124, -6, -3286186; -48, 15222, 12, 0, -16534, -4, 584818; -3998, 176043984, -1124, 16534, 0, 7676, 6762521680; -34, 204480, 6, 4, -7676, 0, 7854900; -12377148, -192, 3286186, -584818, -6762521680, -7854900, 0]
#eval kdSource T7 == some B7
#eval kdDecide (relabel (Equiv.swap 0 3) T7) B7
#eval kdDecide T7 (mutate 2 B7)
#eval kdMem (mutate 2 B7 + mutate 2 B7)
#print axioms toSt_cdescend
