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
#check @Matrix.det_updateRow_single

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
theorem not_unique_dim2 : IsStrictSource S4 ![5, 6, 6, 3] ∧ IsStrictSource T4 ![7, 6, 6, 3] ∧
    mutate 3 S4 = T4 ∧ ¬ ∃ π : Equiv.Perm (Fin 4), relabel π T4 = S4 := by decide

end KDesc

open KDesc
def B3 : Mat 3 := !![0, 4, -4; -4, 0, 4; 4, -4, 0]
def B5 : Mat 5 := !![0, 2, -2, 4, -4; -2, 0, 2, -2, 2; 2, -2, 0, 2, -2; -4, 2, -2, 0, 4; 4, -2, 2, -4, 0]
#eval kdSource B3
#eval kdSource (mutateSeq [0, 1, 2, 0] B3)
#eval kdDecide B3 (mutateSeq [0, 1, 2, 0] B3)
#eval kdSource B5
#eval posKer B5
