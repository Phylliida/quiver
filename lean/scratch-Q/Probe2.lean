import Mathlib
import QuiverMutation.Basic

open Matrix

namespace ProbeQ
def pos (x : ℤ) : ℤ := max x 0
def gmutate {ι : Type*} [DecidableEq ι] (k : ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := fun i j =>
  if i = k ∨ j = k then -B i j
  else B i j + pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j)
def gmutateSeq {ι : Type*} [DecidableEq ι] (ks : List ι) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  ks.foldl (fun B k => gmutate k B) B

example (n : ℕ) (k : Fin n) (B : QuiverMutation.Mat n) : QuiverMutation.mutate k B = gmutate k B := by
  unfold QuiverMutation.mutate gmutate QuiverMutation.pos pos; rfl

-- gadget: 0..3 gadget, 4 = f, 5 = g
def gad6 (b : ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 2, 0, -2, -2, 0;
     -2, 0, 2, 0, 2, -2;
     0, -2, 0, 2, -2, 2;
     2, 0, -2, 0, 2, 0;
     2, -2, 2, -2, 0, b;
     0, 2, -2, 0, -b, 0]

theorem gad6_word0 : gmutateSeq [0, 2, 1, 3] (gad6 0) = gad6 8 := by decide

#check @Subgroup.closure_induction_left
#check @MonoidHom.eqLocus
#check @QuotientGroup.mk'_surjective
#check @Matrix.SpecialLinearGroup.coe_inv
#check @MulAction.toPermHom
#check @Equiv.permCongr
#check @Primrec.of_equiv
#check @Subgroup.mem_zpowers_iff
#check @Quotient.mk_out
#check @Quotient.out_eq
#check @Fintype.sum_prod_type
#check @Fintype.sum_sum_type
#check @Fintype.sum_bool
#check @Equiv.sum_comp
#check @Int.dvd_antisymm
#check @Finset.gcd_eq_zero_iff
#check @Int.le_of_dvd
#check @Finite.injective_iff_bijective
#check @Equiv.ofBijective
#check @Fintype.card_le_of_injective
#check @MonoidHom.prodMap
#check @MonoidHom.prod
#check @commutatorElement_def
#check @Equiv.Perm.sumCongr_apply
#check @Matrix.reindex_apply
#check @Finset.normalize_gcd
#check @Int.natAbs_dvd_natAbs
#check @Matrix.mulVec
#check @Matrix.vecMul
#check @Matrix.submatrix
#check @FreeGroup.lift.of
#check @FreeGroup.lift_of
#check @FreeGroup.of_injective
#check @Subgroup.map_le_iff_le_comap
#check @Function.update
#check @Matrix.SpecialLinearGroup.det_coe
#check @Matrix.SpecialLinearGroup.ext
#check @Equiv.Perm.mul_apply
#check @MulAction.toPerm

inductive TGen (k : ℕ) | x | t (i : Fin k) | s (i : Fin k) | pad (e : Fin 2)
  deriving DecidableEq, Fintype

example : Nontrivial (TGen 0) := ⟨⟨TGen.x, TGen.pad 0, by decide⟩⟩

example (N : ℕ) : DecidableEq (QuiverMutation.Mat N) := inferInstance
end ProbeQ
