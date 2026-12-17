import QuiverMutation.Plane.Core

/-! Preservation of the reverse real-root certificate in the on-wall algorithm.
The two slot calculations adapt `DyadicDescent.ginv_cross_core`. The test of
an oracle and the sign of the initial height do not enter the invariant. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b : Basis n}

lemma Basis.Inv.contact_eq (h : b.Inv U) {i j : Fin n} (lt : i < j) :
    b.contact U (b.order i) (b.order j) = gramM U b.slots i j := by
  have z : bil U (b.slots j) (b.slots i) = 0 := h.tri.lower j i lt
  change bil (U + Uᵀ) (b.slots i) (b.slots j) = bil U (b.slots i) (b.slots j)
  rw [bil_add_symm, z, add_zero]

def Adj (b : Basis n) (x y : Fin n) : Prop :=
  ∃ lo hi : Fin n, hi.val = lo.val + 1 ∧
    ((x = b.order lo ∧ y = b.order hi) ∨ (x = b.order hi ∧ y = b.order lo))

/-- An exchange at either ordering of two adjacent labels preserves both
upper unitriangularity and the reverse real-root certificate. Covers a bare
orthogonal swap (`.sub` at contact 0) and exact divisions with zero remainder. -/
theorem Basis.Inv.perform {x y : Fin n} {m : Act} (hI : b.Inv U)
    (adj : Adj b x y) (ok : m.Legal (b.contact U x y)) : (b.perform U x y m).Inv U := by
  obtain ⟨lo,hi,hlh,hxy⟩ := adj
  have hne : lo ≠ hi := fun h => by rw [h] at hlh; omega
  have hxy' : x ≠ y := by
    rcases hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun h => hne (b.order.injective h)
    · exact fun h => hne (b.order.injective h).symm
  obtain ⟨a,d,ha0,hab,hco⟩ := Act.witness ok
  obtain ⟨p,q,r,s,ct,hco'⟩ : ∃ p q r s ct, m.coeffs (b.contact U x y) = (p,q,r,s,ct) := by
    obtain ⟨p,q,r,s,ct⟩ := m.coeffs (b.contact U x y)
    exact ⟨p,q,r,s,ct,rfl⟩
  rw [hco'] at hco
  obtain ⟨E1,E2,E3,-,hDD,E6⟩ := cross_identities hco
  let T2 := crossT b.X x y p q r s
  have Tx : T2 x = p • b.X x + q • b.X y := crossT_x hxy' p q r s
  have Ty : T2 y = r • b.X x + s • b.X y := crossT_y b.X x y p q r s
  let F := b.slots
  let F' := (b.perform U x y m).slots
  have hF' (i : Fin n) : F' i = T2 (Equiv.swap x y (b.order i)) := by
    simp only [F', Basis.slots, Basis.perform, hco']; rfl
  have hz : bil U (F hi) (F lo) = 0 := hI.tri.lower hi lo (by omega)
  have hcF : bil U (F lo) (F hi) = b.contact U (b.order lo) (b.order hi) :=
    (hI.contact_eq (i := lo) (j := hi) (by omega)).symm
  have hd (i : Fin n) : bil U (F i) (F i) = 1 := hI.tri.diag i
  have hout : ∀ i, i ≠ lo → i ≠ hi → F' i = F i := by
    intro i il ih
    have hx : b.order i ≠ x := by
      rcases hxy with ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> exact b.order.injective.ne (by assumption)
    have hy : b.order i ≠ y := by
      rcases hxy with ⟨-,rfl⟩ | ⟨-,rfl⟩ <;> exact b.order.injective.ne (by assumption)
    rw [hF', Equiv.swap_apply_of_ne_of_ne hx hy]
    exact crossT_o b.X hx hy p q r s
  have hS' := fun h => cartanLike_slot (U := U) (F := F') h
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- Case A: the shorter label is on the left
    have hc : bil U (F lo) (F hi) = b.contact U (b.order lo) (b.order hi) := hcF
    have hlo : F' lo = r • F lo + s • F hi := by
      rw [hF', Equiv.swap_apply_left, Ty]; rfl
    have hhi : F' hi = p • F lo + q • F hi := by
      rw [hF', Equiv.swap_apply_right, Tx]; rfl
    have c11 : bil U (F' lo) (F' lo) = 1 := by
      rw [hlo, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E2
    have c22 : bil U (F' hi) (F' hi) = 1 := by
      rw [hhi, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E3
    have c21 : bil U (F' hi) (F' lo) = 0 := by
      rw [hhi, hlo, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E1
    have c12 : bil U (F' lo) (F' hi) = ct := by
      rw [hlo, hhi, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E6
    have htri' := pair_update_unitri hlh hI.tri hout hlo hhi c11 c22 c21
    have hSlh : ((colMat F')ᵀ * (U + Uᵀ) * colMat F') lo hi = ct := by
      rw [transpose_colMat_mul_mul_apply, bil_add_symm, c12, c21, add_zero]
    obtain ⟨r1, r2⟩ := pair_roots (hS' htri') hne ha0 hab hco hSlh
    obtain ⟨htri2, hframe2⟩ := slot_pair_step hlh hI.tri hI.frame hout hlo hhi c11 c22 c21
      (nlo := (p * s - q * r) • ((-q) • simple lo + s • simple hi))
      (nhi := (p * s - q * r) • (p • simple lo + (-r) • simple hi))
      (by rw [mulVec_smul, colMat_mulVec_comb, hlo, hhi]; ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination (F lo i) * hDD)
      (by rw [mulVec_smul, colMat_mulVec_comb, hlo, hhi]; ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination (F hi i) * hDD)
      r1 r2
    exact ⟨htri2, hframe2⟩
  · -- Case B: the shorter label is on the right
    have hc : bil U (F lo) (F hi) = b.contact U (b.order hi) (b.order lo) := by
      rw [hcF, Basis.symm]
    have hlo : F' lo = q • F lo + p • F hi := by
      rw [hF', Equiv.swap_apply_right, Tx, add_comm]; rfl
    have hhi : F' hi = s • F lo + r • F hi := by
      rw [hF', Equiv.swap_apply_left, Ty, add_comm]; rfl
    have c11 : bil U (F' lo) (F' lo) = 1 := by
      rw [hlo, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E3
    have c22 : bil U (F' hi) (F' hi) = 1 := by
      rw [hhi, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E2
    have c21 : bil U (F' hi) (F' lo) = 0 := by
      rw [hhi, hlo, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E1
    have c12 : bil U (F' lo) (F' hi) = ct := by
      rw [hlo, hhi, chi_pair (hd lo) (hd hi) hz hc]; linear_combination E6
    have htri' := pair_update_unitri hlh hI.tri hout hlo hhi c11 c22 c21
    have hShl : ((colMat F')ᵀ * (U + Uᵀ) * colMat F') hi lo = ct := by
      rw [transpose_colMat_mul_mul_apply, bil_add_symm, c12, c21, zero_add]
    obtain ⟨r1, r2⟩ := pair_roots (hS' htri') (Ne.symm hne) ha0 hab hco hShl
    obtain ⟨htri2, hframe2⟩ := slot_pair_step hlh hI.tri hI.frame hout hlo hhi c11 c22 c21
      (nlo := (p * s - q * r) • (p • simple hi + (-r) • simple lo))
      (nhi := (p * s - q * r) • ((-q) • simple hi + s • simple lo))
      (by rw [mulVec_smul, colMat_mulVec_comb, hlo, hhi]; ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination (F lo i) * hDD)
      (by rw [mulVec_smul, colMat_mulVec_comb, hlo, hhi]; ext i
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linear_combination (F hi i) * hDD)
      r2 r1
    exact ⟨htri2, hframe2⟩

/-- The geometric certificate carried by the reduction, including the original
simple vectors as real roots in the returned system. -/
def Cert (U V : Mat n) : Prop :=
  IsUnitri V ∧ (∀ i j, i < j → V i j ≤ 0) ∧
    ∃ L : Mat n, Lᵀ * V * L = U ∧ ∀ k, IsRealRoot (V + Vᵀ) (L *ᵥ simple k)

theorem Basis.Inv.finish (hI : b.Inv U) (h : ∀ i j, i ≠ j → b.contact U i j ≤ 0) :
    Cert U (gramM U b.slots) := by
  obtain ⟨L, hL, roots⟩ := hI.frame
  refine ⟨hI.tri, fun i j lt => ?_, L, ?_, fun k => ?_⟩
  · rw [← hI.contact_eq lt]
    exact h _ _ (b.order.injective.ne lt.ne)
  · rw [gramM_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc,
        hL, transpose_one, Matrix.one_mul, Matrix.mul_one]
  · have e : gramM U b.slots + (gramM U b.slots)ᵀ =
        (colMat b.slots)ᵀ * (U + Uᵀ) * colMat b.slots := by
      rw [gramM_eq, Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_mul,
        transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [e]; exact roots k

end QuiverMutation.Plane
