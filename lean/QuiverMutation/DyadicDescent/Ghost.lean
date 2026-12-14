import QuiverMutation.DyadicDescent.Int
import QuiverMutation.ST.Prelim
import QuiverMutation.CoxeterPow
import QuiverMutation.Reflections

/-!
# Ghost vectors: generic linear algebra (`DESCENT-PROOF.md` §3)

Generic facts used by the ghost invariant:

* `bil_lin2l`, `bil_lin2r`: bilinearity for two-term combinations;
* `pair_update_unitri`: replacing the vectors at two adjacent slots `lo, hi = lo + 1` of a family with upper
  unitriangular Euler Gram matrix by combinations of themselves keeps the Gram matrix upper unitriangular,
  provided the new pair is itself triangular with unit diagonal;
* `realRoot_transport`: if `P' N = P` and `N` sends simple vectors to real roots of `P'ᵀ S P'`, then `N` sends
  real roots of `Pᵀ S P` to real roots of `P'ᵀ S P'`;
* `realRoot_reflect`: real roots are closed under the reflection in a real root;
* `cross_identities`, `pair_roots`: the coefficients of `cross` give a triangular unit pair, and the old pair
  in the new coordinates consists of real roots (ordinary step: `η s_u v'`; division: the strings
  `(m+1)u' + mv'`, `mu' + (m+1)v'`).
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ}

lemma bil_lin2l (S : Mat n) (p q : ℤ) (x y z : Vec n) :
    bil S (p • x + q • y) z = p * bil S x z + q * bil S y z := by
  simp only [bil, add_dotProduct, smul_dotProduct, smul_eq_mul]

lemma bil_lin2r (S : Mat n) (p q : ℤ) (x y z : Vec n) :
    bil S z (p • x + q • y) = p * bil S z x + q * bil S z y := by
  simp only [bil, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma bil_add_symm (U : Mat n) (x y : Vec n) : bil (U + Uᵀ) x y = bil U x y + bil U y x := by
  simp only [bil, add_mulVec, dotProduct_add]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, transpose_transpose]

/-- The Euler Gram matrix of a slot family. -/
def gramM (U : Mat n) (F : Fin n → Vec n) : Mat n := Matrix.of fun a b => bil U (F a) (F b)

lemma gramM_eq (U : Mat n) (F : Fin n → Vec n) : gramM U F = (colMat F)ᵀ * U * colMat F := by
  ext a b; rw [transpose_colMat_mul_mul_apply]; rfl

/-- Replacing two adjacent slots by a triangular unit pair of combinations keeps the Gram matrix upper
unitriangular. -/
theorem pair_update_unitri {U : Mat n} {F F' : Fin n → Vec n} {lo hi : Fin n} (hlh : hi.val = lo.val + 1)
    (hF : IsUnitri (gramM U F)) (hout : ∀ a, a ≠ lo → a ≠ hi → F' a = F a)
    {m1 m2 m3 m4 : ℤ} (hlo : F' lo = m1 • F lo + m2 • F hi) (hhi : F' hi = m3 • F lo + m4 • F hi)
    (h11 : bil U (F' lo) (F' lo) = 1) (h22 : bil U (F' hi) (F' hi) = 1)
    (h21 : bil U (F' hi) (F' lo) = 0) : IsUnitri (gramM U F') := by
  have hl : ∀ a b, b < a → bil U (F a) (F b) = 0 := fun a b h => by
    have := hF.lower a b h; simpa [gramM] using this
  have hd : ∀ a, bil U (F a) (F a) = 1 := fun a => by
    have := hF.diag a; simpa [gramM] using this
  have hne : lo ≠ hi := fun h => by rw [h] at hlh; omega
  constructor
  · intro a
    simp only [gramM, Matrix.of_apply]
    by_cases ha : a = lo
    · subst ha; exact h11
    by_cases hb : a = hi
    · subst hb; exact h22
    rw [hout a ha hb]; exact hd a
  · intro a b hba
    simp only [gramM, Matrix.of_apply]
    have hlt : ∀ x y : Fin n, x < y ↔ x.val < y.val := fun _ _ => Iff.rfl
    by_cases ha : a = lo ∨ a = hi
    · by_cases hb : b = lo ∨ b = hi
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd hba (lt_irrefl _)
        · rw [hlt] at hba; omega
        · exact h21
        · exact absurd hba (lt_irrefl _)
      · push Not at hb
        rw [hout b hb.1 hb.2]
        have hblo : b < lo := by
          rcases ha with rfl | rfl
          · exact hba
          · rw [hlt] at hba ⊢
            have : b.val ≠ lo.val := fun h => hb.1 (Fin.ext h)
            omega
        have hbhi : b < hi := by rw [hlt] at hblo ⊢; omega
        rcases ha with rfl | rfl
        · rw [hlo, bil_lin2l, hl _ _ hblo, hl _ _ hbhi]; ring
        · rw [hhi, bil_lin2l, hl _ _ hblo, hl _ _ hbhi]; ring
    · push Not at ha
      rw [hout a ha.1 ha.2]
      by_cases hb : b = lo ∨ b = hi
      · have halo : hi < a := by
          rcases hb with rfl | rfl
          · rw [hlt] at hba ⊢
            have : a.val ≠ hi.val := fun h => ha.2 (Fin.ext h)
            omega
          · exact hba
        have halo' : lo < a := by rw [hlt] at halo ⊢; omega
        rcases hb with rfl | rfl
        · rw [hlo, bil_lin2r, hl _ _ halo', hl _ _ halo]; ring
        · rw [hhi, bil_lin2r, hl _ _ halo', hl _ _ halo]; ring
      · push Not at hb
        rw [hout b hb.1 hb.2]; exact hl a b hba

/-- Real roots are closed under the reflection in a real root. -/
lemma realRoot_reflect {S : Mat n} (hS : IsCartanLike S) {r y : Vec n} (hr : IsRealRoot S r)
    (hy : IsRealRoot S y) : IsRealRoot S (reflMat S r *ᵥ y) :=
  (IsRealRoot.reflMat_isW hS hr).isRealRoot hy

/-- **Transport of real roots** along a change of basis `P' N = P`. -/
theorem realRoot_transport {S P P' N : Mat n} (hPN : P' * N = P) (hS' : IsCartanLike (P'ᵀ * S * P'))
    (hN : ∀ i, IsRealRoot (P'ᵀ * S * P') (N *ᵥ simple i)) {x : Vec n}
    (hx : IsRealRoot (Pᵀ * S * P) x) : IsRealRoot (P'ᵀ * S * P') (N *ᵥ x) := by
  have hiso : ∀ u v, bil (Pᵀ * S * P) u v = bil (P'ᵀ * S * P') (N *ᵥ u) (N *ᵥ v) := fun u v => by
    rw [← bil_mulVec_mulVec, ← bil_mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hPN]
  induction hx with
  | simple i => exact hN i
  | reflect i v ih =>
    rw [reflMat_mulVec, mulVec_sub, mulVec_smul, hiso, ← reflMat_mulVec]
    exact realRoot_reflect hS' (hN i) ih

/-! ### The coefficients of `cross` -/

/-- Identities of the coefficients `(p, q, r, s, contact)` of a crossing (division needs `c = 2`). -/
lemma cross_identities {a b c p q r s ct : ℤ} (hco : crossCoeffs a b c = (p, q, r, s, ct)) :
    p * r + p * s * c + q * s = 0 ∧ r * r + r * s * c + s * s = 1 ∧ p * p + p * q * c + q * q = 1 ∧
      2 * p * r + (p * s + q * r) * c + 2 * q * s = ct ∧ (p * s - q * r) * (p * s - q * r) = 1 ∧
      p * r + q * r * c + q * s = ct := by
  unfold crossCoeffs at hco
  split_ifs at hco with hd hη
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    obtain ⟨rfl, -⟩ := hd
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The rank-two strings of the affine pair `S i j = -2`: `(m+1) e_i + m e_j` and `m e_i + (m+1) e_j` are real
roots. -/
lemma string_roots {S : Mat n} (hS : IsCartanLike S) {i j : Fin n} (_hij : i ≠ j) (h2 : S i j = -2)
    (m : ℕ) : IsRealRoot S (((m : ℤ) + 1) • simple i + (m : ℤ) • simple j) ∧
      IsRealRoot S ((m : ℤ) • simple i + ((m : ℤ) + 1) • simple j) := by
  have hji : S j i = -2 := by rw [hS.symm]; exact h2
  have bi : ∀ x y : ℤ, bil S (simple i) (x • simple i + y • simple j) = 2 * x - 2 * y := fun x y => by
    rw [bil_lin2r, bil_simple_simple hS]
    simp only [bil, simple, mulVec, dotProduct, Pi.single_apply]
    simp [h2]; ring
  have bj : ∀ x y : ℤ, bil S (simple j) (x • simple i + y • simple j) = 2 * y - 2 * x := fun x y => by
    rw [bil_lin2r, bil_simple_simple hS]
    simp only [bil, simple, mulVec, dotProduct, Pi.single_apply]
    simp [hji]; ring
  induction m with
  | zero => simpa using ⟨IsRealRoot.simple i, IsRealRoot.simple j⟩
  | succ m ih =>
    obtain ⟨hx, hy⟩ := ih
    constructor
    · -- `x_{m+1} = s_i y_m`
      have := IsRealRoot.reflect i hy
      rw [reflMat_mulVec, bi] at this
      convert this using 1
      ext l; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; push_cast; ring
    · have := IsRealRoot.reflect j hx
      rw [reflMat_mulVec, bj] at this
      convert this using 1
      ext l; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; push_cast; ring

/-- The old pair in the coordinates of the new pair: `D(-q e_i + s e_j)` and `D(p e_i - r e_j)` (`D = ps - qr`)
are real roots, where `S i j` is the new contact. -/
theorem pair_roots {S : Mat n} (hS : IsCartanLike S) {i j : Fin n} (hij : i ≠ j) {a b c p q r s ct : ℤ}
    (ha : 0 ≤ a) (hab : a < b) (hco : crossCoeffs a b c = (p, q, r, s, ct)) (hct : S i j = ct) :
    IsRealRoot S ((p * s - q * r) • ((-q) • simple i + s • simple j)) ∧
      IsRealRoot S ((p * s - q * r) • (p • simple i + (-r) • simple j)) := by
  have hji : S j i = ct := by rw [hS.symm]; exact hct
  unfold crossCoeffs at hco
  split_ifs at hco with hd hη
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    have hk : 0 ≤ a / (b - a) := Int.ediv_nonneg ha (by omega)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = a / (b - a) := ⟨(a / (b - a)).toNat, Int.toNat_of_nonneg hk⟩
    rw [← hm]
    obtain ⟨-, hy0⟩ := string_roots hS hij hct m
    obtain ⟨-, hy1⟩ := string_roots hS hij hct (m + 1)
    have e : ((m : ℤ) + 1) * ((m : ℤ) + 1) - -(m : ℤ) * (-(m : ℤ) - 2) = 1 := by ring
    rw [e, one_smul, one_smul]
    constructor
    · convert hy0 using 1; ext l; simp
    · convert hy1 using 1; ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    -- η = 1: `D = 1`, vectors `e_j` and `e_i + c e_j = s_j e_i`
    have hr := IsRealRoot.reflect j (IsRealRoot.simple (S := S) i)
    rw [reflMat_mulVec] at hr
    have hb : bil S (simple j) (simple i) = -c := by
      simp only [bil, simple, mulVec, dotProduct, Pi.single_apply]; simp [hji]
    rw [hb] at hr
    constructor
    · convert IsRealRoot.simple (S := S) j using 1; ext l; simp
    · convert hr using 1; ext l; simp
  · simp only [Prod.mk.injEq] at hco
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hco
    -- η = -1: `D = -1`, vectors `e_j` and `-(e_i - c e_j) = -(s_j e_i)`
    have hr := IsRealRoot.reflect j (IsRealRoot.simple (S := S) i)
    rw [reflMat_mulVec] at hr
    have hb : bil S (simple j) (simple i) = c := by
      simp only [bil, simple, mulVec, dotProduct, Pi.single_apply]; simp [hji]
    rw [hb] at hr
    constructor
    · convert IsRealRoot.simple (S := S) j using 1; ext l; simp
    · convert hr.neg hS using 1; ext l; simp; ring

end QuiverMutation.DyadicDescent
