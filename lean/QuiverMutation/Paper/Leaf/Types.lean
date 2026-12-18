import QuiverMutation.Paper.Leaf.Orbit
import QuiverMutation.AffClass.Affine
import QuiverMutation.CKFin.Finite

/-!
# Paper §7 (leaf reduction): a transjective `d`-vector exists (Dynkin and affine type)

`docs/dyadic-descent/leaf/LEAN-ROUTE.md` §1 step 4, in a hypothesis-free form (no `TclassSep`).
Let `B⁰` be skew and upper labelled, `Φ = coxeter B⁰`, `d_a = dvec B⁰ ks a`. If neither the forward
orbit (`tauD`) nor the backward orbit (`tauInvD`) of `d_a` meets `±[P_i]`, then `Φ^t d_a ≤ 0` is a real
root for every `t ∈ ℤ` (`fwd_orbit`, `bwd_orbit`).

* `good_of_posDef` (**Dynkin**, `cartan B⁰` positive definite): every `a` is `Good`. Real roots are
  finitely many (`CKFin.finite_of_posDefOn`), so `Φ^p y = y` for some `y = Φ^m d_a`, `p ≥ 1`; then
  `z = Σ_{i<p} Φ^i y` is radical (`cartan_mulVec_sum_of_periodic`), hence `0`, but `z ≤ y ≤ 0`,
  `y ≠ 0`.
* `exists_good_of_affine` (**affine**, `cartan B⁰` psd, singular, `B⁰` connected): some `a` is `Good`.
  The radical is `ℤδ` with `δ_e = 1` (`AffClass.affine_of_psd`). The defect `∂(x) = χ₀(x, δ)` is
  `Φ`-invariant, vanishes on `δ`, and `∂(d_a) ≠ 0` for some `a` (the `d_a` form a basis,
  `dualBasis_spec`). Real roots are finite modulo `δ` (the form is positive definite on `x_e = 0`,
  `isotropic_full_support`), so `Φ^p d_a = d_a + kδ`; nonpositivity of the whole `ℤ`-orbit forces
  `k = 0`, and then `z = Σ_{i<p} Φ^i d_a` is radical, `z = cδ`, `∂(z) = 0 ≠ p ∂(d_a)`.
-/

namespace QuiverMutation.Paper.Leaf

open Matrix

variable {n : ℕ}

lemma exists_neg_of_nonpos_ne_zero {y : Vec n} (h : Nonpos y) (hy : y ≠ 0) : ∃ j, y j < 0 := by
  by_contra hc
  push Not at hc
  exact hy (funext fun j => le_antisymm (h j) (hc j))

lemma ne_zero_of_isRealRoot {S : Mat n} (hS : IsCartanLike S) {y : Vec n} (h : IsRealRoot S y) :
    y ≠ 0 := by
  intro h0
  have := h.bil_self hS
  rw [h0] at this
  simp [bil] at this

/-- `Σ_{i<p} f i ≤ f 0` coordinatewise when all `f i ≤ 0`. -/
lemma sum_apply_le_first {p : ℕ} (hp : 0 < p) (f : ℕ → Vec n) (hf : ∀ i, Nonpos (f i)) (j : Fin n) :
    (∑ i ∈ Finset.range p, f i) j ≤ f 0 j := by
  rw [Finset.sum_apply]
  have := Finset.single_le_sum (f := fun i => -f i j) (fun i _ => neg_nonneg.2 (hf i j))
    (Finset.mem_range.2 hp)
  simp only [Finset.sum_neg_distrib] at this
  linarith


lemma companion_mulVec_eq_zero {B : Mat n} {x : Vec n} (h : companion B *ᵥ x = 0) : x = 0 := by
  have := congrArg (companionInv B *ᵥ ·) h
  simpa [mulVec_mulVec, companionInv_mul] using this

/-- `Φ^t` is an isometry of `χ₀`. -/
lemma bil_cp_cp (B0 : Mat n) (t : ℤ) (x y : Vec n) :
    bil (companion B0) (cp B0 t *ᵥ x) (cp B0 t *ᵥ y) = bil (companion B0) x y := by
  have h := coxPow_preserves (companion_isUnitri B0) t
  simp only [bil]
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc, h,
    ← dotProduct_mulVec]

/-- Adding a radical vector does not change the norm. -/
lemma bil_sub_smul_radical {S : Mat n} (hS : IsCartanLike S) {δ : Vec n} (hδ : S *ᵥ δ = 0)
    (y : Vec n) (c : ℤ) : bil S (y - c • δ) (y - c • δ) = bil S y y := by
  have h1 : S *ᵥ (y - c • δ) = S *ᵥ y := by rw [mulVec_sub, mulVec_smul, hδ, smul_zero, sub_zero]
  have h2 : bil S δ y = 0 := by rw [bil_comm hS]; simp [bil, hδ]
  simp only [bil] at h2 ⊢
  rw [h1, sub_dotProduct, smul_dotProduct, h2, smul_zero, sub_zero]

lemma bil_sum_left (S : Mat n) (s : Finset ℕ) (f : ℕ → Vec n) (y : Vec n) :
    bil S (∑ i ∈ s, f i) y = ∑ i ∈ s, bil S (f i) y := by
  simp only [bil, dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

section Types

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

/-- **Dynkin type** (LEAN-ROUTE §1 step 4, Dynkin): if `cartan B⁰` is positive definite, then for
every path `ks` and every `a`, some path with the same exchange matrix has a row `±e_aᵀ` in `C`. -/
theorem good_of_posDef (hpd : FiniteType.PosDef (cartan B0)) (ks : List (Fin n)) (a : Fin n) :
    Good B0 ks a := by
  by_contra hG
  have hA := avoidF_of_not_good hskew hup hG
  have hS := isCartanLike_cartan hskew
  have hfin := CKFin.finite_of_posDefOn Finset.univ (cartan B0) (fun i j => (hS.symm i j).symm)
    (fun z _ hz => hpd z hz) 2
  have hmem : ∀ m : ℕ, cp B0 m *ᵥ dvec B0 ks a ∈
      {x : Vec n | CKFin.SuppIn Finset.univ x ∧ bil (cartan B0) x x ≤ 2} := fun m =>
    ⟨fun i hi => absurd (Finset.mem_univ i) hi,
      le_of_eq ((fwd_orbit hskew hup hA m).2.2.bil_self hS)⟩
  obtain ⟨m, m', hlt, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  set y := cp B0 m *ᵥ dvec B0 ks a with hydef
  have hp : 0 < m' - m := Nat.sub_pos_of_lt hlt
  have hy : cp B0 ((m' - m : ℕ) : ℤ) *ᵥ y = y := by
    rw [hydef, cp_mulVec_cp, show ((m' - m : ℕ) : ℤ) + m = (m' : ℤ) by push_cast [hlt.le]; ring]
    exact heq.symm
  have hz := cartan_mulVec_sum_of_periodic hskew hup hy
  set z := ∑ i ∈ Finset.range (m' - m), cp B0 i *ᵥ y with hzdef
  have hz0 : z = 0 := by
    by_contra h
    have := hpd z h
    simp [bil, hz] at this
  have hnp : ∀ i : ℕ, Nonpos (cp B0 i *ᵥ y) := by
    intro i
    rw [hydef, cp_mulVec_cp, show (i : ℤ) + m = ((i + m : ℕ) : ℤ) by push_cast; ring]
    exact (fwd_orbit hskew hup hA (i + m)).2.1
  obtain ⟨j, hj⟩ := exists_neg_of_nonpos_ne_zero (fwd_orbit hskew hup hA m).2.1
    (ne_zero_of_isRealRoot hS (fwd_orbit hskew hup hA m).2.2)
  have hle := sum_apply_le_first hp (fun i => cp B0 i *ᵥ y) hnp j
  rw [← hzdef, hz0] at hle
  simp only [Nat.cast_zero, cp_zero, Pi.zero_apply] at hle
  linarith


/-- `Φ` fixes radical vectors. -/
theorem coxeter_mulVec_of_radical {δ : Vec n} (hδ : cartan B0 *ᵥ δ = 0) :
    coxeter B0 *ᵥ δ = δ := by
  have h1 := congrArg (· *ᵥ δ) (companion_mul_coxeter hskew hup)
  simp only [← mulVec_mulVec, neg_mulVec] at h1
  rw [cartan_eq_companion_add hskew hup, add_mulVec] at hδ
  have h2 : (companion B0)ᵀ *ᵥ δ = -(companion B0 *ᵥ δ) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hδ
  rw [h2, neg_neg] at h1
  have : companion B0 *ᵥ (coxeter B0 *ᵥ δ - δ) = 0 := by rw [mulVec_sub, h1, sub_self]
  exact sub_eq_zero.1 (companion_mulVec_eq_zero this)

/-- All powers `Φ^t` fix radical vectors. -/
theorem cp_mulVec_of_radical {δ : Vec n} (hδ : cartan B0 *ᵥ δ = 0) (t : ℤ) :
    cp B0 t *ᵥ δ = δ := by
  have h1 : cp B0 1 *ᵥ δ = δ := by
    have := coxeter_mulVec_of_radical hskew hup hδ
    rwa [coxeter_eq_coxPow_one hskew hup] at this
  have hnat : ∀ m : ℕ, cp B0 m *ᵥ δ = δ := by
    intro m
    induction m with
    | zero => exact cp_zero B0 δ
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℤ) = 1 + m by push_cast; ring, ← cp_mulVec_cp, ih, h1]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg t
  · exact hnat m
  · conv_lhs => rw [← hnat m]
    rw [cp_mulVec_cp, neg_add_cancel, cp_zero]

/-- The defect vanishes on a radical vector: `χ₀(δ, δ) = 0`. -/
theorem bil_companion_self_of_radical {δ : Vec n} (hδ : cartan B0 *ᵥ δ = 0) :
    bil (companion B0) δ δ = 0 := by
  have hT : δ ⬝ᵥ ((companion B0)ᵀ *ᵥ δ) = δ ⬝ᵥ (companion B0 *ᵥ δ) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have h : bil (cartan B0) δ δ = 2 * bil (companion B0) δ δ := by
    rw [cartan_eq_companion_add hskew hup]
    simp only [bil, add_mulVec, dotProduct_add]
    rw [hT]
    ring
  have h0 : bil (cartan B0) δ δ = 0 := by simp [bil, hδ]
  omega

/-- **Affine type** (LEAN-ROUTE §1 step 4, affine): if `B⁰` is connected and `cartan B⁰` is positive
semidefinite but not positive definite, then for every path `ks` some `a` is `Good`. -/
theorem exists_good_of_affine (hconn : IsConnected B0) (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan B0) x x)
    (hnpd : ¬ FiniteType.PosDef (cartan B0)) (ks : List (Fin n)) : ∃ a, Good B0 ks a := by
  obtain ⟨Y, hY, σ, -, hrad⟩ := AffClass.affine_of_psd hskew hconn hpsd hnpd
  set δ : Vec n := fun i => Y.delta n (σ.symm i) with hδdef
  obtain ⟨i0, hi0⟩ := AffClass.AffFamily.exists_delta_eq_one hY
  set e := σ i0 with he
  have hδe : δ e = 1 := by simp [hδdef, e, hi0]
  have hδrad : cartan B0 *ᵥ δ = 0 := (hrad δ).2 ⟨1, by rw [one_smul]⟩
  have hS := isCartanLike_cartan hskew
  -- some `d_a` has nonzero defect
  have hex : ∃ a, bil (companion B0) (dvec B0 ks a) δ ≠ 0 := by
    by_contra h
    push Not at h
    have hspec := dualBasis_spec hskew hup ks
    rw [Matrix.mul_assoc] at hspec
    have hcomm := mul_eq_one_comm.1 hspec
    have hD : (dualBasis B0 ks)ᵀ *ᵥ (companion B0 *ᵥ δ) = 0 := by
      funext a
      have := h a
      simpa [bil, dvec, mulVec, dotProduct, transpose_apply] using this
    have hUδ : companion B0 *ᵥ δ = 0 := by
      rw [← one_mulVec (companion B0 *ᵥ δ), ← hcomm, ← mulVec_mulVec, hD, mulVec_zero]
    have := congrFun (companion_mulVec_eq_zero hUδ) e
    rw [hδe] at this
    simp at this
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ?_⟩
  by_contra hG
  have hF := avoidF_of_not_good hskew hup hG
  have hB := avoidB_of_not_good hskew hup hG
  set x0 := dvec B0 ks a with hx0
  have hYn : ∀ t : ℤ, Nonpos (cp B0 t *ᵥ x0) := by
    intro t
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg t
    · exact (fwd_orbit hskew hup hF m).2.1
    · exact (bwd_orbit hskew hup hB m).2.1
  have hcpδ : ∀ t : ℤ, cp B0 t *ᵥ δ = δ := cp_mulVec_of_radical hskew hup hδrad
  -- real roots are finite modulo `δ`
  set D := Finset.univ.erase e with hD
  have hposD : ∀ x : Vec n, CKFin.SuppIn D x → x ≠ 0 → 0 < bil (cartan B0) x x := by
    intro x hx hx0
    rcases (hpsd x).lt_or_eq with h | h
    · exact h
    · exact absurd (hx e (by simp [D])) (isotropic_full_support hskew hconn hpsd hx0 h.symm e)
  have hfin := CKFin.finite_of_posDefOn D (cartan B0) (fun i j => (hS.symm i j).symm) hposD 2
  have hmem : ∀ m : ℕ, cp B0 m *ᵥ x0 - (cp B0 m *ᵥ x0) e • δ ∈
      {x : Vec n | CKFin.SuppIn D x ∧ bil (cartan B0) x x ≤ 2} := by
    intro m
    refine ⟨fun i hi => ?_, ?_⟩
    · have : i = e := by simpa [D] using hi
      subst this
      simp [hδe]
    · rw [bil_sub_smul_radical hS hδrad, ((fwd_orbit hskew hup hF m).2.2).bil_self hS]
  obtain ⟨m, m', hlt, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  set k := (cp B0 m' *ᵥ x0) e - (cp B0 m *ᵥ x0) e with hk
  have hshift0 : cp B0 m' *ᵥ x0 = cp B0 m *ᵥ x0 + k • δ := by
    funext i
    have := congrFun heq i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this ⊢
    rw [hk]
    linarith
  set p : ℤ := (m' : ℤ) - m with hp
  have hshift : ∀ t : ℤ, cp B0 (p + t) *ᵥ x0 = cp B0 t *ᵥ x0 + k • δ := by
    intro t
    have := congrArg (cp B0 (t - m) *ᵥ ·) hshift0
    simp only [cp_mulVec_cp, mulVec_add, mulVec_smul, hcpδ] at this
    rw [show t - (m : ℤ) + m' = p + t by rw [hp]; ring, show t - (m : ℤ) + m = t by ring] at this
    exact this
  have hj : ∀ j : ℕ, cp B0 (j * p) *ᵥ x0 = x0 + ((j : ℤ) * k) • δ ∧
      cp B0 (-(j * p)) *ᵥ x0 = x0 - ((j : ℤ) * k) • δ := by
    intro j
    induction j with
    | zero => simp [cp_zero]
    | succ j ih =>
      constructor
      · have h := hshift (j * p)
        rw [show p + j * p = ((j + 1 : ℕ) : ℤ) * p by push_cast; ring, ih.1] at h
        rw [h]
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast; ring
      · have h := hshift (-(((j + 1 : ℕ) : ℤ) * p))
        rw [show p + -(((j + 1 : ℕ) : ℤ) * p) = -(j * p) by push_cast; ring, ih.2] at h
        funext i
        have := congrFun h i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        push_cast at this ⊢
        linarith
  have hx0e : x0 e ≤ 0 := by
    have := hYn 0
    rw [cp_zero] at this
    exact this e
  have hk0 : k = 0 := by
    have hjv : (((1 - x0 e).toNat : ℕ) : ℤ) = 1 - x0 e := Int.toNat_of_nonneg (by linarith)
    have n1 := hYn (((1 - x0 e).toNat : ℕ) * p) e
    have n2 := hYn (-((((1 - x0 e).toNat : ℕ) : ℤ) * p)) e
    rw [(hj _).1] at n1
    rw [(hj _).2] at n2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hδe, mul_one, hjv] at n1 n2
    rcases lt_trichotomy k 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  have hper : cp B0 ((m' - m : ℕ) : ℤ) *ᵥ x0 = x0 := by
    have := hshift 0
    rw [add_zero, cp_zero, hk0, zero_smul, add_zero] at this
    rw [Nat.cast_sub hlt.le]
    exact this
  have hz := cartan_mulVec_sum_of_periodic hskew hup hper
  obtain ⟨c, hc⟩ := (hrad _).1 hz
  have hinv : ∀ i : ℕ, bil (companion B0) (cp B0 i *ᵥ x0) δ = bil (companion B0) x0 δ := by
    intro i
    conv_lhs => rw [← hcpδ i]
    exact bil_cp_cp B0 i x0 δ
  have key := congrArg (fun v => bil (companion B0) v δ) hc
  simp only at key
  rw [bil_sum_left, Finset.sum_congr rfl (fun i _ => hinv i), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at key
  have hc0 : bil (companion B0) (c • δ) δ = 0 := by
    have := bil_companion_self_of_radical hskew hup hδrad
    simp only [bil, smul_dotProduct, smul_eq_mul] at this ⊢
    rw [this, mul_zero]
  rw [hc0] at key
  have hpos : (0 : ℤ) < ((m' - m : ℕ) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (ne_of_gt hpos)
  · exact ha h

end Types

end QuiverMutation.Paper.Leaf
