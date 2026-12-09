import QuiverMutation.FZCount.Joint
import QuiverMutation.Laurent.CoeffFree
import QuiverMutation.Laurent.GVec
import QuiverMutation.FK.RootNZ

/-!
# FZCOUNT, coefficient-free cluster variables determine `g`-vectors (bipartite-type seeds)

Let `B⁰` be skew-symmetric with sign-coherent `c`-vectors and suppose some `w` has `B⁰ w < 0`
(coordinatewise; e.g. a bipartite orientation). For the principal-coefficient cluster variable
`X = x^g F(ŷ)` (`F(0) = 1`, `constantCoeff_Fpoly`), the coefficient-free specialisation
`X|_{y=1} = Σ_h f_h x^{g + B⁰ h}` has the unique `w`-minimal monomial `x^g` (`rho_lrep_min`): hence
**a coefficient-free cluster variable determines the `g`-vector** (`gvecL_eq_of_cf_eq`).
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType QuiverMutation.Laurent AddMonoidAlgebra

variable {n : ℕ}

/-- Sign-coherent, nonzero `c`-vectors along every path. -/
def SCNZ (B0 : Mat n) : Prop :=
  ∀ q a, (Nonneg ((seedOf B0 q).cvec a) ∨ Nonpos ((seedOf B0 q).cvec a)) ∧ (seedOf B0 q).cvec a ≠ 0

lemma scnz_of_upper {B0 : Mat n} (hB0 : IsSkew B0) (hup : UpperLabelled B0) : SCNZ B0 := by
  intro q a
  refine ⟨ST.cvec_signCoherent' hB0 hup q a, fun h => ?_⟩
  have := bil_dvec_cvec hB0 hup q a a
  rw [h, if_pos rfl] at this; simp [bil] at this

lemma constantCoeff_prod_X_pow (e : Fin n → ℕ) :
    MvPolynomial.constantCoeff (∏ j, MvPolynomial.X (R := ℤ) j ^ e j) = if ∀ j, e j = 0 then 1 else 0 := by
  rw [map_prod]
  simp only [map_pow, MvPolynomial.constantCoeff_X]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)

/-- **`F(0) = 1`** for sign-coherent patterns. -/
theorem constantCoeff_Fpoly {B0 : Mat n} (hB0 : IsSkew B0) (hsc : SCNZ B0) (ks : List (Fin n))
    (l : Fin n) : MvPolynomial.constantCoeff (Fpoly B0 ks l) = 1 := by
  induction ks using List.reverseRecOn generalizing l with
  | nil => rw [Fpoly_nil hB0, map_one]
  | append_singleton ks k ih =>
    by_cases hl : l = k
    · subst hl
      have h := congrArg MvPolynomial.constantCoeff (Fpoly_append_self hB0 ks l)
      rw [map_mul, ih l, mul_one, map_add, map_mul, map_mul, constantCoeff_prod_X_pow,
        constantCoeff_prod_X_pow] at h
      simp only [map_prod, map_pow, ih, one_pow, Finset.prod_const_one, mul_one] at h
      rw [h]
      obtain ⟨hs, hne⟩ := hsc ks l
      have hex : ∃ j, (seedOf B0 ks).C j l ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hne (funext hcon)
      obtain ⟨j0, hj0⟩ := hex
      rcases hs with h1 | h1
      · have hj : 0 < (seedOf B0 ks).C j0 l := lt_of_le_of_ne (h1 j0) (Ne.symm hj0)
        have c1 : ¬ ∀ j, (pos ((seedOf B0 ks).C j l)).toNat = 0 := fun hall => by
          have := hall j0; simp [pos] at this; omega
        have c2 : ∀ j, (pos (-(seedOf B0 ks).C j l)).toNat = 0 := fun j => by
          have := h1 j; simp only [Seed.cvec] at this; simp [pos]; omega
        rw [if_neg c1, if_pos c2]; rfl
      · have hj : (seedOf B0 ks).C j0 l < 0 := lt_of_le_of_ne (h1 j0) hj0
        have c1 : ∀ j, (pos ((seedOf B0 ks).C j l)).toNat = 0 := fun j => by
          have := h1 j; simp only [Seed.cvec] at this; simp [pos]; omega
        have c2 : ¬ ∀ j, (pos (-(seedOf B0 ks).C j l)).toNat = 0 := fun hall => by
          have := hall j0; simp [pos] at this; omega
        rw [if_pos c1, if_neg c2]; rfl
    · rw [Fpoly_append_ne hB0 ks hl, ih]

/-- Support of a homogeneous cluster variable. -/
lemma lrep_support {B0 : Mat n} (hB0 : IsSkew B0) {ks : List (Fin n)} {l : Fin n} {e : PExp n}
    (he : e ∈ (lrep B0 ks l).support) :
    e.1 = gvecL B0 ks l + B0 *ᵥ fun j => (e.2 j : ℤ) := by
  have := isHomog_lrep hB0 ks l e he
  simp only [degB, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [← this]; abel

lemma mapDomain_apply_sum {α β : Type*} [DecidableEq β] (f : α → β) (g : α →₀ ℤ) (b : β) :
    Finsupp.mapDomain f g b = ∑ e ∈ g.support, if f e = b then g e else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finsupp.single_apply]

/-- The coefficient of `x^g y^0` in a cluster variable is `F(0) = 1`. -/
lemma lrep_coeff_g {B0 : Mat n} (hB0 : IsSkew B0) (hsc : SCNZ B0) (ks : List (Fin n)) (l : Fin n) :
    lrep B0 ks l (gvecL B0 ks l, 0) = 1 := by
  classical
  have h := constantCoeff_Fpoly hB0 hsc ks l
  rw [Fpoly, rho1, MvPolynomial.constantCoeff_eq] at h
  change Finsupp.mapDomain yexpF (lrep B0 ks l) 0 = 1 at h
  rw [mapDomain_apply_sum, Finset.sum_eq_single (gvecL B0 ks l, 0)] at h
  · rwa [if_pos (by ext; simp [yexpF])] at h
  · intro e he hne
    rw [if_neg]
    intro hy
    apply hne
    have h2 : e.2 = 0 := by
      funext j; have := congrArg (fun f : Fin n →₀ ℕ => f j) hy; simpa [yexpF] using this
    have h1 := lrep_support hB0 he
    rw [h2] at h1
    ext1
    · rw [h1]
      have : (fun j => ((0 : Fin n → ℕ) j : ℤ)) = 0 := by funext j; simp
      rw [this, mulVec_zero, add_zero]
    · exact h2
  · intro hnot
    rw [if_pos (by ext; simp [yexpF])]
    exact Finsupp.notMem_support_iff.1 hnot

lemma dot_skew {B0 : Mat n} (hB0 : IsSkew B0) (w h : Vec n) :
    w ⬝ᵥ (B0 *ᵥ h) = -(h ⬝ᵥ (B0 *ᵥ w)) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB0 i j]; ring

section W

variable {B0 : Mat n} (hB0 : IsSkew B0) (hsc : SCNZ B0) {w : Vec n} (hw : ∀ j, (B0 *ᵥ w) j < 0)
include hB0 hsc hw

lemma pos_dot_of_nonneg {h : Vec n} (h0 : ∀ j, 0 ≤ h j) (hne : h ≠ 0) : 0 < w ⬝ᵥ (B0 *ᵥ h) := by
  rw [dot_skew hB0, neg_pos, dotProduct]
  obtain ⟨j, hj⟩ : ∃ j, h j ≠ 0 := by by_contra hc; push Not at hc; exact hne (funext hc)
  have hlt : h j * (B0 *ᵥ w) j < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne (h0 j) (Ne.symm hj)) (hw j)
  calc ∑ i, h i * (B0 *ᵥ w) i ≤ h j * (B0 *ᵥ w) j := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        have : ∑ i ∈ Finset.univ.erase j, h i * (B0 *ᵥ w) i ≤ 0 :=
          Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h0 i) (hw i).le
        linarith
    _ < 0 := hlt

/-- **The `w`-minimal monomial of `X|_{y=1}` is `x^g`, with coefficient `1`.** -/
theorem rho_lrep_min (ks : List (Fin n)) (l : Fin n) :
    rho (lrep B0 ks l) (gvecL B0 ks l) = 1 ∧
      ∀ b, rho (lrep B0 ks l) b ≠ 0 → b ≠ gvecL B0 ks l → w ⬝ᵥ gvecL B0 ks l < w ⬝ᵥ b := by
  classical
  have hrho : ∀ b, rho (lrep B0 ks l) b =
      ∑ e ∈ (lrep B0 ks l).support, if e.1 = b then lrep B0 ks l e else 0 := fun b => by
    change Finsupp.mapDomain (AddMonoidHom.fst _ _) (lrep B0 ks l) b = _
    rw [mapDomain_apply_sum]; rfl
  have hcast : ∀ e : PExp n, (fun j => (e.2 j : ℤ)) = 0 → e.2 = 0 := fun e h => by
    funext j; have := congrFun h j; simp only [Pi.zero_apply, Nat.cast_eq_zero] at this; exact this
  refine ⟨?_, ?_⟩
  · rw [hrho, Finset.sum_eq_single (gvecL B0 ks l, 0)]
    · rw [if_pos rfl]; exact lrep_coeff_g hB0 hsc ks l
    · intro e he hne
      rw [if_neg]
      intro h1
      apply hne
      have hs := lrep_support hB0 he
      rw [h1] at hs
      have hz : B0 *ᵥ (fun j => (e.2 j : ℤ)) = 0 := by
        have := congrArg (fun v => v - gvecL B0 ks l) hs; simpa using this.symm
      have h2 : e.2 = 0 := by
        apply hcast
        by_contra hne'
        have := pos_dot_of_nonneg hB0 hsc hw (fun j => Nat.cast_nonneg _) hne'
        rw [hz, dotProduct_zero] at this; exact lt_irrefl 0 this
      ext1
      · exact h1
      · exact h2
    · intro hnot
      rw [if_pos rfl]; exact Finsupp.notMem_support_iff.1 hnot
  · intro b hb hbne
    rw [hrho] at hb
    obtain ⟨e, he, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    have h1 : e.1 = b := by by_contra hc; rw [if_neg hc] at hb'; exact hb' rfl
    have hs := lrep_support hB0 he
    rw [h1] at hs
    rw [hs, dotProduct_add]
    have hne' : (fun j => (e.2 j : ℤ)) ≠ 0 := by
      intro h0; apply hbne; rw [hs, h0, mulVec_zero, add_zero]
    have := pos_dot_of_nonneg hB0 hsc hw (fun j => Nat.cast_nonneg _) hne'
    linarith

lemma iX_injective' : Function.Injective (iX (n := n)) := by
  intro a b h
  apply Finsupp.mapDomain_injective (f := (xincl (n := n) : (Fin n → ℤ) → PExp n))
  · intro u v huv; simpa [xincl] using congrArg Prod.fst huv
  · exact iS_injective h

/-- The coefficient-free cluster variable is the specialisation of the Laurent representative. -/
lemma cf_eq_iX_rho_lrep (ks : List (Fin n)) (l : Fin n) :
    (cfClusOf B0 ks).x l = iX (rho (lrep B0 ks l)) := by
  obtain ⟨g, hg1, hg2, -⟩ := cf_specialise hB0 ks l
  rw [← hg2, lrep_eq hB0 hg1]

/-- **A coefficient-free cluster variable determines the `g`-vector.** -/
theorem gvecL_eq_of_cf_eq {ks ks' : List (Fin n)} {l l' : Fin n}
    (h : (cfClusOf B0 ks).x l = (cfClusOf B0 ks').x l') : gvecL B0 ks l = gvecL B0 ks' l' := by
  rw [cf_eq_iX_rho_lrep hB0 hsc hw, cf_eq_iX_rho_lrep hB0 hsc hw] at h
  have h' := iX_injective' hB0 hsc hw h
  obtain ⟨m1, m2⟩ := rho_lrep_min hB0 hsc hw ks l
  obtain ⟨m1', m2'⟩ := rho_lrep_min hB0 hsc hw ks' l'
  by_contra hne
  have a := m2 (gvecL B0 ks' l') (by rw [h', m1']; exact one_ne_zero) (Ne.symm hne)
  have b := m2' (gvecL B0 ks l) (by rw [← h', m1]; exact one_ne_zero) hne
  linarith

end W

end QuiverMutation.FZCount
