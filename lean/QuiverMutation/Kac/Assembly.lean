import QuiverMutation.Kac.Reflect

/-!
# Kac's theorem over `\bar F_p`: reduction to the fundamental set (S5, S6 reductions)

Over `Ω = \bar F_p` the counts `PhiN` are orientation independent (`kac_indec_omega_orientation`) and
invariant under admissible reflections (`phiN_reflect`). Hence (height induction, `KMPosRoot.reduce`):
* `root_of_phi` (S5): the dimension vector of an indecomposable is a positive root;
* `phi_of_root_of_fund` (S6 reduction): if every `α ∈ K` has `N` pairwise non-isomorphic indecomposables for
  all `N` (proved in `Kac/Fund.lean`), then every positive imaginary root does, and every positive real root
  has exactly one indecomposable up to isomorphism.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix Kac

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] {n : ℕ}

/-- Orientation independence over `\bar F_p`. -/
lemma phiN_congr {B0 B1 : Mat n} (h : ∀ i j, ucount B0 i j = ucount B1 i j) (α : Fin n → ℕ) (N : ℕ) :
    PhiN (Ω p) B0 α N ↔ PhiN (Ω p) B1 α N :=
  ⟨kac_indec_omega_orientation p h α N,
    kac_indec_omega_orientation p (fun i j => (h i j).symm) α N⟩

/-- Reflection step for an arbitrary orientation. -/
lemma phiN_reflect_any {B : Mat n} (hl : LoopFree B) (i : Fin n) {α β : Fin n → ℕ}
    (hne : toZ α ≠ simple i) (hβ : toZ β = r (gcm B) i *ᵥ toZ α) (N : ℕ) :
    PhiN (Ω p) B α N ↔ PhiN (Ω p) B β N := by
  have h1 := ucount_sinkAt hl i
  have h2 := ucount_srcAt hl i
  have hr := isSinkRefl_sinkAt B i
  have hrefl : toZ β = reflVec (sinkAt B i) i (toZ α) := by
    rw [reflVec_eq_r hr.sinkB, gcm_congr h1, hβ]
  rw [phiN_congr p (fun a b => (h1 a b).symm) α N, phiN_reflect hr hne hrefl N,
    phiN_congr p h2 β N]

/-- `ℕ`-vector of a nonnegative `ℤ`-vector. -/
def toN (x : Vec n) : Fin n → ℕ := fun i => (x i).toNat

lemma toZ_toN {x : Vec n} (hx : Nonneg x) : toZ (toN x) = x := by
  funext i; simp [toZ, toN, Int.toNat_of_nonneg (hx i)]

lemma ht_toZ (α : Fin n → ℕ) : ht (toZ α) = ((∑ i, α i : ℕ) : ℤ) := by
  simp [ht, toZ]

section Assembly

variable {B0 : Mat n}

/-- The simple representation gives exactly one class. -/
lemma phi_simple {B : Mat n} (hl : LoopFree B) (i : Fin n) {α : Fin n → ℕ} (hα : toZ α = simple i) :
    PhiN (Ω p) B α 1 ∧ ¬ PhiN (Ω p) B α 2 := by
  have hdim : (simpleRep (k := Ω p) (B0 := B) i).dimv = simple i := by
    funext j; simp [Rep.dimv, finrank_simpleRep, simple, Pi.single_apply]
  constructor
  · refine ⟨fun _ => RepCl.mk (simpleRep i), fun a b _ => Subsingleton.elim a b, fun _ => ⟨simpleRep_isIndec i, ?_⟩⟩
    apply toZ_injective; rw [RepCl.dim_mk, ← dimv_eq_toZ, hdim, hα]
  · rintro ⟨f, hf, hfi⟩
    have hcl : ∀ a, f a = RepCl.mk (simpleRep i) := by
      intro a
      rw [← RepCl.mk_out (f a)]
      apply RepCl.mk_eq_iff.2
      apply iso_simple_of_dimv (hl i)
      rw [dimv_eq_toZ, ← hα]
      have := (hfi a).2
      rw [← RepCl.mk_out (f a)] at this
      exact congrArg toZ this
    exact absurd (hf ((hcl 0).trans (hcl 1).symm)) (by decide)

/-- **S6 reduction**: from the fundamental set to all positive roots. -/
theorem phi_of_root_of_fund (S : Mat n)
    (hK : ∀ B : Mat n, LoopFree B → gcm B = S → ∀ α : Fin n → ℕ, IsFund S (toZ α) → ∀ N, PhiN (Ω p) B α N) :
    ∀ (m : ℕ) (B : Mat n), LoopFree B → gcm B = S → ∀ α : Fin n → ℕ, ∑ i, α i = m →
      (IsPosIm S (toZ α) → ∀ N, PhiN (Ω p) B α N) ∧
      (IsPosRe S (toZ α) → PhiN (Ω p) B α 1 ∧ ¬ PhiN (Ω p) B α 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro B hl hS α hm
  subst hS
  have hC := isCartanLike_gcm B
  have hneg := gcm_neg B
  have hroot : ∀ h : IsKMPosRoot (gcm B) (toZ α), _ := fun h => KMPosRoot.reduce hC hneg h
  -- reflection case
  have hrefl : ∀ i, 0 < (gcm B *ᵥ toZ α) i → toZ α ≠ simple i → IsKMPosRoot (gcm B) (toZ α) →
      ∃ β : Fin n → ℕ, toZ β = r (gcm B) i *ᵥ toZ α ∧ ∑ j, β j < m ∧
        (∀ N, PhiN (Ω p) B α N ↔ PhiN (Ω p) B β N) := by
    intro i hi hne hα
    have hβr := KMPosRoot.reflect hC hneg hα hne
    have hnn : Nonneg (r (gcm B) i *ᵥ toZ α) := by
      rcases hβr with h | h
      · exact h.2
      · exact posIm_nonneg hC hneg h
    refine ⟨toN (r (gcm B) i *ᵥ toZ α), toZ_toN hnn, ?_, fun N => phiN_reflect_any p hl i hne
      (toZ_toN hnn) N⟩
    have := ht_reflect (S := gcm B) (toZ α) i
    rw [← toZ_toN hnn, ht_toZ, ht_toZ] at this
    omega
  constructor
  · intro him
    rcases hroot (Or.inr him) with ⟨i, hi⟩ | hf | ⟨i, hi, hne⟩
    · exact absurd him (fun h => not_posRe_and_posIm hC (hi ▸ simple_isPosRe i) h)
    · exact hK B hl rfl α hf
    · obtain ⟨β, hβ, hlt, hiff⟩ := hrefl i hi hne (Or.inr him)
      have hβim : IsPosIm (gcm B) (toZ β) := by rw [hβ]; exact posIm_reflect him i
      intro N
      exact (hiff N).2 ((ih _ hlt B hl rfl β rfl).1 hβim N)
  · intro hre
    rcases hroot (Or.inl hre) with ⟨i, hi⟩ | hf | ⟨i, hi, hne⟩
    · exact phi_simple p hl i hi
    · exact absurd (fund_isPosIm hf) (fun h => not_posRe_and_posIm hC hre h)
    · obtain ⟨β, hβ, hlt, hiff⟩ := hrefl i hi hne (Or.inl hre)
      have hβre : IsPosRe (gcm B) (toZ β) := by rw [hβ]; exact posRe_reflect hC hneg hre hne
      obtain ⟨h1, h2⟩ := (ih _ hlt B hl rfl β rfl).2 hβre
      exact ⟨(hiff 1).2 h1, fun h => h2 ((hiff 2).1 h)⟩

/-- **S5**: over `\bar F_p`, the dimension vector of an indecomposable representation is a positive root. -/
theorem root_of_phi :
    ∀ (m : ℕ) (B : Mat n), LoopFree B → ∀ α : Fin n → ℕ, ∑ i, α i = m →
      PhiN (Ω p) B α 1 → IsKMPosRoot (gcm B) (toZ α) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro B hl α hm hphi
  have hC := isCartanLike_gcm B
  have hneg := gcm_neg B
  obtain ⟨f, -, hfi⟩ := hphi
  set V := Quotient.out (f 0)
  have hV : IsIndec V := by have := (hfi 0).1; rw [← RepCl.mk_out (f 0)] at this; exact this
  have hVd : V.dimv = toZ α := by
    have := (hfi 0).2; rw [← RepCl.mk_out (f 0)] at this; rw [dimv_eq_toZ]; exact congrArg toZ this
  by_cases hs : ∃ i, toZ α = simple i
  · obtain ⟨i, hi⟩ := hs
    exact Or.inl (hi ▸ simple_isPosRe i)
  push Not at hs
  by_cases hpos : ∃ i, 0 < (gcm B *ᵥ toZ α) i
  · obtain ⟨i, hi⟩ := hpos
    -- reorient so that `i` is a sink and reflect
    have h1 := ucount_sinkAt hl i
    have hr := isSinkRefl_sinkAt B i
    have hphi' : PhiN (Ω p) (sinkAt B i) α 1 :=
      (phiN_congr p (fun a b => (h1 a b).symm) α 1).1 ⟨f, fun a b _ => Subsingleton.elim a b, hfi⟩
    obtain ⟨g, -, hgi⟩ := hphi'
    set W := Quotient.out (g 0)
    have hW : IsIndec W := by have := (hgi 0).1; rw [← RepCl.mk_out (g 0)] at this; exact this
    have hWd : W.dimv = toZ α := by
      have := (hgi 0).2; rw [← RepCl.mk_out (g 0)] at this; rw [dimv_eq_toZ]; exact congrArg toZ this
    have hSp := Sp_indec_dimv hr hW (by rw [hWd]; exact hs i)
    set β := dimN (Sp hr W)
    have hβ : toZ β = r (gcm B) i *ᵥ toZ α := by
      rw [← dimv_eq_toZ, hSp.2, hWd, reflVec_eq_r hr.sinkB, gcm_congr h1]
    have hlt : ∑ j, β j < m := by
      have := ht_reflect (S := gcm B) (toZ α) i
      rw [← hβ, ht_toZ, ht_toZ] at this
      omega
    have h2 := ucount_srcAt hl i
    have hβroot := ih _ hlt (srcAt B i) (loopFree_of_ucount h2 hl) β rfl
      ⟨fun _ => RepCl.mk (Sp hr W), fun a b _ => Subsingleton.elim a b, fun _ => ⟨hSp.1, rfl⟩⟩
    rw [gcm_congr h2, hβ] at hβroot
    have hne : r (gcm B) i *ᵥ toZ α ≠ simple i := by
      intro h
      have := congrArg (fun x => r (gcm B) i *ᵥ x) h
      simp only [mulVec_mulVec, r_mul_r hC, one_mulVec] at this
      have h0 := congrFun this i
      rw [r_mulVec] at h0
      simp [simple, hC.diag, toZ] at h0
    have := KMPosRoot.reflect hC hneg hβroot hne
    rwa [mulVec_mulVec, r_mul_r hC, one_mulVec] at this
  · push Not at hpos
    refine Or.inr (fund_isPosIm ⟨fun i => by simp [toZ], fun h => ?_, ?_, hpos⟩)
    · apply hV.not_isZero
      rw [Rep.IsZero, hVd, h]
    · rw [← hVd]; exact suppConn_of_indec hV

end Assembly

end

end QuiverMutation.KacThm
