import QuiverMutation.FZCount.Dset

/-!
# FZCOUNT, realized `d`-vectors are the initial classes and the negative roots

For `Q` skew-symmetric, upper labelled, positive definite (Φ⁺ = `rootSet Q`, the `β ≥ 0` with `(β,β) = 2`):

* `neg_root_mem_realized`: every `-β`, `β ∈ Φ⁺`, is a realized `d`-vector (take the first `k ≥ 1` with
  `Φ^{-k} β ≱ 0`; then `Φ^{-(k-1)} β = [I_i]` and `-β = Φ^k [P_i] = τ_D^k [P_i]`);
* `realized_eq`: `Realized Q = {[P_i]} ∪ -Φ⁺`; `ncard_realized`: `|Realized Q| = n + |Φ⁺|`.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

variable {n : ℕ} {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : FiniteType.PosDef (cartan Q))
include hQ hup hpd

/-- **Negative roots are realized `d`-vectors.** -/
theorem neg_root_mem_realized {β : Vec n} (h0 : Nonneg β) (h2 : bil (cartan Q) β β = 2) :
    -β ∈ Realized Q := by
  classical
  have hS := isCartanLike_cartan hQ
  have hβne : β ≠ 0 := fun h => by rw [h] at h2; simp [bil] at h2
  have hβr : IsRealRoot (cartan Q) β := isRealRoot_of_bil hQ hpd h0 hβne h2
  set Ψ := coxPow (companion_isUnitri Q) (-1) with hΨ
  have hΦΨ : coxeter Q * Ψ = 1 := coxeter_mul_coxPow_neg_one hQ hup
  set ψ : ℕ → Vec n := fun k => (Ψ *ᵥ ·)^[k] β with hψ
  have hψs : ∀ k, ψ (k + 1) = Ψ *ᵥ ψ k := fun k => by simp only [hψ]; rw [Function.iterate_succ_apply']
  have hroot : ∀ k, IsRealRoot (cartan Q) (ψ k) := by
    intro k; induction k with
    | zero => exact hβr
    | succ k ih => rw [hψs, hΨ, coxPow_neg_one_eq hQ hup]; exact isRealRoot_wordProd _ ih
  have hΦψ : ∀ k, coxeter Q *ᵥ ψ (k + 1) = ψ k := fun k => by
    rw [hψs, mulVec_mulVec, hΦΨ, one_mulVec]
  -- periodicity
  have hfin := CKFin.finite_of_posDefOn Finset.univ (cartan Q) (fun i j => (hS.symm i j).symm)
    (fun z _ hz => hpd z hz) 2
  obtain ⟨j1, j2, hlt, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem (f := ψ)
    fun k => show ψ k ∈ {x : Vec n | CKFin.SuppIn Finset.univ x ∧ bil (cartan Q) x x ≤ 2} from
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, le_of_eq ((hroot k).bil_self hS)⟩
  set P := j2 - j1 with hP
  have hper : ψ P = β := by
    have e : ∀ t k, (coxeter Q *ᵥ ·)^[t] (ψ (k + t)) = ψ k := by
      intro t; induction t with
      | zero => intro k; rfl
      | succ t ih => intro k; rw [Function.iterate_succ_apply, ← add_assoc, hΦψ, ih]
    have := e j1 P
    rw [show P + j1 = j2 by omega, ← heq] at this
    have h0' := e j1 0
    rw [zero_add] at h0'
    rw [h0'] at this
    exact this.symm
  -- some iterate is not `≥ 0`
  have hex : ∃ k, 1 ≤ k ∧ ¬ Nonneg (ψ k) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k, Nonneg (ψ k) := fun k => by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact h0
      · exact hcon k hk
    set s := ∑ k ∈ Finset.range P, ψ k
    have hfix : Ψ *ᵥ s = s := by
      simp only [s, Matrix.mulVec_sum]
      simp_rw [← hψs]
      have h1 := Finset.sum_range_succ' ψ P
      have h2 := Finset.sum_range_succ ψ P
      rw [h2, hper] at h1
      exact (add_right_cancel h1).symm
    have hfix' : coxeter Q *ᵥ s = s := by
      conv_lhs => rw [← hfix]
      rw [mulVec_mulVec, hΦΨ, one_mulVec]
    have hs0 := eq_zero_of_coxeter_fixed hQ hup hpd hfix'
    apply hβne
    funext r
    have h := congrFun hs0 r
    simp only [s, Finset.sum_apply] at h
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hall k r).1 h 0 (by simp; omega)
  set k0 := Nat.find hex with hk0
  obtain ⟨hk01, hk0n⟩ := Nat.find_spec hex
  have hbelow : ∀ k, k < k0 → Nonneg (ψ k) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · exact h0
    · by_contra hc; exact Nat.find_min hex hk ⟨hkp, hc⟩
  -- `ψ (k0 - 1) = [I_i]`
  have hnp : Nonpos (Ψ *ᵥ ψ (k0 - 1)) := by
    rw [← hψs, show k0 - 1 + 1 = k0 by omega]
    rcases ST.realRoot_nonneg_or_nonpos hQ (hroot k0) with h | h
    · exact absurd h hk0n
    · exact h
  obtain ⟨i, hi⟩ := (coxeter_inv_nonpos_iff hQ hup (hroot (k0 - 1)) (hbelow _ (by omega))).1 hnp
  -- `τ_D^t [P_i] = -ψ (k0 - t)` for `1 ≤ t ≤ k0`
  have hτ : ∀ t, 1 ≤ t → t ≤ k0 → (tauD Q)^[t] (projClass Q i) = -ψ (k0 - t) := by
    intro t ht1 htk
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · simp only [zero_add, Function.iterate_one]
        rw [tauD_of_not fun j => projClass_ne_neg hQ hup i j, coxeter_mulVec_projClass hQ hup, ← hi]
      · rw [Function.iterate_succ_apply', ih htp (by omega)]
        have hnot : ∀ j, -ψ (k0 - t) ≠ -projClass Q j := by
          intro j hj
          have hψj : ψ (k0 - t) = projClass Q j := neg_injective hj
          have e := hΦψ (k0 - t - 1)
          rw [show k0 - t - 1 + 1 = k0 - t by omega, hψj, coxeter_mulVec_projClass hQ hup] at e
          have hnn := hbelow (k0 - t - 1) (by omega) j
          rw [← e, Pi.neg_apply, injClass_self] at hnn
          omega
        rw [tauD_of_not hnot, mulVec_neg, show k0 - t = k0 - (t + 1) + 1 by omega, hΦψ]
  have hfinal := hτ k0 hk01 le_rfl
  rw [Nat.sub_self] at hfinal
  have hb : -β = (tauD Q)^[k0] (projClass Q i) := hfinal.symm
  rw [hb]
  exact tauD_iter_mem hQ hup (projClass_mem hQ hup i) k0

/-- **`Realized Q = {[P_i]} ∪ -Φ⁺`.** -/
theorem realized_eq :
    Realized Q = Set.range (projClass Q) ∪ Neg.neg '' (rootSet Q : Set (Vec n)) := by
  ext d
  constructor
  · intro hd
    rcases mem_realized_cases hQ hup hd with ⟨i, rfl⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr ⟨-d, ?_, neg_neg d⟩
      rw [Finset.mem_coe, mem_rootSet hQ hpd]; exact ⟨h1, h2⟩
  · rintro (⟨i, rfl⟩ | ⟨β, hβ, rfl⟩)
    · exact projClass_mem hQ hup i
    · rw [Finset.mem_coe, mem_rootSet hQ hpd] at hβ
      exact neg_root_mem_realized hQ hup hpd hβ.1 hβ.2

/-- **`|Realized Q| = n + |Φ⁺|`.** -/
theorem ncard_realized : (Realized Q).ncard = n + (rootSet Q).card := by
  rw [realized_eq hQ hup hpd, Set.ncard_union_eq]
  · rw [Set.ncard_range_of_injective (projClass_injective Q), Nat.card_eq_fintype_card, Fintype.card_fin,
      Set.ncard_image_of_injective _ neg_injective, Set.ncard_coe_finset]
  · rw [Set.disjoint_left]
    rintro d ⟨i, rfl⟩ ⟨β, hβ, he⟩
    rw [Finset.mem_coe, mem_rootSet hQ hpd] at hβ
    have := hβ.1 i
    have h1 := congrFun he i
    rw [Pi.neg_apply, projClass_self] at h1
    omega

end QuiverMutation.FZCount
