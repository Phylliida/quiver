import QuiverMutation.FZCount.Tau

/-!
# FZCOUNT, the set of realized `d`-vectors and its `τ`-segments

`Q` skew-symmetric, upper labelled, positive definite. `Realized Q = {d_a(p)}`.

* `realized_eq`: `Realized Q = {[P_i]} ∪ -Φ⁺` (Φ⁺ = `rootSet Q`, the nonzero `β ≥ 0` with `(β,β) = 2`);
  `ncard_realized`: `|Realized Q| = n + |Φ⁺|`.
* `rr Q i`: the length of the `τ_D`-segment starting at `[P_i]` (first return of `τ_D^k [P_i]` to an initial
  class); `ncard_realized_eq_sum`: `|Realized Q| = Σ_i rr Q i` (the segments partition `Realized Q`).
* `rr_eq_of_coxeter`: computing `rr` from the `Φ`-orbit of `[P_i]`.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

variable {n : ℕ}

/-- The realized `d`-vectors. -/
def Realized (Q : Mat n) : Set (Vec n) := {d | ∃ p a, dvec Q p a = d}

lemma projClass_injective (Q : Mat n) : Function.Injective (projClass Q) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hij
  · have := congrFun h i; rw [projClass_self, projClass_of_lt Q hij] at this; exact one_ne_zero this
  · have := congrFun h j; rw [projClass_self, projClass_of_lt Q hij] at this; exact zero_ne_one this

section

variable {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q)
include hQ hup

lemma projClass_ne_neg (i j : Fin n) : projClass Q i ≠ -projClass Q j := by
  intro h
  have := congrFun h i
  rw [projClass_self, Pi.neg_apply] at this
  have := projClass_nonneg (B := Q) hup j i
  omega

lemma projClass_mem (i : Fin n) : projClass Q i ∈ Realized Q := ⟨[], i, dvec_nil hQ hup i⟩

lemma tauD_mem {d : Vec n} (hd : d ∈ Realized Q) : tauD Q d ∈ Realized Q := by
  obtain ⟨p, a, rfl⟩ := hd; exact ⟨srcRound n ++ p, a, dvec_srcRound_append hQ hup p a⟩

lemma tauInvD_mem {d : Vec n} (hd : d ∈ Realized Q) : tauInvD Q d ∈ Realized Q := by
  obtain ⟨p, a, rfl⟩ := hd; exact ⟨(srcRound n).reverse ++ p, a, dvec_revRound_append hQ hup p a⟩

lemma tauD_iter_mem {d : Vec n} (hd : d ∈ Realized Q) (k : ℕ) : (tauD Q)^[k] d ∈ Realized Q := by
  induction k with
  | zero => exact hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact tauD_mem hQ hup ih

lemma tauInvD_iter_mem {d : Vec n} (hd : d ∈ Realized Q) (k : ℕ) : (tauInvD Q)^[k] d ∈ Realized Q := by
  induction k with
  | zero => exact hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact tauInvD_mem hQ hup ih

lemma tauInvD_tauD_of_mem {d : Vec n} (hd : d ∈ Realized Q) : tauInvD Q (tauD Q d) = d := by
  obtain ⟨p, a, rfl⟩ := hd; exact tauInvD_tauD_dvec hQ hup p a

lemma tauD_tauInvD_of_mem {d : Vec n} (hd : d ∈ Realized Q) : tauD Q (tauInvD Q d) = d := by
  obtain ⟨p, a, rfl⟩ := hd; exact tauD_tauInvD_dvec hQ hup p a

lemma tauInvD_iter_tauD_iter {d : Vec n} (hd : d ∈ Realized Q) (k : ℕ) :
    (tauInvD Q)^[k] ((tauD Q)^[k] d) = d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      tauInvD_tauD_of_mem hQ hup (tauD_iter_mem hQ hup hd k), ih]

lemma tauD_iter_tauInvD_iter' {d : Vec n} (hd : d ∈ Realized Q) (k : ℕ) :
    (tauD Q)^[k] ((tauInvD Q)^[k] d) = d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      tauD_tauInvD_of_mem hQ hup (tauInvD_iter_mem hQ hup hd k), ih]

/-- Realized `d`-vectors are initial classes or negative roots. -/
lemma mem_realized_cases {d : Vec n} (hd : d ∈ Realized Q) :
    (∃ i, d = projClass Q i) ∨ (Nonneg (-d) ∧ bil (cartan Q) (-d) (-d) = 2) := by
  obtain ⟨p, a, rfl⟩ := hd
  rcases dvec_sign hQ hup p a with h | ⟨i, hi⟩
  · right
    refine ⟨fun r => by have := h r; simp only [Pi.neg_apply]; omega, ?_⟩
    rw [bil_neg_left, bil_neg_right, neg_neg]
    exact (dvec_isRealRoot hQ hup p a).bil_self (isCartanLike_cartan hQ)
  · exact Or.inl ⟨i, hi⟩

variable (hpd : FiniteType.PosDef (cartan Q))
include hpd

/-- A `τ_D`-orbit of a realized vector returns: `τ_D^p d = d` for some `p ≥ 1`. -/
lemma exists_period {d : Vec n} (hd : d ∈ Realized Q) : ∃ p, 1 ≤ p ∧ (tauD Q)^[p] d = d := by
  obtain ⟨k1, k2, hlt, heq⟩ := (realized_finite hQ hup hpd).exists_lt_map_eq_of_forall_mem
    (f := fun k => (tauD Q)^[k] d) fun k => tauD_iter_mem hQ hup hd k
  refine ⟨k2 - k1, by omega, ?_⟩
  have e : (tauD Q)^[k2] d = (tauD Q)^[k1] ((tauD Q)^[k2 - k1] d) := by
    rw [← Function.iterate_add_apply]; congr 1; omega
  have := congrArg ((tauInvD Q)^[k1]) heq
  simp only at this
  rw [e, tauInvD_iter_tauD_iter hQ hup hd, tauInvD_iter_tauD_iter hQ hup (tauD_iter_mem hQ hup hd _)]
    at this
  exact this.symm

lemma exists_return (i : Fin n) : ∃ k, 1 ≤ k ∧ ∃ j, (tauD Q)^[k] (projClass Q i) = projClass Q j := by
  obtain ⟨p, hp, hper⟩ := exists_period hQ hup hpd (projClass_mem hQ hup i)
  exact ⟨p, hp, i, hper⟩

end

open Classical in
/-- The length of the `τ_D`-segment at `[P_i]`: the first `k ≥ 1` with `τ_D^k [P_i]` an initial class. -/
noncomputable def rr (Q : Mat n) (i : Fin n) : ℕ :=
  if h : ∃ k, 1 ≤ k ∧ ∃ j, (tauD Q)^[k] (projClass Q i) = projClass Q j then Nat.find h else 0

section Segments

variable {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : FiniteType.PosDef (cartan Q))
include hQ hup hpd

lemma rr_spec (i : Fin n) : 1 ≤ rr Q i ∧ ∃ j, (tauD Q)^[rr Q i] (projClass Q i) = projClass Q j := by
  classical
  have h := exists_return hQ hup hpd i
  rw [rr, dif_pos h]; exact Nat.find_spec h

lemma rr_min (i : Fin n) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < rr Q i) (j : Fin n) :
    (tauD Q)^[k] (projClass Q i) ≠ projClass Q j := by
  classical
  have h := exists_return hQ hup hpd i
  intro e
  rw [rr, dif_pos h] at hk
  exact Nat.find_min h hk ⟨hk1, j, e⟩

/-- The segment map `(i, k) ↦ τ_D^k [P_i]`, `k < rr Q i`. -/
noncomputable def segMap (Q : Mat n) : (Σ i : Fin n, Fin (rr Q i)) → Vec n :=
  fun x => (tauD Q)^[x.2] (projClass Q x.1)

lemma segMap_injective : Function.Injective (segMap Q) := by
  have key : ∀ (i i' : Fin n) (k k' : ℕ), k ≤ k' → k' < rr Q i' →
      (tauD Q)^[k] (projClass Q i) = (tauD Q)^[k'] (projClass Q i') → k = k' ∧ i = i' := by
    intro i i' k k' hle hk' e
    have e2 : projClass Q i = (tauD Q)^[k' - k] (projClass Q i') := by
      have := congrArg ((tauInvD Q)^[k]) e
      simp only at this
      rw [tauInvD_iter_tauD_iter hQ hup (projClass_mem hQ hup i)] at this
      rw [this, show k' = k + (k' - k) by omega, Function.iterate_add_apply,
        tauInvD_iter_tauD_iter hQ hup (tauD_iter_mem hQ hup (projClass_mem hQ hup i') _)]
      congr 1; omega
    by_cases hkk : k = k'
    · subst hkk; simp at e2; exact ⟨rfl, projClass_injective Q e2⟩
    · exact absurd e2.symm (rr_min hQ hup hpd i' (by omega) (by omega) i)
  rintro ⟨i, k⟩ ⟨i', k'⟩ h
  simp only [segMap] at h
  rcases le_total (k : ℕ) k' with hle | hle
  · obtain ⟨hk, hi⟩ := key i i' k k' hle k'.isLt h
    subst hi; simp only [Sigma.mk.injEq, heq_eq_eq, true_and]; exact Fin.ext hk
  · obtain ⟨hk, hi⟩ := key i' i k' k hle k.isLt h.symm
    subst hi; simp only [Sigma.mk.injEq, heq_eq_eq, true_and]; exact Fin.ext hk.symm

lemma range_segMap : Set.range (segMap Q) = Realized Q := by
  classical
  ext d
  constructor
  · rintro ⟨x, rfl⟩; exact tauD_iter_mem hQ hup (projClass_mem hQ hup _) _
  · intro hd
    obtain ⟨p, a, rfl⟩ := hd
    have hex := exists_revRep_projClass hQ hup hpd p a
    set j := Nat.find hex with hj
    obtain ⟨i, hi⟩ := Nat.find_spec hex
    have hdj : dvec Q p a = (tauD Q)^[j] (projClass Q i) := by
      rw [← hi, tauD_iter_tauInvD_iter' hQ hup ⟨p, a, rfl⟩]
    have hjr : j < rr Q i := by
      by_contra hcon
      push Not at hcon
      obtain ⟨hr1, i', hi'⟩ := rr_spec hQ hup hpd i
      have : (tauInvD Q)^[j - rr Q i] (dvec Q p a) = projClass Q i' := by
        have e : (tauD Q)^[j] (projClass Q i) =
            (tauD Q)^[j - rr Q i] ((tauD Q)^[rr Q i] (projClass Q i)) := by
          rw [← Function.iterate_add_apply]; congr 1; omega
        rw [hdj, e, tauInvD_iter_tauD_iter hQ hup (tauD_iter_mem hQ hup (projClass_mem hQ hup i) _), hi']
      exact Nat.find_min hex (show j - rr Q i < j by omega) ⟨i', this⟩
    exact ⟨⟨i, ⟨j, hjr⟩⟩, hdj.symm⟩

/-- **`|Realized Q| = Σ_i rr Q i`.** -/
theorem ncard_realized_eq_sum : (Realized Q).ncard = ∑ i, rr Q i := by
  rw [← range_segMap hQ hup hpd, Set.ncard_range_of_injective (segMap_injective hQ hup hpd),
    Nat.card_sigma]
  simp

/-- Computing `rr` from the `Φ`-orbit: if `Φ^k [P_i]` is nonpositive for `1 ≤ k ≤ K`, not of the form
`-[P_j]` for `k < K`, and `Φ^K [P_i] = -[P_j]`, then `rr Q i = K + 1`. -/
theorem rr_eq_of_coxeter (i : Fin n) (K : ℕ) (hK : 1 ≤ K)
    (hneg : ∀ k, 1 ≤ k → k ≤ K → Nonpos ((coxeter Q *ᵥ ·)^[k] (projClass Q i)))
    (hnot : ∀ k, 1 ≤ k → k < K → ∀ j, (coxeter Q *ᵥ ·)^[k] (projClass Q i) ≠ -projClass Q j)
    (hend : ∃ j, (coxeter Q *ᵥ ·)^[K] (projClass Q i) = -projClass Q j) : rr Q i = K + 1 := by
  have hagree : ∀ k, k ≤ K → (tauD Q)^[k] (projClass Q i) = (coxeter Q *ᵥ ·)^[k] (projClass Q i) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      apply tauD_of_not
      intro j
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact projClass_ne_neg hQ hup i j
      · exact hnot k hk0 (by omega) j
  have hnotP : ∀ k, 1 ≤ k → k ≤ K → ∀ j, (tauD Q)^[k] (projClass Q i) ≠ projClass Q j := by
    intro k hk1 hkK j e
    rw [hagree k hkK] at e
    have := hneg k hk1 hkK j
    rw [e, projClass_self] at this; omega
  obtain ⟨hr1, j0, hj0⟩ := rr_spec hQ hup hpd i
  obtain ⟨j, hj⟩ := hend
  have hret : (tauD Q)^[K + 1] (projClass Q i) = projClass Q j := by
    rw [Function.iterate_succ_apply', hagree K le_rfl, hj, tauD_neg_projClass]
  apply le_antisymm
  · by_contra hcon; push Not at hcon
    exact rr_min hQ hup hpd i (by omega) hcon j hret
  · by_contra hcon; push Not at hcon
    exact hnotP _ hr1 (by omega) j0 hj0

end Segments

end QuiverMutation.FZCount
