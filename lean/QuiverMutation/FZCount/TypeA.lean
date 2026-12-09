import QuiverMutation.FZCount.Split
import QuiverMutation.FZCount.Catalan

/-!
# FZCOUNT, type `A_n`

For the linearly oriented `A_n` (`dynA n`, arrows `i → i+1`):

* `projClass_dynA`: `[P_i] = 1_{[i, n-1]}`; `coxeter_dynA_iv`: `Φ 1_{[a,b]} = 1_{[a+1,b+1]}` (`b+1 < n`) and
  `Φ 1_{[a,n-1]} = -1_{[0,a]}`; hence `rr_dynA`: the `τ`-segment of `[P_i]` has length `n + 1 - i`;
* `NQ_Qdel_dynA`: `A_n ∖ i = A_i ⊔ A_{n-1-i}`;
* **`NQ_dynA`**: `N(A_n) = C_{n+1}` (Catalan), by the cluster recursion and `typeA_identity`;
* `card_realized_dynA`: `Σ_i rr_i = n(n+3)/2` realized `d`-vectors.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType FPSTData

variable {n : ℕ}

/-- The interval vector `1_{[a,b]}`. -/
def iv (n a b : ℕ) : Vec n := fun j => if a ≤ (j : ℕ) ∧ (j : ℕ) ≤ b then 1 else 0

lemma companion_dynA (a b : Fin n) :
    companion (dynA n) a b = if a = b then 1 else if (a : ℕ) + 1 = b then -1 else 0 := by
  simp only [companion, dynA, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> omega

lemma sum_shift (v : Vec n) (j : ℕ) :
    (∑ k : Fin n, if j = (k : ℕ) then v k else 0) = if h : j < n then v ⟨j, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro k _ hk; rw [if_neg]; intro e; exact hk (Fin.ext e.symm)
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro e; exact h (e ▸ k.isLt)

lemma U_mulVec_dynA (v : Vec n) (j : Fin n) :
    (companion (dynA n) *ᵥ v) j = v j - if h : (j : ℕ) + 1 < n then v ⟨j + 1, h⟩ else 0 := by
  have e : ∀ k, companion (dynA n) j k * v k =
      (if j = k then v k else 0) - (if (j : ℕ) + 1 = (k : ℕ) then v k else 0) := by
    intro k; rw [companion_dynA]
    by_cases h1 : j = k
    · subst h1; simp
    · by_cases h2 : (j : ℕ) + 1 = (k : ℕ) <;> simp [h1, h2]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_ite_eq, sum_shift]
  simp

lemma UT_mulVec_dynA (v : Vec n) (j : Fin n) :
    ((companion (dynA n))ᵀ *ᵥ v) j = v j - if h : 0 < (j : ℕ) then v ⟨j - 1, by omega⟩ else 0 := by
  have e : ∀ k, (companion (dynA n))ᵀ j k * v k =
      (if j = k then v k else 0) - (if (j : ℕ) - 1 = (k : ℕ) ∧ 0 < (j : ℕ) then v k else 0) := by
    intro k; rw [transpose_apply, companion_dynA]
    by_cases h1 : j = k
    · subst h1
      have : ¬((j : ℕ) - 1 = (j : ℕ) ∧ 0 < (j : ℕ)) := by omega
      simp [this]
    · have h1' : k ≠ j := Ne.symm h1
      by_cases h2 : (k : ℕ) + 1 = (j : ℕ)
      · rw [if_neg h1', if_pos h2, if_neg h1, if_pos ⟨by omega, by omega⟩]; ring
      · rw [if_neg h1', if_neg h2, if_neg h1, if_neg (by omega)]; ring
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  congr 1
  by_cases hj : 0 < (j : ℕ)
  · rw [dif_pos hj]
    have := sum_shift v ((j : ℕ) - 1)
    rw [dif_pos (by omega)] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hj, and_true]
  · rw [dif_neg hj]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; tauto

lemma projClass_dynA (i : Fin n) : projClass (dynA n) i = iv n i (n - 1) := by
  apply companion_transpose_mulVec_injective (dynA n)
  rw [companion_transpose_mulVec_projClass]
  funext j
  rw [UT_mulVec_dynA]
  simp only [iv, simple, Pi.single_apply]
  have := j.isLt; have := i.isLt
  split_ifs with h1 h2 h3 h4 <;> first | rfl | (simp_all [Fin.ext_iff]; omega) | omega

/-- `Φ v = w` if `U w = -Uᵀ v`. -/
lemma coxeter_eq_of {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) {v w : Vec n}
    (h : companion Q *ᵥ w = -((companion Q)ᵀ *ᵥ v)) : coxeter Q *ᵥ v = w := by
  have h1 : companion Q *ᵥ (coxeter Q *ᵥ v) = companion Q *ᵥ w := by
    rw [mulVec_mulVec, companion_mul_coxeter hQ hup, neg_mulVec, h]
  have := congrArg (companionInv Q *ᵥ ·) h1
  simp only [mulVec_mulVec] at this
  rwa [← Matrix.mul_assoc, companionInv_mul, Matrix.one_mul, one_mulVec] at this

lemma coxeter_dynA_iv (a b : ℕ) (hab : a ≤ b) (hb : b + 1 < n) :
    coxeter (dynA n) *ᵥ iv n a b = iv n (a + 1) (b + 1) := by
  apply coxeter_eq_of (dynA_isSkew n) (dynA_upper n)
  funext j
  rw [U_mulVec_dynA, Pi.neg_apply, UT_mulVec_dynA]
  simp only [iv]
  split_ifs <;> simp_all <;> omega

lemma coxeter_dynA_iv_last (a : ℕ) (ha : a < n) :
    coxeter (dynA n) *ᵥ iv n a (n - 1) = -iv n 0 a := by
  apply coxeter_eq_of (dynA_isSkew n) (dynA_upper n)
  funext j
  rw [U_mulVec_dynA, Pi.neg_apply, Pi.neg_apply, UT_mulVec_dynA]
  simp only [iv, Pi.neg_apply]
  have := j.isLt
  split_ifs <;> simp_all <;> omega

lemma posDef_dynA (hn : 1 ≤ n) : FiniteType.PosDef (cartan (dynA n)) :=
  DynkinFamily.posDef_cartan (X := DynkinFamily.A) hn

/-- **The `τ`-segments of `A_n`**: `rr (dynA n) i = n + 1 - i`. -/
theorem rr_dynA (i : Fin n) : rr (dynA n) i = n - i + 1 := by
  have hi := i.isLt
  have hn : 1 ≤ n := by omega
  have horb : ∀ t, 1 ≤ t → t ≤ n - i →
      (coxeter (dynA n) *ᵥ ·)^[t] (projClass (dynA n) i) = -iv n (t - 1) (i + t - 1) := by
    intro t ht1 ht
    induction t with
    | zero => omega
    | succ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · simp only [zero_add, Function.iterate_one]
        rw [projClass_dynA, coxeter_dynA_iv_last _ hi]
        congr 1
      · rw [Function.iterate_succ_apply', ih htp (by omega), mulVec_neg,
          coxeter_dynA_iv _ _ (by omega) (by omega)]
        congr 2 <;> omega
  refine rr_eq_of_coxeter (dynA_isSkew n) (dynA_upper n) (posDef_dynA hn) i (n - i) (by omega) ?_ ?_ ?_
  · intro t ht1 ht r
    rw [horb t ht1 ht]
    simp only [iv, Pi.neg_apply]; split_ifs <;> omega
  · intro t ht1 ht j hj
    rw [horb t ht1 (by omega), projClass_dynA] at hj
    have h1 := congrFun hj ⟨n - 1, by omega⟩
    simp only [iv, Pi.neg_apply, neg_inj] at h1
    have := j.isLt
    (try split_ifs at h1) <;> omega
  · refine ⟨⟨n - 1 - i, by omega⟩, ?_⟩
    rw [horb _ (by omega) le_rfl, projClass_dynA]
    congr 2 <;> simp <;> omega

lemma val_succAbove {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    (i.succAbove j : ℕ) = if (j : ℕ) < (i : ℕ) then (j : ℕ) else (j : ℕ) + 1 := by
  by_cases h : (j : ℕ) < (i : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; exact h), if_pos h]; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega), if_neg h]; simp

/-- **`A_{m+1} ∖ i = A_i ⊔ A_{m-i}`.** -/
theorem NQ_Qdel_dynA (m : ℕ) (i : Fin (m + 1)) :
    NQ (Qdel (dynA (m + 1)) i) = NQ (dynA i) * NQ (dynA (m - i)) := by
  have hi := i.isLt
  set e : Fin i ⊕ Fin (m - i) ≃ Fin m := finSumFinEquiv.trans (finCongr (by omega)) with he
  have hl : ∀ x : Fin i, ((e (.inl x)) : ℕ) = x := fun x => by simp [he]
  have hr : ∀ y : Fin (m - i), ((e (.inr y)) : ℕ) = i + y := fun y => by simp [he]
  have h0 : ∀ x y, Qdel (dynA (m + 1)) i (e (.inl x)) (e (.inr y)) = 0 := by
    intro x y
    simp only [Qdel, submatrix_apply, dynA, val_succAbove, hl, hr]
    have := x.isLt
    split_ifs <;> omega
  rw [NQ_split e (Qdel_isSkew (dynA_isSkew _) i) (Qdel_upper (dynA_upper _) i) h0]
  congr 2
  · ext x y
    simp only [Qdel, submatrix_apply, Function.comp_apply, dynA, val_succAbove, hl]
    have := x.isLt; have := y.isLt
    split_ifs <;> omega
  · ext x y
    simp only [Qdel, submatrix_apply, Function.comp_apply, dynA, val_succAbove, hr]
    split_ifs <;> omega

lemma NQ_zero (Q : Mat 0) : NQ Q = 1 := by
  have : {S | ∃ p, S = colset (seedOf Q p)} = {∅} := by
    ext S; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩; simp [colset]
    · rintro rfl; exact ⟨[], by simp [colset]⟩
  rw [NQ, this, Set.ncard_singleton]

/-- **`N(A_k) = C_{k+1}`** (the number of clusters of type `A_k` is a Catalan number). -/
theorem NQ_dynA (k : ℕ) : NQ (dynA k) = catalan (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | m
    · rw [NQ_zero, catalan_one]
    · have hrec := recursion (dynA_isSkew (m + 1)) (dynA_upper (m + 1)) (posDef_dynA (by omega))
      have hsum : ∑ i : Fin (m + 1), rr (dynA (m + 1)) i * NQ (Qdel (dynA (m + 1)) i) =
          ∑ i ∈ Finset.range (m + 1), (m + 2 - i) * catalan (i + 1) * catalan (m + 1 - i) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i => (m + 2 - i) * catalan (i + 1) * catalan (m + 1 - i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := i.isLt
        rw [rr_dynA, NQ_Qdel_dynA, ih i (by omega), ih (m - i) (by omega),
          show m - i + 1 = m + 1 - i by omega, show m + 1 - i + 1 = m + 2 - i by omega]
        ring
      rw [hsum, typeA_identity] at hrec
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hrec

/-- `|Realized (dynA n)| · 2 = n (n + 3)`. -/
theorem card_realized_dynA (hn : 1 ≤ n) : (Realized (dynA n)).ncard * 2 = n * (n + 3) := by
  rw [ncard_realized_eq_sum (dynA_isSkew n) (dynA_upper n) (posDef_dynA hn)]
  simp only [rr_dynA]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - i + 1)]
  have hr : ∑ i ∈ Finset.range n, (n - i + 1) = ∑ i ∈ Finset.range n, (i + 2) := by
    rw [← Finset.sum_range_reflect (fun i => i + 2) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi; omega
  rw [hr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, add_mul,
    Finset.sum_range_id_mul_two]
  rcases n with _ | k
  · rfl
  · simp only [Nat.add_sub_cancel]; ring

end QuiverMutation.FZCount
