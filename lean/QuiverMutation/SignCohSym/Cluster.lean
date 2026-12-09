import QuiverMutation.SignCohSym.MIW
import QuiverMutation.SignCoh.Cluster

/-!
# The Nakanishi–Zelevinsky dualities for skew-symmetrizable roots, under bounded sign-coherence

Skew-symmetrizable version of `SignCoh/Cluster.lean`: all roots `R` with a fixed symmetrizer `d` (`IsSymz d R`).
[NZ, Thm 1.2 (1.12)] `C_t^{R;t₀} C_{t₀}^{-B_t;t} = I` and [NZ, Prop 1.4 (1.16)] (the left-end step) have the same form
as in the skew-symmetric case. The only skew-symmetric input of `FK.leftE_step` is the row identity
`row ℓ of B_t = s · row k of (R C_t)` when `c_ℓ = s e_k` (from `GᵀC = 1`, `G B_t = R C`); here it is derived from
* `exchange_ofS`: `D B_t = C_tᵀ (D R) C_t` ([NZ, (2.?) eq:Bt-thru-B-and-C]), and
* `dint`: `d_j ∣ d_i c_ij` for every `C`-matrix of a root with symmetrizer `d` (i.e. `D C D⁻¹` is integral),
  applied to `C_t` and to `C_{t₀}^{-B_t;t} = C_t⁻¹`, which forces `d_k = d_ℓ` when `c_ℓ = ±e_k` ([NZ, §3]).

[NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh QuiverMutation.FK Matrix

variable {n : ℕ} {d : Fin n → ℤ}

/-- Sign-coherence for all roots with symmetrizer `d` and all paths of length `≤ m`. -/
def SCleS (d : Fin n → ℤ) (m : ℕ) : Prop :=
  ∀ R : Mat n, IsSymz d R → ∀ q : List (Fin n), q.length ≤ m → SCAt R q

/-- `D B_q = C_qᵀ (D R) C_q`, from sign-coherence along shorter paths. -/
theorem exchange_ofS {R : Mat n} (hR : IsSymz d R) : ∀ q : List (Fin n),
    (∀ q' : List (Fin n), q'.length < q.length → SCAt R q') →
    Om d (seedOf R q).B = (seedOf R q).Cᵀ * Om d R * (seedOf R q).C := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton q k ih =>
    intro h
    set t := seedOf R q
    have hBs : IsSymz d t.B := by rw [seedOf_B]; exact hR.mutateSeq q
    obtain ⟨hs, hsign⟩ := sgnCol_spec (h q (by simp) k)
    rw [seedOf_append_singleton]
    change Om d (QuiverMutation.mutate k t.B) = (t.mutate k).Cᵀ * Om d R * (t.mutate k).C
    rw [Om_mutate hBs k hs, mutate_C_eq_mul t k hs hsign,
      ih fun q' hq' => h q' (by simp; omega), transpose_mul]
    simp only [Matrix.mul_assoc]

/-- `D C D⁻¹` is integral: `d_j ∣ d_i c_ij` for every `C`-matrix of a root with symmetrizer `d`. -/
theorem dint {R : Mat n} (hR : IsSymz d R) : ∀ q : List (Fin n), ∀ i j, d j ∣ d i * (seedOf R q).C i j := by
  intro q
  induction q using List.reverseRecOn with
  | nil =>
    intro i j
    simp only [seedOf_nil, Matrix.one_apply]
    split_ifs with h
    · subst h; simp
    · simp
  | append_singleton q k ih =>
    intro i j
    have hBs : IsSymz d (seedOf R q).B := by rw [seedOf_B]; exact hR.mutateSeq q
    rw [seedOf_append_singleton]
    simp only [Seed.mutate]
    split_ifs with hj
    · subst hj; rw [mul_neg]; exact (ih i j).neg_right
    · set C := (seedOf R q).C
      set Bq := (seedOf R q).B
      obtain ⟨m, hm⟩ := ih i k
      have hsym := hBs.2 k j
      have e1 : d j ∣ d i * (pos (C i k) * pos (Bq k j)) := by
        have : d i * (pos (C i k) * pos (Bq k j)) = pos m * (d j * pos (-Bq j k)) := by
          rw [← mul_assoc, mul_pos_eq (hR.pos i), hm, ← mul_pos_eq (hR.pos k), mul_pos_eq (hR.pos j),
            mul_comm (d k) (pos m), mul_assoc, mul_pos_eq (hR.pos k), hsym, mul_neg]
        rw [this]; exact (dvd_mul_right (d j) _).mul_left _
      have e2 : d j ∣ d i * (pos (-C i k) * pos (-Bq k j)) := by
        have : d i * (pos (-C i k) * pos (-Bq k j)) = pos (-m) * (d j * pos (Bq j k)) := by
          rw [← mul_assoc, mul_pos_eq (hR.pos i), mul_neg, hm, ← mul_neg, ← mul_pos_eq (hR.pos k),
            mul_pos_eq (hR.pos j), mul_comm (d k) (pos (-m)), mul_assoc, mul_pos_eq (hR.pos k), mul_neg,
            hsym, neg_neg]
        rw [this]; exact (dvd_mul_right (d j) _).mul_left _
      rw [mul_sub, mul_add]
      exact ((ih i j).add e1).sub e2

/-- The row identity replacing `GᵀC = 1`, `G B_t = R C`: if `c_ℓ = s e_k` then row `ℓ` of `B_q` is
`s ·` row `k` of `R C_q`. -/
theorem hrowS {R : Mat n} (hR : IsSymz d R) (q : List (Fin n))
    (hsc : ∀ q' : List (Fin n), q'.length < q.length → SCAt R q') (hI : (seedOf R q).C * oppC R q = 1)
    {k ℓ : Fin n} {s : ℤ} (hs : s = 1 ∨ s = -1) (hcol : ∀ i, (seedOf R q).C i ℓ = if i = k then s else 0) :
    ∀ j, (seedOf R q).B ℓ j = s * ∑ a, R k a * (seedOf R q).C a j := by
  intro j
  have hno : ¬ ∃ i, i ≠ k ∧ (seedOf R q).C i ℓ ≠ 0 := by
    rintro ⟨i, hi, hne⟩; rw [hcol i, if_neg hi] at hne; exact hne rfl
  obtain ⟨-, -, hD⟩ := cols_of_not_offRow hI hno
  rw [sgnCol_of_col hs hcol] at hD
  have h1 := dint hR q k ℓ
  rw [hcol k, if_pos rfl] at h1
  have h2 := dint (R := -(mutateSeq q R)) (hR.mutateSeq q).neg q.reverse ℓ k
  change d k ∣ d ℓ * oppC R q ℓ k at h2
  rw [hD ℓ, if_pos rfl] at h2
  have hkl : d k = d ℓ := by
    have a1 : d ℓ ∣ d k := by rcases hs with rfl | rfl <;> simpa using h1
    have a2 : d k ∣ d ℓ := by rcases hs with rfl | rfl <;> simpa using h2
    exact Int.dvd_antisymm (hR.pos k).le (hR.pos ℓ).le a2 a1
  have e := congrFun (congrFun (exchange_ofS hR q hsc) ℓ) j
  simp only [Om_apply, Matrix.mul_apply, transpose_apply, hcol, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
  have e' : d ℓ * (seedOf R q).B ℓ j = d ℓ * (s * ∑ a, R k a * (seedOf R q).C a j) := by
    rw [e, ← hkl, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  exact mul_left_cancel₀ (hR.pos ℓ).ne' e'

/-- `FK.leftE_step` with the row identity as hypothesis (instead of `GᵀC = 1`, `G B_t = R C`). -/
theorem leftE_stepS {R Bt C D : Mat n} {k ℓ : Fin n} (hkk : R k k = 0) (hℓℓ : Bt ℓ ℓ = 0)
    (hCD : C * D = 1)
    (hrow : ∀ s : ℤ, (s = 1 ∨ s = -1) → (∀ i, C i ℓ = if i = k then s else 0) →
      ∀ j, Bt ℓ j = s * ∑ a, R k a * C a j)
    (hcohC : (∀ i, 0 ≤ C i ℓ) ∨ ∀ i, C i ℓ ≤ 0)
    (hcohD : (∀ i, 0 ≤ D i k) ∨ ∀ i, D i k ≤ 0)
    (hcohC1 : (∀ i, 0 ≤ (leftE (sgnCol D k) k R * C) i ℓ) ∨
      ∀ i, (leftE (sgnCol D k) k R * C) i ℓ ≤ 0)
    (hcohD1 : (∀ i, 0 ≤ ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) i k) ∨
      ∀ i, ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) i k ≤ 0) :
    leftE (sgnCol D k) k R * C * (1 + rowE (sgnCol (leftE (sgnCol D k) k R * C) ℓ) ℓ Bt) =
      leftE (sgnCol ((1 + rowE (sgnCol C ℓ) ℓ Bt) * D) k) k R *
        (C * (1 + rowE (sgnCol C ℓ) ℓ Bt)) := by
  by_cases hoff : ∃ i, i ≠ k ∧ C i ℓ ≠ 0
  · rw [sgnCol_leftE_mul hcohC hcohC1 hoff,
      sgnCol_one_add_rowE_mul hcohD hcohD1 ((offRow_iff hCD k ℓ).1 hoff), Matrix.mul_assoc]
  · obtain ⟨hs, hcolC, hcolD⟩ := cols_of_not_offRow hCD hoff
    set s := sgnCol C ℓ
    have hneg : -s = 1 ∨ -s = -1 := by rcases hs with h | h <;> rw [h] <;> simp
    have hεD : sgnCol D k = s := sgnCol_of_col hs hcolD
    rw [hεD, sgnCol_of_col hneg (col_one_add_rowE_mul_of_col hcolC),
      sgnCol_of_col hneg (col_one_add_rowE_mul_of_col hcolD), Matrix.mul_assoc]
    exact leftE_flip' hkk hs hcolC (hrow s hs hcolC) hℓℓ

/-- (II_{d+1}) for `q ++ [ℓ]` from `R` (skew-symmetrizable). -/
lemma dualII_append_ofS {R : Mat n} (hR : IsSymz d R) (q : List (Fin n)) (k ℓ : Fin n)
    (hI : (seedOf R q).C * oppC R q = 1)
    (hII : (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C)
    (hopp : oppC R (q ++ [ℓ]) = (1 + rowE (sgnCol (seedOf R q).C ℓ) ℓ (seedOf R q).B) * oppC R q)
    (hC1 : (∀ i, 0 ≤ (seedOf (mutate k R) (k :: q)).C i ℓ) ∨ (∀ i, (seedOf (mutate k R) (k :: q)).C i ℓ ≤ 0))
    (hD1 : (∀ i, 0 ≤ oppC R (q ++ [ℓ]) i k) ∨ (∀ i, oppC R (q ++ [ℓ]) i k ≤ 0))
    (hCq : (∀ i, 0 ≤ (seedOf R q).C i ℓ) ∨ (∀ i, (seedOf R q).C i ℓ ≤ 0))
    (hDq : (∀ i, 0 ≤ oppC R q i k) ∨ (∀ i, oppC R q i k ≤ 0))
    (hrow : ∀ s : ℤ, (s = 1 ∨ s = -1) → (∀ i, (seedOf R q).C i ℓ = if i = k then s else 0) →
      ∀ j, (seedOf R q).B ℓ j = s * ∑ a, R k a * (seedOf R q).C a j) :
    (seedOf (mutate k R) (k :: (q ++ [ℓ]))).C =
      leftE (sgnCol (oppC R (q ++ [ℓ])) k) k R * (seedOf R (q ++ [ℓ])).C := by
  have hkk : R k k = 0 := hR.diag k
  have hℓℓ : (seedOf R q).B ℓ ℓ = 0 := by rw [seedOf_B]; exact (hR.mutateSeq q).diag ℓ
  have hB1 : (seedOf (mutate k R) (k :: q)).B = (seedOf R q).B := by
    rw [seedOf_B, seedOf_B, mutateSeq_cons, mutate_mutate]
  have hcohC1 := hC1
  rw [hII] at hcohC1
  have hcohD1 := hD1
  rw [hopp] at hcohD1
  have step := leftE_stepS hkk hℓℓ hI hrow hCq hDq hcohC1 hcohD1
  rw [← List.cons_append, cmat_append_singleton_of hC1, hB1, hII, step, hopp, cmat_append_singleton_of hCq]

lemma oppC_sc_ofS {m : ℕ} (hH : SCleS d m) {R : Mat n} (hR : IsSymz d R) {q : List (Fin n)} (hq : q.length ≤ m)
    (k : Fin n) : (∀ i, 0 ≤ oppC R q i k) ∨ (∀ i, oppC R q i k ≤ 0) :=
  hH _ (hR.mutateSeq q).neg q.reverse (by rw [List.length_reverse]; exact hq) k

/-- **[NZ, §3]** (I) and (II) at every root with symmetrizer `d` and every path of length `m' ≤ m`, under
`SCleS d m`. -/
theorem nz_len_ofS {m : ℕ} (hH : SCleS d m) : ∀ m', m' ≤ m → ∀ (R : Mat n), IsSymz d R →
    ∀ q : List (Fin n), q.length = m' →
      (seedOf R q).C * oppC R q = 1 ∧
        ∀ k, (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C := by
  intro m'
  induction m' with
  | zero =>
    intro _ R _ q hq
    rw [List.length_eq_zero_iff.1 hq]
    exact nzDual_nil R
  | succ m' ih =>
    intro hd R hR q hq
    refine ⟨?_, fun k => ?_⟩
    · cases q with
      | nil => simp at hq
      | cons k q =>
        have hq' : q.length = m' := by simpa using hq
        have hR' := hR.mutate k
        obtain ⟨hI, hII⟩ := ih (by omega) (mutate k R) hR' q hq'
        have h := dualI_cons_of q k (oppC_sc_ofS hH hR' (by omega) k) hI (hII k)
        rwa [mutate_mutate] at h
    · rcases List.eq_nil_or_concat q with rfl | ⟨q, ℓ, rfl⟩
      · simp at hq
      · rw [List.concat_eq_append] at hq ⊢
        have hq' : q.length = m' := by simpa using hq
        obtain ⟨hI, hII⟩ := ih (by omega) R hR q hq'
        have hopp := oppC_append_singleton_of q ℓ
          ((ih (by omega) _ (hR.mutateSeq q).neg q.reverse
            (by rw [List.length_reverse, hq'])).2 ℓ)
        have hlen : ∀ q' : List (Fin n), q'.length < q.length → SCAt R q' :=
          fun q' h' => hH R hR q' (by omega)
        exact dualII_append_ofS hR q k ℓ hI (hII k) hopp
          (hH _ (hR.mutate k) (k :: q) (by simp; omega) ℓ)
          (oppC_sc_ofS hH hR (by simp; omega) k)
          (hH R hR q (by omega) ℓ) (oppC_sc_ofS hH hR (by omega) k)
          (fun s hs hcol => hrowS hR q hlen hI hs hcol)

/-- (I_{m+1}) at `(μ_k R, k :: q)` from `SCleS d m` (`|q| = m`). -/
theorem dualI_succS {m : ℕ} (hH : SCleS d m) {R : Mat n} (hR : IsSymz d R) {q : List (Fin n)} (hq : q.length = m)
    (k : Fin n) : (seedOf (mutate k R) (k :: q)).C * oppC (mutate k R) (k :: q) = 1 := by
  obtain ⟨hI, hII⟩ := nz_len_ofS hH m le_rfl R hR q hq
  exact dualI_cons_of q k (oppC_sc_ofS hH hR hq.le k) hI (hII k)

end QuiverMutation.SignCohSym
