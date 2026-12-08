import QuiverMutation.FK.Duality

/-!
# The Nakanishi–Zelevinsky dualities under sign-coherence bounded by path length

Local copies of the induction of `FK/Duality.lean` ([NZ, §3]) in which the global hypothesis `SCBoth R` is replaced
by `SCle n d`: sign-coherence of the `c`-vectors of `seedOf R q` for **all** skew `R` and all paths of length `≤ d`.
This is what the facet induction (`Facet.lean`) has available at stage `d`.

[NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
-/

namespace QuiverMutation.SignCoh

open Matrix QuiverMutation.FK

variable {n : ℕ}

/-- Sign-coherence of all `c`-vectors of `seedOf R q`. -/
def SCAt (R : Mat n) (q : List (Fin n)) : Prop :=
  ∀ a, (∀ i, 0 ≤ (seedOf R q).C i a) ∨ (∀ i, (seedOf R q).C i a ≤ 0)

/-- Sign-coherence for all skew roots and all paths of length `≤ d`. -/
def SCle (n d : ℕ) : Prop := ∀ R : Mat n, IsSkew R → ∀ q : List (Fin n), q.length ≤ d → SCAt R q

lemma cmat_append_singleton_of {R : Mat n} {q : List (Fin n)} {k : Fin n}
    (h : (∀ i, 0 ≤ (seedOf R q).C i k) ∨ (∀ i, (seedOf R q).C i k ≤ 0)) :
    (seedOf R (q ++ [k])).C =
      (seedOf R q).C * (1 + rowE (sgnCol (seedOf R q).C k) k (seedOf R q).B) := by
  obtain ⟨hs, hsign⟩ := sgnCol_spec h
  rw [seedOf_append_singleton]
  exact mutate_C_eq_mul _ k hs hsign

/-- [NZ, (1.11)] `G_qᵀ C_q = 1`, from sign-coherence along shorter paths. -/
theorem gtc_of {R : Mat n} : ∀ q : List (Fin n), (∀ q' : List (Fin n), q'.length < q.length → SCAt R q') →
    (gmat R q)ᵀ * (seedOf R q).C = 1 := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton q k ih =>
    intro h
    rw [gmat_append_singleton, cmat_append_singleton_of (h q (by simp) k)]
    exact leftInv_mul (ih fun q' hq' => h q' (by simp; omega)) (one_add_rowE_sq _ _ _)

/-- `B_q = C_qᵀ R C_q`, from sign-coherence along shorter paths. -/
theorem exchange_of {R : Mat n} (hR : IsSkew R) : ∀ q : List (Fin n),
    (∀ q' : List (Fin n), q'.length < q.length → SCAt R q') →
    (seedOf R q).B = (seedOf R q).Cᵀ * R * (seedOf R q).C := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton q k ih =>
    intro h
    set t := seedOf R q
    have hBskew : IsSkew t.B := by rw [seedOf_B]; exact mutateSeq_isSkew q hR
    obtain ⟨hs, hsign⟩ := sgnCol_spec (h q (by simp) k)
    rw [seedOf_append_singleton]
    change QuiverMutation.mutate k t.B = (t.mutate k).Cᵀ * R * (t.mutate k).C
    rw [mutate_eq_transpose_mul_mul hBskew k hs, mutate_C_eq_mul t k hs hsign,
      ih fun q' hq' => h q' (by simp; omega), transpose_mul]
    simp only [Matrix.mul_assoc]

/-- [FZ IV, (6.14)] `G_q B_q = R C_q`, from sign-coherence along shorter paths. -/
theorem gmB_of {R : Mat n} (hR : IsSkew R) (q : List (Fin n))
    (h : ∀ q' : List (Fin n), q'.length < q.length → SCAt R q') :
    gmat R q * (seedOf R q).B = R * (seedOf R q).C := by
  have hCG : (seedOf R q).C * (gmat R q)ᵀ = 1 := mul_eq_one_comm.1 (gtc_of q h)
  have hGC : gmat R q * (seedOf R q).Cᵀ = 1 := by
    have := congrArg transpose hCG
    rwa [transpose_mul, transpose_transpose, transpose_one] at this
  rw [exchange_of hR q h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGC, Matrix.one_mul]

/-- The right-end step at the root `-B_q`, read as a step of `oppC` (`FK.oppC_cons`). -/
theorem oppC_cons_of {R : Mat n} (q : List (Fin n)) (k : Fin n)
    (hcol : (∀ i, 0 ≤ oppC R q i k) ∨ (∀ i, oppC R q i k ≤ 0)) :
    oppC (mutate k R) (k :: q) = oppC R q * leftE (sgnCol (oppC R q) k) k R := by
  have h := cmat_append_singleton_of (R := -(mutateSeq q R)) (q := q.reverse) (k := k) hcol
  rw [seedOf_oppC_B, one_add_rowE_neg] at h
  unfold oppC
  rw [mutateSeq_cons, mutate_mutate, List.reverse_cons]
  exact h

/-- (I_{d+1}) for `k :: q` from the root `μ_k R`, from (I_d), (II_d) at `(R, q)` (`FK.dualI_cons`). -/
lemma dualI_cons_of {R : Mat n} (q : List (Fin n)) (k : Fin n)
    (hcol : (∀ i, 0 ≤ oppC R q i k) ∨ (∀ i, oppC R q i k ≤ 0))
    (hI : (seedOf R q).C * oppC R q = 1)
    (hII : (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C) :
    (seedOf (mutate k R) (k :: q)).C * oppC (mutate k R) (k :: q) = 1 := by
  rw [hII, oppC_cons_of q k hcol]
  have hE : leftE (sgnCol (oppC R q) k) k R * leftE (sgnCol (oppC R q) k) k R = 1 :=
    one_add_rowE_sq R _ k
  calc leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C *
        (oppC R q * leftE (sgnCol (oppC R q) k) k R)
      = leftE (sgnCol (oppC R q) k) k R * ((seedOf R q).C * oppC R q) *
          leftE (sgnCol (oppC R q) k) k R := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hI, Matrix.mul_one, hE]

/-- (II_{d+1}) for `q ++ [ℓ]` from `R` (`FK.dualII_append` with explicit sign-coherence inputs). -/
lemma dualII_append_of {R : Mat n} (hR : IsSkew R) (q : List (Fin n)) (k ℓ : Fin n)
    (hI : (seedOf R q).C * oppC R q = 1)
    (hII : (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C)
    (hopp : oppC R (q ++ [ℓ]) = (1 + rowE (sgnCol (seedOf R q).C ℓ) ℓ (seedOf R q).B) * oppC R q)
    (hC1 : (∀ i, 0 ≤ (seedOf (mutate k R) (k :: q)).C i ℓ) ∨ (∀ i, (seedOf (mutate k R) (k :: q)).C i ℓ ≤ 0))
    (hD1 : (∀ i, 0 ≤ oppC R (q ++ [ℓ]) i k) ∨ (∀ i, oppC R (q ++ [ℓ]) i k ≤ 0))
    (hCq : (∀ i, 0 ≤ (seedOf R q).C i ℓ) ∨ (∀ i, (seedOf R q).C i ℓ ≤ 0))
    (hDq : (∀ i, 0 ≤ oppC R q i k) ∨ (∀ i, oppC R q i k ≤ 0))
    (hgtc : (gmat R q)ᵀ * (seedOf R q).C = 1) (hgmB : gmat R q * (seedOf R q).B = R * (seedOf R q).C) :
    (seedOf (mutate k R) (k :: (q ++ [ℓ]))).C =
      leftE (sgnCol (oppC R (q ++ [ℓ])) k) k R * (seedOf R (q ++ [ℓ])).C := by
  have hkk : R k k = 0 := by have := hR k k; omega
  have hℓℓ : (seedOf R q).B ℓ ℓ = 0 := by
    have := (show IsSkew (seedOf R q).B by rw [seedOf_B]; exact mutateSeq_isSkew q hR) ℓ ℓ
    omega
  have hB1 : (seedOf (mutate k R) (k :: q)).B = (seedOf R q).B := by
    rw [seedOf_B, seedOf_B, mutateSeq_cons, mutate_mutate]
  have hcohC1 := hC1
  rw [hII] at hcohC1
  have hcohD1 := hD1
  rw [hopp] at hcohD1
  have step := leftE_step hkk hℓℓ hI hgtc hgmB hCq hDq hcohC1 hcohD1
  rw [← List.cons_append, cmat_append_singleton_of hC1, hB1, hII, step, hopp, cmat_append_singleton_of hCq]

lemma oppC_sc_of {d : ℕ} (hH : SCle n d) {R : Mat n} (hR : IsSkew R) {q : List (Fin n)} (hq : q.length ≤ d)
    (k : Fin n) : (∀ i, 0 ≤ oppC R q i k) ∨ (∀ i, oppC R q i k ≤ 0) :=
  hH _ (isSkew_neg (mutateSeq_isSkew q hR)) q.reverse (by rw [List.length_reverse]; exact hq) k

/-- **[NZ, §3]** (I) and (II) at every skew root and every path of length `d' ≤ d`, under `SCle n d`. -/
theorem nz_len_of {d : ℕ} (hH : SCle n d) : ∀ d', d' ≤ d → ∀ (R : Mat n), IsSkew R →
    ∀ q : List (Fin n), q.length = d' →
      (seedOf R q).C * oppC R q = 1 ∧
        ∀ k, (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C := by
  intro d'
  induction d' with
  | zero =>
    intro _ R _ q hq
    rw [List.length_eq_zero_iff.1 hq]
    exact nzDual_nil R
  | succ d' ih =>
    intro hd R hR q hq
    refine ⟨?_, fun k => ?_⟩
    · cases q with
      | nil => simp at hq
      | cons k q =>
        have hq' : q.length = d' := by simpa using hq
        have hR' := mutate_isSkew (k := k) hR
        obtain ⟨hI, hII⟩ := ih (by omega) (mutate k R) hR' q hq'
        have h := dualI_cons_of q k (oppC_sc_of hH hR' (by omega) k) hI (hII k)
        rwa [mutate_mutate] at h
    · rcases List.eq_nil_or_concat q with rfl | ⟨q, ℓ, rfl⟩
      · simp at hq
      · rw [List.concat_eq_append] at hq ⊢
        have hq' : q.length = d' := by simpa using hq
        obtain ⟨hI, hII⟩ := ih (by omega) R hR q hq'
        have hopp := oppC_append_singleton_of q ℓ
          ((ih (by omega) _ (isSkew_neg (mutateSeq_isSkew q hR)) q.reverse
            (by rw [List.length_reverse, hq'])).2 ℓ)
        have hlen : ∀ q' : List (Fin n), q'.length < q.length → SCAt R q' :=
          fun q' h' => hH R hR q' (by omega)
        exact dualII_append_of hR q k ℓ hI (hII k) hopp
          (hH _ (mutate_isSkew hR) (k :: q) (by simp; omega) ℓ)
          (oppC_sc_of hH hR (by simp; omega) k)
          (hH R hR q (by omega) ℓ) (oppC_sc_of hH hR (by omega) k)
          (gtc_of q hlen) (gmB_of hR q hlen)

/-- (I_{d+1}) at `(μ_k R, k :: q)` from `SCle n d` (`|q| = d`). -/
theorem dualI_succ {d : ℕ} (hH : SCle n d) {R : Mat n} (hR : IsSkew R) {q : List (Fin n)} (hq : q.length = d)
    (k : Fin n) : (seedOf (mutate k R) (k :: q)).C * oppC (mutate k R) (k :: q) = 1 := by
  obtain ⟨hI, hII⟩ := nz_len_of hH d le_rfl R hR q hq
  exact dualI_cons_of q k (oppC_sc_of hH hR hq.le k) hI (hII k)

end QuiverMutation.SignCoh
