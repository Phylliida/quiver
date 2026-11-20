import QuiverMutation.FK.LeftEndGen

/-!
# NZ duality by simultaneous induction (Phase I, M3)

At a skew root `R` with `SCBoth R` (sign-coherence at every root of the mutation classes of `R` and
`-R`), for every path `q` from `R` to a seed `t`:

* **[NZ, Thm 1.2 (1.12)]** `C_t^{R;t₀} · C_{t₀}^{-B_t;t} = I`, i.e. `(seedOf R q).C * oppC R q = 1`;
* **[NZ, Prop 1.4 (1.16)]** the left-end step
  `C_t^{μ_k R;t₁} = (J_k + [-εR]_+^{k•}) C_t^{R;t₀}` with `ε` the sign of column `k` of
  `C_{t₀}^{-B_t;t}`, i.e. `(seedOf (mutate k R) (k :: q)).C = leftE ε k R * (seedOf R q).C`;
* **[NZ, (1.13)]** `(G_t^{R;t₀})ᵀ = C_{t₀}^{-B_t;t}` (`gmat_transpose_eq_oppC`);
* **[FZ IV, Conj 6.13] = [NZ, Prop 4.2(iii)]**: row `k` of `G_t^{R;t₀}` is sign-coherent, with the
  sign `ε` used in (1.16) (`gmat_row_sign`).

The proof is that of [NZ, §3]: a simultaneous induction on the length `d` of `q` of
(I_d) = (1.12) and (II_d) = (1.16), for **all** roots at once (`nz_duality_len`).
* (I_{d+1}) peels the **first** letter: for the path `k :: q` from `μ_k R`, it is `dualI_cons`,
  from (I_d) and (II_d) at `(R, q)` and the right-end step of `oppC` (`oppC_cons`, M2).
* (II_{d+1}) peels the **last** letter: for the path `q ++ [ℓ]` it is `dualII_append`, which is
  M2's abstract step `leftE_step`, fed with (I_d) and (II_d) at `(R, q)` and with (II_d) at the
  root `-B_q` along `q.reverse` (read as the `oppC` identity `oppC_append_singleton_of`).

[NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: coefficients*, arXiv:math/0602259.
-/

namespace QuiverMutation.FK

open Matrix

variable {n : ℕ} {R : Mat n}

/-! ### The steps of the induction -/

lemma sgnCol_one (k : Fin n) : sgnCol (1 : Mat n) k = 1 :=
  sgnCol_of_col (Or.inl rfl) fun i => by rw [one_apply]

/-- The base case `q = []`: (I_0) and (II_0). -/
lemma nzDual_nil (R : Mat n) :
    (seedOf R []).C * oppC R [] = 1 ∧
      ∀ k, (seedOf (mutate k R) [k]).C = leftE (sgnCol (oppC R []) k) k R * (seedOf R []).C := by
  refine ⟨by simp, fun k => ?_⟩
  rw [cmat_mutate_singleton, oppC_nil, sgnCol_one]
  simp

/-- **(I_{d+1})** for the path `k :: q` from the root `μ_k R`, from (I_d) and (II_d) at `(R, q)`:
`C(μ_k R, k :: q) · oppC (μ_k R) (k :: q) = E C(R,q) · oppC R q E = E² = 1`. -/
lemma dualI_cons (hsc : SCBoth R) (q : List (Fin n)) (k : Fin n)
    (hI : (seedOf R q).C * oppC R q = 1)
    (hII : (seedOf (mutate k R) (k :: q)).C =
      leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C) :
    (seedOf (mutate k R) (k :: q)).C * oppC (mutate k R) (k :: q) = 1 := by
  rw [hII, oppC_cons q k (hsc.negSeq q).rootSC]
  have hE : leftE (sgnCol (oppC R q) k) k R * leftE (sgnCol (oppC R q) k) k R = 1 :=
    one_add_rowE_sq R _ k
  calc leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C *
        (oppC R q * leftE (sgnCol (oppC R q) k) k R)
      = leftE (sgnCol (oppC R q) k) k R * ((seedOf R q).C * oppC R q) *
          leftE (sgnCol (oppC R q) k) k R := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hI, Matrix.mul_one, hE]

/-- The right-end step of `oppC`: (II) at the root `-B_q` (`B_q = mutateSeq q R`) along the path
`q.reverse` with neighbour `ℓ` reads
`oppC R (q ++ [ℓ]) = (1 + rowE σ ℓ B_q) · oppC R q` with `σ = sgnCol C(R,q) ℓ`. -/
lemma oppC_append_singleton_of (q : List (Fin n)) (ℓ : Fin n)
    (h : (seedOf (mutate ℓ (-(mutateSeq q R))) (ℓ :: q.reverse)).C =
      leftE (sgnCol (oppC (-(mutateSeq q R)) q.reverse) ℓ) ℓ (-(mutateSeq q R)) *
        (seedOf (-(mutateSeq q R)) q.reverse).C) :
    oppC R (q ++ [ℓ]) = (1 + rowE (sgnCol (seedOf R q).C ℓ) ℓ (seedOf R q).B) * oppC R q := by
  have e1 : oppC (-(mutateSeq q R)) q.reverse = (seedOf R q).C := by
    unfold oppC
    rw [mutateSeq_neg, mutateSeq_reverse, neg_neg, List.reverse_reverse]
  have e2 : oppC R (q ++ [ℓ]) = (seedOf (mutate ℓ (-(mutateSeq q R))) (ℓ :: q.reverse)).C := by
    unfold oppC
    rw [List.reverse_append, mutateSeq_append, mutate_neg]
    rfl
  rw [e2, h, e1, leftE, rowE_neg, seedOf_B]
  rfl

/-- **(II_{d+1})** for the path `q ++ [ℓ]` from `R`, from (I_d), (II_d) at `(R, q)` and the
`oppC` identity (which is (II_d) at the root `-B_q`): M2's `leftE_step` with `C = C(R,q)`,
`D = oppC R q`, `G = gmat R q`, `B_t = B_q`. -/
lemma dualII_append (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) (k ℓ : Fin n)
    (hI : (seedOf R q).C * oppC R q = 1)
    (hII : (seedOf (mutate k R) (k :: q)).C =
      leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C)
    (hopp : oppC R (q ++ [ℓ]) =
      (1 + rowE (sgnCol (seedOf R q).C ℓ) ℓ (seedOf R q).B) * oppC R q) :
    (seedOf (mutate k R) (k :: (q ++ [ℓ]))).C =
      leftE (sgnCol (oppC R (q ++ [ℓ])) k) k R * (seedOf R (q ++ [ℓ])).C := by
  have hkk : R k k = 0 := by have := hR k k; omega
  have hℓℓ : (seedOf R q).B ℓ ℓ = 0 := by
    have := (show IsSkew (seedOf R q).B by rw [seedOf_B]; exact mutateSeq_isSkew q hR) ℓ ℓ
    omega
  have hB1 : (seedOf (mutate k R) (k :: q)).B = (seedOf R q).B := by
    rw [seedOf_B, seedOf_B, mutateSeq_cons, mutate_mutate]
  have hcohC1 := (hsc.mutate k).rootSC (k :: q) ℓ
  rw [hII] at hcohC1
  have hcohD1 := hsc.oppC_signCoherent (q ++ [ℓ]) k
  rw [hopp] at hcohD1
  have step := leftE_step hkk hℓℓ hI (gmat_transpose_mul_cmat' hR hsc.rootSC q)
    (gmat_mul_B' hR hsc.rootSC q) (hsc.rootSC q ℓ) (hsc.oppC_signCoherent q k) hcohC1 hcohD1
  rw [← List.cons_append, cmat_append_singleton' (hsc.mutate k).rootSC, hB1, hII, step, hopp,
    cmat_append_singleton' hsc.rootSC]

/-! ### The simultaneous induction -/

/-- **[NZ, §3]**: (I_d) and (II_d) for every skew root with `SCBoth` and every path of length `d`,
by induction on `d`. -/
theorem nz_duality_len (d : ℕ) :
    ∀ (R : Mat n), IsSkew R → SCBoth R → ∀ q : List (Fin n), q.length = d →
      (seedOf R q).C * oppC R q = 1 ∧
        ∀ k, (seedOf (mutate k R) (k :: q)).C =
          leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C := by
  induction d with
  | zero =>
    intro R _ _ q hq
    rw [List.length_eq_zero_iff.1 hq]
    exact nzDual_nil R
  | succ d ih =>
    intro R hR hsc q hq
    refine ⟨?_, fun k => ?_⟩
    · -- (I_{d+1}): peel the first letter; the induction hypothesis is used at the root `μ_k R`
      cases q with
      | nil => simp at hq
      | cons k q =>
        have hq' : q.length = d := by simpa using hq
        have hsc' := hsc.mutate k
        obtain ⟨hI, hII⟩ := ih (mutate k R) (mutate_isSkew hR) hsc' q hq'
        have h := dualI_cons hsc' q k hI (hII k)
        rwa [mutate_mutate] at h
    · -- (II_{d+1}): peel the last letter; the induction hypothesis is used at the roots `R` and
      -- `-B_q`
      rcases List.eq_nil_or_concat q with rfl | ⟨q, ℓ, rfl⟩
      · simp at hq
      · rw [List.concat_eq_append] at hq ⊢
        have hq' : q.length = d := by simpa using hq
        obtain ⟨hI, hII⟩ := ih R hR hsc q hq'
        have hopp := oppC_append_singleton_of q ℓ
          ((ih _ (isSkew_neg (mutateSeq_isSkew q hR)) (hsc.negSeq q) q.reverse
            (by rw [List.length_reverse, hq'])).2 ℓ)
        exact dualII_append hR hsc q k ℓ hI (hII k) hopp

/-! ### The statements -/

/-- **[NZ, Thm 1.2 (1.12) and Prop 1.4 (1.16)]**, proved as in [NZ, §3]. -/
theorem nz_duality (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    (seedOf R q).C * oppC R q = 1 ∧
      ∀ k, (seedOf (mutate k R) (k :: q)).C =
        leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C :=
  nz_duality_len q.length R hR hsc q rfl

/-- (1.12): `C_t^{R;t₀} · C_{t₀}^{-B_t;t} = I`. -/
theorem cmat_mul_oppC (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    (seedOf R q).C * oppC R q = 1 :=
  (nz_duality hR hsc q).1

theorem oppC_mul_cmat (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    oppC R q * (seedOf R q).C = 1 :=
  mul_eq_one_comm.1 (cmat_mul_oppC hR hsc q)

/-- (1.16), the left-end step: `C(μ_k R, k :: q) = E(ε) C(R, q)`, `ε = sgnCol (oppC R q) k`. -/
theorem cmat_cons_mutate (hR : IsSkew R) (hsc : SCBoth R) (k : Fin n) (q : List (Fin n)) :
    (seedOf (mutate k R) (k :: q)).C = leftE (sgnCol (oppC R q) k) k R * (seedOf R q).C :=
  (nz_duality hR hsc q).2 k

/-- The right-end step of `oppC`: `oppC R (q ++ [ℓ]) = (1 + rowE σ ℓ B_q) · oppC R q` with
`σ = sgnCol C(R,q) ℓ`. -/
theorem oppC_append_singleton (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) (ℓ : Fin n) :
    oppC R (q ++ [ℓ]) = (1 + rowE (sgnCol (seedOf R q).C ℓ) ℓ (seedOf R q).B) * oppC R q :=
  oppC_append_singleton_of q ℓ
    (cmat_cons_mutate (isSkew_neg (mutateSeq_isSkew q hR)) (hsc.negSeq q) ℓ q.reverse)

/-- **[NZ, (1.13)]**: `(G_t^{R;t₀})ᵀ = C_{t₀}^{-B_t;t}`. -/
theorem gmat_transpose_eq_oppC (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) :
    (gmat R q)ᵀ = oppC R q := by
  calc (gmat R q)ᵀ = (gmat R q)ᵀ * ((seedOf R q).C * oppC R q) := by
        rw [cmat_mul_oppC hR hsc q, Matrix.mul_one]
    _ = oppC R q := by
        rw [← Matrix.mul_assoc, gmat_transpose_mul_cmat' hR hsc.rootSC q, Matrix.one_mul]

/-- Row `k` of `G_t^{R;t₀}` is column `k` of `C_{t₀}^{-B_t;t}`. -/
theorem gmat_apply_eq_oppC (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) (k j : Fin n) :
    gmat R q k j = oppC R q j k := by
  rw [← gmat_transpose_eq_oppC hR hsc q, transpose_apply]

/-- **[FZ IV, Conj 6.13] = [NZ, Prop 4.2(iii)]**: row `k` of `G_t^{R;t₀}` is sign-coherent, with
the sign `ε = sgnCol (oppC R q) k` used in (1.16). -/
theorem gmat_row_sign (hR : IsSkew R) (hsc : SCBoth R) (q : List (Fin n)) (k : Fin n) :
    ∀ j, 0 ≤ sgnCol (oppC R q) k * gmat R q k j := fun j => by
  rw [gmat_apply_eq_oppC hR hsc q]
  exact (sgnCol_spec (hsc.oppC_signCoherent q k)).2 j

end QuiverMutation.FK
