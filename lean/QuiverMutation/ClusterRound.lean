import QuiverMutation.ClusterMut

/-!
# The source round (APR tilting)

For an upper labelled acyclic `B⁰`, the vertices `0, 1, …, n-1` form a source sequence. Along it
(`srcPrefix`): the exchange matrix has the rows and columns of the mutated vertices negated, the
`c`-vectors of the remaining vertices are nonnegative, and the dual basis of the `c`-vectors is
`-U₀⁻¹ e_j` (the negative injective classes) at mutated vertices and `U₀^{-T} e_j` (the projective
classes) elsewhere (`srcPrefix_inv`). So the round returns `B⁰` (`mutateSeq_srcRound`), and by
Lemma D and `cls_inj` it maps `H[1]` to `τ H[1]` (`ctOf_srcRound`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma col_eq_mulVec_simple' (M : Mat n) (k : Fin n) : (fun i => M i k) = M *ᵥ simple k := by
  ext i; simp [mulVec, dotProduct, simple, Pi.single_apply]

/-- The first `k` vertices `0, …, k-1`. -/
def srcPrefix (n k : ℕ) : List (Fin n) := (List.finRange n).take k

lemma srcPrefix_succ {k : ℕ} (hk : k < n) : srcPrefix n (k + 1) = srcPrefix n k ++ [⟨k, hk⟩] := by
  simp [srcPrefix, List.take_add_one, hk]

/-- The sign pattern after mutating the first `k` vertices. -/
def flipSign (k : ℕ) (i : Fin n) : ℤ := if (i : ℕ) < k then -1 else 1

lemma flip_B_succ {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {k : ℕ}
    (hk : k < n) :
    mutate ⟨k, hk⟩ (fun i j => flipSign k i * flipSign k j * B0 i j) =
      fun i j => flipSign (k + 1) i * flipSign (k + 1) j * B0 i j := by
  ext i j
  simp only [mutate, flipSign, Fin.ext_iff]
  have hrow : ∀ m : Fin n, 0 ≤ flipSign k ⟨k, hk⟩ * flipSign k m * B0 ⟨k, hk⟩ m := by
    intro m
    simp only [flipSign, lt_irrefl, if_false, one_mul]
    rcases lt_trichotomy (m : ℕ) k with h | h | h
    · rw [if_pos h, hskew, neg_one_mul, neg_neg]; exact hup m ⟨k, hk⟩ (Fin.lt_def.2 h)
    · have : m = ⟨k, hk⟩ := Fin.ext h
      subst this; have := hskew ⟨k, hk⟩ ⟨k, hk⟩; simp; omega
    · rw [if_neg (by omega), one_mul]; exact hup ⟨k, hk⟩ m (Fin.lt_def.2 h)
  by_cases hik : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext hik
    subst hi; simp only [true_or, if_true]
    simp; split_ifs <;> first | omega |
      (have hj : j = ⟨k, hk⟩ := Fin.ext (by omega)
       subst hj; have := hskew ⟨k, hk⟩ ⟨k, hk⟩; linarith)
  by_cases hjk : (j : ℕ) = k
  · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
    subst hj; simp only [or_true, if_true]
    simp; split_ifs <;> omega
  · rw [if_neg (by tauto)]
    have h1 := hrow j
    have h2 := hrow i
    have e1 : flipSign k i * flipSign k ⟨k, hk⟩ * B0 i ⟨k, hk⟩ =
        -(flipSign k ⟨k, hk⟩ * flipSign k i * B0 ⟨k, hk⟩ i) := by rw [hskew ⟨k, hk⟩ i]; ring
    simp only [flipSign] at h1 h2 e1 ⊢
    rw [e1]
    have hpos0 : ∀ x : ℤ, 0 ≤ x → pos (-x) = 0 := fun x hx => by unfold pos; omega
    simp only [hpos0 _ h2, hpos0 _ h1, zero_mul, mul_zero, add_zero, sub_zero]
    rw [show (if (i : ℕ) < k + 1 then (-1 : ℤ) else 1) = if (i : ℕ) < k then -1 else 1 by
      split_ifs <;> omega,
      show (if (j : ℕ) < k + 1 then (-1 : ℤ) else 1) = if (j : ℕ) < k then -1 else 1 by
      split_ifs <;> omega]

lemma companion_lower {B : Mat n} {i j : Fin n} (h : j < i) : companion B i j = 0 := by
  unfold companion; rw [if_neg (ne_of_gt h), if_neg (not_lt.2 h.le)]

lemma flip_row_nonneg {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {k : ℕ}
    (hk : k < n) (m : Fin n) : 0 ≤ flipSign k ⟨k, hk⟩ * flipSign k m * B0 ⟨k, hk⟩ m := by
  simp only [flipSign, lt_irrefl, if_false, one_mul]
  rcases lt_trichotomy (m : ℕ) k with h | h | h
  · rw [if_pos h, hskew, neg_one_mul, neg_neg]; exact hup m ⟨k, hk⟩ (Fin.lt_def.2 h)
  · have : m = ⟨k, hk⟩ := Fin.ext h
    subst this; have := hskew ⟨k, hk⟩ ⟨k, hk⟩; simp; omega
  · rw [if_neg (by omega), one_mul]; exact hup ⟨k, hk⟩ m (Fin.lt_def.2 h)

/-- The invariant of the source round. -/
theorem srcPrefix_inv {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    ∀ k, k ≤ n →
      (seedOf B0 (srcPrefix n k)).B = (fun (i j : Fin n) => flipSign k i * flipSign k j * B0 i j) ∧
      (∀ i j : Fin n, k ≤ (j : ℕ) → 0 ≤ (seedOf B0 (srcPrefix n k)).C i j) ∧
      dualBasis B0 (srcPrefix n k) =
        fun (i j : Fin n) => if (j : ℕ) < k then -companionInv B0 i j else companionInv B0 j i := by
  set U := companion B0
  set Q := companionInv B0
  have hQU : Q * U = 1 := companionInv_mul B0
  have hUQ : U * Q = 1 := mul_eq_one_comm.1 hQU
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by ext i j; simp [srcPrefix, flipSign], fun i j _ => ?_, ?_⟩
    · simp [srcPrefix, one_apply]; split_ifs <;> norm_num
    · have hinv : (Uᵀ)⁻¹ = Qᵀ := Matrix.inv_eq_left_inv (by rw [← transpose_mul, hUQ, transpose_one])
      ext i j
      simp [dualBasis, srcPrefix, hinv, U, Q]
  | succ k ih =>
    intro hk1
    have hk : k < n := hk1
    obtain ⟨hB, hC, hD⟩ := ih hk.le
    set kk : Fin n := ⟨k, hk⟩
    set t := seedOf B0 (srcPrefix n k)
    rw [srcPrefix_succ hk]
    have hrow : ∀ m, 0 ≤ t.B kk m := fun m => by rw [hB]; exact flip_row_nonneg hskew hup hk m
    have hcol : ∀ i, 0 ≤ t.C i kk := fun i => hC i kk le_rfl
    have hsgn : sgnCol t.C kk = 1 := by unfold sgnCol; rw [if_pos hcol]
    refine ⟨?_, ?_, ?_⟩
    · rw [seedOf_append_singleton]; show mutate kk t.B = _; rw [hB]; exact flip_B_succ hskew hup hk
    · intro i j hj
      rw [seedOf_append_singleton]
      simp only [Seed.mutate]
      rw [if_neg (by intro h; rw [h] at hj; simp at hj)]
      have h1 := hC i j (by omega)
      have h2 := hcol i
      have h3 := hrow j
      have hp : pos (-t.C i kk) = 0 := by unfold pos; omega
      rw [hp, zero_mul, sub_zero]
      have : 0 ≤ pos (t.C i kk) * pos (t.B kk j) := mul_nonneg (by unfold pos; omega)
        (by unfold pos; omega)
      linarith
    · -- the dual basis: `D' = D Fᵀ`
      have hDF : dualBasis B0 (srcPrefix n k ++ [kk]) =
          dualBasis B0 (srcPrefix n k) * (1 + rowE 1 kk t.B)ᵀ := by
        simp only [dualBasis]
        rw [gmat_append_singleton, hsgn, Matrix.mul_assoc]
      rw [hDF, hD]
      ext i j
      rw [mul_apply]
      by_cases hj : j = kk
      · subst hj
        -- `F_{kk,m} = δ - U_{kk,m} - U_{m,kk}`
        have hF : ∀ m, (1 + rowE 1 kk t.B)ᵀ m kk =
            (if m = kk then 1 else 0) - U kk m - U m kk := by
          intro m
          simp only [transpose_apply, add_apply, one_apply, rowE, if_true]
          rw [hB]
          by_cases hm : m = kk
          · subst hm; simp [U, companion]
          · rw [if_neg (Ne.symm hm), if_neg hm, if_neg hm]
            simp only [U, companion, if_neg (Ne.symm hm), if_neg hm, one_mul]
            rcases lt_or_gt_of_ne (fun h : (m : ℕ) = k => hm (Fin.ext h)) with hlt | hgt
            · rw [if_neg (show ¬ kk < m from fun h => by simp [kk, Fin.lt_def] at h; omega),
                if_pos (show m < kk from Fin.lt_def.2 hlt)]
              simp only [flipSign, kk, lt_irrefl, if_false, if_pos hlt, one_mul]
              rw [hskew]; unfold pos
              have := hup m kk (Fin.lt_def.2 hlt); rw [max_eq_left (by linarith)]; ring
            · rw [if_pos (show kk < m from Fin.lt_def.2 hgt),
                if_neg (show ¬ m < kk from fun h => by simp [kk, Fin.lt_def] at h; omega)]
              simp only [flipSign, kk, lt_irrefl, if_false, if_neg (show ¬ (m : ℕ) < k by omega),
                one_mul]
              unfold pos
              have := hup kk m (Fin.lt_def.2 hgt); rw [max_eq_left this]; ring
        simp only [hF, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
        -- the two sums
        have hs1 : ∑ m : Fin n, (if (m : ℕ) < k then -Q i m else Q m i) * U kk m = if i = kk then 1 else 0 := by
          have e : ∑ m : Fin n, (if (m : ℕ) < k then -Q i m else Q m i) * U kk m = ∑ m, U kk m * Q m i := by
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs with hm
            · rw [show U kk m = 0 from companion_lower (show m < kk from Fin.lt_def.2 hm)]; ring
            · ring
          rw [e, ← mul_apply, hUQ, one_apply]; simp [eq_comm]
        have hs2 : ∑ m : Fin n, (if (m : ℕ) < k then -Q i m else Q m i) * U m kk =
            -(if i = kk then 1 else 0) + Q i kk + Q kk i := by
          have e : ∑ m : Fin n, ((if (m : ℕ) < k then -Q i m else Q m i) * U m kk + Q i m * U m kk) =
              Q kk i + Q i kk := by
            rw [Finset.sum_eq_single kk]
            · simp [kk, U, companion]
            · intro m _ hm
              split_ifs with hlt
              · ring
              · rw [show U m kk = 0 from companion_lower (show kk < m from by
                  rcases lt_or_gt_of_ne (fun h : (m : ℕ) = k => hm (Fin.ext h)) with h | h
                  · omega
                  · exact Fin.lt_def.2 h)]; ring
            · simp
          rw [Finset.sum_add_distrib, ← mul_apply (M := Q), hQU, one_apply] at e
          linarith
        rw [hs1, hs2]
        simp [kk]; ring
      · have hj' : ((j : ℕ) < k + 1) ↔ (j : ℕ) < k := by
          constructor
          · intro h; rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h | h
            · exact h
            · exact absurd (Fin.ext h) hj
          · omega
        rw [Finset.sum_eq_single j]
        · simp only [transpose_apply, add_apply, one_apply, if_true, rowE, if_neg hj, add_zero,
            mul_one]
          simp only [hj']
        · intro m _ hm
          simp only [transpose_apply, add_apply, one_apply, rowE, if_neg hj, if_neg (Ne.symm hm),
            add_zero, mul_zero]
        · simp

/-- The source round `0, 1, …, n-1`. -/
def srcRound (n : ℕ) : List (Fin n) := srcPrefix n n

/-- The source round returns `B⁰`. -/
theorem mutateSeq_srcRound {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    mutateSeq (srcRound n) B0 = B0 := by
  have h := (srcPrefix_inv hskew hup n le_rfl).1
  rw [seedOf_B] at h
  rw [srcRound, h]; ext i j
  simp [flipSign, i.isLt, j.isLt]

/-- After the source round, `d_j = -U₀⁻¹ e_j` (the negative injective classes). -/
theorem dvec_srcRound {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (j : Fin n) :
    dvec B0 (srcRound n) j = -(companionInv B0 *ᵥ simple j) := by
  have h := (srcPrefix_inv hskew hup n le_rfl).2.2
  ext i
  simp only [dvec, srcRound, h, j.isLt, if_true, Pi.neg_apply]
  rw [← col_eq_mulVec_simple' (companionInv B0) j]

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

lemma tauC_initCT (i : Fin n) : D.tauC (D.initCT i) = D.sh (D.tau (D.P i)) := by
  have h : ∀ j, D.initCT i ≠ D.P j := fun j h =>
    sh_ne_mod_of_mod (D.P_mod i) (D.P_mod j) h
  rw [tauC_of_not_P h, initCT, ← D.sh_tau]

/-- **APR tilting**: the source round maps `H[1]` to `τ H[1]`. -/
theorem ctOf_srcRound (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    ctOf C.complement (srcRound n) = tauCT C ⟨D.initCT, D.initCT_isCT⟩ := by
  apply Subtype.ext
  funext i
  show (ctOf C.complement (srcRound n)).1 i = D.tauC (D.initCT i)
  have hfd := C.tauC_fd _ (D.initCT_isCT.fd i)
  have hrig : D.hom (D.tauC (D.initCT i)) (D.sh (D.tauC (D.initCT i))) = 0 := by
    have := C.tauC_ext _ _ (D.initCT_isCT.fd i) (D.initCT_isCT.fd i)
    rw [D.initCT_isCT.rigid i i] at this
    simp only [extC] at this; omega
  refine C.cls_inj _ _ (ctOf_fd C _ i) hfd (ctOf_rigid C _ i) hrig ?_
  have h1 : D.cls ((ctOf C.complement (srcRound n)).1 i) = companionInv B0 *ᵥ simple i := by
    have := C.lemmaD (srcRound n) i
    rw [dvec_srcRound hskew hup] at this
    rw [← neg_neg (D.cls _), ← this, neg_neg]
  rw [h1, tauC_initCT, D.cls_sh, D.cls_tau, D.cls_P]
  -- `-Φ U₀^{-T} e_i = U₀⁻¹ e_i`
  have hUΦ := companion_mul_coxeter hskew hup
  have hQU : companionInv B0 * companion B0 = 1 := companionInv_mul B0
  have e : companion B0 *ᵥ (-(coxeter B0 *ᵥ projClass B0 i)) = simple i := by
    rw [mulVec_neg, mulVec_mulVec, hUΦ, neg_mulVec, neg_neg, companion_transpose_mulVec_projClass]
  rw [← e, mulVec_mulVec, hQU, one_mulVec]

/-- `m` source rounds. -/
def srcRep (n m : ℕ) : List (Fin n) := (List.replicate m (srcRound n)).flatten

lemma srcRep_succ (m : ℕ) : srcRep n (m + 1) = srcRound n ++ srcRep n m := by
  simp [srcRep, List.replicate_succ]

theorem mutateSeq_srcRep {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (m : ℕ) :
    mutateSeq (srcRep n m) B0 = B0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [srcRep_succ, mutateSeq_append, mutateSeq_srcRound hskew hup, ih]

/-- `m` source rounds act as `τ_C^m` on cluster-tilting objects. -/
theorem ctOf_srcRep_append (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (m : ℕ) (p : List (Fin n)) :
    ctOf C.complement (srcRep n m ++ p) = (tauCT C)^[m] (ctOf C.complement p) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [srcRep_succ, List.append_assoc, ctOf_append, ctOf_srcRound C hskew hup, foldl_tauC,
      Function.iterate_succ', Function.comp_apply]
    congr 1
    rw [← ih, ctOf_append]
    simp only [ctOf, List.foldl_append]

end DerivedModel

end QuiverMutation
