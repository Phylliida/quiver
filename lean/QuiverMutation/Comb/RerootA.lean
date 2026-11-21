import QuiverMutation.Comb.DualSign
import QuiverMutation.LeftEnd
import QuiverMutation.NegPattern
import QuiverMutation.ClusterAlg
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The roots of a partial source round, model-free (axiom-removal milestone M-A3, part a)

Blueprint `docs/axiom-removal/BLUEPRINT.md`, §3.2. Let `B⁰` be skew-symmetric and upper labelled,
`U = companion B⁰`, `Q = companionInv B⁰ = U⁻¹`. The root `r_j` is the seed reached from the initial
seed by the first `j` mutations of the source round (`srcPrefix n j`). Write `R_j` and `Γ_j` for its
exchange matrix and `C`-matrix.

* `srcPrefix_inv'`: `R_j` is `B⁰` with the arrows between `{0, …, j-1}` and the rest reversed, the
  columns `≥ j` of `Γ_j` are nonnegative, and the dual basis of `Γ_j` is `-Q e_b = -[I_b]` for
  `b < j` and `[P_b]` for `b ≥ j`. Hence `mutateSeq_srcRound'`, `dvec_srcRound'` and
  `cmat_srcRound`: after the whole round, `Γ_n = Φ = coxeter B⁰`.
* `upper_rot'`, `source_rot'`: `R_j` is upper labelled in the rotated order `j, …, n-1, 0, …, j-1`,
  and `j` is a source of `R_j`.
* Relabelling: `seedOf_relabel'`, `cvec_signCoherent_of_relabel'`, `exchange_of_relabel'`, and (new)
  `gmat_transpose_mul_cmat_of_relabel`, `gmat_relabel`, `gmat_row_signCoherent_of_relabel`: the
  `G`-matrix of an acyclic (not necessarily upper labelled) root is the inverse transpose of its
  `C`-matrix, and its row at a source is sign-coherent (Theorem F1 after relabelling).
* **F1 at the roots `R_j`, in `B⁰` coordinates**: `gmat_root_transpose_mul_cmat`,
  `gmat_root_row_signCoherent` (row `j` of `gmat R_j ks` is sign-coherent), together with
  `cvec_signCoherent_root` and `exchange_root`. These are the hypotheses of the left-end formula
  (`LeftEnd.leftEnd`) at `r_j`.
* `prefix_UΓ_col'`, `prefix_Γ_col'`, `prefix_R_row'`: column `j` of `U Γ_j` is `e_j`, column `j`
  of `Γ_j` is `[I_j]`, and row `j` of `R_j` is row `j` of `(1 - Qᵀ U) Γ_j`.

The lemmas with a prime are copies of model-free lemmas of `PrefixRoot.lean` (l. 31–137, 220–300)
and `ClusterRound.lean` (l. 28–160), whose import closures contain the object layer. The originals
are deleted in M-A8, which can then drop the primes.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Relabelling seeds -/

/-- Relabelling commutes with seeds (copy of `PrefixRoot.seedOf_relabel`). -/
lemma seedOf_relabel' (σ : Equiv.Perm (Fin n)) (B : Mat n) (ks : List (Fin n)) :
    seedOf (relabel σ B) (ks.map σ.symm) =
      ⟨relabel σ (seedOf B ks).B, relabel σ (seedOf B ks).C⟩ := by
  induction ks using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, seedOf, List.foldl_nil]
    congr 1
    ext i j; simp [relabel, one_apply, σ.injective.eq_iff]
  | append_singleton ks k ih =>
    rw [List.map_append, List.map_singleton, seedOf_append_singleton, seedOf_append_singleton, ih]
    simp only [Seed.mutate]
    congr 1
    · rw [show (σ.symm k) = σ.symm k from rfl, ← relabel_mutate σ (σ.symm k),
        Equiv.apply_symm_apply]
    · ext i j
      simp only [relabel_apply, Equiv.apply_symm_apply]
      by_cases hj : j = σ.symm k
      · rw [if_pos hj, if_pos (by rw [hj, Equiv.apply_symm_apply])]
      · rw [if_neg hj, if_neg (fun h => hj (by rw [← h, Equiv.symm_apply_apply]))]

lemma relabel_mul' (σ : Equiv.Perm (Fin n)) (X Y : Mat n) :
    relabel σ (X * Y) = relabel σ X * relabel σ Y := by
  simp only [relabel]; exact (Matrix.submatrix_mul_equiv X Y σ σ σ).symm

lemma relabel_transpose' (σ : Equiv.Perm (Fin n)) (X : Mat n) :
    relabel σ Xᵀ = (relabel σ X)ᵀ := by
  ext i j; rfl

lemma relabel_injective' (σ : Equiv.Perm (Fin n)) : Function.Injective (relabel σ) := by
  intro X Y h
  ext i j
  have := congrFun (congrFun h (σ.symm i)) (σ.symm j)
  simpa [relabel] using this

lemma relabel_one_mat (σ : Equiv.Perm (Fin n)) : relabel σ (1 : Mat n) = 1 := by
  ext i j; simp [relabel, one_apply, σ.injective.eq_iff]

/-- Sign-coherence of `c`-vectors for an acyclic root (relabelled to be upper labelled). -/
lemma cvec_signCoherent_of_relabel' {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel σ B)) (ks : List (Fin n)) (a : Fin n) :
    (∀ i, 0 ≤ (seedOf B ks).C i a) ∨ ∀ i, (seedOf B ks).C i a ≤ 0 := by
  have hBs : IsSkew (relabel σ B) := fun i j => hB (σ i) (σ j)
  have h := cvec_signCoherent hBs hup (ks.map σ.symm) (σ.symm a)
  rw [seedOf_relabel'] at h
  rcases h with h | h
  · left; intro i; have := h (σ.symm i); simpa [Seed.cvec, relabel] using this
  · right; intro i; have := h (σ.symm i); simpa [Seed.cvec, relabel] using this

/-- The exchange formula `B_t = C_tᵀ B C_t` for an acyclic root. -/
lemma exchange_of_relabel' {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel σ B)) (ks : List (Fin n)) :
    (seedOf B ks).B = (seedOf B ks).Cᵀ * B * (seedOf B ks).C := by
  have hBs : IsSkew (relabel σ B) := fun i j => hB (σ i) (σ j)
  have h := exchange_eq_cT_mul_mul_c (relabel σ B) hBs hup (ks.map σ.symm)
  rw [seedOf_relabel'] at h
  simp only at h
  apply relabel_injective' σ
  rw [h, relabel_mul', relabel_mul', relabel_transpose']

/-- **[NZ, Thm 1.2] for an acyclic root**: `G_tᵀ C_t = 1` when some relabelling of `B` is upper
labelled. -/
theorem gmat_transpose_mul_cmat_of_relabel {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel σ B)) (ks : List (Fin n)) :
    (gmat B ks)ᵀ * (seedOf B ks).C = 1 := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton ks k ih =>
    set t := seedOf B ks
    obtain ⟨hs, hsign⟩ := sgnCol_spec (C := t.C) (k := k)
      (cvec_signCoherent_of_relabel' hB hup ks k)
    rw [gmat_append_singleton, seedOf_append_singleton, mutate_C_eq_mul t k hs hsign,
      transpose_mul, transpose_transpose]
    rw [show (1 + rowE (sgnCol t.C k) k t.B) * (gmat B ks)ᵀ *
        (t.C * (1 + rowE (sgnCol t.C k) k t.B)) =
        (1 + rowE (sgnCol t.C k) k t.B) * ((gmat B ks)ᵀ * t.C) *
          (1 + rowE (sgnCol t.C k) k t.B) by simp only [Matrix.mul_assoc]]
    rw [ih, Matrix.mul_one, one_add_rowE_sq]

/-- Relabelling commutes with `G`-matrices (for an acyclic root). -/
theorem gmat_relabel {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel σ B)) (ks : List (Fin n)) :
    gmat (relabel σ B) (ks.map σ.symm) = relabel σ (gmat B ks) := by
  have hBs : IsSkew (relabel σ B) := fun i j => hB (σ i) (σ j)
  refine leftInv_unique (gmat_transpose_mul_cmat hBs hup _) ?_
  rw [seedOf_relabel']
  show (relabel σ (gmat B ks))ᵀ * relabel σ (seedOf B ks).C = 1
  rw [← relabel_transpose', ← relabel_mul', gmat_transpose_mul_cmat_of_relabel hB hup,
    relabel_one_mat]

/-- **Theorem F1 (row form) at an acyclic root**: if some relabelling of `B` is upper labelled and
`k` is a source of `B`, then row `k` of every `G`-matrix is sign-coherent. -/
theorem gmat_row_signCoherent_of_relabel {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel σ B)) {k : Fin n} (hk : ∀ j, 0 ≤ B k j) (ks : List (Fin n)) :
    (∀ b, 0 ≤ gmat B ks k b) ∨ ∀ b, gmat B ks k b ≤ 0 := by
  have hBs : IsSkew (relabel σ B) := fun i j => hB (σ i) (σ j)
  have hk' : ∀ i, relabel σ B i (σ.symm k) ≤ 0 := fun i => by
    simp only [relabel_apply, Equiv.apply_symm_apply]
    rw [hB k (σ i)]; linarith [hk (σ i)]
  have h := gmat_row_signCoherent_source hBs hup hk' (ks.map σ.symm)
  rw [gmat_relabel hB hup] at h
  rcases h with h | h
  · left; intro b; simpa using h (σ.symm b)
  · right; intro b; simpa using h (σ.symm b)

/-! ### The source round -/

/-- Below the diagonal, `U₀` vanishes (copy of `ClusterRound.companion_lower`). -/
lemma companion_lower' {B : Mat n} {i j : Fin n} (h : j < i) : companion B i j = 0 := by
  unfold companion; rw [if_neg (ne_of_gt h), if_neg (not_lt.2 h.le)]

/-- **The invariant of the source round** (copy of `ClusterRound.srcPrefix_inv`). -/
theorem srcPrefix_inv' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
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
    · have hinv : (Uᵀ)⁻¹ = Qᵀ :=
        Matrix.inv_eq_left_inv (by rw [← transpose_mul, hUQ, transpose_one])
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
        have hs1 : ∑ m : Fin n, (if (m : ℕ) < k then -Q i m else Q m i) * U kk m =
            if i = kk then 1 else 0 := by
          have e : ∑ m : Fin n, (if (m : ℕ) < k then -Q i m else Q m i) * U kk m =
              ∑ m, U kk m * Q m i := by
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs with hm
            · rw [show U kk m = 0 from companion_lower' (show m < kk from Fin.lt_def.2 hm)]; ring
            · ring
          rw [e, ← mul_apply, hUQ, one_apply]; simp [eq_comm]
        have hs2 : ∑ m : Fin n, (if (m : ℕ) < k then -Q i m else Q m i) * U m kk =
            -(if i = kk then 1 else 0) + Q i kk + Q kk i := by
          have e : ∑ m : Fin n,
              ((if (m : ℕ) < k then -Q i m else Q m i) * U m kk + Q i m * U m kk) =
              Q kk i + Q i kk := by
            rw [Finset.sum_eq_single kk]
            · simp [kk, U, companion]
            · intro m _ hm
              split_ifs with hlt
              · ring
              · rw [show U m kk = 0 from companion_lower' (show kk < m from by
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

/-- The source round returns `B⁰` (copy of `ClusterRound.mutateSeq_srcRound`). -/
theorem mutateSeq_srcRound' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    mutateSeq (srcRound n) B0 = B0 := by
  have h := (srcPrefix_inv' hskew hup n le_rfl).1
  rw [seedOf_B] at h
  rw [srcRound, h]; ext i j
  simp [flipSign, i.isLt, j.isLt]

/-- After the source round, `d_j = -U₀⁻¹ e_j = -[I_j]` (copy of `ClusterRound.dvec_srcRound`). -/
theorem dvec_srcRound' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (j : Fin n) :
    dvec B0 (srcRound n) j = -injClass B0 j := by
  have h := (srcPrefix_inv' hskew hup n le_rfl).2.2
  ext i
  simp only [dvec, srcRound, h, j.isLt, if_true, Pi.neg_apply, injClass_apply]

/-- **After the source round, the `C`-matrix is the Coxeter matrix**: `Γ_n = Φ`. Indeed its dual
basis is `-U₀⁻¹`, so `U₀ Γ_n = -U₀ᵀ = U₀ Φ`. -/
theorem cmat_srcRound {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    (seedOf B0 (srcRound n)).C = coxeter B0 := by
  have hD : dualBasis B0 (srcRound n) = -companionInv B0 := by
    ext i j
    simp [srcRound, (srcPrefix_inv' hskew hup n le_rfl).2.2, j.isLt]
  have h1 := dualBasis_spec hskew hup (srcRound n)
  rw [hD] at h1
  refine eq_of_mul_eq_one h1 ?_
  rw [Matrix.mul_assoc, companion_mul_coxeter hskew hup, transpose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, ← transpose_mul, mul_eq_one_comm.1 (companionInv_mul B0),
    transpose_one]

/-! ### The roots `r_j` are acyclic -/

/-- Upper labelling by sorting along an injective key compatible with the arrows (copy of
`PrefixRoot.upper_of_key`). -/
lemma upper_of_key' {B : Mat n} (key : Fin n → ℕ) (hinj : Function.Injective key)
    (h : ∀ v w, key v < key w → 0 ≤ B v w) : UpperLabelled (relabel (Tuple.sort key) B) := by
  intro a b hab
  have hmono := Tuple.monotone_sort key hab.le
  have hne : key (Tuple.sort key a) ≠ key (Tuple.sort key b) := fun he =>
    hab.ne ((Tuple.sort key).injective (hinj he))
  exact h _ _ (lt_of_le_of_ne hmono hne)

/-- The rotation key of the `j`-th root: `j, …, n-1, 0, …, j-1` (copy of `PrefixRoot.rotKey`). -/
def rotKey' (j : ℕ) (v : Fin n) : ℕ := if (v : ℕ) < j then v + n else v

lemma rotKey'_injective (j : ℕ) : Function.Injective (rotKey' (n := n) j) := by
  intro v w h
  simp only [rotKey'] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- The `j`-th root matrix is acyclic: upper labelled in the rotated order (copy of
`PrefixRoot.upper_rot`). -/
lemma upper_rot' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j ≤ n) :
    UpperLabelled (relabel (Tuple.sort (rotKey' j)) (seedOf B0 (srcPrefix n j)).B) := by
  rw [(srcPrefix_inv' hskew hup j hj).1]
  refine upper_of_key' _ (rotKey'_injective j) fun v w hvw => ?_
  simp only [rotKey', flipSign] at hvw ⊢
  have hvw' : v ≠ w := fun h => by subst h; omega
  by_cases hv : (v : ℕ) < j <;> by_cases hw : (w : ℕ) < j <;>
    simp only [hv, hw, if_true, if_false] at hvw ⊢
  · have : v < w := Fin.lt_def.2 (by omega)
    have := hup v w this; nlinarith
  · omega
  · have hwv : w < v := Fin.lt_def.2 (by omega)
    have h1 := hup w v hwv; have h2 := hskew w v; have h3 := hskew v w; nlinarith
  · have : v < w := Fin.lt_def.2 (by omega)
    have := hup v w this; nlinarith

/-- The vertex `j` is a source of the `j`-th root (copy of `PrefixRoot.source_rot`). -/
lemma source_rot' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j < n)
    (c : Fin n) : 0 ≤ (seedOf B0 (srcPrefix n j)).B ⟨j, hj⟩ c := by
  rw [(srcPrefix_inv' hskew hup j hj.le).1]
  simp only [flipSign, lt_irrefl, if_false, one_mul]
  by_cases hc : (c : ℕ) < j
  · rw [if_pos hc]
    have hcj : c < ⟨j, hj⟩ := Fin.lt_def.2 hc
    have h1 := hup c ⟨j, hj⟩ hcj; have h2 := hskew c ⟨j, hj⟩; have h3 := hskew ⟨j, hj⟩ c
    linarith
  · rw [if_neg hc]
    rcases eq_or_lt_of_le (show (⟨j, hj⟩ : Fin n) ≤ c from Fin.le_def.2 (by simp; omega)) with
      h | h
    · subst h; have := hskew ⟨j, hj⟩ ⟨j, hj⟩; simp; omega
    · simpa using hup _ _ h

/-! ### Theorem F1 at the roots `r_j`, in `B⁰` coordinates -/

section Roots

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

omit hup in
lemma root_isSkew (j : ℕ) : IsSkew (seedOf B0 (srcPrefix n j)).B := by
  rw [seedOf_B]; exact mutateSeq_isSkew _ hskew

/-- Sign-coherence of the `c`-vectors relative to `r_j`. -/
theorem cvec_signCoherent_root {j : ℕ} (hj : j ≤ n) (ks : List (Fin n)) (a : Fin n) :
    (∀ i, 0 ≤ (seedOf (seedOf B0 (srcPrefix n j)).B ks).C i a) ∨
      ∀ i, (seedOf (seedOf B0 (srcPrefix n j)).B ks).C i a ≤ 0 :=
  cvec_signCoherent_of_relabel' (root_isSkew hskew j) (upper_rot' hskew hup hj) ks a

/-- The exchange formula relative to `r_j`. -/
theorem exchange_root {j : ℕ} (hj : j ≤ n) (ks : List (Fin n)) :
    (seedOf (seedOf B0 (srcPrefix n j)).B ks).B =
      (seedOf (seedOf B0 (srcPrefix n j)).B ks).Cᵀ * (seedOf B0 (srcPrefix n j)).B *
        (seedOf (seedOf B0 (srcPrefix n j)).B ks).C :=
  exchange_of_relabel' (root_isSkew hskew j) (upper_rot' hskew hup hj) ks

/-- `Gᵀ C = 1` relative to `r_j`. -/
theorem gmat_root_transpose_mul_cmat {j : ℕ} (hj : j ≤ n) (ks : List (Fin n)) :
    (gmat (seedOf B0 (srcPrefix n j)).B ks)ᵀ * (seedOf (seedOf B0 (srcPrefix n j)).B ks).C = 1 :=
  gmat_transpose_mul_cmat_of_relabel (root_isSkew hskew j) (upper_rot' hskew hup hj) ks

/-- **Theorem F1 at `r_j`**: row `j` of the `G`-matrix relative to `r_j` is sign-coherent. -/
theorem gmat_root_row_signCoherent {j : ℕ} (hj : j < n) (ks : List (Fin n)) :
    (∀ b, 0 ≤ gmat (seedOf B0 (srcPrefix n j)).B ks ⟨j, hj⟩ b) ∨
      ∀ b, gmat (seedOf B0 (srcPrefix n j)).B ks ⟨j, hj⟩ b ≤ 0 :=
  gmat_row_signCoherent_of_relabel (root_isSkew hskew j) (upper_rot' hskew hup hj.le)
    (source_rot' hskew hup hj) ks

end Roots

/-! ### Linear algebra at the root `r_j` -/

/-- `B⁰ = U₀ᵀ - U₀` (copy of `PrefixRoot.companion_eq_sub`). -/
lemma companion_eq_sub' {B0 : Mat n} (hskew : IsSkew B0) (_hup : UpperLabelled B0) :
    B0 = (companion B0)ᵀ - companion B0 := by
  ext a b
  simp only [sub_apply, transpose_apply, companion]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg h.ne', if_neg (not_lt.2 h.le), if_neg h.ne, if_pos h]; ring
  · have := hskew a a; simp; omega
  · rw [if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.2 h.le)]
    have := hskew a b; linarith

/-- Column `j` of `U₀ Γ_j` is `e_j` (copy of `PrefixRoot.prefix_UΓ_col`). -/
lemma prefix_UΓ_col' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ}
    (hj : j < n) (i : Fin n) :
    (companion B0 * (seedOf B0 (srcPrefix n j)).C) i ⟨j, hj⟩ = if i = ⟨j, hj⟩ then 1 else 0 := by
  set k : Fin n := ⟨j, hj⟩
  have hspec := dualBasis_spec hskew hup (srcPrefix n j)
  have hinv : (companion B0 * (seedOf B0 (srcPrefix n j)).C) * (dualBasis B0 (srcPrefix n j))ᵀ =
      1 := mul_eq_one_comm.1 (by rw [← Matrix.mul_assoc]; exact hspec)
  have hrow : ∀ c, dualBasis B0 (srcPrefix n j) k c = if c = k then 1 else 0 := by
    intro c
    rw [(srcPrefix_inv' hskew hup j hj.le).2.2]
    dsimp only
    by_cases hc : (c : ℕ) < j
    · rw [if_pos hc, companionInv_lower B0 (show c < k from Fin.lt_def.2 hc),
        if_neg (fun h => by rw [h] at hc; simp [k] at hc)]; simp
    · rw [if_neg hc]
      by_cases hck : c = k
      · rw [hck, if_pos rfl, companionInv_diag]
      · rw [if_neg hck, companionInv_lower B0 (show k < c from Fin.lt_def.2 (by
          have : (c : ℕ) ≠ j := fun h => hck (Fin.ext h); simp [k]; omega))]
  have := congrFun (congrFun hinv i) k
  rw [mul_apply] at this
  simp only [transpose_apply, hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, one_apply] at this
  exact this

/-- Column `j` of `Γ_j` is `U₀⁻¹ e_j` (copy of `PrefixRoot.prefix_Γ_col`). -/
lemma prefix_Γ_col' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ}
    (hj : j < n) (i : Fin n) :
    (seedOf B0 (srcPrefix n j)).C i ⟨j, hj⟩ = companionInv B0 i ⟨j, hj⟩ := by
  have h : (seedOf B0 (srcPrefix n j)).C = companionInv B0 * (companion B0 *
      (seedOf B0 (srcPrefix n j)).C) := by
    rw [← Matrix.mul_assoc, companionInv_mul, Matrix.one_mul]
  rw [h, mul_apply]
  simp only [prefix_UΓ_col' hskew hup hj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Row `j` of the root matrix `R_j` is row `j` of `(1 - U₀^{-T} U₀) Γ_j` (copy of
`PrefixRoot.prefix_R_row`). -/
lemma prefix_R_row' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ}
    (hj : j < n) (c : Fin n) : (seedOf B0 (srcPrefix n j)).B ⟨j, hj⟩ c =
      ((1 - (companionInv B0)ᵀ * companion B0) * (seedOf B0 (srcPrefix n j)).C) ⟨j, hj⟩ c := by
  have hex := exchange_eq_cT_mul_mul_c B0 hskew hup (srcPrefix n j)
  have hQ : (1 - (companionInv B0)ᵀ * companion B0) = (companionInv B0)ᵀ * B0 := by
    rw [show (companionInv B0)ᵀ * B0 = (companionInv B0)ᵀ * ((companion B0)ᵀ - companion B0) by
      rw [← companion_eq_sub' hskew hup], Matrix.mul_sub, ← transpose_mul,
      mul_eq_one_comm.1 (companionInv_mul B0), transpose_one]
  rw [hex, hQ, Matrix.mul_assoc, Matrix.mul_assoc, mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [transpose_apply, transpose_apply, prefix_Γ_col' hskew hup hj]

end QuiverMutation
