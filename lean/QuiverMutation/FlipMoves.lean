import QuiverMutation.CoxConj
import QuiverMutation.ConnMut

/-!
# Changes of orientation

A *move* reverses all arrows between a predecessor-closed set `S` of vertices and its complement
(`cutFlip`); it is the composite of the source reflections at the vertices of `S` (in any order
compatible with the arrows). Ringel's admissible changes of orientation are composites of moves.

* `EigEq A λ z`: the local form `(1 + λ) z_k = Σ_{j → k} b z_j + λ Σ_{k → j} b z_j` of the
  eigen-equation `Φ z = λ z` (`eigEq_iff_coxeter`); it only depends on the quiver.
* A move multiplies an eigenvector by `λ⁻¹` on `S` (`eigEq_cutFlip`), so positive eigenvectors
  stay positive; reversing all arrows exchanges `λ` and `λ⁻¹` (`eigEq_neg`).
* A move does not change the Coxeter polynomial (`coxPoly_move`): sort `S` to the front and use
  the root `r_k` of the partial source round (`frameP_gram`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Local eigen-equations -/

/-- The positive part of an integer, as a real number. -/
def ppR (x : ℤ) : ℝ := ((max x 0 : ℤ) : ℝ)

lemma ppR_nonneg (x : ℤ) : 0 ≤ ppR x := by unfold ppR; exact_mod_cast le_max_right x 0

lemma ppR_of_nonneg {x : ℤ} (h : 0 ≤ x) : ppR x = x := by unfold ppR; rw [max_eq_left h]

lemma ppR_of_nonpos {x : ℤ} (h : x ≤ 0) : ppR x = 0 := by unfold ppR; rw [max_eq_right h]; simp

/-- The eigen-equations of `Φ` for the eigenvalue `λ`, in a form that only depends on the quiver. -/
def EigEq (A : Mat n) (l : ℝ) (z : Fin n → ℝ) : Prop :=
  ∀ k, (1 + l) * z k = ∑ j, ppR (A j k) * z j + l * ∑ j, ppR (A k j) * z j

/-- A positive solution of the eigen-equations. -/
def PosEig (A : Mat n) (l : ℝ) : Prop := ∃ z : Fin n → ℝ, (∀ i, 0 < z i) ∧ EigEq A l z

lemma companion_real {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (k j : Fin n) :
    ((companion B k j : ℤ) : ℝ) = (if k = j then 1 else 0) - ppR (B k j) := by
  simp only [companion]
  by_cases hkj : k = j
  · subst hkj
    have h0 : B k k = 0 := by have := hskew k k; omega
    simp [h0, ppR]
  · rw [if_neg hkj, if_neg hkj]
    by_cases hlt : k < j
    · rw [if_pos hlt, ppR_of_nonneg (hup k j hlt)]; push_cast; ring
    · rw [if_neg hlt]
      have hjk : j < k := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hkj)
      rw [ppR_of_nonpos (by have := hup j k hjk; have := hskew j k; linarith)]; simp

/-- **The local eigen-equations** are the eigen-equations of `Φ`. -/
theorem eigEq_iff_coxeter {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (l : ℝ)
    (z : Fin n → ℝ) : EigEq B l z ↔ toReal (coxeter B) *ᵥ z = l • z := by
  set U := toReal (companion B) with hU
  have hUΦ : U * toReal (coxeter B) = -Uᵀ := by
    rw [hU, ← toReal_mul, companion_mul_coxeter hskew hup, toReal_neg, toReal_transpose]
  have hWU : toReal (companionInv B) * U = 1 := by rw [hU, ← toReal_mul, companionInv_mul, toReal_one]
  have hent : ∀ k j, U k j = (if k = j then 1 else 0) - ppR (B k j) := fun k j => by
    simp only [hU, toReal, map_apply, Int.coe_castRingHom]; exact companion_real hskew hup k j
  have hUz : ∀ k, (U *ᵥ z) k = z k - ∑ j, ppR (B k j) * z j := fun k => by
    simp only [mulVec, dotProduct, hent, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hUTz : ∀ k, (Uᵀ *ᵥ z) k = z k - ∑ j, ppR (B j k) * z j := fun k => by
    simp only [mulVec, dotProduct, transpose_apply, hent, sub_mul, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  constructor
  · intro h
    have hkey : U *ᵥ (toReal (coxeter B) *ᵥ z) = U *ᵥ (l • z) := by
      rw [mulVec_mulVec, hUΦ, neg_mulVec, mulVec_smul]
      ext k
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hUz, hUTz]
      linarith [h k]
    have := congrArg (toReal (companionInv B) *ᵥ ·) hkey
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hWU, Matrix.one_mul, one_mulVec] using this
  · intro h k
    have h1 : U *ᵥ (toReal (coxeter B) *ᵥ z) = U *ᵥ (l • z) := by rw [h]
    rw [mulVec_mulVec, hUΦ, neg_mulVec, mulVec_smul] at h1
    have := congrFun h1 k
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hUz, hUTz] at this
    linarith

lemma eigEq_relabel {A : Mat n} {l : ℝ} {z : Fin n → ℝ} (h : EigEq A l z)
    (σ : Equiv.Perm (Fin n)) : EigEq (relabel σ A) l (z ∘ σ) := by
  intro k
  simp only [relabel_apply, Function.comp]
  have e1 : ∑ j, ppR (A (σ j) (σ k)) * z (σ j) = ∑ j, ppR (A j (σ k)) * z j :=
    Equiv.sum_comp σ (fun j => ppR (A j (σ k)) * z j)
  have e2 : ∑ j, ppR (A (σ k) (σ j)) * z (σ j) = ∑ j, ppR (A (σ k) j) * z j :=
    Equiv.sum_comp σ (fun j => ppR (A (σ k) j) * z j)
  rw [e1, e2]; exact h (σ k)

lemma posEig_relabel {A : Mat n} {l : ℝ} (h : PosEig A l) (σ : Equiv.Perm (Fin n)) :
    PosEig (relabel σ A) l := by
  obtain ⟨z, hz, hE⟩ := h
  exact ⟨z ∘ σ, fun i => hz _, eigEq_relabel hE σ⟩

lemma posEig_relabel_iff {A : Mat n} {l : ℝ} (σ : Equiv.Perm (Fin n)) :
    PosEig (relabel σ A) l ↔ PosEig A l :=
  ⟨fun h => by simpa [relabel_symm] using posEig_relabel h σ.symm, fun h => posEig_relabel h σ⟩

/-- Reversing all arrows exchanges `λ` and `λ⁻¹`. -/
lemma eigEq_neg {A : Mat n} (hA : IsSkew A) {l : ℝ} (hl : 0 < l) {z : Fin n → ℝ}
    (h : EigEq (-A) l z) : EigEq A l⁻¹ z := by
  intro k
  have hk := h k
  simp only [Matrix.neg_apply] at hk
  have e1 : ∀ j, ppR (-A j k) = ppR (A k j) := fun j => by rw [hA j k]
  have e2 : ∀ j, ppR (-A k j) = ppR (A j k) := fun j => by rw [hA k j]
  simp only [e1, e2] at hk
  field_simp
  linarith

lemma posEig_neg {A : Mat n} (hA : IsSkew A) {l : ℝ} (hl : 0 < l) (h : PosEig (-A) l) :
    PosEig A l⁻¹ := by
  obtain ⟨z, hz, hE⟩ := h
  exact ⟨z, hz, eigEq_neg hA hl hE⟩

/-! ### Moves -/

/-- Reverse the arrows between `S` and its complement. -/
def cutFlip (S : Fin n → Bool) (A : Mat n) : Mat n := fun i j => if S i = S j then A i j else -A i j

/-- `S` contains the tails of all arrows ending in `S`. -/
def PredClosed (A : Mat n) (S : Fin n → Bool) : Prop := ∀ i j, 0 < A i j → S j = true → S i = true

/-- A move: reverse the arrows across a predecessor-closed set. -/
def Move (A A' : Mat n) : Prop := ∃ S, PredClosed A S ∧ A' = cutFlip S A

/-- Admissible changes of orientation. -/
def MoveReach (A A' : Mat n) : Prop := Relation.ReflTransGen Move A A'

lemma cutFlip_skew {A : Mat n} (hA : IsSkew A) (S : Fin n → Bool) : IsSkew (cutFlip S A) := by
  intro i j
  by_cases h : S i = S j
  · simp only [cutFlip, h, if_true]; exact hA i j
  · have h' : ¬ S j = S i := fun e => h e.symm
    simp only [cutFlip, if_neg h, if_neg h', hA i j]

lemma cutFlip_abs (A : Mat n) (S : Fin n → Bool) (i j : Fin n) : |cutFlip S A i j| = |A i j| := by
  simp only [cutFlip]; split_ifs <;> simp

lemma cutFlip_eq_or (A : Mat n) (S : Fin n → Bool) (i j : Fin n) :
    cutFlip S A i j = A i j ∨ cutFlip S A i j = -A i j := by
  simp only [cutFlip]; split_ifs <;> simp

lemma cutFlip_cutFlip (A : Mat n) (S : Fin n → Bool) : cutFlip S (cutFlip S A) = A := by
  funext i j; simp only [cutFlip]; split_ifs <;> simp

lemma isConnected_cutFlip {A : Mat n} (h : IsConnected A) (S : Fin n → Bool) :
    IsConnected (cutFlip S A) := by
  have e : Adj (cutFlip S A) = Adj A := by
    funext i j
    simp only [Adj, cutFlip, eq_iff_iff]
    split_ifs <;> simp
  intro i j; rw [e]; exact h i j

lemma move_skew {A A' : Mat n} (hA : IsSkew A) (h : Move A A') : IsSkew A' := by
  obtain ⟨S, -, rfl⟩ := h; exact cutFlip_skew hA S

lemma moveReach_skew {A A' : Mat n} (hA : IsSkew A) (h : MoveReach A A') : IsSkew A' := by
  induction h with
  | refl => exact hA
  | tail _ hbc ih => exact move_skew ih hbc

lemma moveReach_connected {A A' : Mat n} (hA : IsConnected A) (h : MoveReach A A') :
    IsConnected A' := by
  induction h with
  | refl => exact hA
  | tail _ hbc ih => obtain ⟨S, -, rfl⟩ := hbc; exact isConnected_cutFlip ih S

lemma moveReach_abs {A A' : Mat n} (h : MoveReach A A') (i j : Fin n) : |A' i j| = |A i j| := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => obtain ⟨S, -, rfl⟩ := hbc; rw [cutFlip_abs, ih]

/-- Moves can be undone. -/
lemma move_symm {A A' : Mat n} (hA : IsSkew A) (h : Move A A') : Move A' A := by
  obtain ⟨S, hS, rfl⟩ := h
  refine ⟨fun i => !S i, fun i j hij hj => ?_, ?_⟩
  · simp only [Bool.not_eq_true'] at hj ⊢
    by_contra hi
    have hi' : S i = true := by simpa using hi
    have hne : ¬ S i = S j := by rw [hi', hj]; decide
    simp only [cutFlip, if_neg hne] at hij
    have hji : 0 < A j i := by rw [hA i j]; exact hij
    have := hS j i hji hi'
    rw [this] at hj; exact Bool.noConfusion hj
  · funext i j
    simp only [cutFlip, Bool.not_inj_iff]
    split_ifs <;> simp

lemma moveReach_symm {A A' : Mat n} (hA : IsSkew A) (h : MoveReach A A') : MoveReach A' A := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    exact Relation.ReflTransGen.head (move_symm (moveReach_skew hA hab) hbc) ih

/-- **A move multiplies an eigenvector by `λ⁻¹` on `S`.** -/
theorem eigEq_cutFlip {A : Mat n} {S : Fin n → Bool} (hA : IsSkew A) (hS : PredClosed A S)
    {l : ℝ} (hl : 0 < l) {z : Fin n → ℝ} (h : EigEq A l z) :
    EigEq (cutFlip S A) l (fun i => if S i then l⁻¹ * z i else z i) := by
  intro k
  have hl0 : l ≠ 0 := hl.ne'
  have hin0 : ∀ j, S k = true → S j = false → ppR (A j k) = 0 := fun j hk hj =>
    ppR_of_nonpos (not_lt.1 fun hp => by
      have := hS j k hp hk; rw [this] at hj; exact Bool.noConfusion hj)
  have hout0 : ∀ j, S k = false → S j = true → ppR (A k j) = 0 := fun j hk hj =>
    ppR_of_nonpos (not_lt.1 fun hp => by
      have := hS k j hp hj; rw [this] at hk; exact Bool.noConfusion hk)
  have hk := h k
  set z' : Fin n → ℝ := fun i => if S i then l⁻¹ * z i else z i with hz'
  cases hSk : S k
  · have hterm : ∀ j, ppR (cutFlip S A j k) * z' j + l * (ppR (cutFlip S A k j) * z' j) =
        ppR (A j k) * z j + l * (ppR (A k j) * z j) := fun j => by
      cases hSj : S j
      · simp [hz', cutFlip, hSk, hSj]
      · have e1 : cutFlip S A j k = A k j := by simp [cutFlip, hSk, hSj, hA k j]
        have e2 : cutFlip S A k j = A j k := by simp [cutFlip, hSk, hSj, hA j k]
        rw [e1, e2, hout0 j hSk hSj]
        simp only [hz', hSj, if_true]
        field_simp
        ring
    have hzk : z' k = z k := by simp [hz', hSk]
    rw [hzk]
    calc (1 + l) * z k = ∑ j, ppR (A j k) * z j + l * ∑ j, ppR (A k j) * z j := hk
      _ = ∑ j, (ppR (A j k) * z j + l * (ppR (A k j) * z j)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ j, (ppR (cutFlip S A j k) * z' j + l * (ppR (cutFlip S A k j) * z' j)) :=
          Finset.sum_congr rfl fun j _ => (hterm j).symm
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  · have hterm : ∀ j, ppR (cutFlip S A j k) * z' j + l * (ppR (cutFlip S A k j) * z' j) =
        l⁻¹ * (ppR (A j k) * z j) + ppR (A k j) * z j := fun j => by
      cases hSj : S j
      · have e1 : cutFlip S A j k = A k j := by simp [cutFlip, hSk, hSj, hA k j]
        have e2 : cutFlip S A k j = A j k := by simp [cutFlip, hSk, hSj, hA j k]
        rw [e1, e2, hin0 j hSk hSj]
        simp [hz', hSj]
      · simp only [cutFlip, hSk, hSj, if_true, hz']
        field_simp
    have hzk : z' k = l⁻¹ * z k := by simp [hz', hSk]
    rw [hzk]
    calc (1 + l) * (l⁻¹ * z k) = l⁻¹ * ((1 + l) * z k) := by ring
      _ = l⁻¹ * (∑ j, ppR (A j k) * z j + l * ∑ j, ppR (A k j) * z j) := by rw [hk]
      _ = ∑ j, (l⁻¹ * (ppR (A j k) * z j) + ppR (A k j) * z j) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; field_simp
      _ = ∑ j, (ppR (cutFlip S A j k) * z' j + l * (ppR (cutFlip S A k j) * z' j)) :=
          Finset.sum_congr rfl fun j _ => (hterm j).symm
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

lemma posEig_move {A A' : Mat n} (hA : IsSkew A) (h : Move A A') {l : ℝ} (hl : 0 < l)
    (hP : PosEig A l) : PosEig A' l := by
  obtain ⟨S, hS, rfl⟩ := h
  obtain ⟨z, hz, hE⟩ := hP
  refine ⟨_, fun i => ?_, eigEq_cutFlip hA hS hl hE⟩
  split_ifs
  · exact mul_pos (inv_pos.2 hl) (hz i)
  · exact hz i

lemma posEig_moveReach {A A' : Mat n} (hA : IsSkew A) (h : MoveReach A A') {l : ℝ} (hl : 0 < l)
    (hP : PosEig A l) : PosEig A' l := by
  induction h with
  | refl => exact hP
  | tail hab hbc ih => exact posEig_move (moveReach_skew hA hab) hbc hl ih

/-! ### Acyclicity -/

lemma isAcyclic_cutFlip {A : Mat n} (hA : IsSkew A) {S : Fin n → Bool} (hS : PredClosed A S)
    (hac : IsAcyclic A) : IsAcyclic (cutFlip S A) := by
  obtain ⟨σ, hσ⟩ := hac
  have hle : ∀ v w : Fin n, (σ.symm v : ℕ) < σ.symm w → 0 ≤ A v w := fun v w h => by
    have := hσ (σ.symm v) (σ.symm w) (Fin.lt_def.2 h)
    simpa using this
  let key : Fin n → ℕ := fun v => (if S v then n else 0) + (σ.symm v : ℕ)
  have hinj : Function.Injective key := by
    intro v w h
    simp only [key] at h
    have hv := (σ.symm v).isLt; have hw := (σ.symm w).isLt
    have : σ.symm v = σ.symm w := by
      apply Fin.ext
      split_ifs at h <;> omega
    exact σ.symm.injective this
  refine ⟨Tuple.sort key, upper_of_key' key hinj fun v w hvw => ?_⟩
  simp only [key] at hvw
  have hv := (σ.symm v).isLt; have hw := (σ.symm w).isLt
  cases hSv : S v <;> cases hSw : S w <;> simp only [hSv, hSw, if_true, Bool.false_eq_true,
    if_false] at hvw
  · simp only [cutFlip, hSv, hSw, if_true]; exact hle v w (by omega)
  · have hne : ¬ S v = S w := by rw [hSv, hSw]; decide
    simp only [cutFlip, if_neg hne]
    by_contra hc; push Not at hc
    have := hS v w (by linarith) hSw
    rw [hSv] at this; exact Bool.noConfusion this
  · omega
  · simp only [cutFlip, hSv, hSw, if_true]; exact hle v w (by omega)

lemma moveReach_acyclic {A A' : Mat n} (hA : IsSkew A) (h : MoveReach A A') (hac : IsAcyclic A) :
    IsAcyclic A' := by
  induction h with
  | refl => exact hac
  | tail hab hbc ih =>
    obtain ⟨S, hS, rfl⟩ := hbc; exact isAcyclic_cutFlip (moveReach_skew hA hab) hS ih

/-! ### The Coxeter polynomial -/

/-- The Coxeter polynomial does not depend on the upper labelling. -/
lemma coxPoly_relabel_eq {A : Mat n} (hA : IsSkew A) {σ τ : Equiv.Perm (Fin n)}
    (hσ : UpperLabelled (relabel σ A)) (hτ : UpperLabelled (relabel τ A)) :
    coxPoly ℂ (relabel σ A) = coxPoly ℂ (relabel τ A) := by
  have hs : IsSkew (relabel σ A) := fun i j => hA _ _
  have e : relabel τ A = relabel (τ.trans σ.symm) (relabel σ A) := by
    rw [relabel_relabel]; congr 1; ext x; simp
  have hs' : IsSkew (relabel (τ.trans σ.symm) (relabel σ A)) := fun i j => hA _ _
  rw [e] at hτ ⊢
  exact coxPoly_eq_of_gram hs hσ hs' hτ (permMat_gram hs hσ _ hτ)

/-- Sorting along a key puts the vertices with small keys first. -/
lemma sort_prefix {key : Fin n → ℕ} (N : ℕ) (a : Fin n) :
    key (Tuple.sort key a) < N ↔ (a : ℕ) < (Finset.univ.filter (fun v => key v < N)).card := by
  set τ := Tuple.sort key
  set D := Finset.univ.filter (fun b : Fin n => key (τ b) < N) with hD
  have hcard : D.card = (Finset.univ.filter (fun v => key v < N)).card := by
    rw [hD, ← Finset.card_map τ.toEmbedding]
    congr 1
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    exact ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun h => ⟨τ.symm v, by simpa using h, by simp⟩⟩
  have hdown : ∀ b c : Fin n, c ≤ b → key (τ b) < N → key (τ c) < N := fun b c hcb h =>
    lt_of_le_of_lt (Tuple.monotone_sort key hcb) h
  rw [← hcard]
  constructor
  · intro h
    have hsub : Finset.Iic a ⊆ D := fun c hc => by
      simp only [Finset.mem_Iic] at hc
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdown a c hc h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  · intro h
    by_contra hc
    have hsub : D ⊆ Finset.Iio a := fun c hc' => by
      simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      simp only [Finset.mem_Iio]
      by_contra hca; push Not at hca
      exact hc (hdown c a hca hc')
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this; omega

/-- **A move does not change the Coxeter polynomial.** -/
theorem coxPoly_move {A A' : Mat n} (hA : IsSkew A) (hmove : Move A A')
    {σ σ' : Equiv.Perm (Fin n)} (hσ : UpperLabelled (relabel σ A))
    (hσ' : UpperLabelled (relabel σ' A')) :
    coxPoly ℂ (relabel σ A) = coxPoly ℂ (relabel σ' A') := by
  obtain ⟨S, hS, rfl⟩ := hmove
  have hle : ∀ v w : Fin n, (σ.symm v : ℕ) < σ.symm w → 0 ≤ A v w := fun v w h => by
    have := hσ (σ.symm v) (σ.symm w) (Fin.lt_def.2 h)
    simpa using this
  let key : Fin n → ℕ := fun v => (if S v then 0 else n) + (σ.symm v : ℕ)
  have hinj : Function.Injective key := by
    intro v w h
    simp only [key] at h
    have hv := (σ.symm v).isLt; have hw := (σ.symm w).isLt
    have : σ.symm v = σ.symm w := by
      apply Fin.ext
      split_ifs at h <;> omega
    exact σ.symm.injective this
  set τ := Tuple.sort key with hτ
  have hup0 : UpperLabelled (relabel τ A) := upper_of_key' key hinj fun v w hvw => by
    simp only [key] at hvw
    have hv := (σ.symm v).isLt; have hw := (σ.symm w).isLt
    cases hSv : S v <;> cases hSw : S w <;> simp only [hSv, hSw, if_true, Bool.false_eq_true,
      if_false] at hvw
    · exact hle v w (by omega)
    · omega
    · by_contra hc; push Not at hc
      have : 0 < A w v := by rw [hA v w]; linarith
      have := hS w v this hSv
      rw [this] at hSw; exact Bool.noConfusion hSw
    · exact hle v w (by omega)
  have hskew0 : IsSkew (relabel τ A) := fun i j => hA _ _
  set k := (Finset.univ.filter (fun v => key v < n)).card with hk
  have hkn : k ≤ n := by
    calc k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  have hSτ : ∀ a, S (τ a) = true ↔ (a : ℕ) < k := fun a => by
    rw [← sort_prefix n a]
    simp only [key]
    have := (σ.symm (τ a)).isLt
    cases S (τ a) <;> simp <;> omega
  have hflip : (seedOf (relabel τ A) (srcPrefix n k)).B = relabel τ (cutFlip S A) := by
    rw [(srcPrefix_inv' hskew0 hup0 k hkn).1]
    funext i j
    simp only [relabel_apply, cutFlip, flipSign]
    have hi := hSτ i; have hj := hSτ j
    by_cases hik : (i : ℕ) < k <;> by_cases hjk : (j : ℕ) < k
    · rw [if_pos hik, if_pos hjk, if_pos (by rw [hi.2 hik, hj.2 hjk])]; ring
    · have hj' : S (τ j) = false := by simpa [hjk] using hj
      rw [if_pos hik, if_neg hjk, if_neg (by rw [hi.2 hik, hj']; decide)]; ring
    · have hi' : S (τ i) = false := by simpa [hik] using hi
      rw [if_neg hik, if_pos hjk, if_neg (by rw [hi', hj.2 hjk]; decide)]; ring
    · have hi' : S (τ i) = false := by simpa [hik] using hi
      have hj' : S (τ j) = false := by simpa [hjk] using hj
      rw [if_neg hik, if_neg hjk, if_pos (by rw [hi', hj'])]; ring
  have hup1 := upper_rot' hskew0 hup0 hkn
  have hskew1 : IsSkew (relabel (rotPerm k) (seedOf (relabel τ A) (srcPrefix n k)).B) :=
    fun i j => by
      simp only [relabel_apply, seedOf_B]; exact mutateSeq_isSkew _ hskew0 _ _
  have h01 := coxPoly_eq_of_gram hskew0 hup0 hskew1 hup1 (frameP_gram hskew0 hup0 hkn)
  rw [hflip, relabel_relabel] at h01 hup1
  rw [coxPoly_relabel_eq hA hσ hup0, h01,
    coxPoly_relabel_eq (cutFlip_skew hA S) hup1 hσ']

theorem coxPoly_moveReach {A A' : Mat n} (hA : IsSkew A) (h : MoveReach A A')
    {σ σ' : Equiv.Perm (Fin n)} (hσ : UpperLabelled (relabel σ A))
    (hσ' : UpperLabelled (relabel σ' A')) :
    coxPoly ℂ (relabel σ A) = coxPoly ℂ (relabel σ' A') := by
  induction h generalizing σ' with
  | refl => exact coxPoly_relabel_eq hA hσ hσ'
  | tail hab hbc ih =>
    obtain ⟨τ, hτ⟩ := moveReach_acyclic hA hab ⟨σ, hσ⟩
    rw [ih hτ]
    exact coxPoly_move (moveReach_skew hA hab) hbc hτ hσ'

end QuiverMutation
