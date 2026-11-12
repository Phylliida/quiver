import QuiverMutation.Certificate

/-!
# A Boolean certificate checker

`Certificate.check` decides `Certificate.Valid`. The only nontrivial part is recognising real
roots. For a positive vector we descend: apply the first simple reflection `s_i` with
`(e_i, v) > 0` until a simple vector is reached. Reaching a simple vector proves that `v` is a real
root (`rootDescent_sound`, no axioms). Conversely, the descent succeeds on every positive real root
(`rootDescent_complete`); this uses `realRoot_nonneg_or_nonpos`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Height `Σ v_i`. -/
def height (v : Vec n) : ℤ := ∑ i, v i

/-- Descent towards a simple vector, with `fuel` steps. -/
def rootDescent (S : Mat n) : ℕ → Vec n → Bool
  | 0, _ => false
  | fuel + 1, v =>
    if ∃ i, v = simple i then true
    else match (List.finRange n).find? (fun i => 0 < (S *ᵥ v) i) with
      | some i => rootDescent S fuel (reflMat S (simple i) *ᵥ v)
      | none => false

/-- Boolean real-root test (positive or negative vectors, by descent). -/
def isRealRootB (S : Mat n) (v : Vec n) : Bool :=
  if Nonneg v then rootDescent S (height v).toNat v
  else if Nonpos v then rootDescent S (height (-v)).toNat (-v)
  else false

/-- Decide validity of a certificate. -/
def Certificate.check (c : Certificate n) (B : Mat n) : Bool :=
  decide (IsSkew c.B0) && decide (UpperLabelled c.B0) &&
  (List.finRange n).all (fun a => isRealRootB (cartan c.B0) (c.r a)) &&
  decide (∀ a b, a ≠ b → SameSign (c.r a) (c.r b) → bil (cartan c.B0) (c.r a) (c.r b) ≤ 0) &&
  decide (∀ a b, a < b → ¬ (Nonpos (c.r a) ∧ Nonneg (c.r b))) &&
  decide (reflProd (cartan c.B0) c.r = coxeter c.B0) &&
  decide (∀ a b, B (c.σ a) (c.σ b) = c.r a ⬝ᵥ (c.B0 *ᵥ c.r b))

/-! ### Reflections for a symmetric form with `2` on the diagonal -/

/-- Symmetric with `2` on the diagonal (true for `cartan B` when `B` is skew). -/
structure IsCartanLike (S : Mat n) : Prop where
  symm : ∀ i j, S j i = S i j
  diag : ∀ i, S i i = 2

lemma isCartanLike_cartan {B : Mat n} (hB : IsSkew B) : IsCartanLike (cartan B) where
  symm i j := by
    unfold cartan
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg (Ne.symm h), if_neg h, hB i j, abs_neg]
  diag i := by simp [cartan]

lemma bil_simple_left (S : Mat n) (i : Fin n) (v : Vec n) : bil S (simple i) v = (S *ᵥ v) i := by
  simp [bil, simple]

lemma bil_comm {S : Mat n} (hS : IsCartanLike S) (v w : Vec n) : bil S v w = bil S w v := by
  simp only [bil, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hS.symm]; ring

lemma bil_simple_simple {S : Mat n} (hS : IsCartanLike S) (i : Fin n) :
    bil S (simple i) (simple i) = 2 := by
  rw [bil_simple_left]; simp [simple, mulVec, dotProduct, Pi.single_apply, hS.diag]

lemma bil_sub_smul_left (S : Mat n) (v w x : Vec n) (a : ℤ) :
    bil S (v - a • w) x = bil S v x - a * bil S w x := by
  simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]

lemma bil_sub_smul_right (S : Mat n) (v w x : Vec n) (a : ℤ) :
    bil S x (v - a • w) = bil S x v - a * bil S x w := by
  simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- Simple reflections are involutions. -/
lemma reflSimple_reflSimple {S : Mat n} (hS : IsCartanLike S) (i : Fin n) (v : Vec n) :
    reflMat S (simple i) *ᵥ (reflMat S (simple i) *ᵥ v) = v := by
  rw [reflMat_mulVec, reflMat_mulVec, bil_sub_smul_right, bil_simple_simple hS]
  ext j; simp; ring

/-- Simple reflections preserve the form. -/
lemma bil_reflSimple {S : Mat n} (hS : IsCartanLike S) (i : Fin n) (v w : Vec n) :
    bil S (reflMat S (simple i) *ᵥ v) (reflMat S (simple i) *ᵥ w) = bil S v w := by
  rw [reflMat_mulVec, reflMat_mulVec, bil_sub_smul_left, bil_sub_smul_right,
    bil_sub_smul_right, bil_simple_simple hS, bil_comm hS v (simple i)]
  ring

lemma IsRealRoot.bil_self {S : Mat n} (hS : IsCartanLike S) {v : Vec n} (h : IsRealRoot S v) :
    bil S v v = 2 := by
  induction h with
  | simple i => exact bil_simple_simple hS i
  | reflect i _ ih => rw [bil_reflSimple hS, ih]

lemma IsRealRoot.neg {S : Mat n} (hS : IsCartanLike S) {v : Vec n} (h : IsRealRoot S v) :
    IsRealRoot S (-v) := by
  induction h with
  | simple i =>
    have : reflMat S (QuiverMutation.simple i) *ᵥ QuiverMutation.simple i =
        -QuiverMutation.simple i := by
      rw [reflMat_mulVec, bil_simple_simple hS]; ext j; simp; ring
    rw [← this]; exact .reflect i (.simple i)
  | reflect i _ ih =>
    rw [← mulVec_neg]; exact .reflect i ih

lemma IsRealRoot.of_reflect {S : Mat n} (hS : IsCartanLike S) {i : Fin n} {v : Vec n}
    (h : IsRealRoot S (reflMat S (QuiverMutation.simple i) *ᵥ v)) : IsRealRoot S v := by
  have := IsRealRoot.reflect i h
  rwa [reflSimple_reflSimple hS] at this

/-! ### Soundness of the root test (no axioms) -/

lemma rootDescent_sound {S : Mat n} (hS : IsCartanLike S) :
    ∀ (fuel : ℕ) (v : Vec n), rootDescent S fuel v = true → IsRealRoot S v
  | 0, v, h => by simp [rootDescent] at h
  | fuel + 1, v, h => by
    unfold rootDescent at h
    by_cases hs : ∃ i, v = simple i
    · obtain ⟨i, rfl⟩ := hs; exact .simple i
    · rw [if_neg hs] at h
      split at h
      · exact (rootDescent_sound hS fuel _ h).of_reflect hS
      · simp at h

lemma isRealRootB_sound {S : Mat n} (hS : IsCartanLike S) {v : Vec n}
    (h : isRealRootB S v = true) : IsRealRoot S v := by
  unfold isRealRootB at h
  split_ifs at h with h1 h2
  · exact rootDescent_sound hS _ _ h
  · simpa using (rootDescent_sound hS _ _ h).neg hS

theorem Certificate.check_sound {c : Certificate n} {B : Mat n} (h : c.check B = true) :
    c.Valid B := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨hskew, hup⟩, hroots⟩, hob⟩, hpos⟩, hcox⟩, hex⟩ := h
  exact ⟨hskew, hup, fun a => isRealRootB_sound (isCartanLike_cartan hskew) (hroots a),
    hob, hpos, hcox, hex⟩

/-- A certificate accepted by the checker proves mutation-acyclicity. -/
theorem Certificate.mutationAcyclic_of_check {c : Certificate n} {B : Mat n}
    (h : c.check B = true) : MutationAcyclic B :=
  (Certificate.check_sound h).mutationAcyclic

/-! ### Completeness of the root test (uses `realRoot_nonneg_or_nonpos`) -/

lemma height_pos_of_root {S : Mat n} (hS : IsCartanLike S) {v : Vec n} (hr : IsRealRoot S v)
    (hv : Nonneg v) : 0 < height v := by
  by_contra hle
  have h0 : ∀ i, v i = 0 := by
    intro i
    have := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hv j) |>.1
      (le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun j _ => hv j)) i (Finset.mem_univ _)
    exact this
  have := hr.bil_self hS
  simp [bil, show v = 0 from funext h0] at this

lemma exists_pos_pairing {S : Mat n} (hS : IsCartanLike S) {v : Vec n} (hr : IsRealRoot S v)
    (hv : Nonneg v) : ∃ i, 0 < (S *ᵥ v) i := by
  by_contra hne
  push Not at hne
  have h2 := hr.bil_self hS
  have : bil S v v ≤ 0 := by
    unfold bil dotProduct
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hv i) (hne i)
  omega

lemma rootDescent_complete {B : Mat n} (hB : IsSkew B) :
    ∀ (fuel : ℕ) (v : Vec n), IsRealRoot (cartan B) v → Nonneg v → height v ≤ fuel →
      rootDescent (cartan B) fuel v = true
  | 0, v, hr, hv, hh => by
    have := height_pos_of_root (isCartanLike_cartan hB) hr hv; omega
  | fuel + 1, v, hr, hv, hh => by
    have hS := isCartanLike_cartan hB
    unfold rootDescent
    by_cases hs : ∃ i, v = simple i
    · rw [if_pos hs]
    rw [if_neg hs]
    obtain ⟨i0, hi0⟩ := exists_pos_pairing hS hr hv
    cases hfind : (List.finRange n).find? (fun i => 0 < (cartan B *ᵥ v) i) with
    | none =>
      have := List.find?_eq_none.1 hfind i0 (List.mem_finRange _)
      simp [hi0] at this
    | some i =>
      have hi : 0 < (cartan B *ᵥ v) i := by simpa using List.find?_some hfind
      set v' := reflMat (cartan B) (simple i) *ᵥ v with hv'
      have hr' : IsRealRoot (cartan B) v' := .reflect i hr
      have hcoord : ∀ j, v' j = v j - (cartan B *ᵥ v) i * simple i j := by
        intro j; rw [hv', reflMat_mulVec, bil_simple_left]; simp
      have hnn : Nonneg v' := by
        rcases realRoot_nonneg_or_nonpos B hB hr' with h | h
        · exact h
        · -- then `v` is a multiple of `e_i`, hence simple: contradiction
          exfalso
          have hz : ∀ j, j ≠ i → v j = 0 := fun j hj => by
            have := h j; rw [hcoord j] at this; simp [simple, hj] at this
            exact le_antisymm this (hv j)
          have hvi : v = v i • simple i := by
            ext j; by_cases hj : j = i
            · subst hj; simp [simple]
            · simp [simple, hj, hz j hj]
          have h2 := hr.bil_self hS
          rw [hvi] at h2
          simp only [bil, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2
          have h22 := bil_simple_simple hS i
          unfold bil at h22
          rw [h22] at h2
          have h1 : v i = 1 := by nlinarith [hv i]
          exact hs ⟨i, by rw [hvi, h1, one_smul]⟩
      refine rootDescent_complete hB fuel v' hr' hnn ?_
      have : height v' = height v - (cartan B *ᵥ v) i := by
        simp only [height, hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [simple]
      omega

lemma isRealRootB_complete {B : Mat n} (hB : IsSkew B) {v : Vec n}
    (hr : IsRealRoot (cartan B) v) : isRealRootB (cartan B) v = true := by
  have hS := isCartanLike_cartan hB
  unfold isRealRootB
  rcases realRoot_nonneg_or_nonpos B hB hr with h | h
  · rw [if_pos h]
    exact rootDescent_complete hB _ v hr h (Int.self_le_toNat _)
  · by_cases h' : Nonneg v
    · rw [if_pos h']; exact rootDescent_complete hB _ v hr h' (Int.self_le_toNat _)
    · rw [if_neg h', if_pos h]
      exact rootDescent_complete hB _ (-v) (hr.neg hS) (fun i => by simpa using h i)
        (Int.self_le_toNat _)

theorem Certificate.check_complete {c : Certificate n} {B : Mat n} (h : c.Valid B) :
    c.check B = true := by
  simp only [Certificate.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies]
  exact ⟨⟨⟨⟨⟨⟨h.skew, h.upper⟩, fun a => isRealRootB_complete h.skew (h.roots a)⟩, h.obtuse⟩,
    h.posFirst⟩, h.coxeter⟩, h.exchange⟩

end QuiverMutation
