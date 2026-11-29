import QuiverMutation.UnitAdmissible

/-!
# The blocking lemma of the one-vertex extension algorithm

Let `S` be a symmetric admissible companion of `B` and `w` a **non-oriented** chordless cycle of `B`. Sign the
cycle vertices by prefix products of `ε_i = −sgn S_{w_i w_{i+1}}`; this closes up because the number of positive
entries on the cycle is even (admissibility). Then `x = Σ s_i e_{w_i}` has
`xᵀSx = 2ℓ − 2 Σ_edges |S_e| = 2ℓ − 2 Σ_edges |b_e| ≤ 0` (`blocking_vector`), so on a positive semidefinite
companion it is a radical vector (`blocking_radical`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

section Cycle

variable {ℓ : ℕ}

/-- The edge sign `−sgn S_e` on a cycle. -/
def edgeSgn (S : Mat n) (w : Fin ℓ → Fin n) (i : Fin ℓ) : ℤ :=
  if 0 < S (w i) (w (finRotate ℓ i)) then -1 else 1

/-- The vertex signs: prefix products of the edge signs. -/
def cycSgn (S : Mat n) (w : Fin ℓ → Fin n) (i : Fin ℓ) : ℤ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin ℓ => j.val < i.val), edgeSgn S w j

lemma edgeSgn_sq (S : Mat n) (w : Fin ℓ → Fin n) (i : Fin ℓ) : edgeSgn S w i * edgeSgn S w i = 1 := by
  unfold edgeSgn; split_ifs <;> norm_num

lemma prod_sq_one {ι : Type*} (s : Finset ι) (f : ι → ℤ) (hf : ∀ i, f i * f i = 1) :
    (∏ i ∈ s, f i) * (∏ i ∈ s, f i) = 1 := by
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => hf i

lemma cycSgn_sq (S : Mat n) (w : Fin ℓ → Fin n) (i : Fin ℓ) : cycSgn S w i * cycSgn S w i = 1 :=
  prod_sq_one _ _ (edgeSgn_sq S w)

lemma prod_edgeSgn (S : Mat n) (w : Fin ℓ → Fin n) :
    ∏ j, edgeSgn S w j = (-1) ^ (Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card := by
  unfold edgeSgn
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

lemma rot_val {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) : (finRotate (m + 1) i).val = (i.val + 1) % (m + 1) := by
  rw [finRotate_apply, Fin.val_add]; simp [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]

lemma rot_val' {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) :
    (finRotate (m + 1) i).val = if i.val = m then 0 else i.val + 1 := by
  rw [rot_val hm]; split_ifs with h
  · rw [h]; simp
  · exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

/-- One step along the cycle. -/
lemma cycSgn_succ {m : ℕ} (hm : 1 ≤ m) (S : Mat n) (w : Fin (m + 1) → Fin n) (i : Fin (m + 1))
    (hi : i.val + 1 < m + 1) :
    cycSgn S w (finRotate (m + 1) i) = cycSgn S w i * edgeSgn S w i := by
  have hrot : (finRotate (m + 1) i).val = i.val + 1 := by rw [rot_val hm, Nat.mod_eq_of_lt hi]
  unfold cycSgn
  rw [hrot]
  have hset : (Finset.univ.filter fun j : Fin (m + 1) => j.val < i.val + 1) =
      insert i (Finset.univ.filter fun j : Fin (m + 1) => j.val < i.val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · right; exact h
      · left; exact Fin.ext h
    · rintro (rfl | h) <;> omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

/-- Closing up: at the last vertex. -/
lemma cycSgn_last {m : ℕ} (hm : 1 ≤ m) (S : Mat n) (w : Fin (m + 1) → Fin n) (i : Fin (m + 1))
    (hi : i.val = m) (hprod : ∏ j, edgeSgn S w j = 1) :
    cycSgn S w (finRotate (m + 1) i) = cycSgn S w i * edgeSgn S w i := by
  have h0 : finRotate (m + 1) i = 0 := Fin.ext (by rw [rot_val hm, hi]; simp)
  rw [h0]
  have hc0 : cycSgn S w 0 = 1 := by
    unfold cycSgn; apply Finset.prod_eq_one; intro j hj; simp at hj
  rw [hc0]
  unfold cycSgn
  have hset : (Finset.univ : Finset (Fin (m + 1))) =
      insert i (Finset.univ.filter fun j : Fin (m + 1) => j.val < i.val) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases h : j = i
    · left; exact h
    · right; have := j.isLt; have : j.val ≠ i.val := fun h' => h (Fin.ext h'); omega
  rw [hset, Finset.prod_insert (by simp)] at hprod
  rw [← hprod, mul_comm]

end Cycle

lemma bil_simple_simple' (S : Mat n) (p q : Fin n) : bil S (simple p) (simple q) = S p q := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-- **The blocking lemma.** -/
theorem blocking_vector {S B : Mat n} (hadm : Admissible S B) (hsym : ∀ i j, S i j = S j i)
    (hBskew : IsSkew B) {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w)
    (hno : ¬ (IsFwd B w ∨ IsBwd B w)) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x ≤ 0 ∧ ∀ j, x j ≠ 0 ↔ ∃ i, w i = j := by
  obtain ⟨hdiag, habs, hcyc⟩ := hadm
  have hprod : ∏ j, edgeSgn S w j = 1 := by
    rw [prod_edgeSgn]
    have heven : Even (Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card := by
      rw [← Nat.not_odd_iff_even]; exact fun h => hno ((hcyc ℓ w hw).1 h)
    exact heven.neg_one_pow
  have hℓ := hw.three
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  set s := cycSgn S w
  have hstep : ∀ i, s (finRotate (m + 1) i) = s i * edgeSgn S w i := fun i => by
    by_cases hi : i.val + 1 < m + 1
    · exact cycSgn_succ hm S w i hi
    · exact cycSgn_last hm S w i (by have := i.isLt; omega) hprod
  have hne : ∀ i, w i ≠ w (finRotate (m + 1) i) := fun i h => hw.adj i (by
    rw [h]; have := hBskew (w (finRotate (m + 1) i)) (w (finRotate (m + 1) i)); omega)
  have hSe : ∀ i, S (w i) (w (finRotate (m + 1) i)) ≠ 0 := fun i h => by
    have := habs _ _ (hne i); rw [h, abs_zero] at this
    exact hw.adj i (abs_eq_zero.1 this.symm)
  have hedge : ∀ i, s i * s (finRotate (m + 1) i) * S (w i) (w (finRotate (m + 1) i)) =
      -|S (w i) (w (finRotate (m + 1) i))| := fun i => by
    rw [hstep, ← mul_assoc, cycSgn_sq, one_mul]
    unfold edgeSgn
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) (hSe i))]; ring
  -- distinct neighbours on the cycle
  have hrot_ne : ∀ i : Fin (m + 1), finRotate (m + 1) i ≠ i := fun i h => by
    have := congrArg Fin.val h; rw [rot_val' hm] at this
    split_ifs at this <;> omega
  have hrot2 : ∀ i : Fin (m + 1), finRotate (m + 1) (finRotate (m + 1) i) ≠ i := fun i h => by
    have := congrArg Fin.val h; rw [rot_val' hm, rot_val' hm] at this
    have hi := i.isLt
    split_ifs at this <;> omega
  have hSw : ∀ i j : Fin (m + 1), S (w i) (w j) =
      (if j = i then 2 else 0) + (if j = finRotate (m + 1) i then S (w i) (w j) else 0) +
        (if i = finRotate (m + 1) j then S (w i) (w j) else 0) := fun i j => by
    by_cases h1 : j = i
    · rw [h1, if_pos rfl, if_neg (hrot_ne i).symm, hdiag]; ring
    by_cases h2 : j = finRotate (m + 1) i
    · have h3 : i ≠ finRotate (m + 1) j := fun h => by rw [h2] at h; exact hrot2 i h.symm
      rw [if_neg h1, if_pos h2, if_neg h3]; ring
    by_cases h3 : i = finRotate (m + 1) j
    · rw [if_neg h1, if_neg h2, if_pos h3]; ring
    rw [if_neg h1, if_neg h2, if_neg h3]
    have hB : B (w i) (w j) = 0 := hw.chordless i j (Ne.symm h1) h2 h3
    have hij : w i ≠ w j := fun h => h1 (hw.inj h).symm
    have := habs _ _ hij; rw [hB, abs_zero] at this
    rw [abs_eq_zero.1 this]; ring
  -- the vector
  set x : Vec n := ∑ i, s i • simple (w i)
  have hlin : ∀ (a : Fin (m + 1) → ℤ) (y : Vec n),
      bil S (∑ i, a i • simple (w i)) y = ∑ i, a i * bil S (simple (w i)) y := by
    intro a y; simp only [bil, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hlin' : ∀ (a : Fin (m + 1) → ℤ) (v : Vec n),
      bil S v (∑ i, a i • simple (w i)) = ∑ i, a i * bil S v (simple (w i)) := by
    intro a v; simp only [bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hbil : bil S x x = ∑ i, ∑ j, s i * s j * S (w i) (w j) := by
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlin', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bil_simple_simple']; ring
  have hx0 : x (w 0) = s 0 := by
    simp [x, simple, Pi.single_apply, hw.inj.eq_iff]
  refine ⟨x, fun h0 => ?_, ?_, fun j => ⟨fun hj => ?_, ?_⟩⟩
  rotate_left 2
  · by_contra hnot
    push Not at hnot
    apply hj
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simple]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.single_apply, if_neg (Ne.symm (hnot i)), mul_zero]
  · rintro ⟨i, rfl⟩
    have hxi : x (w i) = s i := by simp [x, simple, Pi.single_apply, hw.inj.eq_iff]
    rw [hxi]; intro h0
    have h1 : s i * s i = 1 := cycSgn_sq S w i
    rw [h0] at h1; simp at h1
  · have h1 : s 0 * s 0 = 1 := cycSgn_sq S w 0
    rw [show s 0 = 0 by rw [← hx0, h0]; rfl] at h1; simp at h1
  · rw [hbil]
    have hinner : ∀ i, ∑ j, s i * s j * S (w i) (w j) =
        2 + s i * s (finRotate (m + 1) i) * S (w i) (w (finRotate (m + 1) i)) +
          ∑ j, (if i = finRotate (m + 1) j then s i * s j * S (w i) (w j) else 0) := fun i => by
      have hs2 := cycSgn_sq S w i
      have e : ∀ j, s i * s j * S (w i) (w j) = (if j = i then s i * s j * 2 else 0) +
          (if j = finRotate (m + 1) i then s i * s j * S (w i) (w j) else 0) +
          (if i = finRotate (m + 1) j then s i * s j * S (w i) (w j) else 0) := fun j => by
        conv_lhs => rw [hSw i j]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun j _ => e j)]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [show s i * s i * 2 = 2 by rw [hs2]; ring]
    simp only [hinner, Finset.sum_add_distrib]
    have hswap : ∑ i, ∑ j, (if i = finRotate (m + 1) j then s i * s j * S (w i) (w j) else 0) =
        ∑ j, s j * s (finRotate (m + 1) j) * S (w j) (w (finRotate (m + 1) j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [hsym]; ring
    rw [hswap]
    simp only [hedge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_neg_distrib]
    have hsum : ((m + 1 : ℕ) : ℤ) ≤ ∑ i, |S (w i) (w (finRotate (m + 1) i))| := by
      calc ((m + 1 : ℕ) : ℤ) = ∑ _i : Fin (m + 1), (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => Int.one_le_abs (hSe i)
    push_cast at hsum ⊢
    linarith

/-- On a positive semidefinite admissible companion, a non-oriented chordless cycle supports a radical vector. -/
theorem blocking_radical {S B : Mat n} (hadm : Admissible S B) (hsym : ∀ i j, S i j = S j i)
    (hBskew : IsSkew B) (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : IsChordlessCycle B w) (hno : ¬ (IsFwd B w ∨ IsBwd B w)) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x = 0 ∧ ∀ j, x j ≠ 0 ↔ ∃ i, w i = j := by
  obtain ⟨x, hx, hle, hsupp⟩ := blocking_vector hadm hsym hBskew hw hno
  exact ⟨x, hx, le_antisymm hle (hpsd x), hsupp⟩

end QuiverMutation
