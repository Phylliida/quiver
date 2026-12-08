import QuiverMutation.FiniteType.BGZBase
import QuiverMutation.FiniteType.Cycles
import QuiverMutation.UnitBlock

/-!
# BGZ, part 2: positive quasi-Cartan companions (FZFT, Theorem 3)

[BGZ] M. Barot, C. Geiss, A. Zelevinsky, arXiv:math/0411341. Facts about a positive (definite) quasi-Cartan
companion `A` of a skew-symmetric `B`:
* `PosComp.abs_le`: `|a_ij| ≤ 1`, hence `|b_ij| ≤ 1`;
* `PosComp.odd_pos`: every chordless cycle of `B` carries an odd number of positive entries of `A`
  ([BGZ, Prop. 1.3]; the vector of `blocking_vector'`);
* `PosComp.triangle`: on a cyclically oriented triangle `i → k → j → i`, `a_ik a_kj a_ji = 1`
  ([BGZ, Lemma 2.1 (b)]).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- **The blocking lemma** (copy of `UnitBlock.blocking_vector` with the parity of the cycle as hypothesis):
an even number of positive entries of `S` on a chordless cycle gives a nonzero vector with `xᵀSx ≤ 0`. -/
theorem blocking_vector' {S B : Mat n} (hdiag : ∀ i, S i i = 2) (habs : ∀ i j, i ≠ j → |S i j| = |B i j|)
    (hsym : ∀ i j, S i j = S j i)
    (hBskew : IsSkew B) {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w)
    (heven : Even (Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x ≤ 0 ∧ ∀ j, x j ≠ 0 ↔ ∃ i, w i = j := by
  have hprod : ∏ j, edgeSgn S w j = 1 := by
    rw [prod_edgeSgn]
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


/-- A positive quasi-Cartan companion. -/
def PosComp (A B : Mat n) : Prop := IsQuasiCartanCompanion A B ∧ PosDef A

namespace PosComp

variable {A B : Mat n} (hB : IsSkew B) (h : PosComp A B)
include hB h

omit hB in
lemma abs_le_A (i j : Fin n) (hij : i ≠ j) : |A i j| ≤ 1 :=
  abs_le_one_of_posDef h.1.1 h.1.2.1 h.2 i j hij

lemma abs_le (i j : Fin n) : |B i j| ≤ 1 := by
  by_cases hij : i = j
  · subst hij; have := hB i i; rw [show B i i = 0 by omega]; norm_num
  · rw [← h.1.2.2 i j hij]; exact h.abs_le_A i j hij

/-- **Odd parity on chordless cycles** ([BGZ, Prop. 1.3]). -/
lemma odd_pos {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w) :
    Odd (Finset.univ.filter fun i => 0 < A (w i) (w (finRotate ℓ i))).card := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨x, hx, hle, -⟩ := blocking_vector' h.1.2.1 h.1.2.2 h.1.1 hB hw hodd
  exact absurd (h.2 x hx) (not_lt.2 hle)

/-- **Cyclic triangles** ([BGZ, Lemma 2.1 (b)]): `a_ik a_kj a_ji = 1` on `i → k → j → i`. -/
lemma triangle {i j k : Fin n} (hik : 0 < B i k) (hkj : 0 < B k j) (hji : 0 < B j i) :
    A i k * A k j * A j i = 1 := by
  have hb := h.abs_le hB
  have ne_ik : i ≠ k := fun e => by subst e; have := hB i i; omega
  have ne_kj : k ≠ j := fun e => by subst e; have := hB k k; omega
  have ne_ji : j ≠ i := fun e => by subst e; have := hB j j; omega
  have e1 : |A i k| = 1 := by rw [h.1.2.2 i k ne_ik]; have := hb i k; rw [_root_.abs_le] at this; rw [abs_of_pos hik]; omega
  have e2 : |A k j| = 1 := by rw [h.1.2.2 k j ne_kj]; have := hb k j; rw [_root_.abs_le] at this; rw [abs_of_pos hkj]; omega
  have e3 : |A j i| = 1 := by rw [h.1.2.2 j i ne_ji]; have := hb j i; rw [_root_.abs_le] at this; rw [abs_of_pos hji]; omega
  have hsym := h.1.1
  have hd := h.1.2.1
  -- the vector `e_i − a_ik e_k − a_ij e_j` is isotropic if the product is `−1`
  by_contra hne
  have hval : ∀ x : ℤ, |x| = 1 → x = 1 ∨ x = -1 := fun x hx => by
    rcases abs_eq (zero_le_one) |>.1 hx with h | h <;> simp [h]
  have hprod : A i k * A k j * A j i = -1 := by
    have h2c : A i k * A k j * A j i = 1 ∨ A i k * A k j * A j i = -1 := by
      rcases hval _ e1 with h1 | h1 <;> rcases hval _ e2 with h2 | h2 <;> rcases hval _ e3 with h3 | h3 <;>
        simp [h1, h2, h3]
    exact h2c.resolve_left hne
  set x : Vec n := fun t => if t = i then 1 else if t = k then -A i k else if t = j then -A j i else 0
  have hx0 : x ≠ 0 := fun h0 => by have := congrFun h0 i; simp [x] at this
  have hq := h.2 x hx0
  have hsupp : ∀ t, t ≠ i → t ≠ k → t ≠ j → x t = 0 := fun t h1 h2 h3 => by simp [x, h1, h2, h3]
  rw [bil_eq_sum'] at hq
  have hsum : ∀ (f : Fin n → ℤ), (∀ t, t ≠ i → t ≠ k → t ≠ j → f t = 0) →
      ∑ t, f t = f i + f k + f j := fun f hf => by
    rw [← Finset.sum_subset (Finset.subset_univ {i, k, j}) (fun t _ ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht; exact hf t ht.1 ht.2.1 ht.2.2)]
    rw [Finset.sum_insert (by simp [ne_ik, ne_ji.symm]), Finset.sum_insert (by simp [ne_kj]),
      Finset.sum_singleton]; ring
  rw [hsum _ (fun t h1 h2 h3 => by simp [hsupp t h1 h2 h3])] at hq
  rw [hsum _ (fun t h1 h2 h3 => by simp [hsupp t h1 h2 h3]),
    hsum _ (fun t h1 h2 h3 => by simp [hsupp t h1 h2 h3]),
    hsum _ (fun t h1 h2 h3 => by simp [hsupp t h1 h2 h3])] at hq
  have xi : x i = 1 := by simp [x]
  have xk : x k = -A i k := by simp [x, ne_ik.symm]
  have xj : x j = -A j i := by simp [x, ne_ji, ne_kj.symm]
  rw [xi, xk, xj, hd, hd, hd, hsym k i, hsym j k, hsym i j] at hq
  have s1 : A i k * A i k = 1 := by rcases hval _ e1 with h1 | h1 <;> rw [h1] <;> norm_num
  have s3 : A j i * A j i = 1 := by rcases hval _ e3 with h1 | h1 <;> rw [h1] <;> norm_num
  nlinarith [hprod, s1, s3]

end PosComp

end FiniteType

end QuiverMutation
