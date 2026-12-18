import QuiverMutation.Seven.ThinMove

/-! # Contact formulae around the pivot

All lemmas in this module work with arbitrary multiplicities. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n d : ℕ} {B S : Mat n} {k i j : Fin n} {f : ℕ → Fin n}

def edgeSum (S : Mat n) (f : ℕ → Fin n) (d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range d, ind (S (f i) (f (i+1)))

lemma rim_count (S : Mat n) (k : Fin n) (f : ℕ → Fin n) (d : ℕ) :
    count S (rim k f d) = ind (S k (f 0)) + edgeSum S f d + ind (S (f d) k) := by
  unfold count edgeSum
  rw [card_filter_pos,sum_rot d (fun i j => ind (S (rim k f d i) (rim k f d j)))]
  simp only [rim_succ,rim_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i => ind (S (f i) (f (i+1))))]

lemma comp_spoke (sk : IsSkew B) (a : Admissible S B) (ne : i ≠ k) :
    compMut S B k k i = if B k i < 0 then S k i else - S k i := by
  have z : B k k = 0 := by have := sk k k;omega
  rw [compMut_apply];simp only [ne,z,a.1,if_false,if_true,lt_irrefl];split <;> ring

lemma comp_through (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (i0 : i ≠ k) (j0 : j ≠ k)
    (opp : B k i < 0 ∧ B k j > 0 ∨ B k i > 0 ∧ B k j < 0) :
    compMut S B k i j = S i j - S k i * S k j ∧
    compMut S B k k i * compMut S B k k j = -(S k i * S k j) := by
  rw [compMut_ij sk sy a.1 i0 j0,comp_spoke sk a i0,comp_spoke sk a j0,sk k i,sy i k]
  rcases opp with h|h <;> split_ifs <;> first | omega | constructor <;> ring

lemma triangle_step (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (in_ : B k i < 0) (out : 0 < B k j) :
    0 < compMut S B k k i * compMut S B k k j * compMut S B k i j ↔ 0 < mutate k B i j := by
  have ik : 0 < B i k := by rw [sk k i];omega
  have u : i ≠ k := by intro e;subst i;have := sk k k;omega
  have v : j ≠ k := by intro e;subst j;have := sk k k;omega
  have ij : i ≠ j := by rintro rfl;omega
  obtain ⟨p,q⟩ := comp_through sk a sy u v (.inl ⟨in_,out⟩)
  rw [p,q,sy k i,mutate,if_neg (not_or_intro u v)]
  have law := triangle_law sk a sy ik out ij
  have aa := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (a.2.1 i k u)
  have bb := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (a.2.1 k j v.symm)
  have t : -(S i k * S k j) * (S i j - S i k * S k j) =
      B i k * B k j * (B i j + B i k * B k j) := by
    linear_combination (S k j)^2*aa + (B i k)^2*bb - law
  rw [t,mul_pos_iff_of_pos_left (mul_pos ik out)]
  simp [pos,max_eq_left ik.le,max_eq_left out.le,max_eq_right (by omega : -B i k ≤ 0),
    max_eq_right (by omega : -B k j ≤ 0)]

lemma signed_three (a b c : ℤ) (u : a ≠ 0) (v : b ≠ 0) (w : c ≠ 0) :
    Odd (ind a + ind b + ind c) ↔ 0 < a*c*b := by
  rw [Int.mul_pos_iff,Int.mul_neg_iff,Int.mul_pos_iff]
  unfold ind;split_ifs <;> norm_num [Nat.odd_iff] <;> omega

/-- An edge away from the pivot is unchanged on both matrices unless
its endpoints straddle the pivot. -/
lemma flat (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (ik : i ≠ k) (jk : j ≠ k) (side : 0 ≤ B k i ∧ 0 ≤ B k j ∨ B k i ≤ 0 ∧ B k j ≤ 0) :
    mutate k B i j = B i j ∧ compMut S B k i j = S i j := by
  constructor
  · exact mutate_apply_of_same sk ik jk side
  rw [compMut_ij sk sy a.1 ik jk,sk k i]
  by_cases h : B k i = 0
  · have z : S i k = 0 := by rw [sy i k,←abs_eq_zero,a.2.1 _ _ ik.symm,h,abs_zero]
    simp [z]
  by_cases g : B k j = 0
  · have z : S k j = 0 := by rw [←abs_eq_zero,a.2.1 _ _ jk.symm,g,abs_zero]
    simp [z]
  split_ifs <;> omega
end QuiverMutation.Seven
