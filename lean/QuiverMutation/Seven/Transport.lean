import QuiverMutation.Seven.Corank

/-! # A single unrestricted companion mutation

For a signed admissible companion the signed product on a triangle decides
whether the two paths cancel. No restriction on arrow sizes or on the
inertia of the original matrix is needed for the absolute-value formula.
This result does NOT assume or conclude parity on the mutant's long cycles. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n : ℕ} {S B : Mat n} {i j k : Fin n}

private lemma coeff (s : ℤ) : (if 0 < s then (-1:ℤ) else 1) * |s| = -s := by
  split
  · rw [abs_of_pos (by assumption)]; ring
  · rw [abs_of_nonpos (by omega),one_mul]

/-- For a two-step directed path the sign of the third edge decides
between a transitive and a cyclic triangle. A missing edge gives zero. -/
lemma triangle_law (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (ik : 0 < B i k) (kj : 0 < B k j) (ij : i ≠ j) :
    S i k * S k j * S i j = -(B i k * B k j * B i j) := by
  by_cases zero : B i j = 0
  · have z := a.2.1 i j ij;rw [zero,abs_zero,abs_eq_zero] at z;simp [zero,z]
  have ne {x y} (h : 0 < B x y) : x ≠ y := by rintro rfl;have := sk x x;omega
  have e := tri_chordless (B := B) (ne ik) (ne kj) ij ik.ne' kj.ne' (by rw [sk];omega)
  let w : Fin 3 → Fin n := ![i,k,j]
  have ori : (IsFwd B w ∨ IsBwd B w) ↔ 0 < B j i := by
    constructor
    · intro g;rcases tri_signs g with u|u
      · exact u.2.2
      · exact (ik.not_ge u.1.le).elim
    · intro ji;left;intro l;fin_cases l
      · exact ik
      · exact kj
      · exact ji
  have prod : (∏ t, edgeSgn S w t) * |B i j| = B i j := by
    rw [prod_edgeSgn]
    have h := (a.2.2 _ w e).trans ori
    rcases lt_or_gt_of_ne zero with l|l
    · rw [(h.mpr (by rw [sk i j];omega)).neg_one_pow,abs_of_neg l];ring
    · have ev := Nat.not_odd_iff_even.mp (mt h.mp (by rw [sk i j];omega))
      rw [ev.neg_one_pow,abs_of_pos l,one_mul]
  have q : (∏ t, edgeSgn S w t) * (|S i k| * |S k j| * |S j i|) =
      -(S i k * S k j * S j i) := by
    rw [Fin.prod_univ_three]
    change ((if 0 < S i k then -1 else 1)*(if 0 < S k j then -1 else 1)*
      (if 0 < S j i then -1 else 1) : ℤ) * _ = _
    rw [mul_mul_mul_comm,mul_mul_mul_comm (if 0 < S i k then -1 else (1:ℤ)),coeff,coeff,coeff];ring
  rw [sy j i,a.2.1 i k (ne ik),a.2.1 k j (ne kj),a.2.1 i j ij,
    abs_of_pos ik,abs_of_pos kj,mul_left_comm,prod] at q
  linarith

lemma arrow_abs (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (ik : 0 < B i k) (kj : 0 < B k j) (ij : i ≠ j) :
    |compMut S B k i j| = |mutate k B i j| := by
  have ne {x y} (h : 0 < B x y) : x ≠ y := by rintro rfl;have := sk x x;omega
  rw [compMut_ij sk sy a.1 (ne ik) (ne kj).symm,mutate,if_neg (not_or_intro (ne ik) (ne kj).symm)]
  simp only [if_pos ik,if_neg kj.not_gt,add_zero,mul_zero,sub_zero,
    pos,max_eq_left ik.le,max_eq_left kj.le,max_eq_right (neg_nonpos.mpr ik.le),max_eq_right (neg_nonpos.mpr kj.le),mul_one]
  have aa := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (a.2.1 i k (ne ik))
  have bb := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (a.2.1 k j (ne kj))
  have cc := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (a.2.1 i j ij)
  have law := triangle_law sk a sy ik kj ij
  apply (sq_eq_sq_iff_abs_eq_abs _ _).mp
  linear_combination cc + (S k j)^2*aa + (B i k)^2*bb - 2*law

theorem compMut_quasi (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i) (k : Fin n) :
    IsQuasiCartanCompanion (compMut S B k) (mutate k B) := by
  have z : B k k = 0 := by have := sk k k;omega
  refine ⟨compMut_symm sy _,compMut_diag sy a.1 z,fun i j ij => ?_⟩
  by_cases ik : i = k
  · subst i; rw [compMut_kj a.1 z ij.symm,mutate_apply_k_left,abs_neg,a.2.1 _ _ ij]
  by_cases jk : j = k
  · subst j;rw [compMut_ik sy a.1 z ik,mutate_apply_k_right,abs_neg,a.2.1 _ _ ij]
  by_cases thru : 0 < B i k ∧ 0 < B k j
  · exact arrow_abs sk a sy thru.1 thru.2 ij
  by_cases rev : B i k < 0 ∧ B k j < 0
  · rw [compMut_symm sy,mutate_isSkew sk,abs_neg]
    exact arrow_abs sk a sy (by rw [sk k j];omega) (by rw [sk i k];omega) ij.symm
  rw [compMut_ij sk sy a.1 ik jk,mutate,if_neg (not_or_intro ik jk)]
  rcases lt_trichotomy (B i k) 0 with u|u|u
  · have v : 0 ≤ B k j := by omega
    simp [u.not_gt,not_lt.mpr v,pos,max_eq_right u.le,max_eq_right (neg_nonpos.mpr v),a.2.1 i j ij]
  · have v : S i k = 0 := abs_eq_zero.mp (by rw [a.2.1 _ _ ik,u,abs_zero])
    simp [u,v,pos,a.2.1 i j ij]
  rcases lt_or_eq_of_le (show B k j ≤ 0 from by omega) with v|v
  · norm_num [u,v,pos,max_eq_right v.le,max_eq_right (neg_nonpos.mpr u.le),a.2.1 i j ij]
  have z' : S k j = 0 := abs_eq_zero.mp (by rw [a.2.1 _ _ (Ne.symm jk),v,abs_zero])
  simp [v,z',pos,a.2.1 i j ij]
end QuiverMutation.Seven
