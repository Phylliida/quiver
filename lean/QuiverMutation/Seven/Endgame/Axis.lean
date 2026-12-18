import QuiverMutation.Seven.Subdivision.Final

/-! # A corank-one projection bound, without any rational linear algebra

Take doubled coordinate axes in the old vertices. The new vertex has
squared norm two; projecting it to the old axes has strictly smaller
norm because the old vertices already use the one null direction. -/
namespace QuiverMutation.Seven.Endgame
open scoped Matrix
variable {n m : ℕ} {B S : Mat n} {k : Fin n}

def sq (z : Vec m) := ∑ i, z i * z i

theorem budget (t : Thin B S) (no : ¬RadAt S k) (D : Fin m → Vec n)
    (away : ∀ i, D i k = 0) (orth : ∀ i j, bil S (D i) (D j) = if i=j then 4 else 0) :
    sq (fun i => bil S (simple k) (D i)) < 8 := by
  let z := fun i => bil S (simple k) (D i)
  let a := fun i => (-z i) • D i
  let w := ∑ i, a i
  have wo : w k = 0 := by simp [w,a,Finset.sum_apply,away]
  have left (i) : bil S w (D i) = -z i * 4 := by
    rw [bil_symm_of t.sym];unfold w;rw [star_sum]
    simp only [a,bil_smul_right',orth,mul_ite]; simp
  have cross : bil S (simple k) w = -sq z := by
    unfold w;rw [star_sum];simp only [a,bil_smul_right',neg_mul,Finset.sum_neg_distrib];rfl
  have ww : bil S w w = 4*sq z := by
    have b := star_sum S a w Finset.univ
    change bil S w w = _ at b
    rw [b,sq,Finset.mul_sum];apply Finset.sum_congr rfl
    intro i _;rw [show a i = _ from (rfl : a i = -z i • D i),bil_smul_right',left];ring
  let v := (4:ℤ) • simple k + w
  have nz : v k ≠ 0 := by simp [v,simple,wo]
  have pos : 0 < bil S v v := by
    obtain ⟨_,r⟩ := t.regular
    exact lt_of_le_of_ne (t.psd _) (fun e => no (r.transfer t.sym t.psd e.symm nz))
  unfold v at pos
  rw [bil_add_left',bil_add_right',bil_add_right',ww,bil_smul_left',bil_smul_right',
      bil_smul_left',bil_smul_right',bil_simple_simple',t.adm.1,bil_symm_of t.sym w,cross] at pos
  change sq z < 8;linarith

/-- A contact vector in doubled coordinates. -/
inductive Small (z : Vec m) : Prop where
  | zero : (∀ i, z i = 0) → Small z
  | axis (i : Fin m) : (z i = 2 ∨ z i = -2) → (∀ j, j ≠ i → z j = 0) → Small z
  | half : m ≤ 7 → (∀ i, z i = 1 ∨ z i = -1) → Small z

lemma small_of_budget {z : Vec m} (b : sq z < 8) (p : ∀ i j, z i % 2 = z j % 2) : Small z := by
  have u (i) : -2 ≤ z i ∧ z i ≤ 2 := by
    have h : z i * z i ≤ sq z := Finset.single_le_sum (f:=fun j => z j * z j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    constructor
    · by_contra! l;nlinarith
    · by_contra! l;nlinarith
  by_cases odd : ∃ i, z i % 2 = 1
  · obtain ⟨i,hi⟩ := odd
    have each (j) : z j = 1 ∨ z j = -1 := by have := p j i;have := u j;omega
    have eq : sq z = m := by
      have v (j) : z j*z j = 1 := by rcases each j with t|t <;> rw [t] <;> norm_num
      simp [sq,v]
    exact .half (by omega) each
  push Not at odd
  have even (i) (ne : z i ≠ 0) : z i = 2 ∨ z i = -2 := by have := odd i;have := u i;omega
  by_cases any : ∃ i, z i ≠ 0
  · obtain ⟨i,hi⟩ := any
    refine .axis i (even i hi) ?_
    intro j ne;by_contra y
    have h : ∑ a ∈ ({j,i} : Finset _), z a*z a ≤ sq z :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => mul_self_nonneg _)
    rw [Finset.sum_pair ne] at h
    rcases even i hi with t|t <;> rcases even j y with v|v <;> rw [t,v] at h <;> omega
  exact .zero (by push Not at any;exact any)
end QuiverMutation.Seven.Endgame
