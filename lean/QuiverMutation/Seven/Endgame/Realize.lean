import QuiverMutation.Seven.Endgame.Axis

/-! # Transfer of a D realization to a singular Gram space

No basis or independence is assumed. Linear combinations with zero
Euclidean coordinate vector lie in the radical, which suffices to read
the pairing with an additional vertex. -/
namespace QuiverMutation.Seven.Endgame
open scoped Matrix
variable {n m d : ℕ} {B S : Mat n} {k : Fin n}

def dot (v w : Vec d) : ℤ := ∑ i, v i * w i
lemma dot_sym (v w : Vec d) : dot v w = dot w v := Finset.sum_congr rfl fun _ _ => mul_comm _ _
lemma dot_base (v : Vec d) (i) : dot (simple i) v = v i := by simp [dot,simple,Pi.single_apply,ite_mul]
lemma dot_add (v w x : Vec d) : dot (v+w) x = dot v x + dot w x := by simp [dot,add_mul,Finset.sum_add_distrib]
lemma dot_neg (v x : Vec d) : dot (-v) x = - dot v x := by simp [dot,Finset.sum_neg_distrib]
lemma dot_mul (q : ℤ) (v x : Vec d) : dot (q • v) x = q * dot v x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

variable {Y : Fin m → Vec n} {R : Fin m → Vec d}
inductive Pairing (Y : Fin m → Vec n) (R : Fin m → Vec d) : Vec n → Vec d → Prop where
  | row (i) : Pairing Y R (Y i) (R i)
  | neg {u v} : Pairing Y R u v → Pairing Y R (-u) (-v)
  | add {u v a b} : Pairing Y R u v → Pairing Y R a b → Pairing Y R (u+a) (v+b)

lemma Pairing.extend {x z} (p : Pairing Y R x z) (a : Vec n) (b : Vec d)
    (rows : ∀ i, bil S (Y i) a = dot (R i) b) : bil S x a = dot z b := by
  induction p with
  | row i => exact rows _
  | neg _ ih => rw [bil_neg_left',dot_neg,ih]
  | add _ _ h g => rw [bil_add_left',dot_add,h,g]

lemma Pairing.pair {x z a b} (p : Pairing Y R x z) (q : Pairing Y R a b)
    (sy : ∀ i j, S i j = S j i) (rows : ∀ i j, bil S (Y i) (Y j) = dot (R i) (R j)) :
    bil S x a = dot z b := by
  apply p.extend;intro i;rw [bil_symm_of sy,dot_sym];exact q.extend _ _ (fun j => rows j i)

lemma Pairing.off {x z} (p : Pairing Y R x z) (un : ∀ i, Y i k = 0) : x k = 0 := by
  induction p with
  | row i => exact un i
  | neg _ ih => simp [ih]
  | add _ _ h g => simp [h,g]

/-- Euclidean directions obtainable by integral addition and subtraction. -/
def Gets (R : Fin m → Vec d) (v : Vec d) := ∀ {n} (Y : Fin m → Vec n), ∃ u, Pairing Y R u v
lemma Gets.row (R : Fin m → Vec d) (i) : Gets R (R i) := fun _ => ⟨_,.row _⟩
lemma Gets.neg {v} (p : Gets R v) : Gets R (-v) := by
  intro n Y;obtain ⟨_,h⟩ := p Y;exact ⟨_,h.neg⟩
lemma Gets.add {v w} (p : Gets R v) (q : Gets R w) : Gets R (v+w) := by
  intro n Y;obtain ⟨_,h⟩ := p Y;obtain ⟨_,g⟩ := q Y;exact ⟨_,h.add g⟩
lemma Gets.sub {v w} (p : Gets R v) (q : Gets R w) : Gets R (v-w) := by
  rw [sub_eq_add_neg];exact p.add q.neg

structure Full (R : Fin m → Vec d) : Prop where
  diff : ∀ i j : Fin d, Gets R (simple i - simple j)
  sum : ∃ i j : Fin d, Gets R (simple i + simple j)

lemma Full.twice (f : Full R) (i : Fin d) : Gets R ((2:ℤ) • simple i) := by
  obtain ⟨a,b,w⟩ := f.sum
  rw [show (2:ℤ) • simple i = (simple a + simple b + (simple i - simple a)) + (simple i - simple b) by rw [two_smul];abel]
  exact Gets.add (Gets.add w (f.diff i a)) (f.diff i b)

lemma dot_twice (i : Fin d) (z : Vec d) : dot ((2:ℤ) • simple i) z = 2*z i := by
  rw [dot_mul,dot_base]

lemma lift_value (t : Thin B S) (rows : ∀ i j, bil S (Y i) (Y j) = dot (R i) (R j))
    {D : Fin d → Vec n} (axes : ∀ i, Pairing Y R (D i) ((2:ℤ) • simple i))
    {x v} (p : Pairing Y R x v) (k : Fin n) :
    2 * bil S (simple k) x = dot v (fun i => bil S (simple k) (D i)) := by
  let w := ∑ i, v i • D i
  have eq {a b} (h : Pairing Y R a b) : bil S a w = 2 * dot v b := by
    unfold w;rw [star_sum,dot,Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
    rw [bil_smul_right',bil_symm_of t.sym,(axes i).pair h t.sym rows,dot_twice];ring
  have ww : bil S w w = 4 * dot v v := by
    have z := star_sum S (fun i => v i • D i) w Finset.univ
    change bil S w w = _ at z
    rw [z,dot,Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
    rw [bil_smul_right',bil_symm_of t.sym,eq (axes i),dot_sym,dot_twice];ring
  have null : bil S (x+x+ -w) (x+x+ -w) = 0 := by
    simp only [bil_add_left',bil_add_right',bil_neg_left',bil_neg_right',bil_symm_of t.sym w x,p.pair p t.sym rows,eq p,ww];ring
  have z := isotropic_bil_zero t.sym t.psd null (simple k)
  rw [bil_symm_of t.sym,bil_add_right',bil_add_right',bil_neg_right'] at z
  have d : bil S (simple k) w = dot v (fun i => bil S (simple k) (D i)) := by
    unfold w;rw [star_sum];simp only [bil_smul_right',dot]
  rw [←d];linarith

theorem projection (t : Thin B S) (no : ¬RadAt S k)
    (un : ∀ i, Y i k = 0) (rows : ∀ i j, bil S (Y i) (Y j) = dot (R i) (R j))
    (f : Full R) : ∃ z, Small z ∧ ∀ i, 2 * bil S (simple k) (Y i) = dot (R i) z := by
  choose D a using fun i => f.twice i Y
  have o (i j) : bil S (D i) (D j) = if i=j then 4 else 0 := by
    rw [(a i).pair (a j) t.sym rows,dot_twice];simp [simple,Pi.single_apply]
  have b := budget t no D (fun i => (a i).off un) o
  refine ⟨_,small_of_budget b ?_,fun i => lift_value t rows a (.row i) k⟩
  intro i j
  obtain ⟨x,p⟩ := f.diff i j Y
  have w := lift_value t rows a p k
  rw [sub_eq_add_neg,dot_add,dot_neg,dot_base,dot_base] at w
  omega
end QuiverMutation.Seven.Endgame
