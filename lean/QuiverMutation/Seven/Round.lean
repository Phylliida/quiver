import QuiverMutation.Seven.Periodic
import QuiverMutation.NegPattern
import QuiverMutation.FiniteType.Basic

/-! # Realization of a contact sweep by a source round -/
namespace QuiverMutation.Seven
open Matrix
variable {m n : ℕ} {B : Mat n} {A : Mat m} {f : Fin m → Fin n} {v : Fin n}

lemma flip_prefix (sk : IsSkew A) (up : UpperLabelled A) (r : ℕ) (hr : r ≤ m) :
    mutateSeq (srcPrefix m r) A = fun i j => flipSign r i * flipSign r j * A i j := by
  induction r with
  | zero => funext i j; simp [srcPrefix,flipSign,mutateSeq]
  | succ r ih =>
    rw [srcPrefix_succ hr,mutateSeq_append,ih (by omega)]
    exact flip_B_succ sk up hr

lemma round_sub (sk : IsSkew A) (up : UpperLabelled A) (hf : Function.Injective f)
    (eq : B.submatrix f f = A) :
    (mutateSeq ((srcRound m).map f) B).submatrix f f = A := by
  rw [FiniteType.submatrix_mutateSeq hf,eq,srcRound,flip_prefix sk up m le_rfl]
  funext i j; simp [flipSign,i.isLt,j.isLt]

def touch (A : Mat m) (x : Vec m) (k i : Fin m) : ℤ :=
  if i = k then -(2 * x k) else |A k i| * pos (x k)

def row (B : Mat n) (v : Fin n) (f : Fin m → Fin n) (r : ℕ) : Vec m :=
  fun i => mutateSeq ((srcPrefix m r).map f) B v (f i)

def contact (B : Mat n) (v : Fin n) (f : Fin m → Fin n) : Vec m := fun k => row B v f k.val k

lemma row_step (sk : IsSkew A) (up : UpperLabelled A) (hf : Function.Injective f)
    (eq : B.submatrix f f = A) (out : ∀ i, v ≠ f i) (k i : Fin m) :
    row B v f (k.val+1) i - row B v f k.val i = touch A (contact B v f) k i := by
  let M := mutateSeq ((srcPrefix m k.val).map f) B
  have h : M.submatrix f f = fun a b => flipSign k.val a * flipSign k.val b * A a b := by
    unfold M; rw [FiniteType.submatrix_mutateSeq hf,eq,flip_prefix sk up _ k.isLt.le]
  have e : M (f k) (f i) = flipSign k.val k * flipSign k.val i * A k i :=
    congrFun (congrFun h k) i
  have nn : 0 ≤ M (f k) (f i) := by rw [e]; exact flip_row_nonneg sk up k.isLt i
  have hki : M (f k) (f i) = |A k i| := by
    calc
      _ = |M (f k) (f i)| := (abs_of_nonneg nn).symm
      _ = _ := by rw [e,abs_mul,abs_mul]; unfold flipSign;split_ifs <;> simp
  unfold row
  rw [srcPrefix_succ k.isLt,List.map_append,mutateSeq_append]
  change mutate (f k) M v (f i) - M v (f i) = if i = k then -(2 * M v (f k)) else |A k i| * pos (M v (f k))
  by_cases e : i = k
  · subst i;rw [mutate_apply_k_right,if_pos rfl];ring
  rw [if_neg e,mutate,if_neg (not_or_intro (out _) (hf.ne e))]
  rw [show pos (M (f k) (f i)) = M (f k) (f i) from max_eq_left nn,
    show pos (-M (f k) (f i)) = 0 from max_eq_right (neg_nonpos.mpr nn), hki]
  ring

lemma pref_sum (r : ℕ) (hr : r ≤ m) (g : ℕ → ℤ) :
    (∑ k : Fin m, if k.val < r then g (k.val+1) - g k.val else 0) = g r - g 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < r then g (k+1) - g k else 0),
    ←Finset.sum_subset (Finset.range_mono hr) (by intro k _ hk; exact if_neg (by simpa using hk)),
    Finset.sum_ite_of_true (fun k hk => Finset.mem_range.mp hk),Finset.sum_range_sub]

lemma touch_eq (A : Mat m) (x : Vec m) (k i : Fin m) :
    touch A x k i = (if k = i then 2 * pos (-x k) else 0) - cartan A k i * pos (x k) := by
  unfold touch cartan
  by_cases e : k = i
  · subst k; simp [pos];omega
  rw [if_neg e,if_neg e,if_neg (Ne.symm e)];ring

lemma before_eq (up : UpperLabelled A) (x : Vec m) (k i : Fin m) :
    (if k.val < i.val then touch A x k i else 0) =
      (if k = i then pos (x k) else 0) - companion A k i * pos (x k) := by
  unfold companion touch
  by_cases e : k = i
  · subst k;simp
  rcases lt_or_gt_of_ne e with l|l
  · rw [if_pos (Fin.lt_def.mp l),if_neg (Ne.symm e),if_neg e,if_neg e,if_pos l,abs_of_nonneg (up k i l)];ring
  · simp [e,not_lt.mpr l.le,not_lt.mpr (Fin.lt_def.mp l).le]

/-- The entire row update including negative firings. -/
theorem source_sweep (sk : IsSkew A) (up : UpperLabelled A) (hf : Function.Injective f)
    (eq : B.submatrix f f = A) (out : ∀ i, v ≠ f i) :
    Sweep (companion A) (fun i => B v (f i)) (fun i => mutateSeq ((srcRound m).map f) B v (f i)) := by
  let x := contact B v f
  let p : Vec m := fun i => pos (x i)
  let q : Vec m := fun i => pos (-x i)
  have sums (r) (hr : r ≤ m) (i : Fin m) :
      (∑ k : Fin m, if k.val < r then touch A x k i else 0) = row B v f r i - B v (f i) := by
    have g := pref_sum r hr (fun j => row B v f j i)
    simp_rw [row_step sk up hf eq out] at g
    exact g
  have a : (fun i => B v (f i)) = (companion A)ᵀ *ᵥ p - q := by
    funext i
    have e := sums i.val i.isLt.le i
    simp_rw [before_eq up,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
    change p i - ((companion A)ᵀ *ᵥ p) i = x i - B v (f i) at e
    have ee : p i - q i = x i := by dsimp [p,q,pos];omega
    simp only [Pi.sub_apply];omega
  refine ⟨p,q,fun i => le_max_right _ _,a,?_⟩
  have b : (fun i => mutateSeq ((srcRound m).map f) B v (f i)) - (fun i => B v (f i)) =
      (q+q) - (cartan A)ᵀ *ᵥ p := by
    funext i
    have e := sums m le_rfl i
    rw [Finset.sum_ite_of_true (fun k _ => k.isLt)] at e
    simp_rw [touch_eq,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,two_mul] at e
    exact e.symm
  rw [a,cartan_eq_companion_add sk up,transpose_add,transpose_transpose,add_mulVec] at b
  exact sub_left_inj.mp (b.trans (by abel : _ = (q - companion A *ᵥ p) - ((companion A)ᵀ *ᵥ p - q)))
end QuiverMutation.Seven
