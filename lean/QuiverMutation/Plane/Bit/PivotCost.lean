import QuiverMutation.Plane.Bit.Elimination
/-! Rational storage bounds from the original minors. Charge a pivot
using the *actual* largest operand size before that pivot. -/
namespace QuiverMutation.Plane.Bit
open Laurent Costed Matrix
variable {n s : ℕ} {A : Mat n} {P : Finset (Fin n)} {T : RatMat n}

def detW (n s : ℕ) := n*n+s*n
def ratW (n s : ℕ) := n+s+detW n s

lemma det_near (h : ∀ i j, near s (A i j)) : near (detW n s) A.det := by
  have hl := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (2:ℤ)^s) h
  rw [AbsoluteValue.abs_apply,Fintype.card_fin,nsmul_eq_mul] at hl
  apply hl.trans;rw [detW,pow_add,pow_mul,pow_mul 2 s]
  have he : (n:ℤ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have h1 : (n.factorial:ℤ) ≤ (2^n:ℤ)^n := by
    have l : (n.factorial:ℤ) ≤ (n:ℤ)^n := by exact_mod_cast Nat.factorial_le_pow n
    exact l.trans (pow_le_pow_left₀ (by positivity) he _)
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma adj_near (h : ∀ i j, near s (A i j)) (i j) : near (detW n s) (A.adjugate i j) := by
  rw [adjugate_apply];apply det_near;intro a b;rw [updateRow_apply];split
  · simp only [Pi.single_apply];split
    · exact near.one _
    · simp [near]
  · exact h _ _

lemma pad_near (h : ∀ i j, near s (A i j)) (P : Finset (Fin n)) (i j) : near s (pad A P i j) := by
  unfold pad;split_ifs
  · exact near.one _
  · simp [near]
  · exact h _ _

lemma near_sum {x : Fin n → ℤ} (hx : ∀ i, near s (x i)) : near (n+s) (∑ i, x i) := by
  have e : (n:ℤ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul Finset.univ _ ((2:ℤ)^s) (fun i _ => hx i)).trans
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add];gcongr

def rsize (q : ℚ) := q.num.natAbs.size + q.den.size
lemma nsize {x : ℤ} (h : near s x) : x.natAbs.size ≤ s+1 := by
  apply SelC.size_le_of_le_two_pow;apply Int.ofNat_le.mp;rw [Int.natCast_natAbs,Int.natCast_pow];exact h
lemma rsize_bound {a b : ℤ} (ha : near s a) (hb : near s b) (nz : b ≠ 0) :
    rsize ((a:ℚ)/(b:ℚ)) ≤ (s+1)+(s+1) := by
  by_cases az : a = 0
  · subst a; simp [rsize];omega
  rw [←Rat.divInt_eq_div]
  have num := Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a nz) az
  have den := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) nz
  rw [Int.natAbs_natCast] at den
  exact Nat.add_le_add ((Nat.size_le_size num).trans (nsize ha)) ((Nat.size_le_size den).trans (nsize hb))

lemma Residual.entry (h : ∀ i j, near s (A i j)) (r : Residual A T P) (i j) :
    rsize (T i j) ≤ 2*(ratW n s+1) := by
  rw [two_mul]
  by_cases e : j ∈ P
  · rw [r.fraction i e]
    apply rsize_bound _ _ r.nonsingular
    · rw [Matrix.mul_apply,ratW,Nat.add_assoc]
      exact near_sum fun k => (h i k).mul (adj_near (pad_near h P) _ _)
    · exact (det_near (pad_near h P)).mono (by unfold ratW;omega)
  · rw [r.zero _ _ (Or.inr e)];simp [rsize];omega

/-- After reduction at each field operation, one Schur entry uses four
stored fractions. Unreduced products and cross products have at most
`4*(e+2)` bits per integer. Cubic time includes schoolbook gcd reduction;
`(n+2)^4` covers all entries, signs, index scans and list traversal. -/
def pivotBill (n e : ℕ) := 256*(n+2)^4*(4*(e+2)+n)^3
def rmax (T : RatMat n) := Finset.univ.sup fun ij : Fin n × Fin n => rsize (T ij.1 ij.2)

@[noinline] def asRatTable (l : Array (Array ℚ)) : RatMat n :=
  fun i j => (l.getD i.val #[]).getD j.val 0

def ratBuf (A : RatMat n) := Array.ofFn (fun i => Array.ofFn (fun j => A i j))
@[simp] lemma rat_cache (A : RatMat n) : (asRatTable (ratBuf A) : RatMat n) = A := by
  ext i j;simp [asRatTable,ratBuf]

def classC : ℕ → RatMat n → Finset (Fin n) → Costed (Mode n)
  | 0, _, _ => pure (.regular none)
  | f+1, T, P => do
    tick (pivotBill n (rmax T))
    if ∃ i ∈ P, T i i < 0 then pure .wild else
    match (List.finRange n).find? (fun i => decide (i ∈ P ∧ 0 < T i i)) with
    | some p => classC f (asRatTable (ratBuf (schur T p))) (P.erase p)
    | none =>
      if ∃ i ∈ P, ∃ j ∈ P, T i j ≠ 0 then pure .wild else
      if P.card ≤ 1 then pure (.regular ((List.finRange n).find? (fun i => decide (i ∈ P)))) else pure .excess

@[simp] theorem class_val (f : ℕ) (T : RatMat n) (P : Finset (Fin n)) : (classC f T P).val = classify f T P := by
  induction f generalizing P T with
  | zero => rfl
  | succ f ih =>
    rw [classC,classify,val_bind];split
    · rfl
    cases (List.finRange n).find? (fun i => decide (i ∈ P ∧ 0 < T i i)) with
    | none => split_ifs <;> rfl
    | some p => simp only [rat_cache,ih]

theorem class_cost (h : ∀ i j, near s (A i j)) (f : ℕ) (r : Residual A T P) :
    (classC f T P).cost ≤ f * pivotBill n (2*(ratW n s+1)) := by
  induction f generalizing T P with
  | zero => simp [classC]
  | succ f ih =>
    have le : rmax T ≤ 2*(ratW n s+1) := Finset.sup_le fun i _ => r.entry h _ _
    have c : pivotBill n (rmax T) ≤ pivotBill n (2*(ratW n s+1)) := by unfold pivotBill;gcongr
    rw [classC,cost_bind,cost_tick,Nat.succ_mul, Nat.add_comm (f*_)]
    refine Nat.add_le_add c ?_
    split
    · exact Nat.zero_le _
    split
    · rename_i p e
      have hp := List.find?_some e
      simp only [decide_eq_true_eq] at hp
      rw [rat_cache];exact ih (r.pivot hp.1 hp.2)
    split_ifs <;> exact Nat.zero_le _
end QuiverMutation.Plane.Bit
