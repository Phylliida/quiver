import QuiverMutation.Plane.Bit.ExactCost
/-! Check the word calibration behind `exactBlock`. The bound is for
actual rational numerator/denominator sizes, including partial bisections
that do not isolate a root. -/
namespace QuiverMutation.Plane.Bit
open Laurent Exact
variable {s a d k n S t : ℕ} {x y : ℚ}

lemma grid_start (h : S ≤ 2^a) : Grid 0 a (S:ℚ) := by
  refine ⟨S,?_,by simp⟩
  rw [near,abs_of_nonneg (by positivity)];exact_mod_cast h

def FieldSafe (w : ℕ) (p : Poly) (z : ℚ) :=
  rsize z ≤ 2*(w+1) ∧ rsize (LP.eval z p) ≤ 2*(w+1) ∧
    ∀ c ∈ LP.shift z (p.map (Int.cast : ℤ → ℚ)), rsize c ≤ 2*(w+1)

lemma field_safe {p : Poly} (hp : Span s p) (g : Grid d (a+k+2) x) (le : d ≤ k) :
    FieldSafe (exactW n s a k) p x := by
  let w := exactW n s a k
  have b : a+k+2 ≤ w := by unfold w exactW;omega
  obtain ⟨l,r⟩ := shift_size g (by omega) hp
  have bound : shiftW p.length s (a+k+2) ≤ w := by
    have e : p.length*(a+k+2+5) ≤ (s+1)*(a+k+8) := by exact Nat.mul_le_mul (hp.len.trans (Nat.le_succ _)) (by omega)
    unfold w exactW shiftW;omega
  have e : d*p.length ≤ w := by
    apply le_trans _ bound
    unfold shiftW;rw [mul_comm d];exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left _ _)
  exact ⟨(g.promote b).size (by omega),(r.promote bound).size e,fun c hc =>
    ((l.mem c hc).promote bound).size e⟩

lemma grids (pred : ℚ → Bool) (h : S ≤ 2^a) (d : ℕ) :
    let pair := bisect pred 0 S d
    Grid d (a+d) pair.1 ∧ Grid d (a+d) pair.2 := by
  simpa using bisect_grid pred d (Grid.zero 0 a) (grid_start h)

theorem endpoints_safe (pred : ℚ → Bool) (h : S ≤ 2^a) (k n : ℕ) {p : Poly} (hp : Span s p) :
    let pair := bisect pred 0 S k
    let w := exactW n s a k
    FieldSafe w p pair.1 ∧ FieldSafe w p pair.2 ∧ FieldSafe w p (pair.1-(pair.2-pair.1)) := by
  obtain ⟨l,r⟩ := grids pred h k
  have b := (l.promote (Nat.le_succ _)).add (r.add l.neg).neg
  rw [←sub_eq_add_neg,←sub_eq_add_neg] at b
  exact ⟨field_safe hp (l.promote (by omega)) le_rfl,field_safe hp (r.promote (by omega)) le_rfl,
    field_safe hp b le_rfl⟩

theorem midpoint_safe (pred : ℚ → Bool) (h : S ≤ 2^a) (hd : d < k) (n : ℕ) {p : Poly} (hp : Span s p) :
    let pair := bisect pred 0 S d
    FieldSafe (exactW n s a k) p ((pair.1+pair.2)/2) := by
  obtain ⟨l,r⟩ := grids pred h d
  exact field_safe hp ((l.mid r).promote (by omega)) hd

lemma qadd_len (p q : List ℚ) : (LP.add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [LP.add]
  | cons x p ih => cases q <;> simp [LP.add,ih,Nat.succ_max_succ]
lemma shift_len (z : ℚ) (p : List ℚ) : (LP.shift z p).length ≤ p.length + 1 := by
  induction p with
  | nil => simp [LP.shift]
  | cons x p ih =>
    have : (LP.shift z p).length ≤ p.length+1 := ih
    simp only [LP.shift,LP.mul,LP.scale,qadd_len,List.length_cons,List.length_map,List.length_nil];omega
end QuiverMutation.Plane.Bit
