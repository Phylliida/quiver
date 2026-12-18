import QuiverMutation.Plane.Free.RationalSeven
import QuiverMutation.Plane.Bit.Word
/-!
# How wide are the inputs to the cached scalar comparisons?

For the one point actually returned by `pointC`, all signed descent tests
represented in the trace have a common dyadic grid, including the final
probe and unsuccessful proposals. The monitor below is a proof instrument,
not a test or a fallback in `rationalC`. These are bounds on that interface,
not a bit-cost claim about the whole rational solver.
-/
namespace QuiverMutation.Plane.Free.Words
open Bit Exact Dyadic Laurent Costed Arithmetic
variable {n k b d w : ℕ} {x : ℚ} {B : Mat n} {o : Equiv.Perm (Fin n)} {j : Fin n} {m : Meter}

/-- Align a value to a finer grid by shifting its numerator. -/
lemma align (h : Grid k b x) (hd : k ≤ d) (hw : b+(d-k) ≤ w) : Grid d w x := by
  have t := h.mul (grid_one (le_refl (d-k)))
  rw [mul_one,Nat.add_sub_of_le hd] at t
  exact t.promote hw

/-- Bits after the binary point, then a bound on the numerator exponent.
Include both the search for the initial bracket and its signed refinement. -/
def bits (n s : ℕ) := gateDepth n s + precision n s
def argWidth (n s : ℕ) := lengthD n s + bits n s + 2
def places (n s : ℕ) := bits n s * Sample.support n
def word (n s : ℕ) := Bit.shiftW (Sample.support n) (Sample.size n s) (argWidth n s)

lemma digits (n s : ℕ) : places n s ≤ word n s := by
  unfold word Bit.shiftW places argWidth
  rw [Nat.mul_comm (bits n s)]
  exact (Nat.mul_le_mul_left _ (by omega : bits n s ≤ lengthD n s + bits n s + 2 + 5)).trans (Nat.le_add_left _ _)

lemma bits_le (n s : ℕ) (hn : 0 < n) : bits n s ≤ 120000*n^4*(s+1) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold bits gateDepth depth derivW precision Sample.steps Sample.expX Sample.size Sample.len
      extent probeW Ledger.width Ledger.logBank Ledger.logWeight Ledger.logUnit Ledger.logTime
      sharpK lengthD normExp SelC.bB
    ring_nf
    gcongr <;> norm_num

lemma word_le (n s : ℕ) (hn : 0 < n) : word n s ≤ 3000000*n^5*(s+1) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold word Bit.shiftW Sample.support argWidth bits gateDepth depth derivW precision
      Sample.steps Sample.expX Sample.size Sample.len extent probeW Ledger.width
      Ledger.logBank Ledger.logWeight Ledger.logUnit Ledger.logTime sharpK lengthD normExp SelC.bB
    ring_nf
    gcongr <;> norm_num

lemma arg_grid (B : Mat n) (o : Equiv.Perm (Fin n)) :
    let s := (maxAbs B).size
    Grid (bits n s) (argWidth n s) (Sample.pair B o).arg := by
  intro s
  let U := companionAt B o
  let L := lengthD n s
  have depth_le : kRho U ≤ gateDepth n s := by
    rw [steps_eq]
    exact depth_bound n (deriv_span B o).mag (deriv_len U) (row_tight B o)
  have e : Grid (kRho U) (L+kRho U) (rhoBracket U (kRho U)).1 ∧
      Grid (kRho U) (L+kRho U) (rhoBracket U (kRho U)).2 :=
    grids (rootTest (charL U) n 1) (row_tight B o) _
  have lo := (e.1.promote (Nat.le_succ _)).add (e.2.add e.1.neg).neg
  rw [←sub_eq_add_neg,←sub_eq_add_neg] at lo
  have hi := e.2.promote (show L+kRho U ≤ L+kRho U+1+1 by omega)
  have h := (bisect_grid (positive (charL U)) (precision n s) lo hi).1
  exact align h (by unfold bits;omega) (by unfold argWidth bits L; omega)

lemma cut_grid (B : Mat n) (o : Equiv.Perm (Fin n)) :
    let s := (maxAbs B).size
    Grid (places n s) (word n s) (Sample.pair B o).cut := by
  intro s
  let t := Sample.expX (lengthD n s) (Sample.size n s) (Sample.len n)
  let k := t * (n-1) + 1
  have e : Grid k 0 (Sample.pair B o).cut := by
    refine ⟨1,near.one _,?_⟩
    change 1/((2:ℚ)^t)^(n-1)/2 = (1:ℤ)/((2:ℚ)^(t*(n-1)+1))
    rw [pow_succ,pow_mul,div_div];simp
  have hk : k ≤ precision n s := by
    have u := Nat.mul_le_mul_left t (Nat.sub_le n 1)
    change t*(n-1)+1 ≤ lengthD n s+Sample.len n+3+t*n
    omega
  have le : k ≤ places n s := hk.trans ((Nat.le_add_left _ (gateDepth n s)).trans
    (Nat.le_mul_of_pos_right _ (by unfold Sample.support;omega)))
  exact align e le (by have := digits n s;omega)

lemma eval_grid {g : Poly} (h : Span (Sample.size n (maxAbs B).size) g)
    (l : g.length ≤ Sample.support n) (o : Equiv.Perm (Fin n)) :
    let s := (maxAbs B).size
    Grid (places n s) (word n s) (LP.eval (Sample.pair B o).arg g) := by
  intro s
  have le : bits n s ≤ argWidth n s := by unfold argWidth;omega
  have t := (shift_size (arg_grid B o) le h).2
  have ed := Nat.mul_le_mul_left (bits n s) l
  apply align t ed
  have u := Nat.mul_le_mul_left (Sample.support n - g.length) (show bits n s ≤ argWidth n s+5 by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at u
  rw [Nat.mul_comm (Sample.support n) (bits n s),Nat.mul_comm g.length (bits n s)] at u
  change Bit.shiftW g.length (Sample.size n s) (argWidth n s) + (places n s - bits n s*g.length) ≤ word n s
  unfold places word Bit.shiftW
  have big := Nat.mul_le_mul_right (argWidth n s+5) l
  omega

/-- The projected absolute values use the same three-way reading as the
other comparisons. Each monitored argument gets a 1 for a wrong sign OR
for failing the *same* numerator/denominator bound. -/
noncomputable def miss (U : Mat n) (p : Sample.Point) (s : ℕ) (g : Poly) : ℕ := by
  classical
  exact if p.sgn g = signU U g ∧ Grid (places n s) (word n s) (LP.eval p.arg g) then 0 else 1

theorem no_misses (z : Start (companionAt B o) j m) (p : Pack (companionAt B o)) :
    let s := (maxAbs B).size
    let fee := miss (companionAt B o) (pointC p s).val s
    (reduceC (Sample.monitor z fee) 0 (companionAt B o) (companion_isUnitri _)
      (Sample.monitor_ok z fee)).cost = 0 := by
  intro s fee
  apply Sample.trace_zero z fee
  intro g hg len
  obtain ⟨r,h⟩ := root_exists z.pass
  have e := Sample.exact_sign (Fin.pos j) h (row_tight B o) hg.mag (len.trans (Sample.support_le n))
  rw [←h.exact] at e
  unfold fee miss s
  rw [point_val]
  exact if_pos ⟨e,eval_grid hg len o⟩
/-- At the `finishTrial` boundary, the sampled reduction really returns
the same optional matrix. The precision counts the two searches on the
candidate companion giving the sample point, not the separate cofactor and
anchor queries. `places` is a common exponent, not a sum over the trace. -/
theorem sample_certificate (z : Start (companionAt B o) j m) (p : Pack (companionAt B o)) :
    let s := (maxAbs B).size
    let pt := (pointC p s).val
    let fee := miss (companionAt B o) pt s
    let out := Fast.sampled z pt (point_val p)
    kRho (companionAt B o) + precision n s ≤ 120000*n^4*(s+1) ∧
    places n s ≤ word n s ∧ word n s ≤ 3000000*n^5*(s+1) ∧
    Grid (places n s) (word n s) pt.cut ∧
    (reduceC (Sample.monitor z fee) 0 (companionAt B o) (companion_isUnitri _)
      (Sample.monitor_ok z fee)).cost = 0 ∧
    out.val = (reduceC z.device m.block (companionAt B o) (companion_isUnitri _) z.admitted).val ∧
    out.cost ≤ 20000*n^7*(s+1) := by
  intro s pt fee out
  have hl : kRho (companionAt B o) ≤ gateDepth n s := by
    rw [steps_eq]
    exact depth_bound n (deriv_span B o).mag (deriv_len _) (row_tight B o)
  refine ⟨(Nat.add_le_add_right hl _).trans (bits_le n s (Fin.pos j)), digits n s,
    word_le n s (Fin.pos j), ?_, no_misses z p, Fast.sampled_seven z _ (point_val p)⟩
  unfold pt s
  rw [point_val]
  exact cut_grid B o
end QuiverMutation.Plane.Free.Words
