import QuiverMutation.Plane.Free.ScalarValue
import QuiverMutation.Plane.Free.Polynomial
/-! ## n⁷(s+1) cached-scalar bound for the indefinite descent

The meter charges one for a projected height comparison, nine for a
projection check, n+1 per attempted crossing and per outer step, plus
a cubic setup/reconstruction allowance. Thus every reference scan and
all adaptive division probes are counted. This is the arithmetic model
of the descent, **not** the bit cost of constructing algebraic numbers.
The `same` theorem gives equality even of the returned Gram matrix. -/
namespace QuiverMutation.Plane.Free.Scalar
open Matrix Bit Costed
variable {n : ℕ} {B U : Mat n} {o : Equiv.Perm (Fin n)} {j : Fin n} {m : Meter}

def allowed (n s : ℕ) := 20000*n^7*(s+1)

lemma rate_le (n s : ℕ) (hn : 0 < n) :
    n^3 + rateBill n (sharpK n s) ≤ allowed n s := by
  cases n with
  | zero => omega
  | succ n =>
    unfold rateBill sharpK lengthD spanPoly sweep crossing allowed
    ring_nf
    gcongr <;> norm_num

lemma admit (z : Start U j m) : ∃ φ δ, Model (flat z.device) φ δ := by
  obtain ⟨φ,δ,h⟩ := z.admitted
  exact ⟨φ,δ,model h⟩

def reduce (z : Start U j m) (ht : IsUnitri U) : Costed (Option (Mat n)) := do
  tick (n^3)
  Free.reduceC (flat z.device) (n+1) U ht (admit z)

/-- Same output even for an unsuccessful trial; no transport assumption. -/
theorem descent_seven (z : Start (companionAt B o) j m) (ht : IsUnitri (companionAt B o)) :
    (reduce z ht).val = (Free.reduceC z.device m.block _ ht z.admitted).val ∧
    (reduce z ht).cost ≤ 20000*n^7*((maxAbs B).size+1) := by
  refine ⟨same z.device _ _ ht z.admitted (admit z),?_⟩
  obtain ⟨r,hr⟩ := root_exists z.pass
  rw [reduce,cost_bind,cost_tick]
  apply le_trans _ (rate_le n (maxAbs B).size (Fin.pos j))
  apply Nat.add_le_add_left
  apply rate_cost (unit _) (model (z.model hr))
  intro ok
  rw [init_val] at ok
  exact sharp_start z hr ok
end QuiverMutation.Plane.Free.Scalar
