import QuiverMutation.Plane.Free.ArithmeticGate
import QuiverMutation.Plane.Free.ScalarParts
/-! Projected values at a single rational point. In particular `absAt` is
NOT rational absolute value: it uses the same three-way test as the caller. -/
namespace QuiverMutation.Plane.Free.Fast
open Matrix Bit Exact Dyadic Laurent Costed Sample
variable {n : ℕ} {U : Mat n} {j : Fin n} {m : Meter} {d : Forms n} {p : Sample.Point}

abbrev Pair := ℚ × ℚ

def atQ (d : Forms n) (p : Sample.Point) (v : Vec n) : Pair :=
  (LP.eval p.arg (atVec d.A v),LP.eval p.arg (atVec d.F v))

def ht (a : Pair) := a.1+a.2
def read (p : Sample.Point) (a : Pair) : Costed SignType := ⟨p.read (ht a),1⟩

def absAt (p : Sample.Point) (a : ℚ) := if p.read a = -1 then -a else a
structure Env where
  pt : Sample.Point
  large : ℚ
  bound : ℚ
  top : ℚ

def env (d : Forms n) (p : Sample.Point) : Env :=
  let q := LP.eval p.arg d.q
  ⟨p,(1+p.arg)^(4*n+4),q*(p.arg-1)^2,q*(1+p.arg)^(n-1)⟩

def mark (E : Env) (a : Pair) : Costed Verdict :=
  let p := E.pt
  let u := a.1*a.2
  let X := u*E.large
  let va := absAt p a.1
  let vf := absAt p a.2
  ⟨⟨decide (p.read (absAt p X - E.bound) ≠ -1) && decide (p.read (u+E.top) ≠ -1),
    decide (p.read (X-E.bound) ≠ -1),
    decide (p.read u = -1 ∧ p.read (p.arg*va-vf) ≠ -1 ∧ p.read (p.arg*vf-va) = 1)⟩,9⟩

lemma lin (p : Sample.Point) (r : Fin n → Poly) (v : Vec n) :
    LP.eval p.arg (atVec r v) = ∑ i, LP.eval p.arg (r i) * v i := by
  apply Rat.cast_injective (α:=ℝ);simp only [eval_cast,eval_atVec,ev,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast]
@[simp] lemma at_add (d : Forms n) (p : Sample.Point) (v w : Vec n) :
    atQ d p (v+w) = atQ d p v + atQ d p w := by
  ext <;> simp [atQ,lin, mul_add,Finset.sum_add_distrib]
@[simp] lemma at_sub (d : Forms n) (p : Sample.Point) (v w : Vec n) :
    atQ d p (v-w) = atQ d p v - atQ d p w := by
  ext <;> simp [atQ,lin, mul_sub,Finset.sum_sub_distrib]
@[simp] lemma at_mul (d : Forms n) (p : Sample.Point) (v : Vec n) (k : ℤ) :
    atQ d p (k • v) = k • atQ d p v := by
  ext <;> simp [atQ,lin, zsmul_eq_mul, Finset.mul_sum,mul_left_comm]

lemma plusQ (a : ℚ) (t : ℕ) : LP.eval a (plus t) = (1+a)^t := by
  apply Rat.cast_injective (α:=ℝ);simp [eval_cast,eval_plus]
lemma sumQ (a : ℚ) (u v : Poly) : LP.eval a (LP.add u v) = LP.eval a u + LP.eval a v := by
  apply Rat.cast_injective (α:=ℝ);simp [eval_cast,lp_eval_add]
lemma minusQ (a : ℚ) (u v : Poly) : LP.eval a (minus u v) = LP.eval a u - LP.eval a v := by
  apply Rat.cast_injective (α:=ℝ);simp [eval_cast,eval_minus]
lemma prodQ (a : ℚ) (u v : Poly) : LP.eval a (LP.mul u v) = LP.eval a u * LP.eval a v := by
  apply Rat.cast_injective (α:=ℝ);simp [eval_cast,lp_eval_mul]
lemma absQ (p : Sample.Point) (u : Poly) : LP.eval p.arg (absolute p.sgn u) = absAt p (LP.eval p.arg u) := by
  unfold absolute absAt Sample.Point.sgn;split
  · apply Rat.cast_injective (α:=ℝ);simp [eval_cast,lp_eval_scale]
  · rfl
lemma mark_val (d : Forms n) (p : Sample.Point) (v : Vec n) :
    (mark (env d p) (atQ d p v)).val = d.verdict p.sgn v := by
  have b : LP.eval p.arg ([1,-2,1] : Poly) = (p.arg-1)^2 := by simp [LP.eval];ring
  have a : LP.eval p.arg ([0,1] : Poly) = p.arg := by simp [LP.eval]
  simp only [mark,env,atQ,Forms.verdict,classify,Sample.Point.sgn,minusQ,prodQ,sumQ,plusQ,b,a,absQ];rfl

lemma read_ok (z : Start U j m) (v : Vec n) (h : ((audit z p).q v).cost = 0) :
    (read p (atQ z.d p v)).val = ((audit z p).q v).val := by
  change (if p.sgn _ = _ then 0 else 1) = 0 at h
  split at h
  · rename_i eq;rw [Sample.Point.sgn,sumQ] at eq;exact eq
  · contradiction

lemma mark_ok (z : Start U j m) (v : Vec n) (h : ((audit z p).mark v).cost = 0) :
    (mark (env z.d p) (atQ z.d p v)).val = ((audit z p).mark v).val := by
  rw [mark_val]
  have one (g : Poly) (b : (discrepancy U p g).cost = 0) : p.sgn g = signU U g := by
    simp [discrepancy] at b;exact b
  change (verifyC z.d (discrepancy U p) v).cost = 0 at h
  change z.d.verdict p.sgn v = z.d.verdict (signU U) v
  have dis : plain (discrepancy U p) = signU U := rfl
  simp only [verifyC,cost_bind,absC_val,absC_cost,cost_pure,Nat.add_eq_zero_iff,dis] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩ := h
  have ab (g : Poly) (e : p.sgn g = signU U g) : absolute p.sgn g = absolute (signU U) g := by rw [absolute,e];rfl
  simp only [Forms.verdict,classify,ab _ (one _ h2),ab _ (one _ h5),ab _ (one _ h6),one _ h1,
    one _ h3,one _ h4,one _ h7,one _ h8,one _ h9]
end QuiverMutation.Plane.Free.Fast
