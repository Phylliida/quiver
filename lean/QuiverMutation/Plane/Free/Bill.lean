import QuiverMutation.Plane.Free.Checks

/-! Cost of classifying a projection. The caller pays for forming the
polynomials in its dense block. `verifyC` charges each exact sign, including
those used for absolute values. No sign decision is treated as free. -/
namespace QuiverMutation.Plane.Free
open Matrix Dyadic Bit Laurent Costed
variable {n w l a : ℕ} {p : Poly}

lemma plus_span (k : ℕ) : Span (1+2*k) (plus k) := by
  induction k with
  | zero => exact Span.one (by decide)
  | succ k ih =>
    rw [plus,show 1+2*(k+1) = 1+2*k+2 by omega]
    exact ih.mul (show Span 2 [1,1] from ⟨by decide,by decide⟩)

lemma vec_span {A : Fin n → Poly} (h : ∀ i, Span l (A i)) {x : Vec n} (hx : fits w x) :
    Span (l+w+n) (atVec A x) := by
  apply Span.sum;intro i
  constructor
  · rw [Exact.length_scale];exact (h i).len.trans (Nat.le_add_right _ _)
  · rw [Exact.lnorm_scale,add_comm l,pow_add]
    exact mul_le_mul (hx i) (h i).mag (Exact.lnorm_nonneg _) (by positivity)

lemma minus_span {q : Poly} (hp : Span l p) (hq : Span l q) : Span (l+1) (minus p q) :=
  hp.add (hq.sign _ (by norm_num))
lemma abs_span (s : Poly → SignType) (hp : Span l p) : Span l (absolute s p) := by
  unfold absolute;split
  · exact hp.sign _ (by norm_num)
  · exact hp

structure Small (d : Forms n) (l : ℕ) : Prop where
  A : ∀ i, Span l (d.A i)
  F : ∀ i, Span l (d.F i)
  q : Span l d.q

lemma small_actual (B : Mat n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    Small (actual (companionAt B σ) j) (n*n+normExp n (maxAbs B).size) := by
  have mag : ∀ t : SignType, |(if t = -1 then (-1:ℤ) else 1)| = 1 := by intro t;split <;> norm_num
  exact ⟨fun i => kernel_span B σ i j,fun i => (kernel_span B σ j i).sign _ (mag _),
    (kernel_span B σ j j).sign _ (mag _)⟩

abbrev Signer := Poly → Costed SignType
abbrev plain (s : Signer) := fun p => (s p).val

def askC (d : Forms n) (s : Signer) (v : Vec n) :=
  s (LP.add (atVec d.A v) (atVec d.F v))

def absC (s : Signer) (p : Poly) : Costed Poly := do
  let z ← s p
  pure (if z = -1 then LP.scale (-1) p else p)

@[simp] lemma absC_val (s : Signer) (p : Poly) : (absC s p).val = absolute (plain s) p := rfl
@[simp] lemma absC_cost (s : Signer) (p : Poly) : (absC s p).cost = (s p).cost := by simp [absC]

def verifyC (d : Forms n) (s : Signer) (v : Vec n) : Costed Verdict := do
  let x := atVec d.A v
  let y := atVec d.F v
  let u := LP.mul x y
  let X := LP.mul u (plus (4*n+4))
  let Y := LP.mul d.q [1,-2,1]
  let gap ← s (minus X Y)
  let mag ← absC s X
  let lo ← s (minus mag Y)
  let hi ← s (LP.add u (LP.mul d.q (plus (n-1))))
  let va ← absC s x
  let vf ← absC s y
  let low ← s (minus (LP.mul [0,1] va) vf)
  let high ← s (minus (LP.mul [0,1] vf) va)
  let sg ← s u
  pure ⟨decide (lo ≠ -1) && decide (hi ≠ -1),decide (gap ≠ -1),
    decide (sg = -1 ∧ low ≠ -1 ∧ high = 1)⟩

@[simp] lemma verifyC_val (d : Forms n) (s : Signer) (v : Vec n) :
    (verifyC d s v).val = d.verdict (plain s) v := rfl

/-- `w` bits in a column (or query vector), `l` bounds all input polynomials. -/
def extent (n l w : ℕ) := 2*(l+w+n) + (1+2*(4*n+4)) + 1

variable {d : Forms n} {v : Vec n} {s : Signer} {C : ℕ}
def ShortSigns (s : Signer) (u C : ℕ) := ∀ p, Span u p → (s p).cost ≤ C

lemma ask_cost (h : Small d l) (ch : ShortSigns s (extent n l w) C) (hv : fits w v) :
    (askC d s v).cost ≤ C :=
  ch _ (((vec_span h.A hv).add (vec_span h.F hv)).mono (by unfold extent;omega))

lemma verify_cost (h : Small d l) (ch : ShortSigns s (extent n l w) C) (hv : fits w v) :
    (verifyC d s v).cost ≤ 9*C := by
  let L := 2*(l+w+n) + (1+2*(4*n+4))
  have toll (p : Poly) {u : ℕ} (hp : Span u p) (le : u ≤ L+1) : (s p).cost ≤ C := ch _ (hp.mono le)
  have x := vec_span h.A hv
  have y := vec_span h.F hv
  have u := x.mul y
  have X := (u.mul (plus_span (4*n+4))).mono (v:=L) (by unfold L;omega)
  have Y := (h.q.mul (show Span 3 [1,-2,1] from ⟨by decide,by decide⟩)).mono (v:=L) (by unfold L;omega)
  have t : Span 2 [0,1] := ⟨by decide,by decide⟩
  have sl {j : ℕ} {p : Poly} (hp : Span j p) (le : j ≤ L) := hp.mono le
  have c1 := ch _ (minus_span X Y)
  have c2 := toll _ X (by omega)
  have c3 := ch _ (minus_span (abs_span (plain s) X) Y)
  have c4 := ch _ ((sl u (by unfold L;omega)).add (sl (h.q.mul (plus_span (n-1))) (by unfold L;omega)))
  have c5 := toll _ x (by unfold L;omega)
  have c6 := toll _ y (by unfold L;omega)
  have ax := abs_span (plain s) x
  have ay := abs_span (plain s) y
  have c7 := ch _ (minus_span (sl (t.mul ax) (by unfold L;omega)) (sl ay (by unfold L;omega)))
  have c8 := ch _ (minus_span (sl (t.mul ay) (by unfold L;omega)) (sl ax (by unfold L;omega)))
  have c9 := toll _ u (by unfold L;omega)
  simp only [verifyC,cost_bind,absC_cost,absC_val,cost_pure]
  omega

end QuiverMutation.Plane.Free
