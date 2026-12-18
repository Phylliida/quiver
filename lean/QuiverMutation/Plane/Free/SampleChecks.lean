import QuiverMutation.Plane.Free.OnePoint
/-! Concrete query support: a coefficient bit exponent and a separate length.
Only the first depends on input bits. The second does not grow with the run. -/
namespace QuiverMutation.Plane.Free.Sample
open Bit Exact Dyadic Laurent Costed
variable {n s u w : ℕ} {d : Forms n} {sg : Signer} {v : Vec n}

def size (n s : ℕ) := extent n (n*n+normExp n s) (probeW (6*Ledger.width n (sharpK n s)+4))
def len (n : ℕ) := 2*(n*n)+(1+2*(4*n+4))+4

/-- Tighter support for word estimates. Keep `len` for the sampler to avoid
changing any bisection depth. Addition takes a maximum, not a sum. -/
def support (n : ℕ) := 2*n+(1+2*(4*n+4))+4
lemma support_le (n : ℕ) : support n ≤ len n := by
  have := Nat.le_mul_self n
  unfold support len; omega

structure Thin (d : Forms n) : Prop where
  A : ∀ i, (d.A i).length ≤ n
  F : ∀ i, (d.F i).length ≤ n
  q : d.q.length ≤ n

lemma thin (U : Mat n) (a : Fin n) : Thin (actual U a) := by
  have h (i j : Fin n) : (kernelPoly U i j).length ≤ n := by
    unfold kernelPoly sumF
    generalize List.finRange n = L
    induction L with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons,length_add,length_scale];apply max_le _ ih
      unfold lpPoly adjL
      exact (SelC.adjEntry_length _ _ _).trans (SelC.length_adjC _).le
  simp only [actual,forms]
  exact ⟨fun i => h _ _,fun i => by rw [length_scale];exact h _ _,by rw [length_scale];exact h _ _⟩
lemma at_length {p : Fin n → Poly} (l : ∀ i, (p i).length ≤ n) (v : Vec n) :
    (atVec p v).length ≤ n := by
  unfold atVec sumF
  induction List.finRange n with
  | nil => exact Nat.zero_le n
  | cons i t ih =>
    rw [List.foldr_cons,length_add,length_scale]
    exact max_le (l i) ih
lemma abs_length (t : Poly → SignType) (p : Poly) : (absolute t p).length = p.length := by
  unfold absolute;split;exact length_scale _ _;rfl
lemma minus_length (p q : Poly) : (minus p q).length = max p.length q.length := by
  rw [minus,length_add,length_scale]

lemma bills (h : Thin d) (little : Small d u) (hv : fits w v)
    (rate : ∀ p, Span (extent n u w) p → p.length ≤ support n → (sg p).cost = 0) :
    (askC d sg v).cost = 0 ∧ (verifyC d sg v).cost = 0 := by
  have p1 := at_length h.A v
  have p2 := at_length h.F v
  have p3 := h.q
  have pn := Nat.le_mul_self n
  refine ⟨rate _ (((vec_span little.A hv).add (vec_span little.F hv)).mono (by unfold extent;omega))
    (by rw [length_add];unfold support;omega),?_⟩
  let L := 2*(u+w+n) + (1+2*(4*n+4))
  have toll (p : Poly) {j : ℕ} (hp : Span j p) (le : j ≤ L+1) (l : p.length ≤ support n) := rate p (hp.mono le) l
  have x := vec_span little.A hv
  have y := vec_span little.F hv
  have prod := x.mul y
  have X := (prod.mul (plus_span (4*n+4))).mono (v:=L) (by unfold L;omega)
  have Y := (little.q.mul (show Span 3 [1,-2,1] from ⟨by decide,by decide⟩)).mono (v:=L) (by unfold L;omega)
  have t : Span 2 [0,1] := ⟨by decide,by decide⟩
  have sl {j : ℕ} {p : Poly} (hp : Span j p) (le : j ≤ L) := hp.mono le
  have m := length_mul (atVec d.A v) (atVec d.F v)
  have p4 := length_mul (LP.mul (atVec d.A v) (atVec d.F v)) (plus (4*n+4))
  have p5 := length_mul d.q [1,-2,1]
  have p6 := length_mul d.q (plus (n-1))
  have p7 := (plus_span (4*n+4)).len
  have p8 := (plus_span (n-1)).len
  have p9 := length_mul [0,1] (absolute (plain sg) (atVec d.A v))
  have p10 := length_mul [0,1] (absolute (plain sg) (atVec d.F v))
  simp only [List.length_cons,List.length_nil,abs_length] at p5 p9 p10
  have c1 := rate _ (minus_span X Y) (by rw [minus_length];unfold support;omega)
  have c2 := toll _ X (by omega) (by unfold support;omega)
  have c3 := rate _ (minus_span (abs_span (plain sg) X) Y) (by rw [minus_length,abs_length];unfold support;omega)
  have c4 := toll _ ((sl prod (by unfold L;omega)).add (sl (little.q.mul (plus_span (n-1))) (by unfold L;omega)))
    (by omega) (by rw [length_add];unfold support;omega)
  have c5 := toll _ x (by unfold L;omega) (by unfold support;omega)
  have c6 := toll _ y (by unfold L;omega) (by unfold support;omega)
  have ax := abs_span (plain sg) x
  have ay := abs_span (plain sg) y
  have c7 := toll _ (minus_span (sl (t.mul ax) (by unfold L;omega)) (sl ay (by unfold L;omega))) (by omega)
    (by rw [minus_length,abs_length];unfold support;omega)
  have c8 := toll _ (minus_span (sl (t.mul ay) (by unfold L;omega)) (sl ax (by unfold L;omega))) (by omega)
    (by rw [minus_length,abs_length];unfold support;omega)
  have c9 := toll _ prod (by unfold L;omega) (by unfold support;omega)
  simp only [verifyC,cost_bind,absC_cost,absC_val,cost_pure,c1,c2,c3,c4,c5,c6,c7,c8,c9,Nat.zero_add]
end QuiverMutation.Plane.Free.Sample
