import QuiverMutation.Plane.Free.OneSample
/-! # Arithmetic bisection blocks

Arithmetic model: rational operations and comparisons, not bit operations.
`shift` is Horner with the linear factor `[x,1]`. Critically its output is
computed once per midpoint, not once per tested Taylor coefficient. -/
namespace QuiverMutation.Plane.Free.Arithmetic
open Matrix Bit Exact Dyadic Laurent Costed
variable {n s l d a S : ℕ} {p : Poly}

def depth (n l d a : ℕ) :=
  let x := l+a*d
  2+a+d+x+x*n + (2+a+(1+2*a)*n)+3

lemma depth_bound (n : ℕ) (h : lnorm p ≤ 2^l) (hp : p.length ≤ d) (hi : S ≤ 2^a) :
    ratSteps n p S ≤ depth n l d a := by
  have b : Xval p S ≤ 2^(l+a*d) := by
    have le : (lnorm p).toNat ≤ 2^l := by rw [Int.toNat_le,Int.natCast_pow];exact h
    rw [Xval,pow_add,pow_mul];exact Nat.mul_le_mul le
      ((Nat.pow_le_pow_left hi _).trans (Nat.pow_le_pow_right (by positivity) hp))
  have l' : p.length ≤ 2^d := hp.trans Nat.lt_two_pow_self.le
  let t := l+a*d
  let e := 2+a+d+t+t*n
  let f := 2+a+(1+2*a)*n
  have h1 : 4*S*p.length*Xval p S*Xval p S^(n-1) ≤ 2^e := by
    unfold e;rw [pow_add,pow_add,pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hi) l') b)
      ((Nat.pow_le_pow_left b _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have h2 : 4*S*(2*S^2)^(n-1) ≤ 2^f := by
    have h2 : 2*S^2 ≤ 2^(1+2*a) := by rw [pow_add,pow_one,mul_comm 2 a,pow_mul];gcongr
    unfold f;rw [pow_add,pow_add,pow_mul];exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hi)
      ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have h3 := Nat.add_le_add (h1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right e f)))
    (h2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left f e)))
  rw [←two_mul,←pow_succ' 2 (e+f)] at h3
  exact Nat.add_le_add_right (SelC.size_le_of_le_two_pow h3) 1
lemma rounds_bound (n : ℕ) (h : lnorm p ≤ 2^l) (hp : p.length ≤ d) (hi : S ≤ 2^a) :
    rounds n S p ≤ depth n l d a :=
  (Nat.add_le_add_right (Nat.size_le_size (Nat.le_add_right _ _)) 1).trans (depth_bound n h hp hi)

/-- One shared Taylor expansion. -/
def taylor (n : ℕ) (f : Poly) (x : ℚ) :=
  let z := (LP.shift x (f.map (Int.cast : ℤ → ℚ))).toArray
  decide (0 < x) && (List.range (n+1)).all fun i => decide (0 < z.getD i 0)
lemma taylor_eq (n : ℕ) (f : Poly) : taylor n f = rootTest f n 1 := by
  funext x;unfold taylor rootTest;dsimp only;rw [pow_one]
  congr 1;apply congrArg (List.all _);funext i
  simp [Array.getD,List.getD_eq_getElem?_getD]
  split <;> simp_all

/-- Only guaranteed for compatible lists, no root hypothesis. -/
lemma taylor_congr (n : ℕ) {f g : Poly} (h : realPoly f = realPoly g) :
    taylor n f = rootTest g n 1 := by
  rw [taylor_eq];funext x;unfold rootTest
  congr 1;apply congrArg (List.all _);funext i
  have u := coeff_shift_real f (x^1) i
  rw [h,coeff_shift_real] at u
  rw [Rat.cast_injective u]

/-- The derivative test and all projected gate signs use the same two
bisection bills. Setup pays for the norm, powers, and size by doubling. -/
def probeCharge (n : ℕ) := 64*(n+3)^2
def evalCharge (n d : ℕ) := 64*(n+d+3)
def queryBill (n d k : ℕ) := (k+2)*probeCharge n + evalCharge n d

def query (n S : ℕ) (test : ℚ → Bool) (lo hi : ℚ) (p : Poly) : Costed SignType := do
  let k := rounds n S p
  tick (evalCharge n p.length + (k+2)*16)
  if p.all (· == 0) then pure 0 else
    let b ← bisC (probeCharge n - 16) test lo hi k
    let y : ℚ := LP.eval b.1 p
    let L : ℚ := 1 / (((lnorm p:ℚ)*(S:ℚ)^p.length)^(1*n-1))
    pure (if |y| < L/2 then 0 else if 0 < y then 1 else -1)

lemma sign_value (n S : ℕ) (f p : Poly) :
    (query n S (rootTest f n 1) 0 S p).val = signOf f n 1 S 0 S (1*n-1) p := by
  simp only [query,val_bind,signOf,rounds_eq]
  split <;> simp only [val_bind,val_pure,bis_val]
lemma signed_value (n S : ℕ) (f p : Poly) (lo hi : ℚ) :
    (query n S (positive f) lo hi p).val = bySigns f S lo hi (1*n-1) p := by
  simp only [query,val_bind,bySigns,rounds_eq]
  split <;> simp only [val_bind,val_pure,bis_val]
lemma query_cost (test : ℚ → Bool) (lo hi : ℚ) (h : lnorm p ≤ 2^l) (hp : p.length ≤ d) (hs : S ≤ 2^a) :
    (query n S test lo hi p).cost ≤ queryBill n d (depth n l d a) := by
  have z := rounds_bound n h hp hs
  have v : 16 ≤ probeCharge n := by unfold probeCharge;exact (show 16 ≤ 64 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have e : evalCharge n p.length ≤ evalCharge n d := by unfold evalCharge;omega
  have w := Nat.mul_le_mul_right (probeCharge n) (Nat.add_le_add_right z 2)
  rw [query,queryBill,cost_bind,cost_tick]
  have x : rounds n S p*(probeCharge n-16)+ (rounds n S p+2)*16 ≤ (rounds n S p+2)*probeCharge n := by
    rw [Nat.mul_sub,Nat.add_mul,Nat.add_mul];have := Nat.mul_le_mul_left (rounds n S p) v;omega
  split <;> simp only [cost_pure,cost_bind,bis_cost] <;> omega
end QuiverMutation.Plane.Free.Arithmetic
