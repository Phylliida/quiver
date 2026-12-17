import QuiverMutation.Plane.Bit.Grid
/-! Bisection in the bit ledger. This charge is deliberately larger than
`Exact.signCost`: we also pay for actually forming Taylor coefficients of
a possibly padded, invalid Laurent determinant, and for the initial powers. -/
namespace QuiverMutation.Plane.Bit
open Matrix Exact Dyadic Laurent Costed
variable {n a s : ℕ}

/-- Heights of a query are bounded in the same `Span` sense as `char`. -/
lemma query_span (B : Mat n) (σ : Equiv.Perm (Fin n)) (a : Fin n) {x : Vec n} {w : ℕ} (h : fits w x) :
    Span (n*(n*n)+(w+normExp n (maxAbs B).size)) (queryPoly (companionAt B σ) a x) := by
  have hx (i) : |x i| ≤ ((2^w:ℕ):ℤ) := by rw [Int.natCast_pow];exact h i
  obtain ⟨l,m⟩ := query_bounds (companionAt B σ) a x hx
  have hu := DecideW.abs_companionAt_le B σ
  refine ⟨(l.trans (row_bounds hu a).1).trans (Nat.le_add_right _ _), m.trans ?_⟩
  rw [←Nat.cast_mul]
  have p := Nat.mul_le_mul_left (2^w) (totalNorm_le hu (SelC.betaW_le_two_pow B) a)
  rw [←pow_add] at p
  exact_mod_cast p.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

/-- Sign-test bisection count, evaluated using integers only. -/
def rounds (n S : ℕ) (p : Poly) :=
  let x := Xval p S
  Nat.size (4*S*p.length*x*x^(n-1)) + 1
lemma rounds_le (n : ℕ) {p : Poly} (h : Span s p) {S : ℕ} (hi : S ≤ 2^a) :
    rounds n S p ≤ loopW n s a :=
  (Nat.add_le_add_right (Nat.size_le_size (Nat.le_add_right _ _)) 1).trans (steps_le n h hi)

lemma rounds_eq (n S : ℕ) (p : Poly) :
    Nat.size ((⌈((S:ℚ)-0)*4*p.length*((lnorm p:ℚ)*S^p.length) /
      (1 / ((lnorm p:ℚ)*S^p.length)^(1*n-1))⌉).toNat) + 1 = rounds n S p := by
  have e : ((S:ℚ)-0)*4*p.length*((lnorm p:ℚ)*S^p.length) /
      (1 / ((lnorm p:ℚ)*S^p.length)^(1*n-1)) =
      ↑(4*S*p.length*Xval p S*Xval p S^(n-1):ℕ) := by
    rw [xr,one_mul,div_div_eq_mul_div,div_one];push_cast;ring
  rw [e,Int.ceil_natCast,Int.toNat_natCast];rfl

/-- Magnitude bits per rational numerator/denominator. The term `(s+1)
*(a+k+8)` covers the common denominator grid at any bisection depth ≤k,
including the extrapolated endpoint `lo−(hi−lo)`. The other terms cover
`X`, its (n−1)-st power, the products of the initial precision test and
bounded query-formation arithmetic. -/
def exactW (n s a k : ℕ) :=
  12 + s + a + k + n + (s+1)*(a+k+8) + loopW n s a

/-- One fixed-size rational block: at most 64(n+s+4)^3 operations for
power construction by repeated multiplication, a degree-s Taylor shift
repeated for all n+1 test slots, or two endpoint Horner passes. Allow
schoolbook gcd at cubic cost on cross-products of width ≤8(exactW+2).
We do not charge this as a constant-time exact sign primitive. -/
def exactBlock (n s a k : ℕ) := 64*(n+s+4)^3 * (8*(exactW n s a k+2))^3
def exactBill (n s a : ℕ) := (loopW n s a+2) * exactBlock n s a (loopW n s a)

def bisC (D : ℕ) (test : ℚ → Bool) : ℚ → ℚ → ℕ → Costed (ℚ × ℚ)
  | x,y,0 => pure (x,y)
  | x,y,k+1 => do
    tick D
    let mid := (x+y)/2
    if test mid then bisC D test x mid k else bisC D test mid y k
@[simp] lemma bis_val (D t x y k) : (bisC D t x y k).val = bisect t x y k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => simp only [bisC,val_bind,bisect];split <;> exact ih _ _
@[simp] lemma bis_cost (D t x y k) : (bisC D t x y k).cost = k*D := by
  induction k generalizing x y with
  | zero => simp [bisC]
  | succ k ih => simp only [bisC,cost_bind,cost_tick];split <;> rw [ih,Nat.succ_mul,Nat.add_comm]

/-- The coefficient-list sign test with its *actual*, input-dependent
bisection loop. `s` bounds both lists and `a` bounds the radius bits. -/
def queryC (n s a S : ℕ) (f p : Poly) : Costed SignType := do
  let k := rounds n S p
  let D := exactBlock n s a k
  tick D
  if p.all (· == 0) then pure 0 else
    let b ← bisC D (rootTest f n 1) 0 S k
    tick D
    let y : ℚ := LP.eval b.1 p
    let L : ℚ := 1 / (((lnorm p:ℚ)*(S:ℚ)^p.length)^(1*n-1))
    pure (if |y| < L/2 then 0 else if 0 < y then 1 else -1)

@[simp] theorem query_val (n s a S : ℕ) (f p : Poly) :
    (queryC n s a S f p).val = signOf f n 1 S 0 S (1*n-1) p := by
  simp only [queryC,val_bind,signOf,rounds_eq]
  split <;> simp only [val_bind,val_pure,bis_val]

lemma block_mono {k l : ℕ} (e : k ≤ l) : exactBlock n s a k ≤ exactBlock n s a l := by
  unfold exactBlock exactW;gcongr

theorem query_cost {p f : Poly} (_hf : Span s f) (h : Span s p) {S : ℕ} (hi : S ≤ 2^a) :
    (queryC n s a S f p).cost ≤ exactBill n s a := by
  have e := rounds_le n h hi
  have b := block_mono (n:=n) (s:=s) (a:=a) e
  have c := Nat.mul_le_mul e b
  simp only [queryC,cost_bind,cost_tick,exactBill,Nat.add_mul, two_mul]
  split <;> simp only [cost_pure,cost_bind,cost_tick,bis_cost] <;> omega

/-- The spectral gate uses the same journal of bisections. -/
def certC (U : Mat n) (s a : ℕ) : Costed Bool := do
  let D := exactBlock n s a (kRho U)
  tick D
  let p ← bisC D (rootTest (charL U) n 1) 0 (rhoS U) (kRho U)
  tick D
  let b := p.1 - (p.2 - p.1)
  let f := (charL U).map (Int.cast : ℤ → ℚ)
  pure (decide (1 ≤ b) && decide (b ≤ p.2) && decide (LP.eval b f < 0) && decide (0 < LP.eval p.2 f))
@[simp] lemma cert_val (U : Mat n) (s a : ℕ) : (certC U s a).val = rootCert U := by
  simp only [certC,val_bind,bis_val,val_pure];rfl

theorem cert_cost (B : Mat n) (σ : Equiv.Perm (Fin n)) (he : derivW n (maxAbs B).size ≤ s) :
    (certC (companionAt B σ) s (SelC.aS n (maxAbs B).size)).cost ≤ exactBill n s (SelC.aS n (maxAbs B).size) := by
  let a := SelC.aS n (maxAbs B).size
  have e : kRho (companionAt B σ) ≤ loopW n s a := (rho_steps B σ).trans (by unfold loopW xBits a;gcongr)
  have b := block_mono (n:=n) (s:=s) (a:=a) e
  have c := Nat.mul_le_mul e b
  simp only [certC,cost_bind,cost_tick,bis_cost,cost_pure,exactBill,Nat.add_mul,two_mul]
  unfold a at *;omega
end QuiverMutation.Plane.Bit
