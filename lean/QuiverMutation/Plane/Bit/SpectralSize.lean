import QuiverMutation.Plane.Bit.LaurentSize
/-! Precision and coefficient bounds at any proposed order, before any
certificate succeeds. -/
namespace QuiverMutation.Plane.Bit
open Laurent Dyadic Matrix Exact
variable {n s z : ℕ}

def charW (n s : ℕ) := n+1+SelC.bB n s

def derivW (n s : ℕ) := (n+1)+(n+1)+SelC.bB n s

lemma char_entry (B : Mat n) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    near (SelC.bB n (maxAbs B).size) ((charL (companionAt B σ)).getD k 0) := by
  rw [charL,LinAlg.berk_getD]
  have h := LinAlg.abs_charpoly_coeff_le_nat (DecideW.abs_Phi_le (DecideW.abs_companionAt_le B σ)) k
  rw [Fintype.card_fin] at h
  apply h.trans;exact_mod_cast SelC.betaB_le_two_pow (n:=n) (SelC.betaW_le_two_pow B)

lemma of_entry {p : Poly} (l : p.length ≤ n) (h : ∀ i < p.length, near s (p.getD i 0)) : Span (n+s) p := by
  refine ⟨by omega,?_⟩
  induction p generalizing n with
  | nil => simp [lnorm]
  | cons a xs ih =>
    rw [lnorm_cons]
    have u : |a| ≤ (2:ℤ)^s := h 0 (by simp)
    have v := ih (n := n-1) (by simp at l;omega) (fun i hi => by
      have := h (i+1) (by simpa);rwa [List.getD_cons_succ] at this)
    have e : (2:ℤ)^s ≤ 2^(n-1+s) := pow_le_pow_right₀ (by norm_num) (by omega)
    have ne : n+s = (n-1+s)+1 := by simp at l;omega
    rw [ne,pow_succ];linarith

lemma char_span (B : Mat n) (σ : Equiv.Perm (Fin n)) :
    Span (charW n (maxAbs B).size) (charL (companionAt B σ)) :=
  of_entry (LinAlg.berk_length _).le (fun k _ => char_entry B σ k)

lemma deriv_span (B : Mat n) (σ : Equiv.Perm (Fin n)) :
    Span (derivW n (maxAbs B).size) (derivL (charL (companionAt B σ))) := by
  unfold derivW;rw [Nat.add_assoc];apply of_entry
  · simp [derivL,charL,LinAlg.berk_length]
  · intro k hk;rw [getD_derivL];apply near.mul _ (char_entry B σ (k+1))
    simp only [derivL,charL,List.length_map,List.length_range,LinAlg.berk_length] at hk
    rw [near,abs_of_nonneg (by positivity)]
    exact_mod_cast (show k+1 ≤ 2^(n+1) from le_trans (by omega : k+1 ≤ n+1) Nat.lt_two_pow_self.le)

lemma radius (B : Mat n) (σ : Equiv.Perm (Fin n)) :
    rowS (Dyadic.phiU (companionAt B σ)) ≤ 2 ^ SelC.aS n (maxAbs B).size :=
  (DecideW.rowS_Phi_le (DecideW.abs_companionAt_le B σ)).trans
    (SelC.Sb_le_two_pow (SelC.betaW_le_two_pow B))

lemma kernel_span (B : Mat n) (σ : Equiv.Perm (Fin n)) (i j) :
    Span (n*n+normExp n (maxAbs B).size) (kernelPoly (companionAt B σ) i j) := by
  let β := DecideW.betaW B
  let w := n*(β*(n*DecideW.betaB n β))
  have hβ := SelC.betaW_le_two_pow B
  have he := SelC.betaB_le_two_pow (n := n) hβ
  have h : w ≤ 2^(normExp n (maxAbs B).size) := by
    have nn : n ≤ 2^n := Nat.lt_two_pow_self.le
    have v := Nat.mul_le_mul nn (Nat.mul_le_mul hβ (Nat.mul_le_mul nn he))
    apply v.trans
    rw [←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold normExp;omega)
  obtain ⟨l,mag⟩ := kernel_bounds (DecideW.abs_companionAt_le B σ) i j
  exact ⟨by omega,mag.trans (by exact_mod_cast h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))⟩

/-- Exponent for `‖G‖₁ S^len`, then exponents for each summand in
`kRho` and a final bit for their sum. -/
def Xval (p : Poly) (S : ℕ) := (Exact.lnorm p).toNat * S^p.length
def xBits (s a : ℕ) := s+a*s
def loopW (n s a : ℕ) := 2+a+s+xBits s a+(xBits s a)*n + (2+a+(1+2*a)*n)+3

lemma x_bound {p : Poly} (h : Span s p) {S : ℕ} (hi : S ≤ 2^z) :
    Xval p S ≤ 2^(xBits s z) := by
  have le : (lnorm p).toNat ≤ 2^s := by
    rw [Int.toNat_le,Int.natCast_pow];exact h.mag
  unfold Xval xBits;rw [pow_add,pow_mul];exact Nat.mul_le_mul le
    ((Nat.pow_le_pow_left hi _).trans (Nat.pow_le_pow_right (by positivity) h.len))

lemma xr (p : Poly) (S : ℕ) : (lnorm p : ℚ)*(S:ℚ)^p.length = ↑(Xval p S) := by
  have e : (((lnorm p).toNat:ℕ):ℚ) = (lnorm p:ℚ) := by exact_mod_cast Int.toNat_of_nonneg (Exact.lnorm_nonneg p)
  rw [Xval,Nat.cast_mul,e,Nat.cast_pow]

def ratSteps (n : ℕ) (p : Poly) (S : ℕ) :=
  let x := Xval p S
  Nat.size (4*S*p.length*x*x^(n-1) + 4*S*(2*S^2)^(n-1)) + 1

lemma steps_eq (U : Mat n) : kRho U = ratSteps n (derivL (charL U)) (rowS (Dyadic.phiU U)) := by
  unfold kRho rhoS ratSteps
  simp only [xr,div_one,div_div_eq_mul_div]
  generalize rowS _ = S
  generalize derivL _ = g
  congr 2
  rw [←Nat.ceil_natCast (R := ℚ) (4 * S * g.length * Xval g S * Xval g S ^ (n-1) + 4*S*(2*S^2)^(n-1))]
  congr 1;push_cast;ring

lemma steps_le (n : ℕ) {p : Poly} (h : Span s p) {S : ℕ} (hi : S ≤ 2^z) :
    ratSteps n p S ≤ loopW n s z := by
  have b := x_bound h hi
  have l : p.length ≤ 2^s := h.len.trans Nat.lt_two_pow_self.le
  let t := xBits s z
  let e := 2+z+s+t+t*n
  let f := 2+z+(1+2*z)*n
  have h1 : 4*S*p.length*Xval p S*Xval p S^(n-1) ≤ 2^e := by
    unfold e;rw [pow_add,pow_add,pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hi) l) b)
      ((Nat.pow_le_pow_left b _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have h2 : 4*S*(2*S^2)^(n-1) ≤ 2^f := by
    have h2 : 2*S^2 ≤ 2^(1+2*z) := by rw [pow_add,pow_one,mul_comm 2 z,pow_mul];gcongr
    unfold f;rw [pow_add,pow_add,pow_mul];exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hi)
      ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have h3 := Nat.add_le_add (h1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right e f)))
    (h2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left f e)))
  rw [←two_mul,←pow_succ' 2 (e+f)] at h3
  exact Nat.add_le_add_right (SelC.size_le_of_le_two_pow h3) 1

lemma rho_steps (B : Mat n) (σ : Equiv.Perm (Fin n)) :
    kRho (companionAt B σ) ≤ loopW n (derivW n (maxAbs B).size) (SelC.aS n (maxAbs B).size) := by
  rw [steps_eq];exact steps_le _ (deriv_span B σ) (radius B σ)
end QuiverMutation.Plane.Bit
