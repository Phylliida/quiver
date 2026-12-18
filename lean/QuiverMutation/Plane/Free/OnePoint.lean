import QuiverMutation.Plane.Free.LedgerRun
/-! Bisection happens only once. The cut is absolute, including for zero polynomials.
The coefficient exponent w and polynomial length d must be separate. -/
namespace QuiverMutation.Plane.Free.Sample
open Polynomial Matrix Bit Exact Dyadic
variable {n w d a : ℕ} {U : Mat n} {r : ℝ} {G : List ℤ}
structure Point where
  arg : ℚ
  cut : ℚ

def Point.read (p : Point) (x : ℚ) : SignType :=
  if |x| < p.cut then 0 else if 0 < x then 1 else -1

def Point.sgn (p : Point) (G : List ℤ) := p.read (LP.eval p.arg G)

def expX (a w d : ℕ) := w + a*d
def steps (n a w d : ℕ) := a+d+3+expX a w d*n

def take (n a w d : ℕ) (f : List ℤ) (p : ℚ × ℚ) : Point :=
  ⟨(bisect (positive f) p.1 p.2 (steps n a w d)).1,
    (1 / ((2:ℚ)^expX a w d)^(n-1))/2⟩

def atRoot (U : Mat n) (a w d : ℕ) := take n a w d (charL U) (ends U)

lemma budget (hn : 1 ≤ n) :
    (d:ℝ)*2^expX a w d*(2^a/2^steps n a w d) < 1/((2:ℝ)^expX a w d)^(n-1)/4 := by
  let X : ℝ := (2:ℝ)^expX a w d
  have xp : 0 < X := by unfold X;positivity
  have e : (2:ℝ)^steps n a w d = (2:ℝ)^a*2^d*8*X*X^(n-1) := by
    rw [steps,pow_add,pow_mul,pow_add,pow_add]
    have z : X*X^(n-1)=X^n := by rw [←pow_succ',Nat.sub_add_cancel hn]
    rw [mul_assoc _ X,z];unfold X;ring
  rw [e];change (d:ℝ)*X*(2^a/(2^a*2^d*8*X*X^(n-1))) < 1/X^(n-1)/4
  apply (mul_lt_mul_iff_left₀ (show 0 < X^(n-1) by positivity)).mp
  have fall : (d:ℝ) < 2^d := by exact_mod_cast Nat.lt_two_pow_self (n:=d)
  field_simp
  nlinarith [show (0:ℝ) < 2^d by positivity]

lemma bracket (h : Root U r) (sr : rowS (Dyadic.phiU U) ≤ 2^a) (l : ℕ) :
    let S : ℝ := rowS (Dyadic.phiU U)
    let b := (bisect (positive (charL U)) (ends U).1 (ends U).2 l).1
    |(b:ℝ)| ≤ S ∧ |r| ≤ S ∧ |(b:ℝ)-r| ≤ 2^a/2^l := by
  intro S b
  have L : (1:ℝ) ≤ (ends U).1 := by exact_mod_cast (cert h.pass).2.1
  have R : ((ends U).2:ℝ) ≤ S := by have z := Rat.cast_le (K:=ℝ) |>.mpr (cert h.pass).2.2;rw [rhoS,Rat.cast_natCast] at z;exact z
  have ord : (ends U).1 ≤ (ends U).2 := by exact_mod_cast (h.left.trans h.right).le
  have lb : (1:ℝ) ≤ b := L.trans (Rat.cast_le.mpr (bisect_bounds (positive (charL U)) l _ _ ord).1)
  obtain ⟨lower,upper⟩ := h.track l
  have len := bis_length (positive (charL U)) (ends U).1 (ends U).2 l
  have rl := h.right.le.trans R
  refine ⟨by rw [abs_of_pos (zero_lt_one.trans_le lb)];exact lower.trans rl,
    by rw [abs_of_pos (zero_lt_one.trans h.one_lt)];exact rl,?_⟩
  have dist : |(b:ℝ)-r| ≤ (((ends U).2-(ends U).1)/2^l:ℚ) := by
    rw [←len];push_cast;rw [abs_le];unfold b;constructor <;> linarith
  apply dist.trans
  push_cast
  exact div_le_div_of_nonneg_right (by linarith [show S ≤ (2:ℝ)^a by unfold S;exact_mod_cast sr]) (by positivity)

lemma exact_sign (hn : 1 ≤ n) (h : Root U r) (sr : rowS (Dyadic.phiU U) ≤ 2^a)
    (norm : lnorm G ≤ (2:ℤ)^w) (len : G.length ≤ d) :
    (atRoot U a w d).sgn G = SignType.sign (LP.eval r G) := by
  let X : ℝ := 2^expX a w d
  let S : ℝ := rowS (Dyadic.phiU U)
  let p := atRoot U a w d
  have one : 1 ≤ S := by unfold S;exact_mod_cast (show 1 ≤ rowS (Dyadic.phiU U) by unfold rowS;omega)
  have xp : 0 < X := by unfold X;positivity
  have bound : norm1 (LP.toPoly G)*S^(LP.toPoly G).natDegree ≤ X := by
    apply le_trans (mul_le_mul (norm1_toPoly_le G) (pow_le_pow_right₀ one ((natDegree_toPoly_le G).trans len))
      (by positivity) (by exact_mod_cast Exact.lnorm_nonneg G))
    unfold X;rw [expX,pow_add,pow_mul]
    exact mul_le_mul (by exact_mod_cast norm) (pow_le_pow_left₀ (by linarith) (by unfold S;exact_mod_cast sr) d)
      (by positivity) (by positivity)
  obtain ⟨ha,ht,dist⟩ := bracket h sr (steps n a w d)
  have cut : (p.cut:ℝ) = 1/X^(n-1)/2 := by
    change (((1 / ((2:ℚ)^expX a w d)^(n-1))/2:ℚ):ℝ) = _
    push_cast;rfl
  have eb : ((LP.eval p.arg G:ℚ):ℝ) = aeval (p.arg:ℝ) (LP.toPoly G) := by rw [eval_cast,LP.eval_eq]
  have er : LP.eval r G = aeval r (LP.toPoly G) := LP.eval_eq ..
  have pos : 0 < p.cut := by exact Rat.cast_pos.mp (show (0:ℝ) < p.cut by rw [cut];positivity)
  change p.read (LP.eval p.arg G) = _
  rw [er]
  by_cases hz : LP.toPoly G = 0
  · have eq : (LP.eval p.arg G:ℚ) = 0 := by exact_mod_cast (show ((LP.eval p.arg G:ℚ):ℝ) = 0 by rw [eb,hz,map_zero])
    simp [Point.read,hz,eq,pos]
  obtain ⟨v,hv,hve⟩ := h.eig
  have prec : (d:ℝ)*X*|(p.arg:ℝ)-r| < 1/X^(1*n-1)/4 := by
    rw [one_mul];exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left dist (by positivity : 0 ≤ (d:ℝ)*X)) (budget hn)
  have cert := sign_oracle_bd 1 one_pos _ (pow_one r) hv hve one
    (fun i => (rowsum_le_rowS _ i).trans (sub_le_self _ (by norm_num))) _ hz bound
    (by exact_mod_cast (natDegree_toPoly_le G).trans len : ((LP.toPoly G).natDegree:ℝ) ≤ d)
    (a:=(p.arg:ℝ)) ha ht prec
  rw [one_mul,←cut,←eb] at cert
  simp only [← Rat.cast_abs,Rat.cast_lt,Rat.cast_pos] at cert
  unfold Point.read;split
  · rename_i lo;rw [cert.1.mpr lo,sign_zero]
  rename_i large
  have nz := mt cert.1.mp large
  split
  · rename_i h;rw [sign_pos ((cert.2 nz).mp h)]
  · rename_i h;rw [sign_neg (lt_of_le_of_ne (le_of_not_gt (mt (cert.2 nz).mpr h)) nz)]
end QuiverMutation.Plane.Free.Sample
