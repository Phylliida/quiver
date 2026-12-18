import QuiverMutation.Plane.Free.Isolate
import QuiverMutation.Plane.Free.Double
import QuiverMutation.Plane.ProjectionBudget

/-! # The single-threshold tests, using only integer polynomials

Projection coordinates have the scale of the actual adjugate. For `r>1`,
`q>0`, the lower test is `|AF|(1+r)^(4n+4) ≥ q(r-1)^2` and the upper
test `AF ≥ -q(1+r)^(n-1)`. There is no lower height test. The same lower
test without the absolute value is used *before* division. -/
namespace QuiverMutation.Plane.Free
open Matrix Dyadic Projected Bit Laurent
variable {n : ℕ} {r : ℝ}

structure Forms (n : ℕ) where
  A : Fin n → Poly
  F : Fin n → Poly
  q : Poly

def atVec (A : Fin n → Poly) (v : Vec n) := sumF fun i => LP.scale (v i) (A i)
def plus : ℕ → Poly
  | 0 => [1]
  | k+1 => LP.mul (plus k) [1,1]
def minus (p q : Poly) := LP.add p (LP.scale (-1) q)

def absolute (s : Poly → SignType) (p : Poly) :=
  if s p = -1 then LP.scale (-1) p else p

structure Verdict where
  column : Bool
  gap : Bool
  central : Bool
  deriving Repr, DecidableEq

def classify (s : Poly → SignType) (n : ℕ) (a f q : Poly) : Verdict :=
  let u := LP.mul a f
  let X := LP.mul u (plus (4*n+4))
  let Y := LP.mul q [1,-2,1]
  let hi := LP.add u (LP.mul q (plus (n-1)))
  let gap := decide (s (minus X Y) ≠ -1)
  let mag := decide (s (minus (absolute s X) Y) ≠ -1)
  let va := absolute s a
  let vf := absolute s f
  let low := s (minus (LP.mul [0,1] va) vf)
  let high := s (minus (LP.mul [0,1] vf) va)
  ⟨mag && decide (s hi ≠ -1),gap,decide (s u = -1 ∧ low ≠ -1 ∧ high = 1)⟩

def Forms.verdict (d : Forms n) (s : Poly → SignType) (v : Vec n) :=
  classify s n (atVec d.A v) (atVec d.F v) d.q

def Forms.ask (d : Forms n) (s : Poly → SignType) (v : Vec n) :=
  s (LP.add (atVec d.A v) (atVec d.F v))

noncomputable def Forms.pt (d : Forms n) (r : ℝ) (v : Vec n) : Point :=
  ⟨LP.eval r (atVec d.A v), LP.eval r (atVec d.F v)⟩
noncomputable def Forms.row (d : Forms n) (r : ℝ) (i : Fin n) := LP.eval r (d.A i) + LP.eval r (d.F i)

noncomputable def tau (n : ℕ) (r : ℝ) := (r-1)/(1+r)^(2*n+2)
noncomputable def mu (n : ℕ) (r q : ℝ) := tau n r * Real.sqrt q

lemma mu_pos (hr : 1 < r) {q : ℝ} (hq : 0 < q) (n : ℕ) : 0 < mu n r q := by
  have : 0 < r := by linarith
  have : 0 < r-1 := by linarith
  unfold mu tau; positivity

lemma eval_plus (r : ℝ) (k : ℕ) : LP.eval r (plus k) = (1+r)^k := by
  induction k with
  | zero => simp [LP.eval,plus]
  | succ k ih => rw [plus,lp_eval_mul,ih,pow_succ];simp [LP.eval]
lemma eval_minus (r : ℝ) (a b : Poly) : LP.eval r (minus a b) = LP.eval r a - LP.eval r b := by
  rw [minus,lp_eval_add,lp_eval_scale];push_cast;ring

variable {s : Poly → SignType}
lemma eval_absolute (ex : ∀ G, s G = SignType.sign (LP.eval r G)) (p : Poly) :
    LP.eval r (absolute s p) = |LP.eval r p| := by
  simp only [absolute,ex,sign_eq_neg_one_iff];split
  · rename_i h;rw [lp_eval_scale,abs_of_neg h];simp
  · exact (abs_of_nonneg (by linarith)).symm

lemma mu_sq (n : ℕ) (r : ℝ) {q : ℝ} (hq : 0 < q) :
    mu n r q ^2 = q*(r-1)^2 / (1+r)^(4*n+4) := by
  rw [mu,mul_pow,Real.sq_sqrt hq.le,tau,div_pow,←pow_mul,show (2*n+2)*2=4*n+4 by omega];ring

structure Correct (z : Verdict) (n : ℕ) (r q : ℝ) (p : Point) : Prop where
  column : z.column = true ↔ p.checked (mu n r q) ∧ 0 ≤ p.a * p.f + q*(1+r)^(n-1)
  gap : z.gap = true ↔ mu n r q ^2 ≤ p.a * p.f
  central : z.central = true ↔ p.central r

lemma classify_spec (ex : ∀ G, s G = SignType.sign (LP.eval r G)) (hr : 1 < r) (n : ℕ) (a f q : Poly)
    (hq : 0 < LP.eval r q) : Correct (classify s n a f q) n r (LP.eval r q) ⟨LP.eval r a,LP.eval r f⟩ := by
  have h : 0 < 1+r := by linarith
  have y : LP.eval r ([1,-2,1] : Poly) = (r-1)^2 := by simp [LP.eval];ring
  have t : LP.eval r ([0,1] : Poly) = r := by simp [LP.eval]
  constructor
  · simp only [classify,Bool.and_eq_true,decide_eq_true_eq,ex _,Ne,sign_eq_neg_one_iff,not_lt,
      eval_minus,eval_absolute ex,lp_eval_mul,eval_plus,lp_eval_add,y,sub_nonneg,Point.checked,
      mu_sq n r hq,div_le_iff₀ (pow_pos h _),abs_mul,abs_of_pos (pow_pos h _)]
  · simp only [classify,decide_eq_true_eq,ex _,Ne,sign_eq_neg_one_iff,not_lt,eval_minus,lp_eval_mul,
      eval_plus,y,sub_nonneg,mu_sq n r hq,div_le_iff₀ (pow_pos h _)]
  · simp only [classify,decide_eq_true_eq,ex _,Ne,sign_eq_neg_one_iff,not_lt,sign_eq_one_iff,
      eval_minus,lp_eval_mul,eval_absolute ex,t,sub_nonneg,sub_pos,Point.central]

lemma eval_atVec (r : ℝ) (A : Fin n → Poly) (v : Vec n) :
    LP.eval r (atVec A v) = ev (fun i => LP.eval r (A i)) v := by
  rw [atVec,lp_eval_sumF,ev];apply Finset.sum_congr rfl;intro i _;rw [lp_eval_scale,mul_comm]

lemma Forms.pt_h (d : Forms n) (r : ℝ) (v : Vec n) : (d.pt r v).h = ev (d.row r) v := by
  simp only [pt,Point.h,eval_atVec,row,ev,add_mul,Finset.sum_add_distrib]

lemma Forms.ask_spec (d : Forms n) (ex : ∀ G, s G = SignType.sign (LP.eval r G)) :
    ExactHeight (d.ask s) (d.row r) := by
  intro v;rw [ask,ex,lp_eval_add,← d.pt_h];rfl

lemma Forms.correct (d : Forms n) (ex : ∀ G, s G = SignType.sign (LP.eval r G)) (hr : 1 < r)
    (hq : 0 < LP.eval r d.q) (v : Vec n) : Correct (d.verdict s v) n r (LP.eval r d.q) (d.pt r v) :=
  classify_spec ex hr _ _ _ _ hq

def forms (K : Fin n → Fin n → Poly) (a : Fin n) (s : Poly → SignType) : Forms n :=
  let σ : ℤ := if s (K a a) = -1 then -1 else 1
  ⟨fun i => K i a, fun i => LP.scale σ (K a i), LP.scale σ (K a a)⟩

def actual (U : Mat n) (a : Fin n) := forms (kernelPoly U) a (signU U)

variable {U : Mat n}
lemma Root.anchor (h : Root U r) (a : Fin n) : LP.eval r (actual U a).q = |kernelAt U r a a| := by
  simp only [actual,forms,h.exact,lp_eval_scale,eval_kernelPoly,sign_eq_neg_one_iff]
  split
  · rename_i e;rw [abs_of_neg e];simp
  · rw [abs_of_nonneg (by linarith)];simp

lemma Root.row (h : Root U r) (a : Fin n) : (actual U a).row r = heightRow U a r := by
  funext i;simp only [Forms.row,actual,forms,h.exact,lp_eval_scale,eval_kernelPoly,heightRow];split <;> simp

lemma Root.height (h : Root U r) (a : Fin n) : ExactHeight ((actual U a).ask (signU U)) (heightRow U a r) :=
  h.row a ▸ (actual U a).ask_spec h.exact
end QuiverMutation.Plane.Free
