import QuiverMutation.TwoPages.Strict
import QuiverMutation.Plane.Bit.Word

/-! ## Evaluation of one trial

The polynomial `p` evaluates to `(n+2)h(v)`. Its sign is obtained by
Taylor bisection. For the magnitudes there is a cheap, certified fast
path: when the individual polynomial's norm estimate already puts all
nonzero values in the interval, it suffices to test positivity. Otherwise
compare against both endpoints directly. -/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Plane.Laurent Dyadic Matrix Costed
variable {n : ℕ} {Q U L : Mat n}

def argument (H : Fin n → Poly) (v : Vec n) : Poly := sumF fun i => LP.scale (v i) (H i)

lemma eval_argument (hq : Base Q) (sd : SpectralData Q) (hg : Lᵀ * companion Q * L = U)
    (ht : IsUnitri U) (a : Fin n) (j : Fin (n+1)) (v : Vec n) :
    LP.eval sd.ρ (argument (polys U a j) v) =
      ((n:ℝ)+2) * ev (line U a sd.ρ (point sd.ρ j)) v := by
  rw [argument,lp_eval_sumF,ev_eq_sum_simple,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [lp_eval_scale,eval_polys hq sd hg ht];ring

/-- The three summands pay respectively for the inner product, the
clearing factor and the magnitude cutoff. -/
def spanW (n s : ℕ) := W n s + (n*n+normExp n s+(n+6)+probeW (work n s)+n) +
  (n+2) + boxExp n s + 1

def scratch (n s : ℕ) :=
  block n s + 128 * (n+4)^5 * (spanW n s+1) * (n+s+spanW n s+SelC.aS n s+10)^2

def query (s : ℕ) (d : Data n) (p : Poly) :=
  queryC n (spanW n s) (SelC.aS n s) d.S d.f p

@[simp] lemma query_eq (s : ℕ) (U : Mat n) (p : Poly) : (query s (data U) p).val = sgnR U p := by
  rw [query,query_val];rfl

def lowerP (n s : ℕ) (p : Poly) := LP.add (LP.scale (cap n s : ℤ) p) [-(n+2:ℤ)]
def upperP (n s : ℕ) (p : Poly) := LP.add (LP.scale (-1) p) [(n+2:ℤ)*cap n s]

/-- Compare widths without constructing a large power in the fast-path test. -/
def bits (S : ℕ) (p : Poly) := (Exact.lnorm p).toNat.size + S.size * p.length

def magnitude (s : ℕ) (d : Data n) (p : Poly) : Costed Bool := do
  if n * bits d.S p + (n+2) ≤ boxExp n s then
    let positive ← query s d p
    pure (decide (positive = 1))
  else
    let l ← query s d (lowerP n s p)
    let h ← query s d (upperP n s p)
    pure (decide (l ≠ -1 ∧ h ≠ -1))

def reader (s : ℕ) (d : Data n) (a : Fin n) (orient : SignType) (j : Fin (n+1)) : Reader n :=
  let H := read (Array.ofFn (rowP d.K a orient j)) (by simp)
  ⟨fun v => do tick (scratch n s);query s d (argument H v),
   fun v => do tick (scratch n s);magnitude s d (argument H v)⟩

def device (U : Mat n) (s : ℕ) (a : Fin n) (j : Fin (n+1)) :=
  reader s (data U) a (sgnR U (kernelPoly U a a)) j

@[simp] lemma sign_eq (U : Mat n) (s : ℕ) (a : Fin n) (j : Fin (n+1)) :
    raw (device U s a j).sign = ask U a j := by
  funext x;simp only [device,reader,raw,read_of,val_bind,query_eq];rfl

lemma bit_bound {S : ℕ} (p : Poly) (hs : (1:ℝ) ≤ S) :
    let G := LP.toPoly p
    Exact.norm1 G * (S:ℝ)^G.natDegree ≤ 2 ^ bits S p := by
  have m : Exact.norm1 (LP.toPoly p) ≤ 2 ^ (Exact.lnorm p).toNat.size := by
    apply (Exact.norm1_toPoly_le p).trans
    exact (show (Exact.lnorm p:ℝ) ≤ ((Exact.lnorm p).toNat:ℝ) by exact_mod_cast Int.self_le_toNat _).trans
      (le_pow_size _)
  unfold bits; rw [pow_add,pow_mul]
  exact mul_le_mul m ((pow_le_pow_right₀ hs (Exact.natDegree_toPoly_le p)).trans
    (pow_le_pow_left₀ (by positivity) (le_pow_size _) _)) (by positivity) (by positivity)

lemma fast_band {h : ℝ} {e s : ℕ} (hn : 1 ≤ n) (small : n*e+(n+2) ≤ boxExp n s)
    (win : Window (((2:ℝ)^e)^(n-1))⁻¹ (n*e) |((n:ℝ)+2)*h|) :
    0 < ((n:ℝ)+2)*h ↔ Band (cap n s) h := by
  have hc : (1:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have p : (0:ℝ) < (n:ℝ)+2 := by positivity
  have c : (n:ℝ)+2 ≤ (2:ℝ)^(n+2) := by exact_mod_cast (Nat.lt_two_pow_self (n:=n+2)).le
  have hT : (cap n s:ℝ) = 2^boxExp n s := by simp [cap]
  constructor
  · intro hpos
    have hh : 0 < h := pos_of_mul_pos_right hpos p.le
    rw [abs_of_pos hpos] at win
    obtain ⟨l,u⟩ := win.resolve_left hpos.ne'
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at l
    have b : ((2:ℝ)^e)^(n-1) ≤ 2^(n*e) := by
      rw [←pow_mul,mul_comm e];exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (Nat.sub_le ..))
    constructor
    · apply l.trans
      rw [mul_comm ((n:ℝ)+2),mul_assoc,hT]
      apply mul_le_mul_of_nonneg_left _ hh.le
      refine (mul_le_mul c b (by positivity) (by positivity)).trans ?_
      rw [←pow_add];exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [hT]
      exact (le_mul_of_one_le_left hh.le hc).trans (u.trans
        ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
          (one_le_pow₀ (one_le_pow₀ (by norm_num))))).trans (pow_le_pow_right₀ (by norm_num) (by omega))))
  · intro band
    exact mul_pos p (pos_of_mul_pos_left (zero_lt_one.trans_le band.1) (by positivity))

theorem magnitude_exact (hq : Base Q) (sd : SpectralData Q) (hg : Lᵀ * companion Q * L = U)
    (ht : IsUnitri U) (s : ℕ) {h : ℝ} {p : Poly} (ep : LP.eval sd.ρ p = ((n:ℝ)+2) * h) :
    (magnitude s (data U) p).val = true ↔ Band (cap n s) h := by
  unfold magnitude
  split
  · rename_i small
    obtain ⟨-, -, -, -, ⟨w, hw, he⟩, hS, hc, hr⟩ :=
      seed_oracle_inputs sd hg ht (coxP hq.sk hq.up hg ht) (q := 1) one_pos (t := sd.ρ) (pow_one _)
    push_cast at hc hr
    have hS : (1:ℝ) ≤ rowS (Dyadic.phiU U) := by exact_mod_cast hS
    have hw := algebraic_window (Dyadic.phiU U) hw he hS hc (bit_bound p hS)
      (by rw [abs_of_pos (by linarith [sd.one_lt] : 0 < sd.ρ)]; exact hr.le)
    rw [←LP.eval_eq,ep] at hw
    simp only [val_bind,val_pure,query_eq,sgnR_eq hq.sk hq.up sd hg ht,ep,decide_eq_true_eq,sign_eq_one_iff]
    exact fast_band (pos_of_spectralData sd) small hw
  · simp only [val_bind,val_pure,query_eq,sgnR_eq hq.sk hq.up sd hg ht,decide_eq_true_eq,
      Ne,sign_eq_neg_one_iff,not_lt,lowerP,upperP,lp_eval_add,lp_eval_scale,ep]
    have l : LP.eval sd.ρ [-(n+2:ℤ)] = -((n:ℝ)+2) := by simp [LP.eval]
    have u : LP.eval sd.ρ [(n+2:ℤ)*cap n s] = ((n:ℝ)+2)*cap n s := by simp [LP.eval]
    rw [l,u];push_cast
    have pos : 0 < (n:ℝ)+2 := by positivity
    rw [show (cap n s:ℝ)*(((n:ℝ)+2)*h) + -((n:ℝ)+2) = ((n:ℝ)+2)*(h*cap n s-1) by ring,
      show (-1:ℝ)*(((n:ℝ)+2)*h)+((n:ℝ)+2)*cap n s = ((n:ℝ)+2)*(cap n s-h) by ring]
    simp only [mul_nonneg_iff_of_pos_left pos,sub_nonneg,Band]

lemma device_ready (hq : Base Q) (sd : SpectralData Q) (hg : Lᵀ * companion Q * L = U)
    (ht : IsUnitri U) {β : ℕ} {a : Fin n} {j : Fin (n+1)}
    (g : Good U (line U a sd.ρ (point sd.ρ j)) β) :
    Ready U β (device U β.size a j) (line U a sd.ρ (point sd.ρ j)) := by
  refine ⟨ht,⟨g⟩,by rw [sign_eq];exact ask_exact hq sd hg ht a j,?_⟩
  intro v hv
  simp only [device,reader,read_of,val_bind]
  exact (magnitude_exact hq sd hg ht β.size (eval_argument hq sd hg ht a j v)).mpr hv
end QuiverMutation.TwoPages
