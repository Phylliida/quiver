import QuiverMutation.TwoPages.Descent

/-! ## The strict tests of §5

`Plane`'s ordered exchanges also work on walls. Here we require positive
heights in an explicit interval even at initialization. At positive contact
check strict order and strict decrease, and test halving on a flip. On a
division check the height of the difference as well. The bounded search may
run before the gap check: the independent coordinate cutoff bounds its cost.
-/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Matrix Costed DyadicDescent
variable {n β : ℕ} {U : Mat n} {φ : Fin n → ℝ} {b d : Basis n} {sg : Query n}
    {x y : Fin n}

def cap (n s : ℕ) : ℕ := 2 ^ boxExp n s

def Band (T h : ℝ) := 1 ≤ h*T ∧ h ≤ T

lemma Good.band (g : Good U φ β) (ex : ExactHeight sg φ) (r : Plane.Reach U φ sg b) (i : Fin n) :
    Band (cap n β.size) (heights φ b i) := by
  let h := heights φ b i
  let D : ℝ := H0 n β
  have p : 1 ≤ D := g.strict.one
  have le : D^(2*n) ≤ (cap n β.size:ℝ) := calc
    _ ≤ D^(2*n)*D^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ p)
    _ ≤ (M0 n β:ℝ) := H_le g.rank β
    _ ≤ _ := by exact_mod_cast M0_le g.rank β
  have h0 : 1 ≤ |h| * D^(2*n) := g.strict.lower (g.C.roots r i)
  have hh : 0 ≤ h := r.nn ex i
  rw [abs_of_nonneg hh] at h0
  have ne : h ≠ 0 := fun e => by rw [e,zero_mul] at h0;norm_num at h0
  have hi := ((g.window ex r i).resolve_left ne).2
  exact ⟨h0.trans (mul_le_mul_of_nonneg_left le hh),
    hi.trans ((mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ p))).trans
      (by simp [cap]))⟩

/-- `test` implements the closed height interval. The final solver supplies
both methods by bisection on integer polynomials. -/
structure Reader (n : ℕ) where
  sign : Ask n
  test : Vec n → Costed Bool

structure Ready (U : Mat n) (β : ℕ) (q : Reader n) (φ : Fin n → ℝ) : Prop where
  tri : IsUnitri U
  chart : Nonempty (Good U φ β)
  ex : ExactHeight (raw q.sign) φ
  ok : ∀ v, Band (cap n β.size) (ev φ v) → (q.test v).val = true

variable {q : Reader n}

lemma Ready.laws (p : Ready U β q φ) : Laws U φ (raw q.sign) (box n β) := by
  obtain ⟨g⟩ := p.chart
  exact g.atlas.laws p.tri p.ex

lemma Ready.band (p : Ready U β q φ) (r : Plane.Reach U φ (raw q.sign) b) (i : Fin n) :
    Band (cap n β.size) (heights φ b i) := by
  obtain ⟨g⟩ := p.chart; exact g.band p.ex r i

lemma Ready.pos (p : Ready U β q φ) (r : Plane.Reach U φ (raw q.sign) b) (i : Fin n) :
    0 < heights φ b i := by
  by_contra! h
  have := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α := ℝ) (cap n β.size))
  linarith [(p.band r i).1]

def inRange (q : Reader n) (b : Basis n) : Costed Bool := do
  let t ← batch (fun i => q.test (b.X i))
  pure ((List.finRange n).all t)

lemma Ready.range (p : Ready U β q φ) (r : Plane.Reach U φ (raw q.sign) b) :
    (inRange q b).val = true := by
  simp only [inRange,val_bind,batch_val,val_pure,List.all_eq_true]
  exact fun i _ => p.ok _ (p.band r i)

/-- The three comparisons are done on the persistent labels. For a jump
`y` is the formerly taller label; `d` is the proposed endpoint. -/
def strictTests (q : Reader n) (b d : Basis n) (m : Plane.Move n) : Costed Bool := do
  let delta := b.X m.y - b.X m.x
  let ordered ← q.sign delta
  let drop ← q.sign (b.X m.y - d.X m.y)
  let half ← q.sign (b.X m.y - (2:ℤ) • d.X m.y)
  let more ← match m.act with
    | .sub => pure true
    | .flip => pure (decide (half ≠ -1))
    | .jump _ => do
      let gap ← q.test delta
      pure (gap && decide (half ≠ -1))
  pure (decide (ordered = 1 ∧ drop = 1) && more)

/-- In a jump the difference is exactly the sum of the two new columns.
In particular its height is bounded below, even though the difference
itself need not be a real root. -/
lemma Ready.jump (p : Ready U β q φ) (r : Plane.Reach U φ (raw q.sign) b)
    (ne : x ≠ y) {k : ℕ} (r' : Plane.Reach U φ (raw q.sign) (b.perform U x y (.jump k))) :
    (q.test (b.X y - b.X x)).val = true := by
  apply p.ok
  have e : ev φ (b.X y - b.X x) = heights φ (b.perform U x y (.jump k)) x +
      heights φ (b.perform U x y (.jump k)) y := by
    unfold heights; simp only [jump_y ne,ev_sub'];ring
  constructor
  · rw [e,add_mul]
    linarith [(p.band r' x).1, (p.band r' y).1]
  · rw [ev_sub']; exact (sub_le_self _ (r.nn p.ex x)).trans (p.band r y).2

lemma Ready.strict (p : Ready U β q φ) (r : Plane.Reach U φ (raw q.sign) b)
    (adj : Plane.Adj b x y) (hc : 0 < b.contact U x y) (le : heights φ b x ≤ heights φ b y)
    {m : Act} (ch : Change U φ (raw q.sign) (box n β) b x y m) :
    (strictTests q b (b.perform U x y m) ⟨x,y,m⟩).val = true := by
  have ne := adj_ne adj
  have r' := Plane.Reach.next r adj hc.le (Or.inr le) ch.1 ch.2.1
  have drop : heights φ (b.perform U x y m) y < heights φ b y := by
    rcases ch.2.2.1 with rfl|h
    · simp only [heights,sub_y,ev_sub',ev_smul,sub_lt_self_iff]
      exact mul_pos (by exact_mod_cast hc) (p.pos r x)
    · linarith [p.pos r y]
  have lt : heights φ b x < heights φ b y := by
    apply lt_of_le_of_ne le
    intro e
    have c := (p.laws.tie r ne hc e).1
    have l := p.pos r' y
    cases m with
    | sub => simp only [heights,sub_y,ev_sub',ev_smul,c,Int.cast_one,one_mul] at l
             unfold heights at e;linarith
    | flip => have k : 3 ≤ b.contact U x y := ch.1;omega
    | jump k => have h : b.contact U x y = 2 := ch.1.1;omega
  have test (u v : Vec n) (h : ev φ v < ev φ u) : (q.sign (u-v)).val = 1 := by
    change raw q.sign _ = _;rw [p.ex,sign_eq_one_iff,ev_sub'];exact sub_pos.mpr h
  have ord := test _ _ lt
  have dec := test _ _ drop
  have half (ne : m ≠ .sub) : (q.sign (b.X y - (2:ℤ) • (b.perform U x y m).X y)).val ≠ -1 := by
    apply (p.ex.sub _ _).mpr
    rw [ev_smul, Int.cast_ofNat];exact (ch.2.2.1.resolve_left ne).le
  cases m with
  | sub => simp only [strictTests,val_bind,val_pure,ord,dec];simp
  | flip => simp only [strictTests,val_bind,val_pure,ord,dec];simp;exact half (by intro h;cases h)
  | jump k => simp only [strictTests,val_bind,val_pure,ord,dec,p.jump r ne r'];simp;exact half (by intro h;cases h)
end QuiverMutation.TwoPages
