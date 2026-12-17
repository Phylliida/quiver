import QuiverMutation.Plane.Bit.Transient

/-! Costed height probes for a single comparison and the compressed
contact-two update. Arithmetic outside the sign oracle is charged per
fixed-size block in the caller. -/
namespace QuiverMutation.Plane.Bit
open Matrix Costed Accel
variable {n J w C : ℕ} {U : Mat n} {b : Basis n}
abbrev Ask (n : ℕ) := Vec n → Costed SignType
abbrev raw (q : Ask n) : Query n := fun v => (q v).val

def probeW (w : ℕ) := 6*w+6

def Cheap (q : Ask n) (w C : ℕ) := ∀ x, fits (probeW w) x → (q x).cost ≤ C

lemma cheap (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (w : ℕ) :
    Cheap (costedSign (companionAt B o) a) w (signPoly n (maxAbs B).size (probeW w)) := by
  intro x h;apply costedSign_poly;intro i;rw [Int.natCast_pow];exact h i

variable {q : Ask n}

/-- `v−k•d` with `k` drawn from the binary search or its two final probes. -/
lemma divArg (r : Room U J w) {x y : Vec n} (u : fits w x) (v : fits w y)
    {k : ℤ} (kl : 1 ≤ k) (ku : k ≤ 2*(J:ℤ)+1) : fits (probeW w) (x - k • (y-x)) := by
  have e : near (w+2) k := by
    have h : (J:ℤ) ≤ 2^w := by exact_mod_cast r.cap
    unfold near;rw [abs_of_nonneg (by omega),pow_succ,pow_succ]
    have := r.pos;omega
  exact ((u.mono (by omega : w ≤ w+2+(w+1))).sub ((v.sub u).smul e)).mono (by unfold probeW;omega)

def test (q : Ask n) (x d : Vec n) (k : ℤ) : Costed Bool := do
  let s ← q (x-k • d)
  pure (decide (s ≠ -1))

def divC (q : Ask n) (x d : Vec n) (J : ℕ) : Costed (Option ℕ) := do
  let k ← floorSearchC (test q x d) 1 (2*J) (Nat.size (2*J))
  let u ← test q x d k
  let v ← test q x d (k+1)
  pure (if 1 ≤ k ∧ k ≤ 2*(J:ℤ) ∧ u ∧ !v then some k.toNat else none)

@[simp] lemma div_val (q : Ask n) (x d : Vec n) (J : ℕ) :
    (divC q x d J).val = divide (raw q) x d J := by
  simp only [divC,val_bind,val_pure,val_floorSearchC,test,divide,raw]

lemma div_cost (r : Room U J w) (h : Cheap q w C) {x y : Vec n} (u : fits w x) (v : fits w y) :
    (divC q x (y-x) J).cost ≤ (w+4)*C := by
  let P := test q x (y-x)
  let f := (2*J).size
  let t := floorSearchC P 1 (2*J) f
  have pr (k : ℤ) (l : 1 ≤ k) (m : k ≤ 2*(J:ℤ)+1) : (P k).cost ≤ C := by
    simp only [P,test,cost_bind,cost_pure,add_zero];exact h _ (divArg r u v l m)
  have fl : f ≤ w+2 := by
    have p : 2*J ≤ 2^(w+1) := by rw [pow_succ,mul_comm _ 2];exact Nat.mul_le_mul_left 2 r.cap
    exact SelC.size_le_of_le_two_pow p
  have pos : (1:ℤ) ≤ 2*J := by have := r.pos;omega
  obtain ⟨lo,hi⟩ := floorSearchC_mem P f _ _ pos
  have c1 : t.cost ≤ (w+2)*C :=
    (cost_floorSearchC_le' P pr f _ _ le_rfl (by omega)).trans (Nat.mul_le_mul_right C fl)
  have c2 := pr t.val lo (hi.trans (by omega))
  have c3 := pr (t.val+1) (by unfold t;omega) (by unfold t;omega)
  change t.cost + ((P t.val).cost + ((P (t.val+1)).cost + 0)) ≤ _
  rw [show w+4 = (w+2)+2 by omega,Nat.add_mul, two_mul];omega

/-- The other probes prior to creating the `Move` are the difference,
the first height, and the two possible oriented subtractions. -/
lemma raw_pair (r : Room U J w) (hb : inBox J b) (h : Cheap q w C) (x y : Fin n) :
    (q (b.X x-b.X y)).cost ≤ C ∧ (q (b.X x)).cost ≤ C ∧
    (q (b.X y-b.contact U x y • b.X x)).cost ≤ C := by
  have sm := room_col r hb
  have p := (sm x).smul (contact r hb x y)
  exact ⟨h _ (((sm x).sub (sm y)).mono (by unfold probeW;omega)),
    h _ ((sm x).mono (by unfold probeW;omega)),
    h _ (((sm y).mono (by omega : w ≤ 5*w+1+w) |>.sub p).mono (by unfold probeW;omega))⟩

lemma guard_pair (r : Room U J w) (h : Cheap q w C) {d : Basis n} (hb : inBox J b) (hd : inBox J d) (i) :
    (q (b.X i - d.X i)).cost ≤ C ∧ (q (b.X i - (2:ℤ) • d.X i)).cost ≤ C := by
  have u := room_col r hb i;have v := room_col r hd i
  have t := v.smul (c := 2) (u := 1) (by norm_num [near])
  exact ⟨h _ ((u.sub v).mono (by unfold probeW;omega)),
    h _ (((u.mono (by omega : w ≤ 1+w)).sub t).mono (by unfold probeW;omega))⟩

end QuiverMutation.Plane.Bit
