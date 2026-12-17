import QuiverMutation.Plane.QueryCost
import QuiverMutation.Plane.Laurent.Main
/-! Signed operand sizes on rejected **and** accepted steps. No height
oracle or root hypothesis in these estimates. -/
namespace QuiverMutation.Plane.Bit
open Matrix Accel
variable {n w J : ℕ} {U B : Mat n} {b : Basis n} {i j : Fin n}

def near (w : ℕ) (c : ℤ) := |c| ≤ (2:ℤ)^w
def fits (w : ℕ) (v : Vec n) := ∀ i, near w (v i)

lemma near.mono {x : ℤ} {u v : ℕ} (h : near u x) (le : u ≤ v) : near v x :=
  h.trans (pow_le_pow_right₀ (by norm_num) le)
lemma near.mul {x y : ℤ} {u v : ℕ} (hx : near u x) (hy : near v y) : near (u+v) (x*y) := by
  rw [near,abs_mul,pow_add];exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
lemma near.add {x y : ℤ} (hx : near w x) (hy : near w y) : near (w+1) (x+y) := by
  rw [near,pow_succ];apply (abs_add_le _ _).trans;unfold near at hx hy;omega
lemma near.neg {x : ℤ} (h : near w x) : near w (-x) := by rw [near,abs_neg];exact h
lemma near.sub {x y : ℤ} (h : near w x) (g : near w y) : near (w+1) (x-y) := by
  rw [sub_eq_add_neg];exact h.add g.neg
lemma near.one (w : ℕ) : near w 1 := by rw [near,abs_one];exact one_le_pow₀ (by norm_num)
lemma fits.mono {x : Vec n} {u v : ℕ} (h : fits u x) (le : u ≤ v) : fits v x := fun i => (h i).mono le
lemma fits.sub {x y : Vec n} (h : fits w x) (g : fits w y) : fits (w+1) (x-y) := fun i => (h i).sub (g i)
lemma fits.smul {x : Vec n} {c : ℤ} {u : ℕ} (h : fits w x) (g : near u c) : fits (u+w) (c • x) :=
  fun i => g.mul (h i)

/-- An envelope usable at all times during an order trial. -/
structure Room (U : Mat n) (J w : ℕ) : Prop where
  nle : n ≤ w
  pos : 1 ≤ J
  cap : J ≤ 2^w
  inp : ∀ i j, near w (U i j)

def work (n s : ℕ) := n+s+boxExp n s+1
lemma box_pos (n β : ℕ) : 1 ≤ box n β := by
  cases n with
  | zero => simp [box]
  | succ n => change 0 < _;unfold box;positivity

lemma room (B : Mat n) (σ : Equiv.Perm (Fin n)) :
    Room (companionAt B σ) (box n (maxAbs B)) (work n (maxAbs B).size) := by
  refine ⟨by unfold work;omega,box_pos _ _,(box_le _ _).trans (Nat.pow_le_pow_right (by decide) ?_),?_⟩
  · unfold work;omega
  intro i j
  have t := (DecideW.abs_companionAt_le B σ i j).trans (Int.ofNat_le.mpr (SelC.betaW_le_two_pow B))
  rw [Int.natCast_pow] at t
  exact near.mono (u := (maxAbs B).size) t (by unfold work;omega)

lemma room_col (r : Room U J w) (hb : inBox J b) (i : Fin n) : fits w (b.X i) := by
  simp only [inBox,decide_eq_true_eq] at hb
  intro j;apply (hb i j).trans;exact_mod_cast r.cap

lemma contact (r : Room U J w) (hb : inBox J b) (i j : Fin n) :
    near (5*w+1) (b.contact U i j) := by
  have hs (k l) : |(U+Uᵀ) k l| ≤ ((2^(w+1):ℕ):ℤ) := by
    rw [Int.natCast_pow];exact (r.inp k l).add (r.inp l k)
  have sm (k) : Small (2^w) (b.X k) := fun l => by
    rw [Int.natCast_pow];exact room_col r hb k l
  have h := bil_abs_le hs (sm i) (sm j)
  have nn : n ≤ 2^w := r.nle.trans Nat.lt_two_pow_self.le
  apply h.trans
  have eq : (2:ℤ)^(5*w+1) = ↑((2^w)*(2^w)*2^(w+1)*2^w*2^w:ℕ) := by push_cast;ring
  rw [eq];gcongr

lemma jump_size {sg : Query n} {x d : Vec n} {k : ℕ} (e : divide sg x d J = some k) : k ≤ 2*J := by
  unfold divide at e;dsimp only at e;split at e
  · rename_i h;cases e;omega
  · cases e

def Allowed (J : ℕ) (m : Move n) := ∀ k, m.act = .jump k → k ≤ 2*J
lemma chosen_size {sg : Query n} {m : Move n} {c : ℤ} (h : choose sg b c i j J = some m) : Allowed J m := by
  by_cases neg : c < 0
  · simp [choose,neg] at h
  by_cases z : c = 0
  · simp [choose,z] at h;subst m;simp [Allowed]
  cases sh : shorter sg b c i j with
  | none => simp [choose,neg,z,sh] at h
  | some xy =>
    rcases xy with ⟨x,y⟩
    by_cases t : sg (b.X y - c • b.X x) = -1
    · by_cases p : c = 2
      · subst c;cases hd : divide sg (b.X x) (b.X y - b.X x) J with
        | none => simp only [choose,if_neg neg,if_neg z,sh,bind,pure,Option.bind,if_pos t,if_true,hd,reduceCtorEq] at h
        | some q =>
          simp only [choose,if_neg neg,if_neg z,sh,bind,pure,Option.bind,if_pos t,if_true,hd,Option.some.injEq] at h;subst m;intro k e;cases e;exact jump_size hd
      · simp only [choose,if_neg neg,if_neg z,sh,bind,pure,Option.bind,if_pos t,if_neg p,Option.some.injEq] at h;subst m;simp [Allowed]
    · simp only [choose,if_neg neg,if_neg z,sh,bind,pure,Option.bind,if_neg t,Option.some.injEq] at h;subst m;simp [Allowed]

lemma small_coeff (r : Room U J w) (hb : inBox J b) (m : Move n) (k : Allowed J m) :
    let v := m.act.coeffs (b.contact U m.x m.y)
    near (5*w+3) v.1 ∧ near (5*w+3) v.2.1 ∧ near (5*w+3) v.2.2.1 ∧ near (5*w+3) v.2.2.2.1 := by
  have hc := (contact r hb m.x m.y).mono (v := 5*w+3) (by omega)
  have h1 := near.one (5*w+3)
  have h0 : near (5*w+3) 0 := by rw [near,abs_zero];positivity
  cases e : m.act with
  | sub => exact ⟨h1,h0,hc.neg,h1⟩
  | flip => exact ⟨h1,h0,hc,h1.neg⟩
  | jump l =>
    have hk : near (w+1) l := by
      rw [near,abs_of_nonneg (by positivity),pow_succ,mul_comm];exact_mod_cast (k _ e).trans (Nat.mul_le_mul_left 2 r.cap)
    have ht : near (w+1) 2 := by rw [near,abs_of_nonneg (by norm_num),pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n := w)]
    have p := (hk.add (near.one _)).mono (v := 5*w+3) (by omega)
    exact ⟨p,hk.neg.mono (by omega),(hk.neg.sub ht).mono (by omega),p⟩

/-- Includes a candidate which will immediately fail `inBox`. -/
theorem proposal (r : Room U J w) (hb : inBox J b) {m : Move n} (k : Allowed J m)
    {d : Basis n} (hs : step U b m = some d) (i : Fin n) : fits (6*w+4) (d.X i) := by
  unfold step at hs;split at hs
  · cases hs
    obtain ⟨p,q,t,u⟩ := small_coeff r hb m k
    have sm := room_col r hb
    intro j
    simp only [Basis.perform,DyadicDescent.crossT,Function.update_apply]
    split_ifs
    · exact ((t.mul (sm _ j)).add (u.mul (sm _ j))).mono (by omega)
    · exact ((p.mul (sm _ j)).add (q.mul (sm _ j))).mono (by omega)
    · exact (sm _ j).mono (by omega)
  · cases hs
end QuiverMutation.Plane.Bit
