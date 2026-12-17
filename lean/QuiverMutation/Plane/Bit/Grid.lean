import QuiverMutation.Plane.Bit.PivotCost
import QuiverMutation.Plane.Bit.SpectralSize
/-! A common denominator for every intermediate in the Horner and Taylor
passes of the exact sign test. The bisection predicate may be arbitrary. -/
namespace QuiverMutation.Plane.Bit
open Laurent Matrix Exact
variable {k d b a s : ℕ} {x y : ℚ}

def Grid (k b : ℕ) (x : ℚ) := ∃ z : ℤ, near b z ∧ x = (z:ℚ)/2^k
lemma Grid.zero (k b) : Grid k b 0 := ⟨0,by simp [near],by simp⟩
lemma Grid.promote (h : Grid k b x) (e : b ≤ a) : Grid k a x := by
  obtain ⟨z,hz,eq⟩ := h;exact ⟨z,hz.mono e,eq⟩
lemma Grid.size (h : Grid k b x) (le : k ≤ b) : rsize x ≤ 2*(b+1) := by
  obtain ⟨z,hz,eq⟩ := h
  have en : x = (z:ℚ)/((2^k:ℤ):ℚ) := by push_cast;exact eq
  rw [en,two_mul];apply rsize_bound hz _ (by positivity)
  rw [near,abs_of_nonneg (by positivity)];exact pow_le_pow_right₀ (by decide) le
lemma Grid.add (h : Grid k b x) (g : Grid k b y) : Grid k (b+1) (x+y) := by
  obtain ⟨i,hi,rfl⟩ := h;obtain ⟨j,hj,rfl⟩ := g;exact ⟨i+j,hi.add hj,by rw [Int.cast_add,add_div]⟩
lemma Grid.neg (h : Grid k b x) : Grid k b (-x) := by
  obtain ⟨i,hi,rfl⟩ := h;exact ⟨-i,hi.neg,by rw [Int.cast_neg,neg_div]⟩
lemma Grid.mul (h : Grid k b x) (g : Grid d a y) : Grid (k+d) (b+a) (x*y) := by
  obtain ⟨i,hi,rfl⟩ := h;obtain ⟨j,hj,rfl⟩ := g;exact ⟨i*j,hi.mul hj,by rw [Int.cast_mul,pow_add,div_mul_div_comm]⟩
lemma grid_int {z : ℤ} (hz : near b z) (d : ℕ) : Grid d (b+d) z := by
  have h : near d ((2:ℤ)^d) := by simp [near]
  exact ⟨z*2^d,hz.mul h,by push_cast;field_simp⟩
lemma grid_one (le : k ≤ b) : Grid k b 1 := by
  have h := grid_int (near.one 0) k;norm_num at h;exact h.promote le
lemma Grid.double (h : Grid k b x) : Grid (k+1) (b+1) x := by
  simpa using h.mul (grid_one (le_refl 1))
lemma Grid.mid (h : Grid k b x) (g : Grid k b y) : Grid (k+1) (b+1) ((x+y)/2) := by
  obtain ⟨i,hi,e⟩ := h.add g;exact ⟨i,hi,by rw [e,pow_succ];ring⟩

lemma bisect_grid (t : ℚ → Bool) (f : ℕ) (h : Grid k b x) (g : Grid k b y) :
    Grid (k+f) (b+f) (bisect t x y f).1 ∧ Grid (k+f) (b+f) (bisect t x y f).2 := by
  induction f generalizing k b x y with
  | zero => exact ⟨h,g⟩
  | succ f ih =>
    rw [bisect,show k+f.succ = k+1+f by omega,show b+f.succ = b+1+f by omega]
    split
    · exact ih h.double (h.mid g)
    · exact ih (h.mid g) g.double

/-- `p` shares a denominator 2^k, its length and each numerator are bounded by b (bits). -/
structure GridList (k b : ℕ) (p : List ℚ) : Prop where
  len : p.length ≤ b
  mem : ∀ x ∈ p, Grid k b x
variable {p q : List ℚ}
lemma GridList.up (h : GridList k b p) (le : b ≤ a) : GridList k a p :=
  ⟨h.len.trans le,fun _ e => (h.mem _ e).promote le⟩
lemma GridList.cons (h : GridList k b p) : GridList k (b+1) (0::p) := by
  refine ⟨by simpa using h.len,?_⟩
  intro t e;rcases List.mem_cons.mp e with e|e
  · subst t;exact Grid.zero _ _
  · exact (h.mem t e).promote (by omega)
lemma GridList.add (h : GridList k b p) (g : GridList k b q) : GridList k (b+1) (LP.add p q) := by
  induction p generalizing q with
  | nil => simpa [LP.add] using g.up (Nat.le_succ _)
  | cons a p ih =>
    cases q with
    | nil => simpa [LP.add] using h.up (Nat.le_succ _)
    | cons c q =>
      have u := h.len;have v := g.len;simp only [List.length_cons] at u v
      obtain ⟨l,m⟩ := ih ⟨by omega,fun _ e => h.mem _ (List.mem_cons_of_mem _ e)⟩
        (q := q) ⟨by omega,fun _ e => g.mem _ (List.mem_cons_of_mem _ e)⟩
      have al : ∀ (p q : List ℚ), (LP.add p q).length ≤ max p.length q.length := by
        intro t;induction t with
        | nil => simp [LP.add]
        | cons a t it =>
          rintro (_|⟨b,u⟩)
          · simp [LP.add]
          · have := it u;simp only [LP.add,List.length_cons] at *;omega
      rw [LP.add];refine ⟨by rw [List.length_cons];have := al p q;omega,?_⟩
      intro t e;rcases List.mem_cons.mp e with e|e
      · subst t;exact (h.mem a (by simp)).add (g.mem c (by simp))
      · exact m _ e
lemma GridList.scale (h : GridList k b p) (g : Grid d a x) : GridList (d+k) (a+b) (LP.scale x p) := by
  refine ⟨by simp only [LP.scale,List.length_map];exact h.len.trans (by omega),?_⟩
  intro t e;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp e;exact g.mul (h.mem z hz)

/-- Multiplication by `[x,1]`: both products have the same denominator;
the two additions, even including the padded zero term, cost only O(1) bits. -/
lemma GridList.linear (h : GridList k b p) (g : Grid d a x) (le : d ≤ a) :
    GridList (d+k) (a+b+4) (LP.mul [x,1] p) := by
  have z : GridList (d+k) (a+b+1) [0] := ⟨by simp,by simp [Grid.zero]⟩
  have r := (((h.scale (grid_one le)).up (Nat.le_succ _)).add z).cons
  exact ((h.scale g).up (by omega : a+b ≤ a+b+1+1+1)).add r

def shiftW (l s b : ℕ) := s + l*(b+5)
lemma shift_size (g : Grid d b x) (le : d ≤ b) {p : Poly} (hp : Span s p) :
    GridList (d*p.length) (shiftW p.length s b) (LP.shift x (p.map (Int.cast : ℤ → ℚ))) ∧
    Grid (d*p.length) (shiftW p.length s b) (LP.eval x p) := by
  induction p with
  | nil => exact ⟨⟨by simp [LP.shift],by simp [LP.shift]⟩,Grid.zero _ _⟩
  | cons a p ih =>
    have v := hp.mag;rw [lnorm_cons] at v
    have l := hp.len;rw [List.length_cons] at l
    obtain ⟨f,h⟩ := ih ⟨by omega,by linarith [abs_nonneg a]⟩
    have e : near s a := by unfold near;linarith [Exact.lnorm_nonneg p]
    have m := Nat.mul_le_mul_right p.length le
    let r := b+shiftW p.length s b+4
    have u : Grid (d+d*p.length) r a :=
      (grid_int e _).promote (by unfold r shiftW;rw [Nat.mul_add,mul_comm p.length b];omega)
    have t : GridList (d+d*p.length) r [(a:ℚ)] :=
      ⟨by simp only [List.length_singleton];unfold r;omega,by simpa using u⟩
    rw [List.length_cons,Nat.mul_succ,add_comm (d*_)]
    have he : shiftW (p.length+1) s b = r+1 := by unfold r shiftW;rw [Nat.succ_mul];omega
    rw [he,List.map_cons,LP.shift,LP.eval,algebraMap_int_eq,Int.coe_castRingHom]
    exact ⟨t.add (f.linear g le),u.add ((g.mul h).promote (by unfold r;omega))⟩
end QuiverMutation.Plane.Bit
