import QuiverMutation.Plane.Laurent.Branch
/-! Interface from the executable rational classification to integral forms. -/
namespace QuiverMutation.Plane.Laurent
open Matrix
variable {n : ℕ} {A : Mat n}

def ratM (A : Mat n) : RatMat n := fun i j => (A i j : ℚ)
def ratV (x : Vec n) : RatVec n := fun i => (x i : ℚ)

def branch (A : Mat n) := classify n (ratM A) Finset.univ

lemma scaled (x : RatVec n) : ∃ (d : ℚ) (v : Vec n), 0 < d ∧ ratV v = d • x := by
  let D := ∏ i, (x i).den
  have hd : 0 < D := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (Rat.den_ne_zero _)
  have f (i) : ∃ z : ℤ, (z:ℚ) = (D:ℚ)*x i := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
    change D = _ at hk
    refine ⟨(x i).num * k,?_⟩
    have h := Rat.num_div_den (x i)
    have hn : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_ne_zero _
    rw [hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,(div_eq_iff hn).mp h];ring
  choose v hv using f
  exact ⟨D,v,by exact_mod_cast hd,funext hv⟩

lemma form_rat (A : Mat n) (v : Vec n) : form (ratM A) (ratV v) = (bil A v v:ℚ) := by
  simp [form,bil,ratM,ratV,mulVec,dotProduct]
lemma form_scale (A : RatMat n) (x : RatVec n) (d : ℚ) : form A (d • x) = d^2 * form A x := by
  rw [form,mulVec_smul,smul_dotProduct,dotProduct_smul,form,smul_eq_mul,smul_eq_mul];ring

lemma positive_iff : Positive (ratM A) Finset.univ ↔ IsPSD A := by
  constructor
  · intro h x;have := h (ratV x) (by simp [On]);rw [form_rat] at this;exact_mod_cast this
  · intro h x _
    obtain ⟨d,v,hd,e⟩ := scaled x
    have H : 0 ≤ (bil A v v:ℚ) := by exact_mod_cast h v
    rw [←form_rat,e,form_scale] at H;exact nonneg_of_mul_nonneg_right H (by positivity)

lemma scaled_null {x : RatVec n} (hx : form (ratM A) x = 0) :
    ∃ (d : ℚ) (v : Vec n), 0 < d ∧ ratV v = d • x ∧ bil A v v = 0 := by
  obtain ⟨d,v,hd,e⟩ := scaled x
  have z : (bil A v v:ℚ) = 0 := by rw [←form_rat,e,form_scale,hx,mul_zero]
  exact ⟨d,v,hd,e,by exact_mod_cast z⟩

lemma thin_of_rad (s : ∀ i j, A i j = A j i) (ps : IsPSD A) {v : Fin n} (rad : RadAt A v) :
    Thin (ratM A) Finset.univ := by
  intro x y _ _ hx hy i _ j _
  obtain ⟨a,u,ha,ex,zu⟩ := scaled_null hx
  obtain ⟨b,w,hb,ey,zw⟩ := scaled_null hy
  have det : u i * w j = u j * w i := by
    by_cases un : u = 0
    · simp [un]
    have nz := rad u un zu
    have e := RadAt.prop s ps rad zu zw
    have hi := congrFun e i;have hj := congrFun e j
    simp only [Pi.smul_apply,smul_eq_mul] at hi hj
    apply mul_left_cancel₀ nz
    linear_combination u j * hi - u i * hj
  have dt : ratV u i * ratV w j = ratV u j * ratV w i := by unfold ratV;exact_mod_cast det
  rw [ex,ey] at dt
  simp only [Pi.smul_apply,smul_eq_mul] at dt
  apply mul_left_cancel₀ (mul_pos ha hb).ne';linear_combination dt

lemma detects_rad {v : Option (Fin n)} (d : Detects (ratM A) Finset.univ v)
    (i : Fin n) (h : ∀ j ∈ v, j = i) : RadAt A i := by
  intro x nz form0 xi
  have e := d.2 (ratV x) (by simp [On]) (by rw [form_rat,form0];simp)
    (fun j hj => by rw [h j hj];simp [ratV,xi])
  apply nz;ext j;have := congrFun e j;simpa [ratV] using this

lemma branch_spec (s : ∀ i j, A i j = A j i) : Outcome (ratM A) Finset.univ (branch A) :=
  classify_spec _ _ _ (by simp) (by intro i j;simp only [ratM,s i j])

lemma branch_wild (s : ∀ i j, A i j = A j i) (neg : ¬IsPSD A) : branch A = .wild := by
  have h := branch_spec s
  cases e : branch A with
  | wild => rfl
  | regular v => rw [e] at h;exact (neg (positive_iff.mp h.1)).elim
  | excess => rw [e] at h;exact (neg (positive_iff.mp h.1)).elim

lemma branch_regular (s : ∀ i j, A i j = A j i) (ps : IsPSD A) {v : Fin n} (rad : RadAt A v)
    (i : Fin n) : ∃ w, branch A = .regular w ∧ RadAt A (w.getD i) := by
  have h := branch_spec s
  cases e : branch A with
  | wild => rw [e] at h;exact (h (positive_iff.mpr ps)).elim
  | excess => rw [e] at h;exact (h.2 (thin_of_rad s ps rad)).elim
  | regular w =>
    rw [e] at h
    exact ⟨w,rfl,detects_rad h.2 _ (by cases w <;> simp)⟩
end QuiverMutation.Plane.Laurent
