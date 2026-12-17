import QuiverMutation.UnitAlgoComplete

/-! Exact Schur complements on the remaining vertices. A null vector can
be extended through a positive pivot uniquely. We only need existence and
preservation of the coordinates off the pivot. -/
namespace QuiverMutation.Plane.Laurent
open Matrix
abbrev RatMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev RatVec (n : ℕ) := Fin n → ℚ
variable {n : ℕ} {A : RatMat n} {P : Finset (Fin n)} {p : Fin n}

def form (A : RatMat n) (x : RatVec n) := x ⬝ᵥ A *ᵥ x
def On (P : Finset (Fin n)) (x : RatVec n) := ∀ i, i ∉ P → x i = 0
def Positive (A : RatMat n) (P : Finset (Fin n)) := ∀ x, On P x → 0 ≤ form A x

def Thin (A : RatMat n) (P : Finset (Fin n)) := ∀ x y, On P x → On P y →
    form A x = 0 → form A y = 0 → ∀ i ∈ P, ∀ j ∈ P, x i * y j = x j * y i

def Detects (A : RatMat n) (P : Finset (Fin n)) (v : Option (Fin n)) :=
  (∀ i ∈ v, i ∈ P) ∧ ∀ x, On P x → form A x = 0 → (∀ i ∈ v, x i = 0) → x = 0

def cache (A : RatMat n) : RatMat n :=
  let t := List.ofFn (fun i => List.ofFn fun j => A i j)
  fun i j => (t.getD i.val []).getD j.val 0
@[simp] lemma cache_eq (A : RatMat n) : cache A = A := by
  ext i j; simp [cache,List.getD_eq_getElem?_getD]

def schur (A : RatMat n) (p : Fin n) : RatMat n :=
  cache (fun i j => A i j - A i p * A p j / A p p)

lemma schur_sym (s : ∀ i j, A i j = A j i) (p : Fin n) (i j) : schur A p i j = schur A p j i := by
  unfold schur;rw [cache_eq];rw [s i j,s i p,s p j,mul_comm (A p i)]

lemma schur_form (s : ∀ i j, A i j = A j i) (x : RatVec n) (p : Fin n) :
    form (schur A p) x = form A x - ((A *ᵥ x) p)^2 / A p p := by
  have sum : ∑ i, x i * A i p = (A *ᵥ x) p := by
    apply Finset.sum_congr rfl;intro i _;rw [s i p,mul_comm]
  have eq : schur A p *ᵥ x = A *ᵥ x - ((A *ᵥ x) p / A p p) • (fun i => A i p) := by
    ext i;unfold schur;rw [cache_eq]
    simp only [mulVec,dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
      Finset.sum_div,Finset.sum_mul]
    congr 1;apply Finset.sum_congr rfl; intro j _;ring
  rw [form,eq,dotProduct_sub,dotProduct_smul,smul_eq_mul,form]
  change _ - _ * (∑ i, x i * A i p) = _;rw [sum];ring

def e (p : Fin n) : RatVec n := Pi.single p 1
lemma e_val (i j : Fin n) : e i j = if j = i then 1 else 0 := by simp [e,Pi.single_apply]
lemma e_on (mem : p ∈ P) : On P (e p) := fun i hi => by rw [e_val,if_neg (by rintro rfl;contradiction)]
lemma e_form (A : RatMat n) (i : Fin n) : form A (e i) = A i i := by
  simp [form,e]

lemma expand (s : ∀ i j, A i j = A j i) (x : RatVec n) (p : Fin n) (a : ℚ) :
    form A (x + a • e p) = form A x + 2*a*(A *ᵥ x) p + a^2*A p p := by
  have u : x ⬝ᵥ A *ᵥ e p = (A *ᵥ x) p := by
    rw [e,mulVec_single_one]
    simp only [dotProduct,mulVec,col_apply]
    apply Finset.sum_congr rfl;intro i _;rw [s i p,mul_comm]
  have v : e p ⬝ᵥ A *ᵥ x = (A *ᵥ x) p := by simp [e]
  rw [form,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_smul,dotProduct_smul,u,v,show e p ⬝ᵥ A *ᵥ e p = _ from e_form A p]
  simp only [form,smul_eq_mul];ring

lemma lift (s : ∀ i j, A i j = A j i) (mem : p ∈ P) (hp : 0 < A p p)
    {x : RatVec n} (hx : On (P.erase p) x) :
    ∃ y, On P y ∧ form A y = form (schur A p) x ∧ ∀ i, i ≠ p → y i = x i := by
  let a := -(A *ᵥ x) p / A p p
  refine ⟨x + a • e p,fun i hi => ?_,?_,fun i hi => ?_⟩
  · have h := hx i (fun m => hi (Finset.mem_of_mem_erase m))
    simp [h,e_on mem i hi]
  · rw [expand s,schur_form s];unfold a;field_simp;ring
  · simp [e_val,hi]

lemma eliminate (s : ∀ i j, A i j = A j i) (_mem : p ∈ P) (hp : 0 < A p p)
    {x : RatVec n} (hx : On P x) :
    ∃ y, On (P.erase p) y ∧ form A x = form (schur A p) y + ((A *ᵥ x) p)^2 / A p p ∧
      (∀ i, i ≠ p → y i = x i) ∧ (y = 0 → (A *ᵥ x) p = 0 → x = 0) := by
  let y := x + (-x p) • e p
  have keep (i) (hi : i ≠ p) : y i = x i := by simp [y,e_val,hi]
  have ay : (A *ᵥ y) p = (A *ᵥ x) p + (-x p) * A p p := by
    rw [show y = _ from rfl,mulVec_add,mulVec_smul,e,mulVec_single_one]; rfl
  refine ⟨y,fun i hi => ?_,?_,keep,?_⟩
  · by_cases eq : i = p
    · simp [y,eq,e_val]
    · rw [keep i eq];exact hx i (fun m => hi (Finset.mem_erase.mpr ⟨eq,m⟩))
  · rw [schur_form s,ay];unfold y;rw [expand s];field_simp;ring
  · intro z w;rw [z,mulVec_zero,Pi.zero_apply,w,zero_add] at ay
    have h := neg_eq_zero.mp ((mul_eq_zero.mp ay.symm).resolve_right hp.ne')
    simpa [y,h] using z

lemma schur_pos (s : ∀ i j, A i j = A j i) (mem : p ∈ P) (hp : 0 < A p p) :
    Positive A P ↔ Positive (schur A p) (P.erase p) := by
  constructor
  · intro h x hx;obtain ⟨y,hy,eq,_⟩ := lift s mem hp hx;rw [←eq];exact h y hy
  · intro h x hx;obtain ⟨y,hy,eq,_⟩ := eliminate s mem hp hx;rw [eq];exact add_nonneg (h y hy) (by positivity)

lemma schur_thin (s : ∀ i j, A i j = A j i) (mem : p ∈ P) (hp : 0 < A p p) (h : Thin A P) :
    Thin (schur A p) (P.erase p) := by
  intro x y hx hy zx zy i hi j hj
  obtain ⟨x',hx',ex,kx⟩ := lift s mem hp hx
  obtain ⟨y',hy',ey,ky⟩ := lift s mem hp hy
  obtain ⟨ip,hi'⟩ := Finset.mem_erase.mp hi
  obtain ⟨jp,hj'⟩ := Finset.mem_erase.mp hj
  have := h x' y' hx' hy' (ex.trans zx) (ey.trans zy) i hi' j hj'
  rwa [kx i ip,kx j jp,ky i ip,ky j jp] at this

lemma schur_detect (s : ∀ i j, A i j = A j i) (mem : p ∈ P) (hp : 0 < A p p)
    {v : Option (Fin n)} (h : Positive (schur A p) (P.erase p)) (d : Detects (schur A p) (P.erase p) v) :
    Detects A P v := by
  refine ⟨fun i hi => Finset.mem_of_mem_erase (d.1 i hi),fun x hx zx xv => ?_⟩
  obtain ⟨y,hy,eq,keep,back⟩ := eliminate s mem hp hx
  have q := h y hy
  have u : 0 ≤ ((A *ᵥ x) p)^2 / A p p := by positivity
  have w : (A *ᵥ x) p = 0 := by
    by_contra bad;have : 0 < ((A *ᵥ x) p)^2 / A p p := div_pos (sq_pos_of_ne_zero bad) hp;linarith
  exact back (d.2 _ hy (by linarith) (fun i hi => (keep i (Finset.mem_erase.mp (d.1 i hi)).1).trans (xv i hi))) w
end QuiverMutation.Plane.Laurent
