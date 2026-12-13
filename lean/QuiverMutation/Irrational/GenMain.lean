import QuiverMutation.Irrational.GenLoops

/-!
# Every real quadratic field occurs (IRRATIONAL.md §7)

For `m ≥ 2`, even `p > 2m`, the ten-vertex all-even matrix `Bg m p` has no genuine labelled
loops, and its persistent cone `Kinf (Bg m p)` is the ray through `z(α,1)`, `α = m + √(m²-1)`.
Hence it has no nonzero rational point. If `m² - D k² = 1` (Pell), the projective coordinates of
every nonzero point of the ray generate `ℚ(√D)`. Distinct `p` give mutation-inequivalent
matrices: the property "some row is divisible by `d`" is invariant under mutation and
relabelling, and the largest such `d` is `p`.
-/
namespace Persistent.Gen
open Matrix Tang Restoring QuiverMutation QuiverMutation.PolyArea
noncomputable section

variable {m p : ℤ}

def safe (m : ℤ) (a b : ℝ) := ∀ w, nn (walk ⟨Cg m,sq a b⟩ w)
lemma safe0 {a b : ℝ} (hs : safe m a b) : 0 ≤ a ∧ 0 ≤ b := ⟨hs [] 0, hs [] 1⟩
lemma safe_next (hm : 0 < m) {a b : ℝ} (hs : safe m a b) :
    safe m (2*m*b-a) ((4*m^2-1)*b-2*m*a) := by
  intro w; rw [← rot hm, ← app]; exact hs _

def fits (m : ℤ) (a b : ℝ) := safe m a b ∧ safe m (m*a-b) (a-m*b)
lemma fits_bounds {a b : ℝ} (hf : fits m a b) : 0 ≤ a ∧ 0 ≤ b ∧ m*b ≤ a :=
  ⟨(safe0 hf.1).1,(safe0 hf.1).2,sub_nonneg.mp (safe0 hf.2).2⟩
lemma fits_next (hm : 0 < m) {a b : ℝ} (hf : fits m a b) :
    fits m (2*m*b-a) ((4*m^2-1)*b-2*m*a) := by
  refine ⟨safe_next hm hf.1,?_⟩
  have h := safe_next hm hf.2
  have e1 : (m:ℝ)*(2*m*b-a) - ((4*m^2-1)*b-2*m*a) = 2*m*(a-m*b) - (m*a-b) := by ring
  have e2 : (2*m*b-a) - m*((4*m^2-1)*b-2*m*a) = (4*m^2-1)*(a-m*b) - 2*m*(m*a-b) := by ring
  rw [e1, e2]; exact h

/-- The growth argument: `a - αb` expands by `α²` under `T`, while the sign restrictions on
both squares keep it bounded. -/
lemma no_escape (hm : 2 ≤ m) {a b : ℝ} (hf : fits m a b) : a = ag m*b := by
  have hm0 : (0:ℤ) < m := by omega
  have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hr := r2 hm; have hrp := rpos hm; have hrl := rlt hm
  have bound : ∀ n : ℕ, ∃ c d, fits m c d ∧ c ≤ a ∧ c-ag m*d=(ag m^2)^n*(a-ag m*b) := by
    intro n; induction n with
    | zero => exact ⟨a,b,hf,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨c,d,h,hc,he⟩ := ih
      obtain ⟨_,_,hb⟩ := fits_bounds h
      refine ⟨2*m*d-c,(4*m^2-1)*d-2*m*c,fits_next hm0 h,by linarith,?_⟩
      rw [show (ag m^2)^(n+1)*(a-ag m*b) = ag m^2*((ag m^2)^n*(a-ag m*b)) by ring, ← he]
      unfold ag; linear_combination (-c + (3*m + rg m)*d) * hr
  by_contra h
  have hpos : 0 < |a-ag m*b| := abs_pos.mpr (sub_ne_zero.mpr h)
  have hag : 1 < ag m^2 := by have := agt hm; nlinarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*a/|a-ag m*b|) hag
  obtain ⟨c,d,hcd,hc,he⟩ := bound n
  have ht := (div_lt_iff₀ hpos).mp hn
  rw [← abs_of_pos (pow_pos (show 0 < ag m^2 by linarith) n),← abs_mul,← he] at ht
  obtain ⟨hp,hq,hb⟩ := fits_bounds hcd
  have hrd : rg m * d ≤ m * d := mul_le_mul_of_nonneg_right hrl.le hq
  apply not_le_of_gt ht; rw [abs_le]; unfold ag; constructor <;> nlinarith

lemma upper (hm : 2 ≤ m) (hp : 2*m < p) {v : I → ℝ} (hv : Kinf (Bg m p) v) :
    ∃ t : ℝ, 0 ≤ t ∧ v = t • (init m p).v := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, v = z m a b := ⟨_,_,ker_z (by omega) (by omega) hv.1⟩
  have hf : fits m a b := by
    constructor
    · intro w i
      have ht := (prescribed (s:=⟨Bg m p,z m a b⟩) (al m p) (mute_z _ _ _) w).1
      rw [left_z] at ht; rw [← ht]; exact hv.2 _ (left i)
    · intro w i
      have ht := (prescribed (s:=⟨Bg m p,z m a b⟩) (ar m p) (mute_z _ _ _) w).1
      rw [right_z] at ht; rw [← ht]; exact hv.2 _ (right i)
  refine ⟨b,(fits_bounds hf).2.1,?_⟩
  rw [no_escape hm hf]; funext i; fin_cases i <;> simp [z,init] <;> ring

/-- The persistent cone of `Bg m p` is exactly the ray through `z(α,1)`. -/
theorem ray (hm : 2 ≤ m) (hp : 2*m < p) (hpe : Even p) (v : I → ℝ) :
    Kinf (Bg m p) v ↔ ∃ t : ℝ, 0 ≤ t ∧ v = t • (init m p).v := by
  refine ⟨upper hm hp,?_⟩
  rintro ⟨t,ht,rfl⟩
  constructor
  · intro i
    have he := (z_ok m hpe (ag m) 1).ker i
    change ∑ j, (Bg m p i j : ℝ) * (init m p).v j = 0 at he
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (↑(Bg m p _ _):ℝ) t,← Finset.mul_sum,he,
      mul_zero]
  · intro w i
    have hl := lin w (Bg m p) (init m p).v (init m p).v t 0
    simp only [zero_smul,add_zero] at hl
    rw [hl, Pi.smul_apply,smul_eq_mul]; exact mul_nonneg ht (survives hm hp hpe w i)

lemma not_square (hm : 2 ≤ m) : ¬ IsSquare (m^2-1) := by
  rintro ⟨j,hj⟩
  have ha : |j| * |j| = m^2-1 := by rw [← abs_mul, ← hj, abs_of_nonneg (by nlinarith)]
  have h0 := abs_nonneg j
  rcases le_or_gt m |j| with h|h
  · nlinarith
  · have : |j| ≤ m-1 := by omega
    nlinarith

lemma irr (hm : 2 ≤ m) : Irrational (ag m) := by
  have hi : Irrational (rg m) := by
    unfold rg
    have := (irrational_sqrt_intCast_iff_of_nonneg (z:=m^2-1) (by nlinarith)).mpr (not_square hm)
    simpa using this
  intro h
  obtain ⟨t,ht⟩ := h
  apply hi
  refine ⟨t-m,?_⟩; push_cast; rw [ht]; unfold ag; ring

theorem no_rat (hm : 2 ≤ m) (hp : 2*m < p) (q : I → ℚ) (hq : Kinf (Bg m p) (fun i => (q i : ℝ))) :
    q = 0 := by
  obtain ⟨t,_,ht⟩ := upper hm hp hq
  by_cases h : t = 0
  · subst t; rw [zero_smul] at ht
    funext i; exact_mod_cast (show (q i : ℝ) = 0 from congrFun ht i)
  apply False.elim; apply irr hm
  refine ⟨q 0/q 1,?_⟩
  rw [Rat.cast_div,show (q 0 : ℝ) = t * ag m from congrFun ht 0,
    show (q 1 : ℝ) = t * 1 from congrFun ht 1,mul_one]
  field_simp

/-! ## The field of projective coordinates -/

open IntermediateField in
/-- With `m² - D k² = 1`, `k > 0`: `ℚ(α) = ℚ(√D)`. -/
lemma adjoin_ag {D k : ℤ} (hk : 0 < k) (hpell : m^2 - D*k^2 = 1) :
    ℚ⟮ag m⟯ = ℚ⟮Real.sqrt D⟯ := by
  have hrg : rg m = k * Real.sqrt D := by
    unfold rg
    have e : ((m:ℝ)^2 - 1) = (k:ℝ)^2 * D := by
      have : ((m^2 - 1 : ℤ) : ℝ) = ((D*k^2 : ℤ) : ℝ) := by congr 1; linarith
      push_cast at this; linarith
    have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk.le
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq hk']
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    rw [show ag m = (m:ℝ) + k * Real.sqrt D by unfold ag; rw [hrg]]
    exact add_mem (intCast_mem _ m) (mul_mem (intCast_mem _ k) (mem_adjoin_simple_self ℚ _))
  · rw [adjoin_simple_le_iff]
    rw [show Real.sqrt D = (ag m - m) / k by unfold ag; rw [hrg]; field_simp; ring]
    exact div_mem (sub_mem (mem_adjoin_simple_self ℚ _) (intCast_mem _ m)) (intCast_mem _ k)

open IntermediateField in
/-- The projective coordinates of a nonzero point of the ray generate `ℚ(α)`. -/
lemma adjoin_ray {t : ℝ} (ht : t ≠ 0) :
    adjoin ℚ (Set.range fun i => (t • (init m p).v) i / (t • (init m p).v) 1) = ℚ⟮ag m⟯ := by
  have hv : (fun i => (t • (init m p).v) i / (t • (init m p).v) 1) = z m (ag m) 1 := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, init]
    rw [show z m (ag m) 1 1 = 1 from rfl, mul_one, mul_div_cancel_left₀ _ ht]
  rw [hv]
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro _ ⟨i,rfl⟩
    have hα : ag m ∈ ℚ⟮ag m⟯ := mem_adjoin_simple_self ℚ _
    have hm : ((m:ℤ):ℝ) ∈ ℚ⟮ag m⟯ := intCast_mem _ m
    fin_cases i <;> simp only [z, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    all_goals first
      | exact hα
      | exact one_mem _
      | exact zero_mem _
      | exact sub_mem (mul_mem hm hα) (one_mem _)
      | exact sub_mem hα (mul_mem hm (one_mem _))
  · rw [adjoin_simple_le_iff]
    exact subset_adjoin ℚ _ ⟨0, rfl⟩

/-! ## Inequivalence for distinct `p` -/

/-- Some row consists of multiples of `d`. -/
def RowDvd (d : ℤ) (A : Mat 10) : Prop := ∃ i, ∀ j, d ∣ A i j

lemma dvd_corr (x y : ℤ) : x ∣ corr x y := by
  unfold corr pos
  rcases le_total 0 x with h|h
  · rw [max_eq_right (by omega : -x ≤ 0), max_eq_left h]; exact ⟨max y 0, by ring⟩
  · rw [max_eq_right h, max_eq_left (by omega : 0 ≤ -x)]; exact ⟨max (-y) 0, by ring⟩

lemma rowDvd_gmutate {d : ℤ} {A : Mat 10} (k : I) (h : RowDvd d A) : RowDvd d (gmutate k A) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun j => ?_⟩
  rw [gmutate_apply]; split
  · exact (dvd_neg).mpr (hi j)
  · exact dvd_add (hi j) ((hi k).trans (dvd_corr _ _))

lemma rowDvd_seq {d : ℤ} (ks : List I) {A : Mat 10} (h : RowDvd d A) :
    RowDvd d (gmutateSeq ks A) := by
  induction ks generalizing A with
  | nil => exact h
  | cons k ks ih => rw [gmutateSeq_cons]; exact ih (rowDvd_gmutate k h)

lemma rowDvd_relabel {d : ℤ} (π : Equiv.Perm I) {A : Mat 10} (h : RowDvd d (relabel π A)) :
    RowDvd d A := by
  obtain ⟨i,hi⟩ := h
  refine ⟨π i,fun j => ?_⟩
  have := hi (π.symm j); simpa [relabel] using this

lemma rowDvd_transfer {d : ℤ} {A A' : Mat 10} (he : MutEquiv A A') (h : RowDvd d A) :
    RowDvd d A' := by
  obtain ⟨ks,π,hk⟩ := he
  apply rowDvd_relabel π
  rw [← hk, mutateSeq_eq_gmutateSeq]; exact rowDvd_seq ks h

lemma rowDvd_B (m p : ℤ) : RowDvd p (Bg m p) := by
  refine ⟨8,fun j => ?_⟩
  fin_cases j <;> simp [Bg]

lemma not_rowDvd (hm : 2 ≤ m) (hp : 2*m < p) {d : ℤ} (hd : p < d) : ¬ RowDvd d (Bg m p) := by
  rintro ⟨i,hi⟩
  have key : ∀ e : ℤ, e ≠ 0 → |e| ≤ p → d ∣ e → False := by
    intro e he hle hde
    have := Int.le_of_dvd (abs_pos.mpr he) ((dvd_abs _ _).mpr hde)
    omega
  fin_cases i
  · exact key 2 (by norm_num) (by norm_num; omega) (by simpa [Bg] using hi 9)
  · exact key (-(2*m)) (by omega) (by rw [abs_neg, abs_of_pos (by omega)]; omega)
      (by simpa [Bg] using hi 0)
  · exact key (2*m) (by omega) (by rw [abs_of_pos (by omega)]; omega) (by simpa [Bg] using hi 3)
  · exact key (2*m) (by omega) (by rw [abs_of_pos (by omega)]; omega) (by simpa [Bg] using hi 0)
  · exact key (2*m) (by omega) (by rw [abs_of_pos (by omega)]; omega) (by simpa [Bg] using hi 5)
  · exact key (-2) (by norm_num) (by norm_num; omega) (by simpa [Bg] using hi 9)
  · exact key (2*m) (by omega) (by rw [abs_of_pos (by omega)]; omega) (by simpa [Bg] using hi 7)
  · exact key (2*m) (by omega) (by rw [abs_of_pos (by omega)]; omega) (by simpa [Bg] using hi 4)
  · exact key p (by omega) (by rw [abs_of_pos (by omega)]) (by simpa [Bg] using hi 1)
  · exact key (-2) (by norm_num) (by norm_num; omega) (by simpa [Bg] using hi 0)

/-- Distinct `p` give mutation-inequivalent matrices (IRRATIONAL.md §7). -/
theorem inequivalent {m' p' : ℤ} (hm : 2 ≤ m) (hp : 2*m < p) (hm' : 2 ≤ m') (hp' : 2*m' < p')
    (he : MutEquiv (Bg m p) (Bg m' p')) : p = p' := by
  rcases lt_trichotomy p p' with h|h|h
  · exact (not_rowDvd hm hp h (rowDvd_transfer (MutEquiv.symm he) (rowDvd_B m' p'))).elim
  · exact h
  · exact (not_rowDvd hm' hp' h (rowDvd_transfer he (rowDvd_B m p))).elim

end
end Persistent.Gen
