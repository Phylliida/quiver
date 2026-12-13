import QuiverMutation.Irrational.GenSquare

/-! # The ten-vertex matrix `Bg m p` (IRRATIONAL.md §7)

Generalization of `Irrational/Blocks.lean`: two weight-`2m` cycles (controls `0..7`) and two
links `8, 9` with
`Q₁ = p(1-2m,1,-1,1,1,1,1,-1)`, `Q₂ = 2(-1,m,0,0,0,1,0,0)`, `F₁₂ = p`.
The kernel is `z m a b = (a,b,a,b, ma-b,a-mb,ma-b,a-mb, 0,0)`, and the contracting vector
survives every mutation word. The generic projection lemmas of `Blocks.lean` are reused. -/
namespace Persistent.Gen
open Matrix Tang QuiverMutation QuiverMutation.PolyArea
noncomputable section

/-- The generalized ten-vertex matrix (zero-based; `8, 9` are the links). -/
def Bg (m p : ℤ) : Mat 10 := !![
 0,2*m,0,-(2*m),0,0,0,0,-(p*(1-2*m)),2;
 -(2*m),0,2*m,0,0,0,0,0,-p,-(2*m);
 0,-(2*m),0,2*m,0,0,0,0,p,0;
 2*m,0,-(2*m),0,0,0,0,0,-p,0;
 0,0,0,0,0,2*m,0,-(2*m),-p,0;
 0,0,0,0,-(2*m),0,2*m,0,-p,-2;
 0,0,0,0,0,-(2*m),0,2*m,-p,0;
 0,0,0,0,2*m,0,-(2*m),0,p,0;
 p*(1-2*m),p,-p,p,p,p,p,-p,0,p;
 -2,2*m,0,0,0,2,0,0,-p,0]

lemma skewB (m p : ℤ) : GIsSkew (Bg m p) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Bg]
lemma evenB (m : ℤ) {p : ℤ} (hp : Even p) : ∀ i j, Even (Bg m p i j) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Bg, hp]

/-- The kernel parametrization. -/
def z (m : ℤ) (a b : ℝ) : I → ℝ := ![a,b,a,b,m*a-b,a-m*b,m*a-b,a-m*b,0,0]

lemma z_ok (m : ℤ) {p : ℤ} (hp : Even p) (a b : ℝ) : OK ⟨Bg m p,z m a b⟩ := by
  refine ⟨skewB m p,evenB m hp,?_⟩
  intro i; fin_cases i <;> simp [Bg,z,Fin.sum_univ_succ] <;> ring

lemma ker_z {m p : ℤ} (hm : m ≠ 0) (hp : p ≠ 0) {v : I → ℝ} (hv : IsKerR (Bg m p) v) :
    v = z m (v 0) (v 1) := by
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3; have h4 := hv 4
  have h5 := hv 5; have h6 := hv 6; have h7 := hv 7; have h8 := hv 8; have h9 := hv 9
  simp [Bg, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hpR : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  have e8 : v 8 = 0 := by
    have : (p:ℝ) * v 8 = 0 := by linear_combination (-1/2:ℝ) * (h4 + h6)
    exact (mul_eq_zero.mp this).resolve_left hpR
  have e9 : v 9 = 0 := by
    have : (m:ℝ) * v 9 = 0 := by linear_combination (-1/2:ℝ) * (h1 + h3) - (p:ℝ) * e8
    exact (mul_eq_zero.mp this).resolve_left hmR
  have e2 : v 2 = v 0 := by
    have : (m:ℝ) * (v 0 - v 2) = 0 := by linear_combination (1/2:ℝ) * h3 + (p/2:ℝ) * e8
    have := (mul_eq_zero.mp this).resolve_left hmR; linarith
  have e3 : v 3 = v 1 := by
    have : (m:ℝ) * (v 3 - v 1) = 0 := by linear_combination (1/2:ℝ) * h2 - (p/2:ℝ) * e8
    have := (mul_eq_zero.mp this).resolve_left hmR; linarith
  have e7 : v 7 = v 5 := by
    have : (m:ℝ) * (v 5 - v 7) = 0 := by linear_combination (1/2:ℝ) * h4 + (p/2:ℝ) * e8
    have := (mul_eq_zero.mp this).resolve_left hmR; linarith
  have e6 : v 6 = v 4 := by
    have : (m:ℝ) * (v 4 - v 6) = 0 := by linear_combination (1/2:ℝ) * h7 - (p/2:ℝ) * e8
    have := (mul_eq_zero.mp this).resolve_left hmR; linarith
  have e4 : v 4 = m * v 0 - v 1 := by
    have : (p:ℝ) * (2 * (v 4 - (m * v 0 - v 1))) = 0 := by
      rw [e2, e3, e6, e7, e9] at h8; linear_combination h8
    have := (mul_eq_zero.mp this).resolve_left hpR; linarith
  have e5 : v 5 = v 0 - m * v 1 := by
    linear_combination (1/2:ℝ) * h9 + (p/2:ℝ) * e8
  funext i; fin_cases i <;> simp [z] <;> linarith

lemma al (m p : ℤ) : Apart (Bg m p) left := by
  have hr : ∀ j : I, ctrl j → j ∉ Set.range left → 4 ≤ j.val := by
    simp only [Set.mem_range, not_exists]; decide
  constructor
  · decide
  · intro i j hj ho
    have h4 := hr j hj ho
    have h8 : j.val < 8 := hj
    fin_cases i <;> fin_cases j <;> simp_all [Bg, left]
lemma ar (m p : ℤ) : Apart (Bg m p) right := by
  have hr : ∀ j : I, ctrl j → j ∉ Set.range right → j.val < 4 := by
    simp only [Set.mem_range, not_exists]; decide
  constructor
  · decide
  · intro i j hj ho
    have h4 := hr j hj ho
    fin_cases i <;> fin_cases j <;> simp_all [Bg, right]
lemma bl (m p : ℤ) : (Bg m p).submatrix left left = Cg m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bg, Cg, left]
lemma br (m p : ℤ) : (Bg m p).submatrix right right = Cg m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bg, Cg, right]

lemma no_link_isolated {A : Mat 10} (hA : ∀ i : I, ¬ctrl i → ∃ j, ctrl j ∧ A i j ≠ 0)
    {w : List I} (hw : On ctrl w) (k : I) (hk : ¬ctrl k) :
    ∃ j, ctrl j ∧ gmutateSeq w A k j ≠ 0 := by
  induction w using List.reverseRecOn with
  | nil => rw [gmutateSeq_nil]; exact hA k hk
  | append_singleton w i ih =>
    obtain ⟨j,hj,hne⟩ := ih (fun l hl => hw l (by simp [hl]))
    have hi := hw i (by simp)
    rw [gmutateSeq_append,gmutateSeq_cons,gmutateSeq_nil]
    by_cases e : gmutateSeq w A k i = 0
    · exact ⟨j,hj,by rw [gmutate_row_of_zero (show i ≠ k by rintro rfl; contradiction) e]; exact hne⟩
    · exact ⟨i,hi,by simpa using e⟩

lemma links_B {m p : ℤ} (hp : p ≠ 0) : ∀ i : I, ¬ctrl i → ∃ j, ctrl j ∧ Bg m p i j ≠ 0 := by
  intro i hi
  have : i = 8 ∨ i = 9 := by
    unfold ctrl at hi; rcases i with ⟨i,hi'⟩; simp only [Fin.ext_iff]; simp at hi ⊢; omega
  rcases this with rfl|rfl
  · exact ⟨1, by decide, by simpa [Bg] using hp⟩
  · exact ⟨0, by decide, by simp [Bg]⟩

/-- The initial state: the contracting vector `z(α,1)`. -/
def init (m p : ℤ) : RS I := ⟨Bg m p,z m (ag m) 1⟩
lemma mute_z (m : ℤ) (a b : ℝ) : mute (z m a b) := by
  intro i hi; fin_cases i <;> simp_all [ctrl,z]
lemma left_z (m p : ℤ) (a b : ℝ) : cut ⟨Bg m p,z m a b⟩ left = ⟨Cg m,sq a b⟩ := by
  unfold cut; rw [bl]; congr 1; funext i; fin_cases i <;> rfl
lemma right_z (m p : ℤ) (a b : ℝ) :
    cut ⟨Bg m p,z m a b⟩ right = ⟨Cg m,sq (m*a-b) (a-m*b)⟩ := by
  unfold cut; rw [br]; congr 1; funext i; fin_cases i <;> rfl

variable {m p : ℤ} (hm : 2 ≤ m) (hp : 2*m < p) (hpe : Even p)
include hm

lemma control_pos {w : List I} (hw : On ctrl w) : ∀ i, ctrl i → 0 < (walk (init m p) w).v i := by
  have hl : ∀ j, 0 < (walk (init m p) w).v (left j) := by
    obtain ⟨u,hu⟩ := project (s:=init m p) (al m p) (mute_z _ _ _) hw
    unfold init at hu; rw [left_z] at hu
    intro j; change 0 < (cut (walk (init m p) w) left).v j; unfold init; rw [hu]
    exact sq_pos hm _ _
  have hr : ∀ j, 0 < (walk (init m p) w).v (right j) := by
    obtain ⟨u,hu⟩ := project (s:=init m p) (ar m p) (mute_z _ _ _) hw
    have r2' := r2 hm
    have he : sq (m*ag m-1) (ag m-m*1) = rg m • sq (ag m) 1 + (0:ℝ) • sq (ag m) 1 := by
      funext j; fin_cases j <;> simp [sq,ag] <;> nlinarith
    unfold init at hu; rw [right_z,he] at hu
    intro j; change 0 < (cut (walk (init m p) w) right).v j; unfold init; rw [hu]
    change 0 < rtransportSeq u (Cg m) _ j
    rw [lin,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul]
    exact mul_pos (rpos hm) (sq_pos hm _ _)
  intro i hi
  rcases (show ∀ i, ctrl i → (∃ j, left j=i) ∨ ∃ j, right j=i by decide) i hi with
    ⟨j,rfl⟩|⟨j,rfl⟩
  · exact hl _
  · exact hr _

include hp hpe
lemma live_init (w : List I) (hw : On ctrl w) : Live ctrl (walk (init m p) w) := by
  have hpos := control_pos (p:=p) hm hw
  have hz := mute_walk (s:=init m p) (mute_z _ _ _) hw
  have hnn : nn (walk (init m p) w) := by
    intro i; by_cases he : ctrl i
    · exact (hpos i he).le
    · exact (hz i he).ge
  refine ⟨hpos,fun i hi => ⟨hz i hi,?_⟩⟩
  obtain ⟨j,hj,hne⟩ := no_link_isolated (links_B (m:=m) (p:=p) (by omega)) hw i hi
  exact lt_of_lt_of_le (mul_pos (by norm_num) (hpos j hj))
    (lower (ok_walk (z_ok m hpe _ _) w) hnn hne)

/-- The contracting vector stays nonnegative under every mutation word. -/
theorem survives (w : List I) : nn (walk (init m p) w) :=
  (lifting (z_ok m hpe _ _) (live_init hm hp hpe) w).1

end
end Persistent.Gen
