import QuiverMutation.Irrational.Loops

/-!
# Counterexample to rationality of the persistent nonnegative kernel cone

`Persistent.B` is a ten-vertex, all-even ordinary quiver. It has no genuine
labelled loops, but the cone `Kinf B` of real gradings which remain nonnegative
after every mutation word is an irrational ray. The complete writeup is in
`docs/mutation-equivalence/orbit/IRRATIONAL.md`.
-/
namespace Persistent
open Matrix Tang Restoring QuiverMutation QuiverMutation.PolyArea
noncomputable section

def Kinf {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (v : ι → ℝ) :=
  IsKerR A v ∧ ∀ (w : List ι) i, 0 ≤ rtransportSeq w A v i

def safe (a b : ℝ) := ∀ w, nn (walk ⟨C,sq a b⟩ w)
lemma safe0 {a b : ℝ} (hs : safe a b) : 0 ≤ a ∧ 0 ≤ b := ⟨hs [] 0, hs [] 1⟩
lemma safe_next {a b : ℝ} (hs : safe a b) : safe (4*b-a) (15*b-4*a) := by
  intro w; rw [← rot, ← app]; exact hs _

def fits (a b : ℝ) := safe a b ∧ safe (2*a-b) (a-2*b)
lemma fits_bounds {a b : ℝ} (hf : fits a b) : 0 ≤ a ∧ 0 ≤ b ∧ 2*b ≤ a :=
  ⟨(safe0 hf.1).1,(safe0 hf.1).2,sub_nonneg.mp (safe0 hf.2).2⟩
lemma fits_next {a b : ℝ} (hf : fits a b) : fits (4*b-a) (15*b-4*a) := by
  refine ⟨safe_next hf.1,?_⟩
  convert safe_next hf.2 using 1 <;> ring

lemma no_escape {a b : ℝ} (hf : fits a b) : a = α*b := by
  have bound : ∀ n : ℕ, ∃ c d, fits c d ∧ c ≤ a ∧ c-α*d=δ^n*(a-α*b) := by
    intro n; induction n with
    | zero => exact ⟨a,b,hf,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨c,d,h,hc,he⟩ := ih
      refine ⟨4*d-c,15*d-4*c,fits_next h,by linarith [(fits_bounds h).2.2],?_⟩
      rw [pow_succ',mul_assoc,← he]
      unfold α δ; linear_combination 4 * d * r2
  by_contra h
  have hpos : 0 < |a-α*b| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (4*a/|a-α*b|) (show 1 < δ by linarith [dgt])
  obtain ⟨c,d,hcd,hc,he⟩ := bound n
  have ht := (div_lt_iff₀ hpos).mp hn
  rw [← abs_of_pos (pow_pos (show 0 < δ by linarith [dgt]) n),← abs_mul,← he] at ht
  obtain ⟨hp,hq,hb⟩ := fits_bounds hcd
  apply not_le_of_gt ht; rw [abs_le]; unfold α; constructor <;> nlinarith [rhi,rlo]

lemma upper {v : I → ℝ} (hv : Kinf B v) : ∃ t : ℝ, 0 ≤ t ∧ v = t • init.v := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, v = z a b := ⟨_,_,ker_z hv.1⟩
  have hf : fits a b := by
    constructor
    · intro w i
      have ht := (prescribed (s:=⟨B,z a b⟩) al (mute_z _ _) w).1
      rw [left_z] at ht; rw [← ht]; exact hv.2 _ (left i)
    · intro w i
      have ht := (prescribed (s:=⟨B,z a b⟩) ar (mute_z _ _) w).1
      rw [right_z] at ht; rw [← ht]; exact hv.2 _ (right i)
  refine ⟨b,(fits_bounds hf).2.1,?_⟩
  rw [no_escape hf]; funext i; fin_cases i <;> simp [z,init] <;> ring

theorem ray (v : I → ℝ) : Kinf B v ↔ ∃ t : ℝ, 0 ≤ t ∧ v = t • init.v := by
  refine ⟨upper,?_⟩
  rintro ⟨t,ht,rfl⟩
  constructor
  · intro i
    have he := (z_ok α 1).ker i
    change ∑ j, (B i j : ℝ) * init.v j = 0 at he
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (↑(B _ _):ℝ) t,← Finset.mul_sum,he,mul_zero]
  · intro w i
    have hl := lin w B init.v init.v t 0
    simp only [zero_smul,add_zero] at hl
    rw [hl, Pi.smul_apply,smul_eq_mul]; exact mul_nonneg ht (survives w i)

lemma irr : Irrational α := by
  have hi : Irrational (Real.sqrt 3) := by simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  intro h
  obtain ⟨t,ht⟩ := h
  apply hi
  refine ⟨t-2,?_⟩; push_cast; rw [ht]; unfold α r; ring

theorem no_rat (q : I → ℚ) (hq : Kinf B (fun i => (q i : ℝ))) : q = 0 := by
  obtain ⟨t,_,ht⟩ := upper hq
  by_cases h : t = 0
  · subst t; rw [zero_smul] at ht
    funext i; exact_mod_cast (show (q i : ℝ) = 0 from congrFun ht i)
  apply False.elim; apply irr
  refine ⟨q 0/q 1,?_⟩
  rw [Rat.cast_div,show (q 0 : ℝ) = t * α from congrFun ht 0,
    show (q 1 : ℝ) = t * 1 from congrFun ht 1,mul_one]
  field_simp

/-- All ten vertices are mutable. No loop except elementary moves, but the
persistent cone is nonzero and contains no nonzero rational vector. -/
theorem counterexample : GIsSkew B ∧ (∀ i j, Even (B i j)) ∧
    (∀ w, gmutateSeq w B = B → Moves B w []) ∧
    (∃ v, v ≠ 0 ∧ Kinf B v) ∧ (∀ q : I → ℚ, Kinf B (fun i => (q i : ℝ)) → q = 0) := by
  refine ⟨skewB,evenB,unlooped,⟨init.v,?_,(ray _).mpr ⟨1,zero_le_one,by simp⟩⟩,no_rat⟩
  intro he; exact one_ne_zero (show (1:ℝ) = 0 from congrFun he 1)
end
end Persistent
#print axioms Persistent.ray
#print axioms Persistent.counterexample
