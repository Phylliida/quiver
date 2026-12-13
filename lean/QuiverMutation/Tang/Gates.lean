import QuiverMutation.Tang.Normalize

/-!
# Gates: one marked vertex in a fully mutable quiver

See `docs/mutation-equivalence/orbit/GATES.md`. The parity marker, sign
independence of the gate test on positive integral gradings, and growth
between gates along nondecreasing runs. There are no restricted letters
in these definitions. The global termination question is separate.
-/

namespace Tang.Gates
open QuiverMutation Matrix
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
  {B : Matrix ι ι ℤ} {f k : ι} {p : ℤ} {x y : ι → ℤ}

/-- A scaled odd row. -/
def Mark (B : Matrix ι ι ℤ) (f : ι) (p : ℤ) : Prop :=
  ∀ i, i ≠ f → ∃ a : ℤ, Odd a ∧ B f i = p*a

def Heavy (B : Matrix ι ι ℤ) (f : ι) (p : ℤ) : Prop :=
  ∀ i, i ≠ f → p ≤ |B f i|

omit [DecidableEq ι] [Fintype ι] in
theorem Mark.heavy (hm : Mark B f p) (hp : 0 ≤ p) : Heavy B f p := by
  intro i hi
  obtain ⟨a,ha,he⟩ := hm i hi
  have ha0 : a ≠ 0 := by obtain ⟨r,hr⟩ := ha; omega
  rw [he, abs_mul, abs_of_nonneg hp]
  exact le_mul_of_one_le_right hp (Int.one_le_abs ha0)

omit [Fintype ι] in
theorem Mark.step (hm : Mark B f p) (hp : 0 ≤ p) (hev : ∀ i j, Even (B i j))
    (k : ι) : Mark (gmutate k B) f p := by
  intro i hi
  obtain ⟨a,ha,he⟩ := hm i hi
  by_cases hf : f = k ∨ i = k
  · exact ⟨-a, ha.neg, by rw [gmutate_apply, if_pos hf, he, mul_neg]⟩
  rw [not_or] at hf
  obtain ⟨b,_,hb⟩ := hm k (Ne.symm hf.1)
  refine ⟨a+corr b (B k i),ha.add_even ?_,?_⟩
  · rw [corr_eq]
    exact ((hev k i).mul_left _).add ((even_pos (hev k i).neg).mul_left _)
  · rw [gmutate_apply_of_ne hf.1 hf.2, he,hb, mul_add]
    have h := corr_mul_mul hp (show (0:ℤ) ≤ 1 by decide) b (B k i)
    simpa using h

omit [Fintype ι] in
theorem Mark.run (hm : Mark B f p) (hp : 0 ≤ p) (hev : ∀ i j, Even (B i j))
    (ks : List ι) : Mark (gmutateSeq ks B) f p := by
  induction ks generalizing B with
  | nil => exact hm
  | cons k ks ih =>
    apply ih (hm.step hp hev k)
    intro i j
    rw [gmutate_apply]
    split
    · exact (hev i j).neg
    · exact (hev i j).add (even_corr (hev i k))

def Weak (B : Matrix ι ι ℤ) : Prop :=
  ∃ x : ι → ℤ, B *ᵥ x = 0 ∧ (∀ i, 0 < x i) ∧ (∀ i, 2*x i ≤ budget B x i)

def delta (B : Matrix ι ι ℤ) (x : ι → ℤ) (f : ι) := budget B x f - 2*x f

omit [DecidableEq ι] in
theorem control_bound (hm : Heavy B f p) (hker : B *ᵥ x = 0) (hx : ∀ j, 0 ≤ x j)
    (hg : budget B x f ≤ 2*x f) (hk : k ≠ f) : p*x k ≤ 2*x f := by
  have h := abs_mul_le_budget (show (B *ᵥ x) f = 0 from congrFun hker f) hx k
  exact (mul_le_mul_of_nonneg_right (hm k hk) (hx k)).trans (h.trans hg)

omit [DecidableEq ι] in
theorem other_budget (hm : Heavy B f p) (hb : GIsSkew B) (hker : B *ᵥ x = 0)
    (hx : ∀ j, 0 ≤ x j) (hk : k ≠ f) : p*x f ≤ budget B x k := by
  have h := abs_mul_le_budget (show (B *ᵥ x) k = 0 from congrFun hker k) hx f
  rw [hb f k, abs_neg] at h
  exact (mul_le_mul_of_nonneg_right (hm k hk) (hx f)).trans h

omit [DecidableEq ι] in
private theorem nonzero (hm : Heavy B f p) (hp : 4 ≤ p) (hb : GIsSkew B) (hnw : ¬ Weak B)
    (hker : B *ᵥ x = 0) (hx : ∀ j, 0 < x j) : delta B x f ≠ 0 := by
  unfold delta
  intro h
  apply hnw
  refine ⟨x, hker,hx, fun k => ?_⟩
  by_cases hk : k = f
  · subst k; omega
  have hnn := fun j => (hx j).le
  have h1 := control_bound hm hker hnn (by omega) hk
  have h2 := other_budget hm hb hker hnn hk
  nlinarith [hx f, hx k]

omit [DecidableEq ι] in
private lemma delta_lin (a b : ℤ) :
    delta B (a • x + b • y) f = a*delta B x f + b*delta B y f := by
  have h : budget B (a • x + b • y) f = a*budget B x f + b*budget B y f := by
    simp only [budget, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intros; ring
  simp only [delta,h,Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

omit [DecidableEq ι] in
private lemma incompatible (hm : Heavy B f p) (hp : 4 ≤ p) (hb : GIsSkew B) (hnw : ¬ Weak B)
    (hkx : B *ᵥ x = 0) (hx : ∀ j, 0 < x j) (hky : B *ᵥ y = 0) (hy : ∀ j, 0 < y j)
    (h1 : delta B x f < 0) (h2 : 0 < delta B y f) : False := by
  let z := delta B y f • x + (-delta B x f) • y
  have hz : B *ᵥ z = 0 := by
    simp only [z, mulVec_add, mulVec_smul, hkx, hky, smul_zero, add_zero]
  have hpos : ∀ j, 0 < z j := by
    intro j
    exact add_pos (mul_pos h2 (hx j)) (mul_pos (neg_pos.mpr h1) (hy j))
  apply nonzero hm hp hb hnw hz hpos
  unfold z
  rw [delta_lin]; ring

omit [DecidableEq ι] in
/-- A positive kernel vector of either choice gives the same strict sign. -/
theorem same_side (hm : Heavy B f p) (hp : 4 ≤ p) (hb : GIsSkew B) (hnw : ¬ Weak B)
    (hkx : B *ᵥ x = 0) (hx : ∀ j, 0 < x j) (hky : B *ᵥ y = 0) (hy : ∀ j, 0 < y j) :
    (delta B x f < 0 ∧ delta B y f < 0) ∨ (0 < delta B x f ∧ 0 < delta B y f) := by
  rcases lt_or_gt_of_ne (nonzero hm hp hb hnw hkx hx) with h|h <;>
    rcases lt_or_gt_of_ne (nonzero hm hp hb hnw hky hy) with h'|h'
  · exact .inl ⟨h,h'⟩
  · exact (incompatible hm hp hb hnw hkx hx hky hy h h').elim
  · exact (incompatible hm hp hb hnw hky hy hkx hx h' h).elim
  · exact .inr ⟨h,h'⟩

/-- Growth along an outward, nondecreasing path from a gate to another gate.
    In applications k is a control, the tail ends with f. -/
theorem gate_growth {s : St ι} {ks : List ι} (hp : 4 ≤ p) (hk : k ≠ f)
    (hb : GIsSkew s.B) (hker : s.B *ᵥ s.v = 0) (hx : ∀ i, 0 ≤ s.v i)
    (hm : Heavy s.B f p) (hg : budget s.B s.v f ≤ 2 * s.v f)
    (hn : NonDecPath (fun _ => True) ks (s.mut k))
    (hm' : Heavy (s.run (k::ks)).B f p)
    (hker' : (s.run (k::ks)).B *ᵥ (s.run (k::ks)).v = 0)
    (hx' : ∀ i, 0 ≤ (s.run (k::ks)).v i)
    (hg' : budget (s.run (k::ks)).B (s.run (k::ks)).v f ≤ 2 * (s.run (k::ks)).v f) :
    (p^2-2)*s.v f ≤ 2 * (s.run (k::ks)).v f := by
  have h1 := control_bound hm hker hx hg hk
  have h2 := other_budget hm hb hker hx hk
  have h3 := hn.v_le_run k
  have h4 := control_bound hm' hker' hx' hg' hk
  rw [St.run_cons] at h4 ⊢
  rw [St.mut_v_self] at h3
  have hp0 : 0 ≤ p := by omega
  linarith [mul_le_mul_of_nonneg_left h3 hp0, mul_le_mul_of_nonneg_left h2 hp0]

end Tang.Gates
#print axioms Tang.Gates.Mark.run
#print axioms Tang.Gates.same_side
#print axioms Tang.Gates.gate_growth
