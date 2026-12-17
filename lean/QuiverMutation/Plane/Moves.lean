import QuiverMutation.Plane.Rank

/-! Unguarded exchanges. Membership in `Reach` does not assert anything about
how labels are selected or whether the implementation passes its size checks. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b ref b' : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y : Fin n} {J : ℕ}

def start (sg : Query n) := orient fun i => decide (sg (simple i) = -1)

structure Decreases (φ : Fin n → ℝ) (b b' : Basis n) : Prop where
  nn : ∀ i, 0 ≤ heights φ b' i
  le : ∀ i, heights φ b' i ≤ heights φ b i
  freeze : ∀ i, heights φ b i = 0 → b.X i = b'.X i

inductive Reach (U : Mat n) (φ : Fin n → ℝ) (sg : Query n) : Basis n → Prop where
  | init : Reach U φ sg (start sg)
  | next {b : Basis n} {x y : Fin n} {m : Act} (prev : Reach U φ sg b) (adj : Adj b x y)
      (nn : 0 ≤ b.contact U x y) (le : b.contact U x y = 0 ∨ heights φ b x ≤ heights φ b y)
      (legal : m.Legal (b.contact U x y)) (dec : Decreases φ b (b.perform U x y m)) :
      Reach U φ sg (b.perform U x y m)

lemma Reach.inv (r : Reach U φ sg b) (ht : IsUnitri U) : b.Inv U := by
  induction r with
  | init => exact inv_orient ht _
  | next _ adj _ _ ok _ ih => exact ih.perform adj ok

lemma Reach.nn (r : Reach U φ sg b) (ex : ExactHeight sg φ) : ∀ i, 0 ≤ heights φ b i := by
  cases r with
  | init => exact (safe_orient ex (J := 1) le_rfl).pos
  | next _ _ _ _ _ d => exact d.nn

/-- The local mathematical facts needed for the scheduling theorem. -/
structure Laws (U : Mat n) (φ : Fin n → ℝ) (sg : Query n) (J : ℕ) : Prop where
  ex : ExactHeight sg φ
  tri : IsUnitri U
  box : ∀ {b}, Reach U φ sg b → inBox J b = true
  tie : ∀ {b x y}, Reach U φ sg b → x ≠ y → 0 < b.contact U x y →
    heights φ b x = heights φ b y → b.contact U x y = 1 ∧ 0 < heights φ b x
  gap : ∀ {b x y}, Reach U φ sg b → x ≠ y → 0 < b.contact U x y →
    (b.contact U x y : ℝ) * heights φ b x * heights φ b y ≤ heights φ b x ^ 2 + heights φ b y ^ 2
  route : ∀ {b x y z}, Reach U φ sg b → 0 < b.contact U x y →
    heights φ b x ≤ heights φ b y → Between b x z y → 0 ≤ b.contact U x z

lemma adj_ne (a : Adj b x y) : x ≠ y := by
  obtain ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := a <;> exact b.order.injective.ne (by omega)

lemma adj_rev (a : Adj b x y) : Adj b y x := by
  obtain ⟨i,j,h,e⟩ := a; exact ⟨i,j,h,by tauto⟩

lemma adj_true (a : Adj b x y) : adjacent b x y = true := by
  obtain ⟨i,j,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := a <;> simp [adjacent,h]

lemma same_other (m : Act) (i : Fin n) (hx : i ≠ x) (hy : i ≠ y) :
    (b.perform U x y m).X i = b.X i := crossT_o _ hx hy _ _ _ _

lemma sub_x (ne : x ≠ y) : (b.perform U x y .sub).X x = b.X x := by
  simp only [Basis.perform, Act.coeffs, crossT_x ne, one_smul, zero_smul, add_zero]
lemma sub_y (b : Basis n) (U : Mat n) (x y : Fin n) :
    (b.perform U x y .sub).X y = b.X y - b.contact U x y • b.X x := by
  simp only [Basis.perform, Act.coeffs, crossT_y, one_smul, neg_smul, sub_eq_add_neg, add_comm]
lemma flip_x (ne : x ≠ y) : (b.perform U x y .flip).X x = b.X x := by
  simp only [Basis.perform, Act.coeffs, crossT_x ne, one_smul,zero_smul,add_zero]
lemma flip_y (b : Basis n) (U : Mat n) (x y : Fin n) :
    (b.perform U x y .flip).X y = b.contact U x y • b.X x - b.X y := by
  simp only [Basis.perform, Act.coeffs, crossT_y,neg_one_smul,sub_eq_add_neg]
lemma jump_x (ne : x ≠ y) (k : ℕ) :
    (b.perform U x y (.jump k)).X x = b.X x - (k:ℤ) • (b.X y - b.X x) := by
  simp only [Basis.perform,Act.coeffs,crossT_x ne]; ext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul];ring
lemma jump_y (ne : x ≠ y) (k : ℕ) :
    (b.perform U x y (.jump k)).X y = (b.X y - b.X x) - (b.perform U x y (.jump k)).X x := by
  rw [jump_x ne]; simp only [Basis.perform,Act.coeffs,crossT_y]; ext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul];ring

lemma ev_sub' (φ : Fin n → ℝ) (x y : Vec n) : ev φ (x-y) = ev φ x - ev φ y := by
  rw [sub_eq_add_neg,ev_add,ev_neg,sub_eq_add_neg]

lemma decreases_pair {m : Act} (h : ∀ i, 0 ≤ heights φ b i)
    (dx : 0 ≤ heights φ (b.perform U x y m) x ∧ heights φ (b.perform U x y m) x ≤ heights φ b x ∧
       (heights φ b x = 0 → b.X x = (b.perform U x y m).X x))
    (dy : 0 ≤ heights φ (b.perform U x y m) y ∧ heights φ (b.perform U x y m) y ≤ heights φ b y ∧
       (heights φ b y = 0 → b.X y = (b.perform U x y m).X y)) : Decreases φ b (b.perform U x y m) := by
  have prop (i) : 0 ≤ heights φ (b.perform U x y m) i ∧ heights φ (b.perform U x y m) i ≤ heights φ b i ∧
       (heights φ b i = 0 → b.X i = (b.perform U x y m).X i) := by
    by_cases ix : i = x
    · subst i; exact dx
    by_cases iy : i = y
    · subst i; exact dy
    simp only [heights,same_other m i ix iy]; exact ⟨h i,le_rfl,fun _ => trivial⟩
  exact ⟨fun i => (prop i).1, fun i => (prop i).2.1, fun i => (prop i).2.2⟩

lemma Decreases.good (ex : ExactHeight sg φ) (d : Decreases φ b b') : Plane.good sg b b' = true := by
  apply List.all_eq_true.mpr; intro i _
  simp only [decide_eq_true_eq, ev_sub', sub_nonneg, ex _, Ne,sign_eq_neg_one_iff,not_lt,
    show ∀ a : ℝ, SignType.sign a = 0 ↔ a = 0 from fun _ => not_iff_not.mp sign_ne_zero]
  exact ⟨d.nn i,d.le i,d.freeze i⟩

structure Active (φ : Fin n → ℝ) (ref b : Basis n) : Prop where
  le : ∀ i, heights φ b i ≤ heights φ ref i
  dbl : ∀ i, 0 < heights φ ref i → heights φ ref i < 2 * heights φ b i

lemma notlost (ex : ExactHeight sg φ) (h : lost sg ref b = false) (i : Fin n)
    (hi : 0 < heights φ ref i) : heights φ ref i < 2 * heights φ b i := by
  by_contra! hc
  have a : lost sg ref b = true := by
    apply List.any_eq_true.mpr; refine ⟨i,List.mem_finRange i,decide_eq_true ?_⟩
    rw [ex.sub,ev_smul,ex _,sign_eq_one_iff,Int.cast_ofNat];exact ⟨hi,hc⟩
  simp [h] at a

lemma shorter_spec (law : Laws U φ sg J) (r : Reach U φ sg b) (hne : x ≠ y)
    (hc : 0 < b.contact U x y) : ∃ t g,
    shorter sg b (b.contact U x y) x y = some (t,g) ∧
    ((t = x ∧ g = y) ∨ (t = y ∧ g = x)) ∧ heights φ b t ≤ heights φ b g := by
  have ex := law.ex
  simp only [shorter,ex _,ev_sub',sign_eq_neg_one_iff,sign_eq_one_iff,sub_neg,
    show ∀ a : ℝ, SignType.sign a = 0 ↔ a = 0 from fun _ => not_iff_not.mp sign_ne_zero,sub_eq_zero]
  split
  · rename_i e
    have ht := law.tie r hne hc e
    unfold heights at ht
    rw [if_pos ht]
    rcases le_total x y with h|h
    · rw [min_eq_left h, max_eq_right h]; exact ⟨_,_,rfl,Or.inl ⟨rfl,rfl⟩,e.le⟩
    · rw [min_eq_right h,max_eq_left h]; exact ⟨_,_,rfl,Or.inr ⟨rfl,rfl⟩,e.ge⟩
  · split
    · rename_i h; exact ⟨_,_,rfl,Or.inl ⟨rfl,rfl⟩,h.le⟩
    · rename_i h; exact ⟨_,_,rfl,Or.inr ⟨rfl,rfl⟩,le_of_not_gt h⟩

end QuiverMutation.Plane
