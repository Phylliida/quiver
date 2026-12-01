import QuiverMutation.Tang.Q6Gen
import QuiverMutation.Tang.Normalize

/-!
# Strictly positive sources, part 1: oriented triangles through the frozen vertices (milestone SP1)

`docs/kernel-descent/journal-SP.md`; prover log `prover-logs/prover logs 33.txt`, "Positive triangles and
unrestricted equivalence". Generic in the old active type `α` and old frozen type `β`.

* `attachT B H`: at each old frozen `f`, an oriented triangle `f → a_f → b_f → f` of weight `H f` through `f`
  (private vertices `a_f = (f, false)`, `b_f = (f, true)`), no other new edges.
* `extT x`: a kernel vector of `B` extended by `x_f` on the triangle at `f` is a kernel vector of `attachT B H`
  (`attachT_mulVec_extT`); positivity and strict budgets (`sInc_attachT`).
* `TriRows M H`: the private rows of `M` are those of a triangle through `f` (either orientation). Preserved
  by active mutations, and true at a relabelled endpoint whose relabelling fixes the frozen indices and keeps
  each private pair (`triRows_grelabel`).
* **Triangle exclusion** (`active_of_strictPath`): along a strictly increasing path from a positive kernel
  vector ending at a matrix with `TriRows`, every letter is old active: at the state after the last inactive
  letter, the private kernel equations give `y_f = y_a = y_b`, so its budget is at least `H y > 2 y`, while the
  step just made it a strict decrease.
* **`mutEquivFixG_of_attachT`**: an equivalence of `attachT B H`, `attachT B' H` whose relabelling fixes the frozen
  indices and keeps the private pairs is an old equivalence by active mutations fixing the frozen indices;
  `gMutEquiv_attachT_of_fixG` is the converse lift.
-/

namespace Tang

open QuiverMutation Matrix

section TriT

variable {α β : Type*} [DecidableEq β]

/-- The entry from the old frozen `f` to the private vertex `t`: `H f` to `a_f`, `−H f` to `b_f`. -/
def triE (H : β → ℤ) (f : β) (t : β × Bool) : ℤ :=
  if t.1 = f then (if t.2 then -H f else H f) else 0

/-- The private block: `H f` from `a_f` to `b_f`. -/
def triP (H : β → ℤ) (t t' : β × Bool) : ℤ :=
  if t.1 = t'.1 then
    (if t.2 = false ∧ t'.2 = true then H t.1 else if t.2 = true ∧ t'.2 = false then -H t.1 else 0)
  else 0

/-- Attach the oriented triangle `f → a_f → b_f → f` of weight `H f` at every old frozen `f`. -/
def attachT (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (H : β → ℤ) :
    Matrix ((α ⊕ β) ⊕ (β × Bool)) ((α ⊕ β) ⊕ (β × Bool)) ℤ := fun x y =>
  match x, y with
  | Sum.inl x, Sum.inl y => B x y
  | Sum.inl (Sum.inl _), Sum.inr _ => 0
  | Sum.inl (Sum.inr f), Sum.inr t => triE H f t
  | Sum.inr _, Sum.inl (Sum.inl _) => 0
  | Sum.inr t, Sum.inl (Sum.inr f) => -triE H f t
  | Sum.inr t, Sum.inr t' => triP H t t'

section Blocks

variable (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (H : β → ℤ)

@[simp] lemma attachT_oo (x y : α ⊕ β) : attachT B H (Sum.inl x) (Sum.inl y) = B x y := rfl
@[simp] lemma attachT_ap (a : α) (t : β × Bool) :
    attachT B H (Sum.inl (Sum.inl a)) (Sum.inr t) = 0 := rfl
@[simp] lemma attachT_fp (f : β) (t : β × Bool) :
    attachT B H (Sum.inl (Sum.inr f)) (Sum.inr t) = triE H f t := rfl
@[simp] lemma attachT_pa (a : α) (t : β × Bool) :
    attachT B H (Sum.inr t) (Sum.inl (Sum.inl a)) = 0 := rfl
@[simp] lemma attachT_pf (f : β) (t : β × Bool) :
    attachT B H (Sum.inr t) (Sum.inl (Sum.inr f)) = -triE H f t := rfl
@[simp] lemma attachT_pp (t t' : β × Bool) : attachT B H (Sum.inr t) (Sum.inr t') = triP H t t' := rfl

end Blocks

lemma triP_skew (H : β → ℤ) (t t' : β × Bool) : triP H t' t = -triP H t t' := by
  obtain ⟨f, b⟩ := t
  obtain ⟨g, b'⟩ := t'
  by_cases h : f = g
  · subst h; cases b <;> cases b' <;> simp [triP]
  · simp [triP, h, Ne.symm h]

theorem attachT_skew {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (H : β → ℤ) :
    GIsSkew (attachT B H) := by
  intro x y
  rcases x with x | t <;> rcases y with y | t'
  · exact hB x y
  · rcases x with a | f <;> simp
  · rcases y with a | f <;> simp
  · exact triP_skew H t t'

theorem attachT_even {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : ∀ x y, Even (B x y)) {H : β → ℤ}
    (hH : ∀ f, Even (H f)) (x y : (α ⊕ β) ⊕ (β × Bool)) : Even (attachT B H x y) := by
  have hE : ∀ f t, Even (triE H f t) := fun f t => by
    unfold triE; split_ifs <;> simp [hH, even_neg]
  have hP : ∀ t t', Even (triP H t t') := fun t t' => by
    unfold triP; split_ifs <;> simp [hH, even_neg]
  rcases x with x | t <;> rcases y with y | t'
  · exact hB x y
  · rcases x with a | f
    · simp
    · exact hE f t'
  · rcases y with a | f
    · simp
    · simpa using hE f t
  · exact hP t t'

/-! ### The extended kernel vector -/

/-- Extend a column on the old indices by `x_f` on both private vertices of `f`. -/
def extT (x : α ⊕ β → ℤ) : (α ⊕ β) ⊕ (β × Bool) → ℤ := fun z => match z with
  | Sum.inl z => x z
  | Sum.inr t => x (Sum.inr t.1)

@[simp] lemma extT_inl (x : α ⊕ β → ℤ) (z : α ⊕ β) : extT (β := β) x (Sum.inl z) = x z := rfl
@[simp] lemma extT_inr (x : α ⊕ β → ℤ) (t : β × Bool) : extT (α := α) x (Sum.inr t) = x (Sum.inr t.1) :=
  rfl

variable [DecidableEq α] [Fintype α] [Fintype β]

omit [DecidableEq α] [Fintype α] in
lemma sum_triE (H : β → ℤ) (f : β) (w : β → ℤ) : ∑ t : β × Bool, triE H f t * w t.1 = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [Fintype.sum_bool]
  unfold triE
  by_cases hg : g = f
  · simp [hg]
  · simp [hg]

omit [DecidableEq α] [Fintype α] in
lemma sum_neg_triE (H : β → ℤ) (t : β × Bool) (w : β → ℤ) :
    ∑ g : β, -triE H g t * w g = -(if t.2 then -H t.1 else H t.1) * w t.1 := by
  unfold triE
  rw [Finset.sum_eq_single t.1]
  · simp
  · intro g _ hg; rw [if_neg (Ne.symm hg)]; simp
  · simp

omit [DecidableEq α] [Fintype α] in
lemma sum_triP (H : β → ℤ) (t : β × Bool) (w : β → ℤ) :
    ∑ t' : β × Bool, triP H t t' * w t'.1 = (if t.2 then -H t.1 else H t.1) * w t.1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t.1]
  · obtain ⟨f, b⟩ := t
    rw [Fintype.sum_bool]
    cases b <;> simp [triP]
  · intro g _ hg
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [triP, Ne.symm hg]
  · simp

theorem attachT_mulVec_extT {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (H : β → ℤ) {x : α ⊕ β → ℤ}
    (hx : B *ᵥ x = 0) : attachT B H *ᵥ extT x = 0 := by
  funext z
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply]
  rcases z with (a | f) | t
  · have := congrFun hx (Sum.inl a)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at this
    simp only [attachT_oo, extT_inl, attachT_ap, zero_mul, Finset.sum_const_zero, add_zero]
    exact this
  · have := congrFun hx (Sum.inr f)
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at this
    simp only [attachT_oo, extT_inl, attachT_fp, extT_inr]
    have h2 := sum_triE H f (fun g => x (Sum.inr g))
    simp only at h2
    rw [this, h2, add_zero]
  · simp only [attachT_pa, attachT_pf, extT_inl, attachT_pp, extT_inr, zero_mul,
      Finset.sum_const_zero, zero_add]
    have h1 := sum_neg_triE H t (fun g => x (Sum.inr g))
    have h2 := sum_triP H t (fun g => x (Sum.inr g))
    simp only at h1 h2
    rw [h1, h2]
    ring

/-! ### Triangle rows -/

/-- The private rows of `M` are those of a triangle through `f` (orientation `ε`). -/
def TriRows (M : Matrix ((α ⊕ β) ⊕ (β × Bool)) ((α ⊕ β) ⊕ (β × Bool)) ℤ) (H : β → ℤ) : Prop :=
  ∀ f, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ y,
    M (Sum.inr (f, false)) y =
      (if y = Sum.inl (Sum.inr f) then -ε * H f else if y = Sum.inr (f, true) then ε * H f else 0) ∧
    M (Sum.inr (f, true)) y =
      (if y = Sum.inl (Sum.inr f) then ε * H f else if y = Sum.inr (f, false) then -ε * H f else 0)

omit [Fintype α] [Fintype β] in
theorem triRows_attachT (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (H : β → ℤ) : TriRows (attachT B H) H := by
  intro f
  refine ⟨1, Or.inl rfl, fun y => ⟨?_, ?_⟩⟩
  · rcases y with (a | g) | ⟨g, b⟩
    · simp
    · by_cases h : g = f
      · subst h; simp [triE]
      · simp [triE, Ne.symm h, h]
    · by_cases h : g = f
      · subst h; cases b <;> simp [triP]
      · simp [triP, Ne.symm h, h]
  · rcases y with (a | g) | ⟨g, b⟩
    · simp
    · by_cases h : g = f
      · subst h; simp [triE]
      · simp [triE, Ne.symm h, h]
    · by_cases h : g = f
      · subst h; cases b <;> simp [triP]
      · simp [triP, Ne.symm h, h]

omit [Fintype α] [Fintype β] in
/-- Private rows have no active entries. -/
lemma TriRows.priv_act {M : Matrix ((α ⊕ β) ⊕ (β × Bool)) ((α ⊕ β) ⊕ (β × Bool)) ℤ} {H : β → ℤ}
    (hT : TriRows M H) (t : β × Bool) (a : α) : M (Sum.inr t) (Sum.inl (Sum.inl a)) = 0 := by
  obtain ⟨f, b⟩ := t
  obtain ⟨ε, -, h⟩ := hT f
  cases b
  · rw [(h _).1]; simp
  · rw [(h _).2]; simp

omit [Fintype α] [Fintype β] in
/-- Active mutations do not change the private rows. -/
lemma gmutate_priv_row {M : Matrix ((α ⊕ β) ⊕ (β × Bool)) ((α ⊕ β) ⊕ (β × Bool)) ℤ} {H : β → ℤ}
    (hT : TriRows M H) (a : α) (t : β × Bool) (y : (α ⊕ β) ⊕ (β × Bool)) :
    gmutate (Sum.inl (Sum.inl a)) M (Sum.inr t) y = M (Sum.inr t) y := by
  rw [gmutate_apply]
  by_cases hy : y = Sum.inl (Sum.inl a)
  · subst hy; rw [if_pos (Or.inr rfl), hT.priv_act t a, neg_zero]
  · rw [if_neg (by simp [hy]), hT.priv_act t a, corr_zero_left, add_zero]

omit [Fintype α] [Fintype β] in
theorem TriRows.gmutate {M : Matrix ((α ⊕ β) ⊕ (β × Bool)) ((α ⊕ β) ⊕ (β × Bool)) ℤ} {H : β → ℤ}
    (hT : TriRows M H) (a : α) : TriRows (gmutate (Sum.inl (Sum.inl a)) M) H := by
  intro f
  obtain ⟨ε, hε, h⟩ := hT f
  exact ⟨ε, hε, fun y => by rw [gmutate_priv_row hT, gmutate_priv_row hT]; exact h y⟩

omit [Fintype α] [Fintype β] in
/-- `TriRows` at a relabelled endpoint. -/
theorem triRows_grelabel {M : Matrix ((α ⊕ β) ⊕ (β × Bool)) ((α ⊕ β) ⊕ (β × Bool)) ℤ} {H : β → ℤ}
    (hT : TriRows M H) {π : Equiv.Perm ((α ⊕ β) ⊕ (β × Bool))}
    (hfix : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f))
    (hsw : ∀ f, (π (Sum.inr (f, false)) = Sum.inr (f, false) ∧ π (Sum.inr (f, true)) = Sum.inr (f, true)) ∨
      (π (Sum.inr (f, false)) = Sum.inr (f, true) ∧ π (Sum.inr (f, true)) = Sum.inr (f, false))) :
    TriRows (grelabel π M) H := by
  intro f
  obtain ⟨ε, hε, h⟩ := hT f
  have hF : ∀ y, π y = Sum.inl (Sum.inr f) ↔ y = Sum.inl (Sum.inr f) := fun y =>
    ⟨fun h => π.injective (h.trans (hfix f).symm), fun h => h ▸ hfix f⟩
  rcases hsw f with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨ε, hε, fun y => ⟨?_, ?_⟩⟩
    · have hB : π y = Sum.inr (f, true) ↔ y = Sum.inr (f, true) :=
        ⟨fun h => π.injective (h.trans h2.symm), fun h => h ▸ h2⟩
      rw [grelabel_apply, h1, (h (π y)).1]
      simp only [hF, hB]
    · have hA : π y = Sum.inr (f, false) ↔ y = Sum.inr (f, false) :=
        ⟨fun h => π.injective (h.trans h1.symm), fun h => h ▸ h1⟩
      rw [grelabel_apply, h2, (h (π y)).2]
      simp only [hF, hA]
  · refine ⟨-ε, by rcases hε with rfl | rfl <;> simp, fun y => ⟨?_, ?_⟩⟩
    · have hA : π y = Sum.inr (f, false) ↔ y = Sum.inr (f, true) :=
        ⟨fun h => π.injective (h.trans h2.symm), fun h => h ▸ h2⟩
      rw [grelabel_apply, h1, (h (π y)).2]
      simp only [hF, hA, neg_neg]
    · have hB : π y = Sum.inr (f, true) ↔ y = Sum.inr (f, false) :=
        ⟨fun h => π.injective (h.trans h1.symm), fun h => h ▸ h1⟩
      rw [grelabel_apply, h2, (h (π y)).1]
      simp only [hF, hB, neg_neg]

/-! ### Budgets at triangle vertices -/

/-- A row with a single nonzero entry pattern: the sum of two terms. -/
lemma sum_two {γ : Type*} [Fintype γ] [DecidableEq γ] {p q : γ} (hpq : p ≠ q) (c d : ℤ) (y : γ → ℤ) :
    ∑ z, (if z = p then c else if z = q then d else 0) * y z = c * y p + d * y q := by
  rw [Finset.sum_eq_add p q hpq (fun z _ hz => by rw [if_neg hz.1, if_neg hz.2, zero_mul])
    (fun h => absurd (Finset.mem_univ p) h) (fun h => absurd (Finset.mem_univ q) h)]
  rw [if_pos rfl, if_neg (Ne.symm hpq), if_pos rfl]

lemma budget_ge_single {γ : Type*} [Fintype γ] {M : Matrix γ γ ℤ} {y : γ → ℤ} (hy : ∀ i, 0 ≤ y i)
    (k z : γ) : pos (M k z) * y z ≤ budget M y k := by
  unfold budget
  exact Finset.single_le_sum (f := fun j => pos (M k j) * y j)
    (fun j _ => mul_nonneg (pos_nonneg _) (hy j)) (Finset.mem_univ z)

/-- **Triangle vertices are strict increases** for every positive vector satisfying the private kernel
equations. -/
theorem sInc_of_triRows {M : Matrix ((α ⊕ β) ⊕ (β × Bool)) ((α ⊕ β) ⊕ (β × Bool)) ℤ} {H : β → ℤ}
    (hH : ∀ f, 2 < H f) (hM : GIsSkew M) (hT : TriRows M H) {y : (α ⊕ β) ⊕ (β × Bool) → ℤ}
    (hy : ∀ i, 0 < y i) (hker : ∀ t, (M *ᵥ y) (Sum.inr t) = 0) (k : (α ⊕ β) ⊕ (β × Bool))
    (hk : ∀ a, k ≠ Sum.inl (Sum.inl a)) : 2 * y k < budget M y k := by
  have hy0 : ∀ i, 0 ≤ y i := fun i => (hy i).le
  -- the private equations
  have heq : ∀ f, y (Sum.inr (f, false)) = y (Sum.inl (Sum.inr f)) ∧
      y (Sum.inr (f, true)) = y (Sum.inl (Sum.inr f)) := by
    intro f
    obtain ⟨ε, hε, h⟩ := hT f
    have hεH : ε * H f ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num)
      (by have := hH f; omega)
    have ha := hker (f, false)
    have hb := hker (f, true)
    simp only [mulVec, dotProduct] at ha hb
    simp only [fun z => (h z).1] at ha
    simp only [fun z => (h z).2] at hb
    have hne1 : (Sum.inl (Sum.inr f) : (α ⊕ β) ⊕ (β × Bool)) ≠ Sum.inr (f, true) := by simp
    have hne2 : (Sum.inl (Sum.inr f) : (α ⊕ β) ⊕ (β × Bool)) ≠ Sum.inr (f, false) := by simp
    rw [sum_two hne1] at ha
    rw [sum_two hne2] at hb
    constructor
    · have : ε * H f * (y (Sum.inr (f, true)) - y (Sum.inl (Sum.inr f))) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hεH
      have h2 : ε * H f * (y (Sum.inr (f, false)) - y (Sum.inl (Sum.inr f))) = 0 := by linarith
      linarith [(mul_eq_zero.1 h2).resolve_left hεH]
    · have : ε * H f * (y (Sum.inr (f, true)) - y (Sum.inl (Sum.inr f))) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hεH]
  rcases k with (a | f) | ⟨f, b⟩
  · exact absurd rfl (hk a)
  · obtain ⟨ε, hε, h⟩ := hT f
    have hfa : M (Sum.inl (Sum.inr f)) (Sum.inr (f, false)) = ε * H f := by
      rw [hM, (h _).1]; simp
    have hfb : M (Sum.inl (Sum.inr f)) (Sum.inr (f, true)) = -ε * H f := by
      rw [hM, (h _).2]; simp
    have hHf := hH f
    have hyf := hy (Sum.inl (Sum.inr f))
    rcases hε with rfl | rfl
    · have := budget_ge_single (M := M) hy0 (Sum.inl (Sum.inr f)) (Sum.inr (f, false))
      rw [hfa, (heq f).1, one_mul, show pos (H f) = H f from max_eq_left (by omega)] at this
      nlinarith
    · have := budget_ge_single (M := M) hy0 (Sum.inl (Sum.inr f)) (Sum.inr (f, true))
      rw [hfb, (heq f).2, neg_neg, one_mul, show pos (H f) = H f from max_eq_left (by omega)] at this
      nlinarith
  · obtain ⟨ε, hε, h⟩ := hT f
    have hHf := hH f
    have hyf := hy (Sum.inl (Sum.inr f))
    have hpH : pos (H f) = H f := max_eq_left (by omega)
    cases b
    · rcases hε with rfl | rfl
      · have := budget_ge_single (M := M) hy0 (Sum.inr (f, false)) (Sum.inr (f, true))
        rw [(h _).1, if_neg (by simp), if_pos rfl, one_mul, hpH, (heq f).2] at this
        rw [(heq f).1]; nlinarith
      · have := budget_ge_single (M := M) hy0 (Sum.inr (f, false)) (Sum.inl (Sum.inr f))
        rw [(h _).1, if_pos rfl, neg_neg, one_mul, hpH] at this
        rw [(heq f).1]; nlinarith
    · rcases hε with rfl | rfl
      · have := budget_ge_single (M := M) hy0 (Sum.inr (f, true)) (Sum.inl (Sum.inr f))
        rw [(h _).2, if_pos rfl, one_mul, hpH] at this
        rw [(heq f).2]; nlinarith
      · have := budget_ge_single (M := M) hy0 (Sum.inr (f, true)) (Sum.inr (f, false))
        rw [(h _).2, if_neg (by simp), if_pos rfl, neg_neg, one_mul, hpH, (heq f).1] at this
        rw [(heq f).2]; nlinarith

/-! ### Triangle exclusion -/

/-- An old active index. -/
def IsActT (k : (α ⊕ β) ⊕ (β × Bool)) : Prop := ∃ a, k = Sum.inl (Sum.inl a)

omit [DecidableEq α] [DecidableEq β] in
/-- After a strict increase at `k`, the step at `k` is a strict decrease. -/
lemma budget_lt_after {ι : Type*} [Fintype ι] [DecidableEq ι] {s : St ι} {k : ι} (hB : GIsSkew s.B)
    (hk : (s.B *ᵥ s.v) k = 0) (hs : SInc s k) : budget (s.mut k).B (s.mut k).v k < 2 * (s.mut k).v k := by
  simp only [St.mut_B, St.mut_v]
  rw [budget_gmutate_transport hB hk, transport_apply_self]
  unfold SInc at hs
  omega

/-- **Triangle exclusion.** -/
theorem active_of_strictPath {H : β → ℤ} (hH : ∀ f, 2 < H f) {s₀ : St ((α ⊕ β) ⊕ (β × Bool))}
    (hs : Good (fun _ => True) s₀) (hpos : ∀ i, 0 < s₀.v i) :
    ∀ {ks : List ((α ⊕ β) ⊕ (β × Bool))}, StrictPath (fun _ => True) ks s₀ →
      TriRows (s₀.run ks).B H → ∀ k ∈ ks, IsActT k := by
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro _ _ k hk; simp at hk
  | append_singleton l k ih =>
    intro hp hT
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hp
    obtain ⟨hpl, -, hinc⟩ := hp
    set s := s₀.run l with hsdef
    have hgood : Good (fun _ => True) s := hs.run (fun _ _ => trivial)
    have hgood' : Good (fun _ => True) (s.mut k) := hgood.mut trivial
    have hEnd : s₀.run (l ++ [k]) = s.mut k := by rw [St.run_append]; rfl
    rw [hEnd] at hT
    have hposE : ∀ i, 0 < (s.mut k).v i := fun i => by
      have h1 := (hpl.nonDecPath.v_le_run i)
      have h2 := St.v_le_mut (le_of_lt hinc) i
      have := hpos i
      rw [← hsdef] at h1
      omega
    -- the last letter is active
    have hk : IsActT k := by
      by_contra hna
      have hna' : ∀ a, k ≠ Sum.inl (Sum.inl a) := fun a he => hna ⟨a, he⟩
      have h1 := sInc_of_triRows hH hgood'.skew hT hposE (fun t => hgood'.ker _ trivial) k hna'
      have h2 := budget_lt_after hgood.skew (hgood.ker k trivial) hinc
      omega
    obtain ⟨a, rfl⟩ := hk
    have hTl : TriRows (s₀.run l).B H := by
      have := hT.gmutate a
      rwa [St.mut_B, gmutate_gmutate] at this
    intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · exact ih hpl hTl j hj
    · rw [List.mem_singleton] at hj; exact ⟨a, hj⟩

omit [Fintype α] [Fintype β] in
theorem gmutate_attachT (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (H : β → ℤ) (a : α) :
    gmutate (Sum.inl (Sum.inl a)) (attachT B H) = attachT (gmutate (Sum.inl a) B) H := by
  ext x y
  rcases x with x | t <;> rcases y with y | t'
  · simp only [gmutate_apply, attachT_oo, Sum.inl.injEq]
  · rw [gmutate_apply]
    rcases x with b | f
    · by_cases h : b = a
      · subst h; simp
      · rw [if_neg (by simp [h])]; simp
    · rw [if_neg (by simp)]; simp
  · rw [gmutate_apply]
    rcases y with b | f
    · by_cases h : b = a
      · subst h; simp
      · rw [if_neg (by simp [h])]; simp
    · rw [if_neg (by simp)]; simp
  · rw [gmutate_apply, if_neg (by simp)]; simp

omit [Fintype α] [Fintype β] in
theorem gmutateSeq_attachT (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (H : β → ℤ) :
    ∀ ks : List α, gmutateSeq (ks.map (fun a => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ (β × Bool))))
      (attachT B H) = attachT (gmutateSeq (ks.map Sum.inl) B) H
  | [] => rfl
  | a :: ks => by
    simp only [List.map_cons, gmutateSeq_cons]
    rw [gmutate_attachT, gmutateSeq_attachT]

omit [Fintype α] [Fintype β] in
theorem grelabel_attachT (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (H : β → ℤ) (π : Equiv.Perm α) :
    attachT (grelabel (π.sumCongr 1) B) H = grelabel ((π.sumCongr 1).sumCongr 1) (attachT B H) := by
  ext x y
  rcases x with (a | f) | t <;> rcases y with (b | f') | t' <;> simp

/-- **The lift.** -/
theorem gMutEquiv_attachT_of_fixG {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (H : β → ℤ)
    (h : MutEquivFixG B B') : GMutEquiv (attachT B H) (attachT B' H) := by
  obtain ⟨ks, π, hks⟩ := h
  exact ⟨ks.map fun a => Sum.inl (Sum.inl a), (π.sumCongr 1).sumCongr 1, by
    rw [gmutateSeq_attachT, hks, grelabel_attachT]⟩

/-- **Soundness of the triangles.** -/
theorem mutEquivFixG_of_attachT {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {H : β → ℤ} (hH : ∀ f, 2 < H f)
    (hHev : ∀ f, Even (H f)) (hB : GIsSkew B) (hev : ∀ x y, Even (B x y)) (hB' : GIsSkew B')
    {x : α ⊕ β → ℤ} (hxpos : ∀ i, 0 < x i) (hker : B *ᵥ x = 0)
    (hstrict : ∀ a, 2 * x (Sum.inl a) < budget B x (Sum.inl a))
    {ks : List ((α ⊕ β) ⊕ (β × Bool))} {π : Equiv.Perm ((α ⊕ β) ⊕ (β × Bool))}
    (h : gmutateSeq ks (attachT B H) = grelabel π (attachT B' H))
    (hfix : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f))
    (htri : ∀ f b, ∃ b', π (Sum.inr (f, b)) = Sum.inr (f, b')) : MutEquivFixG B B' := by
  have _ := hB'
  set s₀ : St ((α ⊕ β) ⊕ (β × Bool)) := ⟨attachT B H, extT x⟩ with hs₀
  have hker' := attachT_mulVec_extT H hker
  have hgood : Good (fun _ => True) s₀ :=
    ⟨attachT_skew hB H, fun i j _ _ => attachT_even hev hHev i j, fun i hi => absurd trivial hi,
      fun i _ => by show (attachT B H *ᵥ extT x) i = 0; rw [hker']; rfl⟩
  have hpos : ∀ i, 0 < s₀.v i := by
    intro i; rcases i with i | t
    · exact hxpos i
    · exact hxpos _
  have hsinc : ∀ k, SInc s₀ k := by
    intro k
    by_cases hk : ∃ a, k = Sum.inl (Sum.inl a)
    · obtain ⟨a, rfl⟩ := hk
      show 2 * x (Sum.inl a) < budget (attachT B H) (extT x) (Sum.inl (Sum.inl a))
      have : budget (attachT B H) (extT x) (Sum.inl (Sum.inl a)) = budget B x (Sum.inl a) := by
        simp only [budget, Fintype.sum_sum_type, attachT_oo, extT_inl, attachT_ap, pos, max_self,
          zero_mul, Finset.sum_const_zero, add_zero]
      rw [this]; exact hstrict a
    · push_neg at hk
      exact sInc_of_triRows hH hgood.skew (triRows_attachT B H) hpos
        (fun t => hgood.ker _ trivial) k hk
  obtain ⟨ks', hp, hrun⟩ := normalize_strict hgood (fun i => (hpos i).le) (fun i _ => hpos i)
    (fun k _ => hsinc k) ks (fun _ _ => trivial)
  have hend : (s₀.run ks').B = grelabel π (attachT B' H) := by rw [hrun, St.run_B]; exact h
  -- the relabelling keeps or swaps each private pair
  have hsw : ∀ f, (π (Sum.inr (f, false)) = Sum.inr (f, false) ∧ π (Sum.inr (f, true)) = Sum.inr (f, true)) ∨
      (π (Sum.inr (f, false)) = Sum.inr (f, true) ∧ π (Sum.inr (f, true)) = Sum.inr (f, false)) := by
    intro f
    obtain ⟨b1, h1⟩ := htri f false
    obtain ⟨b2, h2⟩ := htri f true
    have hne : b1 ≠ b2 := by
      intro he; subst he
      have := π.injective (h1.trans h2.symm)
      simp at this
    cases b1 <;> cases b2
    · exact absurd rfl hne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd rfl hne
  have hT : TriRows (s₀.run ks').B H := by
    rw [hend]; exact triRows_grelabel (triRows_attachT B' H) hfix hsw
  have hact := active_of_strictPath hH hgood hpos hp hT
  -- ks' is a word of old active letters
  have hks' : ks' = (ks'.filterMap fun z => match z with
      | Sum.inl (Sum.inl a) => some a
      | _ => none).map fun a => Sum.inl (Sum.inl a) := by
    clear hrun hend hT hp
    induction ks' with
    | nil => rfl
    | cons z zs ih =>
      obtain ⟨a, rfl⟩ := hact z (List.mem_cons_self ..)
      simp only [List.filterMap_cons, List.map_cons]
      exact congrArg _ (ih fun j hj => hact j (List.mem_cons_of_mem _ hj))
  set ws := ks'.filterMap fun z => match z with
      | Sum.inl (Sum.inl a) => some a
      | _ => none with hws
  have hmain : attachT (gmutateSeq (ws.map Sum.inl) B) H = grelabel π (attachT B' H) := by
    rw [← gmutateSeq_attachT, ← hks']; rw [St.run_B] at hend; exact hend
  -- π maps old active indices to old active indices
  have hα : ∀ a, ∃ b, π (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl b) := by
    intro a
    rcases hπ : π (Sum.inl (Sum.inl a)) with (b | f) | ⟨f, b⟩
    · exact ⟨b, rfl⟩
    · rw [← hfix f] at hπ
      exact absurd (π.injective hπ) (by simp)
    · exfalso
      rcases hsw f with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases b
      · rw [← h1] at hπ; exact absurd (π.injective hπ) (by simp)
      · rw [← h2] at hπ; exact absurd (π.injective hπ) (by simp)
      · rw [← h2] at hπ; exact absurd (π.injective hπ) (by simp)
      · rw [← h1] at hπ; exact absurd (π.injective hπ) (by simp)
  choose pf hpf using hα
  have hpinj : Function.Injective pf := by
    intro a a' he
    have : π (Sum.inl (Sum.inl a)) = π (Sum.inl (Sum.inl a')) := by rw [hpf, hpf, he]
    simpa using π.injective this
  set π' := Equiv.ofBijective pf (Finite.injective_iff_bijective.1 hpinj) with hπ'
  refine ⟨ws, π', ?_⟩
  ext i j
  have hi : π (Sum.inl i) = Sum.inl ((π'.sumCongr 1) i) := by
    rcases i with a | f
    · rw [hpf]; rfl
    · rw [hfix]; rfl
  have hj : π (Sum.inl j) = Sum.inl ((π'.sumCongr 1) j) := by
    rcases j with a | f
    · rw [hpf]; rfl
    · rw [hfix]; rfl
  have := congrFun (congrFun hmain (Sum.inl i)) (Sum.inl j)
  rw [attachT_oo, grelabel_apply, hi, hj, attachT_oo] at this
  rw [this, grelabel_apply]

end TriT

end Tang
