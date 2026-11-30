import QuiverMutation.Tang.Normalize

/-!
# Making every index mutable: Prop 7.1 (Track Q, milestone Q5)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §7, Prop 7.1, generic in
the old active type `α` and the old frozen type `β`. See `docs/tang-undecidability/BLUEPRINT-Q.md`,
§2.5.1–2.5.2.

* `attach B G`: two oriented 3-cycles of weight `G f` at each old frozen index `f`, joined to `f` by one
  edge of weight `G f` each, with opposite signs.
* `restricted_charge` (T11): the `T`-restricted charge of a row is conserved by a mutation at `k ∈ T`
  whose `v`-weighted neighbours lie in `T`. (Tang cites (4.2) here, but `f` is not frozen in the
  enlarged matrix; this is the statement that is needed.)
* `unfreeze_forward`: if the endpoint relabelling maps old indices to old indices and fixes every old
  frozen index, an ordinary equivalence of the enlarged matrices gives an equivalence of the old ones by
  old active mutations and a relabelling `π'.sumCongr 1` (so frozen indices fixed).
* `unfreeze_backward`: the converse lift.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Triangles -/

/-- Two triangles `(f, b)` per old frozen index `f`, with vertices `0, 1, 2`. -/
abbrev Tri (β : Type*) := β × Bool × Fin 3

/-- The oriented 3-cycle: `+1` from `i` to `i + 1`, `−1` from `i + 1` to `i`. -/
def cyc3 (i j : Fin 3) : ℤ := if j = i + 1 then 1 else if i = j + 1 then -1 else 0

lemma cyc3_skew (i j : Fin 3) : cyc3 j i = -cyc3 i j := by
  fin_cases i <;> fin_cases j <;> decide

lemma sum_cyc3_row (i : Fin 3) : ∑ j, cyc3 i j = 0 := by
  fin_cases i <;> decide

lemma sum_cyc3_col (j : Fin 3) : ∑ i, cyc3 i j = 0 := by
  fin_cases j <;> decide

variable {α β : Type*} [DecidableEq β]

/-- The attachment entry of the old frozen index `f` at triangle vertex `t`: `±G f` at vertex `0`
of the triangles of `f` (sign `+` for `b = true`), `0` otherwise. -/
def att (G : β → ℤ) (f : β) (t : Tri β) : ℤ :=
  if t.1 = f ∧ t.2.2 = 0 then (if t.2.1 then G f else -G f) else 0

/-- The triangle block. -/
def triBlock (G : β → ℤ) (t t' : Tri β) : ℤ :=
  if t.1 = t'.1 ∧ t.2.1 = t'.2.1 then G t.1 * cyc3 t.2.2 t'.2.2 else 0

/-- Tang §7: attach two oriented triangles of weight `G f` at each old frozen index `f`. -/
def attach (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (G : β → ℤ) :
    Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ := fun x y =>
  match x, y with
  | Sum.inl x, Sum.inl y => B x y
  | Sum.inl (Sum.inl _), Sum.inr _ => 0
  | Sum.inl (Sum.inr f), Sum.inr t => att G f t
  | Sum.inr _, Sum.inl (Sum.inl _) => 0
  | Sum.inr t, Sum.inl (Sum.inr f) => -att G f t
  | Sum.inr t, Sum.inr t' => triBlock G t t'

section Blocks

variable (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (G : β → ℤ)

@[simp] lemma attach_old_old (x y : α ⊕ β) : attach B G (Sum.inl x) (Sum.inl y) = B x y := rfl
@[simp] lemma attach_oa_tr (a : α) (t : Tri β) :
    attach B G (Sum.inl (Sum.inl a)) (Sum.inr t) = 0 := rfl
@[simp] lemma attach_of_tr (f : β) (t : Tri β) :
    attach B G (Sum.inl (Sum.inr f)) (Sum.inr t) = att G f t := rfl
@[simp] lemma attach_tr_oa (a : α) (t : Tri β) :
    attach B G (Sum.inr t) (Sum.inl (Sum.inl a)) = 0 := rfl
@[simp] lemma attach_tr_of (f : β) (t : Tri β) :
    attach B G (Sum.inr t) (Sum.inl (Sum.inr f)) = -att G f t := rfl
@[simp] lemma attach_tr_tr (t t' : Tri β) : attach B G (Sum.inr t) (Sum.inr t') = triBlock G t t' :=
  rfl

end Blocks

lemma triBlock_skew (G : β → ℤ) (t t' : Tri β) : triBlock G t' t = -triBlock G t t' := by
  unfold triBlock
  by_cases h : t.1 = t'.1 ∧ t.2.1 = t'.2.1
  · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩, h.1, cyc3_skew]; ring
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), neg_zero]

theorem attach_skew {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (G : β → ℤ) :
    GIsSkew (attach B G) := by
  intro x y
  rcases x with x | t <;> rcases y with y | t'
  · exact hB x y
  · rcases x with a | f <;> simp
  · rcases y with a | f <;> simp
  · exact triBlock_skew G t t'

lemma even_att {G : β → ℤ} (hG : ∀ f, Even (G f)) (f : β) (t : Tri β) : Even (att G f t) := by
  unfold att; split_ifs
  · exact hG f
  · exact (hG f).neg
  · exact ⟨0, by simp⟩

lemma even_triBlock {G : β → ℤ} (hG : ∀ f, Even (G f)) (t t' : Tri β) : Even (triBlock G t t') := by
  unfold triBlock; split_ifs
  · exact (hG t.1).mul_right _
  · exact ⟨0, by simp⟩

theorem attach_even {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : ∀ x y, Even (B x y)) {G : β → ℤ}
    (hG : ∀ f, Even (G f)) (x y : (α ⊕ β) ⊕ Tri β) : Even (attach B G x y) := by
  rcases x with x | t <;> rcases y with y | t'
  · exact hB x y
  · rcases x with a | f
    · simp
    · exact even_att hG f t'
  · rcases y with a | f
    · simp
    · simpa using (even_att hG f t).neg
  · exact even_triBlock hG t t'

/-! ### The restricted charge lemma (T11) -/

/-- **Restricted charge conservation (T11).** If all `v`-weighted neighbours of `k` lie in `T` and the
kernel equation holds at `k` restricted to `T`, then mutation at `k` preserves the `T`-charge of every
row `x ≠ k`. -/
theorem restricted_charge {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℤ} {v : ι → ℤ}
    {k x : ι} (T : Finset ι) (hB : GIsSkew B) (hk : k ∈ T) (hx : x ≠ k)
    (hker : ∑ j ∈ T, B k j * v j = 0) (hout : ∀ j ∉ T, B k j = 0 ∨ v j = 0) :
    ∑ j ∈ T, gmutate k B x j * transport B v k j = ∑ j ∈ T, B x j * v j := by
  have hkk : B k k = 0 := hB.diag k
  -- the budget is the restricted positive budget
  have hbud : budget B v k = ∑ j ∈ T, pos (B k j) * v j := by
    unfold budget
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro j _ hj
    rcases hout j hj with h | h <;> simp [h]
  have hneg : ∑ j ∈ T, pos (B k j) * v j = ∑ j ∈ T, pos (-B k j) * v j := by
    have : ∑ j ∈ T, pos (B k j) * v j - ∑ j ∈ T, pos (-B k j) * v j = ∑ j ∈ T, B k j * v j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← sub_mul, pos_sub_pos_neg]
    linarith
  have herase : ∀ F : ι → ℤ, ∑ j ∈ T, F j = F k + ∑ j ∈ T.erase k, F j :=
    fun F => (Finset.add_sum_erase T F hk).symm
  have hP : ∑ j ∈ T.erase k, pos (B k j) * v j = ∑ j ∈ T, pos (B k j) * v j := by
    rw [herase (fun j => pos (B k j) * v j), hkk, pos_zero, zero_mul, zero_add]
  have hN : ∑ j ∈ T.erase k, pos (-B k j) * v j = ∑ j ∈ T, pos (-B k j) * v j := by
    rw [herase (fun j => pos (-B k j) * v j), hkk, neg_zero, pos_zero, zero_mul, zero_add]
  rw [herase, herase (fun j => B x j * v j)]
  have hoff : ∑ j ∈ T.erase k, gmutate k B x j * transport B v k j =
      ∑ j ∈ T.erase k, B x j * v j +
        (pos (B x k) * ∑ j ∈ T.erase k, pos (B k j) * v j -
          pos (-B x k) * ∑ j ∈ T.erase k, pos (-B k j) * v j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [gmutate_apply_of_ne hx hjk, transport_apply_of_ne _ _ hjk, corr]
    ring
  rw [hoff, hP, hN, ← hneg, ← hbud, gmutate_apply_right, transport_apply_self]
  have := pos_sub_pos_neg (B x k)
  linear_combination (budget B v k) * this

/-! ### Old active mutations commute with attaching the triangles -/

theorem gmutate_attach [DecidableEq α] (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (G : β → ℤ) (a : α) :
    gmutate (Sum.inl (Sum.inl a)) (attach B G) = attach (gmutate (Sum.inl a) B) G := by
  ext x y
  rcases x with x | t <;> rcases y with y | t'
  · simp only [gmutate_apply, attach_old_old, Sum.inl.injEq]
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

theorem gmutateSeq_attach [DecidableEq α] (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (G : β → ℤ) :
    ∀ ks : List α, gmutateSeq (ks.map (fun a => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Tri β)))
      (attach B G) = attach (gmutateSeq (ks.map Sum.inl) B) G
  | [] => rfl
  | a :: ks => by
    simp only [List.map_cons, gmutateSeq_cons]
    rw [gmutate_attach, gmutateSeq_attach]

theorem grelabel_attach (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (G : β → ℤ) (π : Equiv.Perm α) :
    attach (grelabel (π.sumCongr 1) B) G = grelabel ((π.sumCongr 1).sumCongr 1) (attach B G) := by
  ext x y
  rcases x with (a | f) | t <;> rcases y with (b | f') | t' <;> simp

/-- **Prop 7.1, converse.** An old equivalence whose relabelling fixes the old frozen indices lifts. -/
theorem unfreeze_backward [DecidableEq α] {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (G : β → ℤ) {ks : List α}
    {π' : Equiv.Perm α} (h : gmutateSeq (ks.map Sum.inl) B = grelabel (π'.sumCongr 1) B') :
    GMutEquiv (attach B G) (attach B' G) := by
  refine ⟨ks.map (fun a => Sum.inl (Sum.inl a)), (π'.sumCongr 1).sumCongr 1, ?_⟩
  rw [gmutateSeq_attach, h, grelabel_attach]


/-! ### Prop 7.1, forward direction -/

section Forward

variable [DecidableEq α] [Fintype α] [Fintype β]

/-- The indicator of the triangle vertices (Tang's column: `0` on old indices, `1` on new ones). -/
def vTri : (α ⊕ β) ⊕ Tri β → ℤ := fun z => match z with
  | Sum.inl _ => 0
  | Sum.inr _ => 1

omit [DecidableEq β] [DecidableEq α] [Fintype α] [Fintype β] in
lemma vTri_nonneg : ∀ z : (α ⊕ β) ⊕ Tri β, 0 ≤ vTri z := by
  intro z; rcases z with z | t <;> simp [vTri]

omit [DecidableEq α] [DecidableEq β] in
lemma sum_tri (F : Tri β → ℤ) : ∑ t, F t = ∑ f, ∑ b : Bool, ∑ i : Fin 3, F (f, b, i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]

omit [DecidableEq α] in
omit [DecidableEq β] in
lemma mulVec_vTri (M : Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ) (z : (α ⊕ β) ⊕ Tri β) :
    (M *ᵥ vTri) z = ∑ t, M z (Sum.inr t) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, vTri, mul_zero, Finset.sum_const_zero,
    zero_add, mul_one]

lemma sum_att (G : β → ℤ) (f : β) : ∑ t, att G f t = 0 := by
  rw [sum_tri, Finset.sum_eq_single f]
  · simp [att]
  · intro f' _ hf'
    simp [att, hf']
  · simp

lemma sum_triBlock_row (G : β → ℤ) (t : Tri β) : ∑ t', triBlock G t t' = 0 := by
  rw [sum_tri, Finset.sum_eq_single t.1]
  · rw [Fintype.sum_bool]
    rcases t with ⟨f, b, i⟩
    cases b <;> simp [triBlock, ← Finset.mul_sum, sum_cyc3_row]
  · intro f' _ hf'
    simp [triBlock, Ne.symm hf']
  · simp

omit [Fintype β] in
lemma sum_triBlock_col (G : β → ℤ) (f : β) (b : Bool) (t' : Tri β) :
    ∑ i : Fin 3, triBlock G (f, b, i) t' = 0 := by
  unfold triBlock
  by_cases h : f = t'.1 ∧ b = t'.2.1
  · simp only [h, and_self, if_true]
    rw [← Finset.mul_sum, sum_cyc3_col, mul_zero]
  · simp [h]

omit [Fintype β] in
lemma sum_att_tri (G : β → ℤ) (f f' : β) (b : Bool) :
    ∑ i : Fin 3, att G f' (f, b, i) = if f = f' then (if b then G f' else -G f') else 0 := by
  simp only [att, Fin.sum_univ_three]
  by_cases h : f = f' <;> simp [h]

omit [DecidableEq α] in
theorem good_attach {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (hev : ∀ x y, Even (B x y))
    {G : β → ℤ} (hGe : ∀ f, Even (G f)) :
    Good (fun _ => True) (⟨attach B G, vTri⟩ : St ((α ⊕ β) ⊕ Tri β)) where
  skew := attach_skew hB G
  even := fun i j _ _ => attach_even hev hGe i j
  frz := fun _ h => absurd trivial h
  ker := by
    intro z _
    rw [mulVec_vTri]
    rcases z with (a | f) | t
    · simp
    · simpa using sum_att G f
    · simpa using sum_triBlock_row G t

omit [DecidableEq α] in
theorem inc_attach (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) {G : β → ℤ} (hG : ∀ f, 2 ≤ G f)
    (k : (α ⊕ β) ⊕ Tri β) : Inc (⟨attach B G, vTri⟩ : St ((α ⊕ β) ⊕ Tri β)) k := by
  unfold Inc
  rcases k with x | t
  · simp only [vTri, mul_zero]
    exact budget_nonneg vTri_nonneg _
  · have hle : pos (attach B G (Sum.inr t) (Sum.inr (t.1, t.2.1, t.2.2 + 1))) *
        vTri (Sum.inr (t.1, t.2.1, t.2.2 + 1) : (α ⊕ β) ⊕ Tri β) ≤ budget (attach B G) vTri (Sum.inr t) :=
      Finset.single_le_sum (f := fun j => pos (attach B G (Sum.inr t) j) * vTri j)
        (fun j _ => mul_nonneg (pos_nonneg _) (vTri_nonneg j)) (Finset.mem_univ _)
    simp only [attach_tr_tr, triBlock, and_self, if_true, cyc3, if_true, mul_one, vTri] at hle
    rw [pos_of_nonneg (by linarith [hG t.1])] at hle
    simp only [vTri]
    linarith [hG t.1]

/-! #### The endpoint: old frozen coordinates vanish -/

lemma mulVec_grelabel {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Equiv.Perm ι)
    (A : Matrix ι ι ℤ) (w : ι → ℤ) (z : ι) :
    (grelabel π A *ᵥ w) z = (A *ᵥ (w ∘ π.symm)) (π z) := by
  simp only [mulVec, dotProduct, grelabel_apply, Function.comp]
  rw [show (∑ y, A (π z) y * w (π.symm y)) = ∑ x, A (π z) (π x) * w (π.symm (π x)) from
    (Equiv.sum_comp π (fun y => A (π z) y * w (π.symm y))).symm]
  simp

lemma zero_of_ker_attach {B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {G : β → ℤ} (hG : ∀ f, 2 ≤ G f)
    {w : (α ⊕ β) ⊕ Tri β → ℤ} (hker : ∀ z, (attach B' G *ᵥ w) z = 0) (f : β) :
    w (Sum.inl (Sum.inr f)) = 0 := by
  have hsum : ∑ i : Fin 3, (attach B' G *ᵥ w) (Sum.inr (f, true, i)) = 0 := by
    simp [hker]
  simp only [mulVec, dotProduct] at hsum
  rw [Finset.sum_comm] at hsum
  have hc : ∀ y : (α ⊕ β) ⊕ Tri β, ∑ i : Fin 3, attach B' G (Sum.inr (f, true, i)) y * w y =
      (if y = Sum.inl (Sum.inr f) then -G f else 0) * w y := by
    intro y
    rw [← Finset.sum_mul]
    congr 1
    rcases y with (a | f') | t'
    · simp
    · simp only [attach_tr_of, Finset.sum_neg_distrib, sum_att_tri, Sum.inl.injEq, Sum.inr.injEq]
      by_cases h : f = f'
      · subst h; simp
      · simp [h, Ne.symm h]
    · simp [sum_triBlock_col]
  simp only [hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  have := hG f
  nlinarith [hsum]

/-! #### Triangle invariants -/

/-- Old frozen indices. -/
def IsOF (z : (α ⊕ β) ⊕ Tri β) : Prop := ∃ f, z = Sum.inl (Sum.inr f)

instance (z : (α ⊕ β) ⊕ Tri β) : Decidable (IsOF z) :=
  match z with
  | Sum.inl (Sum.inl _) => isFalse (by rintro ⟨f, hf⟩; cases hf)
  | Sum.inl (Sum.inr f) => isTrue ⟨f, rfl⟩
  | Sum.inr _ => isFalse (by rintro ⟨f, hf⟩; cases hf)

/-- Triangles are disjoint and attached only at their own old frozen index. -/
structure TriShape (M : Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ) : Prop where
  skew : GIsSkew M
  tt : ∀ t t' : Tri β, (t.1 ≠ t'.1 ∨ t.2.1 ≠ t'.2.1) → M (Sum.inr t) (Sum.inr t') = 0
  ot : ∀ (x : α ⊕ β) (t : Tri β), x ≠ Sum.inr t.1 →
    M (Sum.inl x) (Sum.inr t) = 0 ∧ M (Sum.inr t) (Sum.inl x) = 0

omit [DecidableEq α] [Fintype α] [Fintype β] in
lemma triShape_attach {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (G : β → ℤ) :
    TriShape (attach B G) where
  skew := attach_skew hB G
  tt t t' h := by
    simp only [attach_tr_tr, triBlock]
    rw [if_neg]; tauto
  ot x t h := by
    rcases x with a | f
    · simp
    · have : t.1 ≠ f := fun e => h (by rw [e])
      simp [att, this]

omit [Fintype α] [Fintype β] in
lemma TriShape.gmutate {M : Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ} (hM : TriShape M)
    {k : (α ⊕ β) ⊕ Tri β} (hk : ¬ IsOF k) : TriShape (gmutate k M) where
  skew := hM.skew.gmutate k
  tt t t' h := by
    rw [gmutate_apply]
    by_cases hc : (Sum.inr t : (α ⊕ β) ⊕ Tri β) = k ∨ (Sum.inr t' : (α ⊕ β) ⊕ Tri β) = k
    · rw [if_pos hc, hM.tt t t' h, neg_zero]
    · rw [if_neg hc, hM.tt t t' h, zero_add]
      rcases k with (a | f) | t''
      · rw [(hM.ot (Sum.inl a) t (by simp)).2, corr_zero_left]
      · exact absurd ⟨f, rfl⟩ hk
      · by_cases h1 : t.1 = t''.1 ∧ t.2.1 = t''.2.1
        · have h2 : t''.1 ≠ t'.1 ∨ t''.2.1 ≠ t'.2.1 := by
            rcases h with h | h
            · left; rwa [← h1.1]
            · right; rwa [← h1.2]
          rw [hM.tt t'' t' h2, corr_zero_right]
        · have h2 : t.1 ≠ t''.1 ∨ t.2.1 ≠ t''.2.1 := by tauto
          rw [hM.tt t t'' h2, corr_zero_left]
  ot x t h := by
    constructor
    · rw [gmutate_apply]
      by_cases hc : (Sum.inl x : (α ⊕ β) ⊕ Tri β) = k ∨ (Sum.inr t : (α ⊕ β) ⊕ Tri β) = k
      · rw [if_pos hc, (hM.ot x t h).1, neg_zero]
      · rw [if_neg hc, (hM.ot x t h).1, zero_add]
        rcases k with (a | f) | t''
        · rw [(hM.ot (Sum.inl a) t (by simp)).1, corr_zero_right]
        · exact absurd ⟨f, rfl⟩ hk
        · by_cases hx : x = Sum.inr t''.1
          · have h2 : t''.1 ≠ t.1 ∨ t''.2.1 ≠ t.2.1 := by
              left; intro e; exact h (by rw [hx, e])
            rw [hM.tt t'' t h2, corr_zero_right]
          · rw [(hM.ot x t'' hx).1, corr_zero_left]
    · rw [gmutate_apply]
      by_cases hc : (Sum.inr t : (α ⊕ β) ⊕ Tri β) = k ∨ (Sum.inl x : (α ⊕ β) ⊕ Tri β) = k
      · rw [if_pos hc, (hM.ot x t h).2, neg_zero]
      · rw [if_neg hc, (hM.ot x t h).2, zero_add]
        rcases k with (a | f) | t''
        · rw [(hM.ot (Sum.inl a) t (by simp)).2, corr_zero_left]
        · exact absurd ⟨f, rfl⟩ hk
        · by_cases hx : x = Sum.inr t''.1
          · have h2 : t.1 ≠ t''.1 ∨ t.2.1 ≠ t''.2.1 := by
              left; intro e; exact h (by rw [hx, e])
            rw [hM.tt t t'' h2, corr_zero_left]
          · rw [(hM.ot x t'' hx).2, corr_zero_right]

/-- The vertices of triangle `(f, true)`. -/
def triSet (f : β) : Finset ((α ⊕ β) ⊕ Tri β) :=
  Finset.univ.map ⟨fun i : Fin 3 => Sum.inr (f, true, i), fun i j h => by simpa using h⟩

omit [DecidableEq α] [DecidableEq β] [Fintype α] in
omit [Fintype β] in
lemma mem_triSet {f : β} {z : (α ⊕ β) ⊕ Tri β} :
    z ∈ triSet f ↔ ∃ i, z = Sum.inr (f, true, i) := by
  simp [triSet, eq_comm]

/-- The invariants used before the first mutation at an old frozen index. -/
structure TriInv (G : β → ℤ) (st : St ((α ⊕ β) ⊕ Tri β)) : Prop where
  shape : TriShape st.B
  charge : ∀ f, ∑ j ∈ triSet f, st.B (Sum.inl (Sum.inr f)) j * st.v j = G f

lemma TriInv.mut {G : β → ℤ} {st : St ((α ⊕ β) ⊕ Tri β)} (h : TriInv G st)
    (hgood : Good (fun _ => True) st) (hvf : ∀ f, st.v (Sum.inl (Sum.inr f)) = 0)
    {k : (α ⊕ β) ⊕ Tri β} (hk : ¬ IsOF k) : TriInv G (st.mut k) where
  shape := h.shape.gmutate hk
  charge f := by
    simp only [St.mut_B, St.mut_v]
    rw [← h.charge f]
    by_cases hkT : k ∈ triSet f
    · obtain ⟨i₀, rfl⟩ := mem_triSet.1 hkT
      have hout : ∀ j ∉ triSet f, st.B (Sum.inr (f, true, i₀)) j = 0 ∨ st.v j = 0 := by
        intro j hj
        rcases j with (a | f') | t'
        · exact Or.inl (h.shape.ot (Sum.inl a) _ (by simp)).2
        · by_cases hf : f' = f
          · subst hf; exact Or.inr (hvf f')
          · exact Or.inl (h.shape.ot (Sum.inr f') _ (by simpa using hf)).2
        · refine Or.inl (h.shape.tt _ _ ?_)
          by_contra hc
          push Not at hc
          apply hj
          rw [mem_triSet]
          exact ⟨t'.2.2, by rw [show t' = (t'.1, t'.2.1, t'.2.2) from rfl, ← hc.1, ← hc.2]⟩
      apply restricted_charge (triSet f) h.shape.skew hkT (by simp)
      · rw [← hgood.ker _ trivial]
        simp only [mulVec, dotProduct]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        rcases hout j hj with h0 | h0 <;> simp [h0]
      · exact hout
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨i, rfl⟩ := mem_triSet.1 hj
      have hjk : (Sum.inr (f, true, i) : (α ⊕ β) ⊕ Tri β) ≠ k := fun e => hkT (e ▸ hj)
      have hfk : (Sum.inl (Sum.inr f) : (α ⊕ β) ⊕ Tri β) ≠ k := fun e => hk ⟨f, e.symm⟩
      rw [gmutate_apply_of_ne hfk hjk, transport_apply_of_ne _ _ hjk]
      have hz : st.B k (Sum.inr (f, true, i)) = 0 := by
        rcases k with (a | f') | t''
        · exact (h.shape.ot (Sum.inl a) _ (by simp)).1
        · exact absurd ⟨f', rfl⟩ hk
        · refine h.shape.tt _ _ ?_
          by_contra hc
          push Not at hc
          apply hkT
          rw [mem_triSet]
          exact ⟨t''.2.2, by rw [show t'' = (t''.1, t''.2.1, t''.2.2) from rfl, hc.1, hc.2]⟩
      rw [hz, corr_zero_right, add_zero]

omit [DecidableEq α] [Fintype α] [Fintype β] in
lemma triInv_attach {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (G : β → ℤ) :
    TriInv G (⟨attach B G, vTri⟩ : St ((α ⊕ β) ⊕ Tri β)) where
  shape := triShape_attach hB G
  charge f := by
    simp only [triSet, Finset.sum_map, Function.Embedding.coeFn_mk, attach_of_tr, vTri, mul_one]
    simp [att]

/-! #### The old block -/

/-- The old block of a matrix on the enlarged index type. -/
def oldBlock (M : Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ) : Matrix (α ⊕ β) (α ⊕ β) ℤ :=
  fun x y => M (Sum.inl x) (Sum.inl y)

/-- The old active letter, if any. -/
def oldA (z : (α ⊕ β) ⊕ Tri β) : Option α := match z with
  | Sum.inl (Sum.inl a) => some a
  | _ => none

omit [Fintype α] [Fintype β] in
lemma oldBlock_gmutate {M : Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ} (hM : TriShape M)
    {k : (α ⊕ β) ⊕ Tri β} (hk : ¬ IsOF k) :
    oldBlock (gmutate k M) = gmutateSeq (((oldA k).toList).map Sum.inl) (oldBlock M) := by
  ext x y
  rcases k with (a | f) | t
  · simp only [oldA, Option.toList_some, List.map_cons, List.map_nil, gmutateSeq_cons,
      gmutateSeq_nil, oldBlock, gmutate_apply, Sum.inl.injEq]
  · exact absurd ⟨f, rfl⟩ hk
  · simp only [oldA, Option.toList_none, List.map_nil, gmutateSeq_nil, oldBlock]
    rw [gmutate_apply, if_neg (by simp)]
    by_cases hx : x = Sum.inr t.1
    · by_cases hy : y = Sum.inr t.1
      · subst hx hy
        rw [hM.skew (Sum.inl (Sum.inr t.1)) (Sum.inr t), corr_neg_self, add_zero]
      · rw [(hM.ot y t hy).2, corr_zero_right, add_zero]
    · rw [(hM.ot x t hx).1, corr_zero_left, add_zero]

omit [Fintype α] [Fintype β] in
lemma oldBlock_gmutateSeq :
    ∀ (ws : List ((α ⊕ β) ⊕ Tri β)) {M : Matrix ((α ⊕ β) ⊕ Tri β) ((α ⊕ β) ⊕ Tri β) ℤ},
      TriShape M → (∀ z ∈ ws, ¬ IsOF z) →
      oldBlock (gmutateSeq ws M) = gmutateSeq ((ws.filterMap oldA).map Sum.inl) (oldBlock M)
  | [], _, _, _ => rfl
  | k :: ws, M, hM, hws => by
    have hk : ¬ IsOF k := hws k (by simp)
    rw [gmutateSeq_cons, oldBlock_gmutateSeq ws (hM.gmutate hk) (fun z hz => hws z (by simp [hz])),
      oldBlock_gmutate hM hk, ← gmutateSeq_append]
    congr 1
    cases h : oldA k <;> simp [h]

/-! #### Splitting at the first old frozen letter -/

lemma exists_first {γ : Type*} (P : γ → Prop) [DecidablePred P] :
    ∀ l : List γ, (∃ x ∈ l, P x) → ∃ pre x post, l = pre ++ x :: post ∧ P x ∧ ∀ y ∈ pre, ¬ P y
  | [], ⟨_, hx, _⟩ => absurd hx (by simp)
  | a :: l, h => by
    by_cases ha : P a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hpx ha
      · obtain ⟨pre, y, post, he, hy, hpre⟩ := exists_first P l ⟨x, hx, hpx⟩
        refine ⟨a :: pre, y, post, by simp [he], hy, ?_⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ha
        · exact hpre z hz

/-- **Prop 7.1** (Tang §7). If the endpoint relabelling maps old indices to old indices and fixes every
old frozen index, an ordinary equivalence of the enlarged matrices gives an equivalence of the old
matrices by old active mutations, with a relabelling fixing the old frozen indices. -/
theorem unfreeze_forward {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {G : β → ℤ} (hB : GIsSkew B)
    (hev : ∀ x y, Even (B x y)) (hG : ∀ f, 2 ≤ G f) (hGe : ∀ f, Even (G f))
    {ks : List ((α ⊕ β) ⊕ Tri β)} {π : Equiv.Perm ((α ⊕ β) ⊕ Tri β)}
    (h : gmutateSeq ks (attach B G) = grelabel π (attach B' G))
    (hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y)
    (hfr : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f)) :
    ∃ (ks' : List α) (π' : Equiv.Perm α),
      gmutateSeq (ks'.map Sum.inl) B = grelabel (π'.sumCongr 1) B' := by
  set s₀ : St ((α ⊕ β) ⊕ Tri β) := ⟨attach B G, vTri⟩ with hs₀
  have hgood₀ : Good (fun _ => True) s₀ := good_attach hB hev hGe
  obtain ⟨ks', hp, hrun⟩ := normalize hgood₀ vTri_nonneg (fun k _ => inc_attach B hG k) ks
    (fun _ _ => trivial)
  have hendB : (s₀.run ks').B = grelabel π (attach B' G) := by rw [hrun, St.run_B]; exact h
  -- old frozen coordinates vanish at the endpoint
  have hend : ∀ f, (s₀.run ks').v (Sum.inl (Sum.inr f)) = 0 := by
    intro f
    have hker : ∀ z, (grelabel π (attach B' G) *ᵥ (s₀.run ks').v) z = 0 := by
      intro z; rw [← hendB]; exact (hgood₀.run hp.active).ker z trivial
    have hker' : ∀ z, (attach B' G *ᵥ ((s₀.run ks').v ∘ π.symm)) z = 0 := by
      intro z
      have := hker (π.symm z)
      rwa [mulVec_grelabel, Equiv.apply_symm_apply] at this
    have := zero_of_ker_attach hG hker' f
    have hπ : π.symm (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f) := by
      rw [Equiv.symm_apply_eq, hfr]
    simpa [hπ] using this
  -- hence along the whole path
  have hzero : ∀ ks₁ ks₂, ks' = ks₁ ++ ks₂ → ∀ f, (s₀.run ks₁).v (Sum.inl (Sum.inr f)) = 0 := by
    intro ks₁ ks₂ he f
    rw [he] at hp hend
    have h1 := (hp.v_le (Sum.inl (Sum.inr f))).1
    have h2 := (hp.v_le (Sum.inl (Sum.inr f))).2
    have h0 : s₀.v (Sum.inl (Sum.inr f)) = 0 := rfl
    rw [hend f] at h2
    omega
  -- triangle invariants along prefixes without old frozen letters
  have hinv : ∀ ks₁ ks₂, ks' = ks₁ ++ ks₂ → (∀ z ∈ ks₁, ¬ IsOF z) → TriInv G (s₀.run ks₁) := by
    intro ks₁
    induction ks₁ using List.reverseRecOn with
    | nil => intro _ _ _; exact triInv_attach hB G
    | append_singleton l z ih =>
      intro ks₂ he hno
      have he' : ks' = l ++ (z :: ks₂) := by rw [he]; simp
      have hl := ih (z :: ks₂) he' (fun y hy => hno y (by simp [hy]))
      rw [St.run_concat]
      exact hl.mut (hgood₀.run (fun _ _ => trivial)) (hzero l (z :: ks₂) he')
        (hno z (by simp))
  -- no letter is an old frozen index
  have hnofr : ∀ z ∈ ks', ¬ IsOF z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨pre, z, post, he, ⟨f, rfl⟩, hpre⟩ := exists_first IsOF ks' hcon
    have hT := hinv pre (Sum.inl (Sum.inr f) :: post) he hpre
    set σ := s₀.run pre
    have hnn : ∀ i, 0 ≤ σ.v i := by
      rw [he, NonDecPath.append_iff] at hp
      exact hp.1.nonneg vTri_nonneg
    have hvf : σ.v (Sum.inl (Sum.inr f)) = 0 := hzero pre _ he f
    have hvf' : (σ.mut (Sum.inl (Sum.inr f))).v (Sum.inl (Sum.inr f)) = 0 := by
      have := hzero (pre ++ [Sum.inl (Sum.inr f)]) post (by rw [he]; simp) f
      rwa [St.run_concat] at this
    have hbud : G f ≤ budget σ.B σ.v (Sum.inl (Sum.inr f)) := by
      rw [← hT.charge f]
      calc ∑ j ∈ triSet f, σ.B (Sum.inl (Sum.inr f)) j * σ.v j
          ≤ ∑ j ∈ triSet f, pos (σ.B (Sum.inl (Sum.inr f)) j) * σ.v j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn j)
        _ ≤ budget σ.B σ.v (Sum.inl (Sum.inr f)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => mul_nonneg (pos_nonneg _) (hnn j))
    rw [St.mut_v_self, hvf] at hvf'
    have := hG f
    omega
  -- the old block
  have hold' := oldBlock_gmutateSeq ks' (triShape_attach hB G) hnofr
  have hoB : oldBlock (attach B G) = B := rfl
  rw [hoB] at hold'
  have hsame : gmutateSeq ks' (attach B G) = grelabel π (attach B' G) := by
    have := St.run_B ks' s₀
    rw [hendB] at this
    exact this.symm
  rw [hsame] at hold'
  -- restrict the relabelling
  choose τf hτf using hold
  have hτinj : Function.Injective τf := by
    intro x x' he
    have : π (Sum.inl x) = π (Sum.inl x') := by rw [hτf, hτf, he]
    simpa using π.injective this
  set τ := Equiv.ofBijective τf (Finite.injective_iff_bijective.1 hτinj) with hτ
  have hτa : ∀ x, π (Sum.inl x) = Sum.inl (τ x) := hτf
  have hτfr : ∀ f, τ (Sum.inr f) = Sum.inr f := by
    intro f
    have := hτa (Sum.inr f)
    rw [hfr] at this
    exact (Sum.inl.inj this).symm
  have hα : ∀ a, ∃ b, τ (Sum.inl a) = Sum.inl b := by
    intro a
    rcases hτ' : τ (Sum.inl a) with b | f
    · exact ⟨b, rfl⟩
    · rw [← hτfr f] at hτ'
      exact absurd (τ.injective hτ') (by simp)
  choose pf hpf using hα
  have hpinj : Function.Injective pf := by
    intro a a' he
    have : τ (Sum.inl a) = τ (Sum.inl a') := by rw [hpf, hpf, he]
    simpa using τ.injective this
  set π' := Equiv.ofBijective pf (Finite.injective_iff_bijective.1 hpinj) with hπ'
  refine ⟨ks'.filterMap oldA, π', ?_⟩
  rw [← hold']
  ext x y
  have hx : π (Sum.inl x) = Sum.inl ((π'.sumCongr 1) x) := by
    rcases x with a | f
    · rw [hτa, hpf]; rfl
    · rw [hfr]; rfl
  have hy : π (Sum.inl y) = Sum.inl ((π'.sumCongr 1) y) := by
    rcases y with a | f
    · rw [hτa, hpf]; rfl
    · rw [hfr]; rfl
  simp only [oldBlock, grelabel_apply, hx, hy, attach_old_old]

end Forward

end Tang
