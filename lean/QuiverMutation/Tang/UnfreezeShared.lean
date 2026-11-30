import QuiverMutation.Tang.Unfreeze

/-!
# Prop 7.1 with two shared triangles (size reduction, trim T2)

`docs/size-reduction/TRIM.md`, §T2. Tang's §7 attaches two oriented triangles to *each* old frozen
index. Here only **two triangles in total** are attached: `T₊ = {(true, i)}` and `T₋ = {(false, i)}`
(oriented 3-cycles of weight `W`), and **every** old frozen index `f` is joined to vertex `0` of
`T₊` with weight `c f > 0` and to vertex `0` of `T₋` with weight `-c f`.

The proof follows `Tang/Unfreeze.lean`:
* `good_attach2`, `inc_attach2`: the column `vAnc` (`0` on old indices, `1` on the anchors) is a
  kernel vector and every index is mutable;
* `zero_of_ker_attach2`: at the endpoint, summing the kernel equations over `T₊` gives
  `∑_f c f · w f = 0`, hence `w f = 0` for every old frozen `f` (as `w ≥ 0`);
* `AncShape`: the anchors are not adjacent to old active indices nor to each other, and on the
  anchors every old frozen row is `c f` times a common row `ρ` (**proportionality**); preserved by
  mutations at non-frozen indices (`corr (c x) y = c · corr x y`). Consequently a mutation at an
  anchor changes no old entry: frozen–frozen entries move by `c f c g · corr (ρ k) (-ρ k) = 0`;
* `ChargeInv`: the charge `∑_{j ∈ T₊} B(f, j) v(j) = c f` is conserved (`restricted_charge`);
* `unfreeze_forward2` (**Prop 7.1, shared anchors**) and `unfreeze_backward2`.
-/

namespace Tang

open QuiverMutation Matrix

/-- The six anchor vertices: `(true, i)` form `T₊`, `(false, i)` form `T₋`. -/
abbrev Anc := Bool × Fin 3

variable {α β : Type*}

/-- The attachment of the old frozen index `f` at anchor `t`: `± c f` at vertex `0`. -/
def att2 (c : β → ℤ) (f : β) (t : Anc) : ℤ := if t.2 = 0 then (if t.1 then c f else -c f) else 0

/-- The common attachment row: `att2 c f = c f • ρ₀`. -/
def rho0 (t : Anc) : ℤ := if t.2 = 0 then (if t.1 then 1 else -1) else 0

lemma att2_eq (c : β → ℤ) (f : β) (t : Anc) : att2 c f t = c f * rho0 t := by
  unfold att2 rho0; split_ifs <;> ring

/-- The anchor block: two oriented 3-cycles of weight `W`. -/
def ancBlock (W : ℤ) (t t' : Anc) : ℤ := if t.1 = t'.1 then W * cyc3 t.2 t'.2 else 0

/-- Attach the two shared triangles to all old frozen indices. -/
def attach2 (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ) (W : ℤ) :
    Matrix ((α ⊕ β) ⊕ Anc) ((α ⊕ β) ⊕ Anc) ℤ := fun x y =>
  match x, y with
  | Sum.inl x, Sum.inl y => B x y
  | Sum.inl (Sum.inl _), Sum.inr _ => 0
  | Sum.inl (Sum.inr f), Sum.inr t => att2 c f t
  | Sum.inr _, Sum.inl (Sum.inl _) => 0
  | Sum.inr t, Sum.inl (Sum.inr f) => -att2 c f t
  | Sum.inr t, Sum.inr t' => ancBlock W t t'

section Blocks

variable (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ) (W : ℤ)

@[simp] lemma attach2_old_old (x y : α ⊕ β) : attach2 B c W (Sum.inl x) (Sum.inl y) = B x y := rfl
@[simp] lemma attach2_oa_an (a : α) (t : Anc) :
    attach2 B c W (Sum.inl (Sum.inl a)) (Sum.inr t) = 0 := rfl
@[simp] lemma attach2_of_an (f : β) (t : Anc) :
    attach2 B c W (Sum.inl (Sum.inr f)) (Sum.inr t) = att2 c f t := rfl
@[simp] lemma attach2_an_oa (a : α) (t : Anc) :
    attach2 B c W (Sum.inr t) (Sum.inl (Sum.inl a)) = 0 := rfl
@[simp] lemma attach2_an_of (f : β) (t : Anc) :
    attach2 B c W (Sum.inr t) (Sum.inl (Sum.inr f)) = -att2 c f t := rfl
@[simp] lemma attach2_an_an (t t' : Anc) :
    attach2 B c W (Sum.inr t) (Sum.inr t') = ancBlock W t t' := rfl

end Blocks

lemma ancBlock_skew (W : ℤ) (t t' : Anc) : ancBlock W t' t = -ancBlock W t t' := by
  unfold ancBlock
  by_cases h : t.1 = t'.1
  · rw [if_pos h, if_pos h.symm, cyc3_skew]; ring
  · rw [if_neg h, if_neg (fun h' => h h'.symm), neg_zero]

theorem attach2_skew {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (c : β → ℤ) (W : ℤ) :
    GIsSkew (attach2 B c W) := by
  intro x y
  rcases x with x | t <;> rcases y with y | t'
  · exact hB x y
  · rcases x with a | f <;> simp
  · rcases y with a | f <;> simp
  · exact ancBlock_skew W t t'

theorem attach2_even {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : ∀ x y, Even (B x y)) {c : β → ℤ}
    (hc : ∀ f, Even (c f)) {W : ℤ} (hW : Even W) (x y : (α ⊕ β) ⊕ Anc) :
    Even (attach2 B c W x y) := by
  have hatt : ∀ f t, Even (att2 c f t) := by
    intro f t; unfold att2; split_ifs
    · exact hc f
    · exact (hc f).neg
    · exact ⟨0, by simp⟩
  have hanc : ∀ t t', Even (ancBlock W t t') := by
    intro t t'; unfold ancBlock; split_ifs
    · exact hW.mul_right _
    · exact ⟨0, by simp⟩
  rcases x with x | t <;> rcases y with y | t'
  · exact hB x y
  · rcases x with a | f
    · simp
    · exact hatt f t'
  · rcases y with a | f
    · simp
    · simpa using (hatt f t).neg
  · exact hanc t t'

/-! ### Old active mutations commute with attaching the anchors -/

theorem gmutate_attach2 [DecidableEq α] [DecidableEq β] (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ)
    (W : ℤ) (a : α) :
    gmutate (Sum.inl (Sum.inl a)) (attach2 B c W) = attach2 (gmutate (Sum.inl a) B) c W := by
  ext x y
  rcases x with x | t <;> rcases y with y | t'
  · simp only [gmutate_apply, attach2_old_old, Sum.inl.injEq]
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

theorem gmutateSeq_attach2 [DecidableEq α] [DecidableEq β] (B : Matrix (α ⊕ β) (α ⊕ β) ℤ)
    (c : β → ℤ) (W : ℤ) :
    ∀ ks : List α, gmutateSeq (ks.map (fun a => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Anc)))
      (attach2 B c W) = attach2 (gmutateSeq (ks.map Sum.inl) B) c W
  | [] => rfl
  | a :: ks => by
    simp only [List.map_cons, gmutateSeq_cons]
    rw [gmutate_attach2, gmutateSeq_attach2]

theorem grelabel_attach2 (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ) (W : ℤ) (π : Equiv.Perm α) :
    attach2 (grelabel (π.sumCongr 1) B) c W =
      grelabel ((π.sumCongr 1).sumCongr 1) (attach2 B c W) := by
  ext x y
  rcases x with (a | f) | t <;> rcases y with (b | f') | t' <;> simp

/-- **Prop 7.1, converse (shared anchors).** -/
theorem unfreeze_backward2 [DecidableEq α] [DecidableEq β] {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ}
    (c : β → ℤ) (W : ℤ) {ks : List α} {π' : Equiv.Perm α}
    (h : gmutateSeq (ks.map Sum.inl) B = grelabel (π'.sumCongr 1) B') :
    GMutEquiv (attach2 B c W) (attach2 B' c W) := by
  refine ⟨ks.map (fun a => Sum.inl (Sum.inl a)), (π'.sumCongr 1).sumCongr 1, ?_⟩
  rw [gmutateSeq_attach2, h, grelabel_attach2]

/-! ### Prop 7.1, forward direction -/

section Forward

variable [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- The indicator of the anchor vertices. -/
def vAnc : (α ⊕ β) ⊕ Anc → ℤ := fun z => match z with
  | Sum.inl _ => 0
  | Sum.inr _ => 1

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma vAnc_nonneg : ∀ z : (α ⊕ β) ⊕ Anc, 0 ≤ vAnc z := by
  intro z; rcases z with z | t <;> simp [vAnc]

omit [DecidableEq α] [DecidableEq β] in
lemma mulVec_vAnc (M : Matrix ((α ⊕ β) ⊕ Anc) ((α ⊕ β) ⊕ Anc) ℤ) (z : (α ⊕ β) ⊕ Anc) :
    (M *ᵥ vAnc) z = ∑ t, M z (Sum.inr t) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, vAnc, mul_zero, Finset.sum_const_zero,
    zero_add, mul_one]

omit [DecidableEq β] in
lemma sum_anc (F : Anc → ℤ) : ∑ t, F t = ∑ i : Fin 3, F (true, i) + ∑ i : Fin 3, F (false, i) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]

omit [DecidableEq β] [Fintype β] in
lemma sum_att2 (c : β → ℤ) (f : β) : ∑ t, att2 c f t = 0 := by
  rw [sum_anc]; simp [att2]

omit [DecidableEq β] in
lemma sum_ancBlock_row (W : ℤ) (t : Anc) : ∑ t', ancBlock W t t' = 0 := by
  rw [sum_anc]
  rcases t with ⟨b, i⟩
  cases b <;> simp [ancBlock, ← Finset.mul_sum, sum_cyc3_row]

omit [DecidableEq α] [DecidableEq β] in
theorem good_attach2 {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (hev : ∀ x y, Even (B x y))
    {c : β → ℤ} (hce : ∀ f, Even (c f)) {W : ℤ} (hWe : Even W) :
    Good (fun _ => True) (⟨attach2 B c W, vAnc⟩ : St ((α ⊕ β) ⊕ Anc)) where
  skew := attach2_skew hB c W
  even := fun i j _ _ => attach2_even hev hce hWe i j
  frz := fun _ h => absurd trivial h
  ker := by
    intro z _
    rw [mulVec_vAnc]
    rcases z with (a | f) | t
    · simp
    · simpa using sum_att2 c f
    · simpa using sum_ancBlock_row W t

omit [DecidableEq α] [DecidableEq β] in
theorem inc_attach2 (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ) {W : ℤ} (hW : 2 ≤ W)
    (k : (α ⊕ β) ⊕ Anc) : Inc (⟨attach2 B c W, vAnc⟩ : St ((α ⊕ β) ⊕ Anc)) k := by
  unfold Inc
  rcases k with x | t
  · simp only [vAnc, mul_zero]
    exact budget_nonneg vAnc_nonneg _
  · have hle : pos (attach2 B c W (Sum.inr t) (Sum.inr (t.1, t.2 + 1))) *
        vAnc (Sum.inr (t.1, t.2 + 1) : (α ⊕ β) ⊕ Anc) ≤ budget (attach2 B c W) vAnc (Sum.inr t) :=
      Finset.single_le_sum (f := fun j => pos (attach2 B c W (Sum.inr t) j) * vAnc j)
        (fun j _ => mul_nonneg (pos_nonneg _) (vAnc_nonneg j)) (Finset.mem_univ _)
    simp only [attach2_an_an, ancBlock, if_true, cyc3, if_true, mul_one, vAnc] at hle
    rw [pos_of_nonneg (by linarith)] at hle
    simp only [vAnc]
    linarith

/-! #### The endpoint: old frozen coordinates vanish -/

omit [DecidableEq α] [DecidableEq β] in
lemma zero_of_ker_attach2 {B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {c : β → ℤ} (hc : ∀ f, 0 < c f)
    {W : ℤ} {w : (α ⊕ β) ⊕ Anc → ℤ} (hker : ∀ z, (attach2 B' c W *ᵥ w) z = 0)
    (hw : ∀ z, 0 ≤ w z) (f : β) : w (Sum.inl (Sum.inr f)) = 0 := by
  have hsum : ∑ i : Fin 3, (attach2 B' c W *ᵥ w) (Sum.inr (true, i)) = 0 := by
    simp [hker]
  simp only [mulVec, dotProduct] at hsum
  rw [Finset.sum_comm] at hsum
  have hcol : ∀ y : (α ⊕ β) ⊕ Anc, ∑ i : Fin 3, attach2 B' c W (Sum.inr (true, i)) y * w y =
      (match y with
        | Sum.inl (Sum.inr g) => -c g
        | _ => 0) * w y := by
    intro y
    rw [← Finset.sum_mul]
    congr 1
    rcases y with (a | g) | ⟨b, j⟩
    · simp
    · simp [att2]
    · cases b
      · simp [ancBlock]
      · simp only [attach2_an_an, ancBlock, if_true]
        rw [← Finset.mul_sum, sum_cyc3_col, mul_zero]
  simp only [hcol, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at hsum
  have hnn : ∀ g ∈ Finset.univ, 0 ≤ c g * w (Sum.inl (Sum.inr g)) :=
    fun g _ => mul_nonneg (hc g).le (hw _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum f (Finset.mem_univ f)
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h (hc f).ne'
  · exact h

/-! #### Anchor invariants -/

/-- Old frozen indices of the enlarged matrix. -/
def IsOF2 (z : (α ⊕ β) ⊕ Anc) : Prop := ∃ f, z = Sum.inl (Sum.inr f)

instance (z : (α ⊕ β) ⊕ Anc) : Decidable (IsOF2 z) :=
  match z with
  | Sum.inl (Sum.inl _) => isFalse (by rintro ⟨f, hf⟩; cases hf)
  | Sum.inl (Sum.inr f) => isTrue ⟨f, rfl⟩
  | Sum.inr _ => isFalse (by rintro ⟨f, hf⟩; cases hf)

/-- The anchors are adjacent neither to old active indices nor to each other (across signs), and on
the anchors every old frozen row is `c f` times a common row. -/
structure AncShape (c : β → ℤ) (M : Matrix ((α ⊕ β) ⊕ Anc) ((α ⊕ β) ⊕ Anc) ℤ) : Prop where
  skew : GIsSkew M
  aa : ∀ t t' : Anc, t.1 ≠ t'.1 → M (Sum.inr t) (Sum.inr t') = 0
  oa : ∀ (a : α) (t : Anc), M (Sum.inl (Sum.inl a)) (Sum.inr t) = 0 ∧
    M (Sum.inr t) (Sum.inl (Sum.inl a)) = 0
  prop : ∃ ρ : Anc → ℤ, ∀ f t, M (Sum.inl (Sum.inr f)) (Sum.inr t) = c f * ρ t

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma ancShape_attach2 {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (c : β → ℤ) (W : ℤ) :
    AncShape c (attach2 B c W) where
  skew := attach2_skew hB c W
  aa t t' h := by simp [ancBlock, h]
  oa a t := ⟨rfl, rfl⟩
  prop := ⟨rho0, fun f t => att2_eq c f t⟩

omit [Fintype α] [Fintype β] in
lemma AncShape.gmutate {c : β → ℤ} (hc : ∀ f, 0 ≤ c f)
    {M : Matrix ((α ⊕ β) ⊕ Anc) ((α ⊕ β) ⊕ Anc) ℤ} (hM : AncShape c M)
    {k : (α ⊕ β) ⊕ Anc} (hk : ¬ IsOF2 k) : AncShape c (gmutate k M) where
  skew := hM.skew.gmutate k
  aa t t' h := by
    rw [gmutate_apply]
    by_cases hc' : (Sum.inr t : (α ⊕ β) ⊕ Anc) = k ∨ (Sum.inr t' : (α ⊕ β) ⊕ Anc) = k
    · rw [if_pos hc', hM.aa t t' h, neg_zero]
    · rw [if_neg hc', hM.aa t t' h, zero_add]
      rcases k with (a | f) | t''
      · rw [(hM.oa a t).2, corr_zero_left]
      · exact absurd ⟨f, rfl⟩ hk
      · by_cases h1 : t.1 = t''.1
        · rw [hM.aa t'' t' (by rw [← h1]; exact h), corr_zero_right]
        · rw [hM.aa t t'' h1, corr_zero_left]
  oa a t := by
    constructor
    · rw [gmutate_apply]
      by_cases hc' : (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Anc) = k ∨ (Sum.inr t : (α ⊕ β) ⊕ Anc) = k
      · rw [if_pos hc', (hM.oa a t).1, neg_zero]
      · rw [if_neg hc', (hM.oa a t).1, zero_add]
        rcases k with (a' | f) | t''
        · rw [(hM.oa a' t).1, corr_zero_right]
        · exact absurd ⟨f, rfl⟩ hk
        · rw [(hM.oa a t'').1, corr_zero_left]
    · rw [gmutate_apply]
      by_cases hc' : (Sum.inr t : (α ⊕ β) ⊕ Anc) = k ∨ (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Anc) = k
      · rw [if_pos hc', (hM.oa a t).2, neg_zero]
      · rw [if_neg hc', (hM.oa a t).2, zero_add]
        rcases k with (a' | f) | t''
        · rw [(hM.oa a' t).2, corr_zero_left]
        · exact absurd ⟨f, rfl⟩ hk
        · rw [(hM.oa a t'').2, corr_zero_right]
  prop := by
    obtain ⟨ρ, hρ⟩ := hM.prop
    rcases k with (a | f₀) | t₀
    · refine ⟨ρ, fun f t => ?_⟩
      rw [gmutate_apply, if_neg (by simp), (hM.oa a t).1, corr_zero_right, add_zero, hρ]
    · exact absurd ⟨f₀, rfl⟩ hk
    · refine ⟨fun t => if t = t₀ then -ρ t₀ else ρ t + corr (ρ t₀) (M (Sum.inr t₀) (Sum.inr t)),
        fun f t => ?_⟩
      rw [gmutate_apply]
      dsimp only
      by_cases ht : t = t₀
      · subst ht
        rw [if_pos (Or.inr rfl), if_pos rfl, hρ]; ring
      · have hcorr : corr (c f * ρ t₀) (M (Sum.inr t₀) (Sum.inr t)) =
            c f * corr (ρ t₀) (M (Sum.inr t₀) (Sum.inr t)) := by
          simpa using corr_mul_mul (hc f) zero_le_one (ρ t₀) (M (Sum.inr t₀) (Sum.inr t))
        rw [if_neg (by simp [ht]), if_neg ht, hρ, hρ, hcorr]
        ring

/-- The vertices of `T₊`. -/
def ancSet : Finset ((α ⊕ β) ⊕ Anc) :=
  Finset.univ.map ⟨fun i : Fin 3 => Sum.inr (true, i), fun i j h => by simpa using h⟩

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma mem_ancSet {z : (α ⊕ β) ⊕ Anc} : z ∈ (ancSet : Finset ((α ⊕ β) ⊕ Anc)) ↔
    ∃ i, z = Sum.inr (true, i) := by
  simp [ancSet, eq_comm]

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma not_mem_ancSet_anc {t : Anc} (h : (Sum.inr t : (α ⊕ β) ⊕ Anc) ∉ ancSet) : t.1 = false := by
  rcases t with ⟨b, i⟩
  cases b
  · rfl
  · exact absurd (mem_ancSet.2 ⟨i, rfl⟩) h

/-- The invariants used before the first mutation at an old frozen index. -/
structure ChargeInv (c : β → ℤ) (st : St ((α ⊕ β) ⊕ Anc)) : Prop where
  shape : AncShape c st.B
  charge : ∀ f, ∑ j ∈ ancSet, st.B (Sum.inl (Sum.inr f)) j * st.v j = c f

lemma ChargeInv.mut {c : β → ℤ} {st : St ((α ⊕ β) ⊕ Anc)}
    (h : ChargeInv c st) (hc : ∀ f, 0 ≤ c f) (hgood : Good (fun _ => True) st)
    (hvf : ∀ f, st.v (Sum.inl (Sum.inr f)) = 0) {k : (α ⊕ β) ⊕ Anc} (hk : ¬ IsOF2 k) :
    ChargeInv c (st.mut k) where
  shape := h.shape.gmutate hc hk
  charge f := by
    simp only [St.mut_B, St.mut_v]
    rw [← h.charge f]
    by_cases hkT : k ∈ (ancSet : Finset ((α ⊕ β) ⊕ Anc))
    · obtain ⟨i₀, rfl⟩ := mem_ancSet.1 hkT
      have hout : ∀ j ∉ (ancSet : Finset ((α ⊕ β) ⊕ Anc)),
          st.B (Sum.inr (true, i₀)) j = 0 ∨ st.v j = 0 := by
        intro j hj
        rcases j with (a | f') | t'
        · exact Or.inl (h.shape.oa a _).2
        · exact Or.inr (hvf f')
        · refine Or.inl (h.shape.aa _ _ ?_)
          rw [not_mem_ancSet_anc hj]; simp
      apply restricted_charge ancSet h.shape.skew hkT (by simp)
      · rw [← hgood.ker _ trivial]
        simp only [mulVec, dotProduct]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        rcases hout j hj with h0 | h0 <;> simp [h0]
      · exact hout
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨i, rfl⟩ := mem_ancSet.1 hj
      have hjk : (Sum.inr (true, i) : (α ⊕ β) ⊕ Anc) ≠ k := fun e => hkT (e ▸ hj)
      have hfk : (Sum.inl (Sum.inr f) : (α ⊕ β) ⊕ Anc) ≠ k := fun e => hk ⟨f, e.symm⟩
      rw [gmutate_apply_of_ne hfk hjk, transport_apply_of_ne _ _ hjk]
      have hz : st.B k (Sum.inr (true, i)) = 0 := by
        rcases k with (a | f') | t''
        · exact (h.shape.oa a _).1
        · exact absurd ⟨f', rfl⟩ hk
        · refine h.shape.aa _ _ ?_
          rw [not_mem_ancSet_anc hkT]; simp
      rw [hz, corr_zero_right, add_zero]

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma chargeInv_attach2 {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (c : β → ℤ) (W : ℤ) :
    ChargeInv c (⟨attach2 B c W, vAnc⟩ : St ((α ⊕ β) ⊕ Anc)) where
  shape := ancShape_attach2 hB c W
  charge f := by
    simp only [ancSet, Finset.sum_map, Function.Embedding.coeFn_mk, attach2_of_an, vAnc, mul_one]
    simp [att2]

/-! #### The old block -/

/-- The old block of a matrix on the enlarged index type. -/
def oldBlock2 (M : Matrix ((α ⊕ β) ⊕ Anc) ((α ⊕ β) ⊕ Anc) ℤ) : Matrix (α ⊕ β) (α ⊕ β) ℤ :=
  fun x y => M (Sum.inl x) (Sum.inl y)

/-- The old active letter, if any. -/
def oldA2 (z : (α ⊕ β) ⊕ Anc) : Option α := match z with
  | Sum.inl (Sum.inl a) => some a
  | _ => none

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma corr_prop_zero {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℤ) : corr (a * r) (-(b * r)) = 0 := by
  rw [show -(b * r) = b * (-r) by ring, corr_mul_mul ha hb, corr_neg_self, mul_zero]

omit [Fintype α] [Fintype β] in
lemma oldBlock2_gmutate {c : β → ℤ} (hc : ∀ f, 0 ≤ c f)
    {M : Matrix ((α ⊕ β) ⊕ Anc) ((α ⊕ β) ⊕ Anc) ℤ} (hM : AncShape c M)
    {k : (α ⊕ β) ⊕ Anc} (hk : ¬ IsOF2 k) :
    oldBlock2 (gmutate k M) = gmutateSeq (((oldA2 k).toList).map Sum.inl) (oldBlock2 M) := by
  ext x y
  rcases k with (a | f) | t
  · simp only [oldA2, Option.toList_some, List.map_cons, List.map_nil, gmutateSeq_cons,
      gmutateSeq_nil, oldBlock2, gmutate_apply, Sum.inl.injEq]
  · exact absurd ⟨f, rfl⟩ hk
  · simp only [oldA2, Option.toList_none, List.map_nil, gmutateSeq_nil, oldBlock2]
    rw [gmutate_apply, if_neg (by simp)]
    obtain ⟨ρ, hρ⟩ := hM.prop
    rcases x with a | f
    · rw [(hM.oa a t).1, corr_zero_left, add_zero]
    · rcases y with a | g
      · rw [(hM.oa a t).2, corr_zero_right, add_zero]
      · rw [hρ, hM.skew (Sum.inl (Sum.inr g)) (Sum.inr t), hρ, corr_prop_zero (hc f) (hc g),
          add_zero]

omit [Fintype α] [Fintype β] in
lemma oldBlock2_gmutateSeq {c : β → ℤ} (hc : ∀ f, 0 ≤ c f) :
    ∀ (ws : List ((α ⊕ β) ⊕ Anc)) {M : Matrix ((α ⊕ β) ⊕ Anc) ((α ⊕ β) ⊕ Anc) ℤ},
      AncShape c M → (∀ z ∈ ws, ¬ IsOF2 z) →
      oldBlock2 (gmutateSeq ws M) = gmutateSeq ((ws.filterMap oldA2).map Sum.inl) (oldBlock2 M)
  | [], _, _, _ => rfl
  | k :: ws, M, hM, hws => by
    have hk : ¬ IsOF2 k := hws k (by simp)
    rw [gmutateSeq_cons, oldBlock2_gmutateSeq hc ws (hM.gmutate hc hk)
      (fun z hz => hws z (by simp [hz])), oldBlock2_gmutate hc hM hk, ← gmutateSeq_append]
    congr 1
    cases h : oldA2 k <;> simp [h]

/-- **Prop 7.1 with two shared triangles.** If the endpoint relabelling maps old indices to old
indices and fixes every old frozen index, an ordinary equivalence of the enlarged matrices gives an
equivalence of the old matrices by old active mutations, with a relabelling fixing the old frozen
indices. -/
theorem unfreeze_forward2 {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {c : β → ℤ} {W : ℤ} (hB : GIsSkew B)
    (hev : ∀ x y, Even (B x y)) (hc : ∀ f, 0 < c f) (hce : ∀ f, Even (c f)) (hW : 2 ≤ W)
    (hWe : Even W) {ks : List ((α ⊕ β) ⊕ Anc)} {π : Equiv.Perm ((α ⊕ β) ⊕ Anc)}
    (h : gmutateSeq ks (attach2 B c W) = grelabel π (attach2 B' c W))
    (hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y)
    (hfr : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f)) :
    ∃ (ks' : List α) (π' : Equiv.Perm α),
      gmutateSeq (ks'.map Sum.inl) B = grelabel (π'.sumCongr 1) B' := by
  have hc0 : ∀ f, 0 ≤ c f := fun f => (hc f).le
  set s₀ : St ((α ⊕ β) ⊕ Anc) := ⟨attach2 B c W, vAnc⟩ with hs₀
  have hgood₀ : Good (fun _ => True) s₀ := good_attach2 hB hev hce hWe
  obtain ⟨ks', hp, hrun⟩ := normalize hgood₀ vAnc_nonneg (fun k _ => inc_attach2 B c hW k) ks
    (fun _ _ => trivial)
  have hendB : (s₀.run ks').B = grelabel π (attach2 B' c W) := by
    rw [hrun, St.run_B]; exact h
  -- old frozen coordinates vanish at the endpoint
  have hend : ∀ f, (s₀.run ks').v (Sum.inl (Sum.inr f)) = 0 := by
    intro f
    have hker : ∀ z, (grelabel π (attach2 B' c W) *ᵥ (s₀.run ks').v) z = 0 := by
      intro z; rw [← hendB]; exact (hgood₀.run hp.active).ker z trivial
    have hker' : ∀ z, (attach2 B' c W *ᵥ ((s₀.run ks').v ∘ π.symm)) z = 0 := by
      intro z
      have := hker (π.symm z)
      rwa [mulVec_grelabel, Equiv.apply_symm_apply] at this
    have hnn : ∀ z, 0 ≤ ((s₀.run ks').v ∘ π.symm) z := fun z => hp.nonneg vAnc_nonneg _
    have := zero_of_ker_attach2 hc hker' hnn f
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
  -- anchor invariants along prefixes without old frozen letters
  have hinv : ∀ ks₁ ks₂, ks' = ks₁ ++ ks₂ → (∀ z ∈ ks₁, ¬ IsOF2 z) →
      ChargeInv c (s₀.run ks₁) := by
    intro ks₁
    induction ks₁ using List.reverseRecOn with
    | nil => intro _ _ _; exact chargeInv_attach2 hB c W
    | append_singleton l z ih =>
      intro ks₂ he hno
      have he' : ks' = l ++ (z :: ks₂) := by rw [he]; simp
      have hl := ih (z :: ks₂) he' (fun y hy => hno y (by simp [hy]))
      rw [St.run_concat]
      exact hl.mut hc0 (hgood₀.run (fun _ _ => trivial)) (hzero l (z :: ks₂) he')
        (hno z (by simp))
  -- no letter is an old frozen index
  have hnofr : ∀ z ∈ ks', ¬ IsOF2 z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨pre, z, post, he, ⟨f, rfl⟩, hpre⟩ := exists_first IsOF2 ks' hcon
    have hT := hinv pre (Sum.inl (Sum.inr f) :: post) he hpre
    set σ := s₀.run pre
    have hnn : ∀ i, 0 ≤ σ.v i := by
      rw [he, NonDecPath.append_iff] at hp
      exact hp.1.nonneg vAnc_nonneg
    have hvf : σ.v (Sum.inl (Sum.inr f)) = 0 := hzero pre _ he f
    have hvf' : (σ.mut (Sum.inl (Sum.inr f))).v (Sum.inl (Sum.inr f)) = 0 := by
      have := hzero (pre ++ [Sum.inl (Sum.inr f)]) post (by rw [he]; simp) f
      rwa [St.run_concat] at this
    have hbud : c f ≤ budget σ.B σ.v (Sum.inl (Sum.inr f)) := by
      rw [← hT.charge f]
      calc ∑ j ∈ ancSet, σ.B (Sum.inl (Sum.inr f)) j * σ.v j
          ≤ ∑ j ∈ ancSet, pos (σ.B (Sum.inl (Sum.inr f)) j) * σ.v j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn j)
        _ ≤ budget σ.B σ.v (Sum.inl (Sum.inr f)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => mul_nonneg (pos_nonneg _) (hnn j))
    rw [St.mut_v_self, hvf] at hvf'
    have := hc f
    omega
  -- the old block
  have hold' := oldBlock2_gmutateSeq hc0 ks' (ancShape_attach2 hB c W) hnofr
  have hoB : oldBlock2 (attach2 B c W) = B := rfl
  rw [hoB] at hold'
  have hsame : gmutateSeq ks' (attach2 B c W) = grelabel π (attach2 B' c W) := by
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
  refine ⟨ks'.filterMap oldA2, π', ?_⟩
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
  simp only [oldBlock2, grelabel_apply, hx, hy, attach2_old_old]

end Forward

end Tang

/-
Axiom check (`lean/scratch-ST/AxiomsU.lean`, 2026-11-30): `good_attach2`, `inc_attach2`,
`zero_of_ker_attach2`, `AncShape.gmutate`, `ChargeInv.mut`, `oldBlock2_gmutateSeq`,
`unfreeze_forward2`, `unfreeze_backward2` depend on [propext, Classical.choice, Quot.sound].
-/
