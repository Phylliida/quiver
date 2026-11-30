import QuiverMutation.Tang.InstanceM

/-!
# Unfreezing with a single guard vertex (self-cancelling stage 1, milestone SC4)

`docs/size-reduction/SELF-CANCEL.md`, claim 4. One guard vertex `h = inr ()` with weight `c f > 0` (even) from
`h` to every old frozen index `f`, and no other edges (`attachG`).

**Forward direction** (`unfreeze_forwardG`, the analogue of Prop 7.1), for an old matrix `B` whose rows all
sum to `0` over the old active columns, whose active budgets are `≥ 2` and whose frozen rows are nonzero on
the active columns:
* the column `𝟏` on the old active indices is a kernel vector of the whole matrix and every index is
  mutable, so the non-strict Lemma 4.1 applies;
* at the endpoint the guard's kernel equation `Σ_f c f · w f = 0` forces `w f = 0`, and monotonicity keeps
  every old frozen coordinate at `0` along the path;
* along a prefix without old frozen letters (`GInv`): the guard row is `± c` on the frozen indices and `0` on
  the active ones (guard letters only flip its sign, and change no old entry since `corr(∓c f, ± c g) = 0`),
  the guard coordinate stays `0`, and every frozen row stays nonzero on the active columns;
* a first frozen letter `f` would give `v_f = S_f > 0` (the kernel equation of `f` against positive active
  coordinates forces a positive active entry), a contradiction.

**Gcd identification** (`gMutEquiv_guard_iff`): with frozen rows scaled by `2 p_f` (`lamG`), guard weights
`4 p_f Q`, `Q` odd and `p_f < Q`, and the frozen rows pinned as in `RowHypM`: old active rows have gcd `≤ K*`,
old frozen rows `4 p_f`, the guard row `≥ 4 Q`.
-/

namespace Tang

open QuiverMutation Matrix

section Guard

variable {α β : Type*}

/-- Attach a guard vertex `inr ()` with weight `c f` from the guard to every old frozen index `f`. -/
def attachG (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ) :
    Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ := fun x y => match x, y with
  | Sum.inl x, Sum.inl y => B x y
  | Sum.inl (Sum.inl _), Sum.inr _ => 0
  | Sum.inl (Sum.inr f), Sum.inr _ => -c f
  | Sum.inr _, Sum.inl (Sum.inl _) => 0
  | Sum.inr _, Sum.inl (Sum.inr f) => c f
  | Sum.inr _, Sum.inr _ => 0

section Blocks

variable (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ)

@[simp] lemma attachG_oo (x y : α ⊕ β) : attachG B c (Sum.inl x) (Sum.inl y) = B x y := rfl
@[simp] lemma attachG_ah (a : α) (u : Unit) : attachG B c (Sum.inl (Sum.inl a)) (Sum.inr u) = 0 := rfl
@[simp] lemma attachG_fh (f : β) (u : Unit) : attachG B c (Sum.inl (Sum.inr f)) (Sum.inr u) = -c f := rfl
@[simp] lemma attachG_ha (a : α) (u : Unit) : attachG B c (Sum.inr u) (Sum.inl (Sum.inl a)) = 0 := rfl
@[simp] lemma attachG_hf (f : β) (u : Unit) : attachG B c (Sum.inr u) (Sum.inl (Sum.inr f)) = c f := rfl
@[simp] lemma attachG_hh (u u' : Unit) : attachG B c (Sum.inr u) (Sum.inr u') = 0 := rfl

end Blocks

theorem attachG_skew {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (c : β → ℤ) :
    GIsSkew (attachG B c) := by
  intro x y
  rcases x with (a | f) | u <;> rcases y with (b | g) | u' <;>
    simp only [attachG_oo, attachG_ah, attachG_fh, attachG_ha, attachG_hf, attachG_hh] <;>
    first | exact hB _ _ | simp

theorem attachG_even {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : ∀ x y, Even (B x y)) {c : β → ℤ}
    (hc : ∀ f, Even (c f)) (x y : (α ⊕ β) ⊕ Unit) : Even (attachG B c x y) := by
  rcases x with (a | f) | u <;> rcases y with (b | g) | u' <;>
    simp only [attachG_oo, attachG_ah, attachG_fh, attachG_ha, attachG_hf, attachG_hh, even_neg] <;>
    first | exact Even.zero | exact hB _ _ | exact hc _

variable [DecidableEq α] [DecidableEq β]

theorem gmutate_attachG (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ) (a : α) :
    gmutate (Sum.inl (Sum.inl a)) (attachG B c) = attachG (gmutate (Sum.inl a) B) c := by
  ext x y
  rcases x with (b | f) | u <;> rcases y with (b' | g) | u' <;>
    simp [gmutate_apply]

theorem gmutateSeq_attachG (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ) (ks : List α) :
    gmutateSeq ((ks.map Sum.inl).map Sum.inl) (attachG B c) =
      attachG (gmutateSeq (ks.map Sum.inl) B) c := by
  induction ks generalizing B with
  | nil => rfl
  | cons a ks ih => simp only [List.map_cons, gmutateSeq_cons, gmutate_attachG, ih]

omit [DecidableEq α] [DecidableEq β] in
theorem grelabel_attachG (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ) (π : Equiv.Perm α) :
    grelabel ((π.sumCongr 1).sumCongr 1) (attachG B c) = attachG (grelabel (π.sumCongr 1) B) c := by
  ext x y
  rcases x with (a | f) | u <;> rcases y with (b | g) | u' <;> rfl

/-- **(⟸) of the guard unfreezing**: active words lift. -/
theorem unfreeze_backwardG {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (c : β → ℤ)
    (h : MutEquivFixG B B') : GMutEquiv (attachG B c) (attachG B' c) := by
  obtain ⟨ks, π, h⟩ := h
  exact ⟨(ks.map Sum.inl).map Sum.inl, (π.sumCongr 1).sumCongr 1, by
    rw [gmutateSeq_attachG, h, grelabel_attachG]⟩

/-! ### The forward direction -/

/-- The guard. -/
abbrev hG : (α ⊕ β) ⊕ Unit := Sum.inr ()

/-- An old frozen index. -/
def IsOFG (z : (α ⊕ β) ⊕ Unit) : Prop := ∃ f, z = Sum.inl (Sum.inr f)

instance : DecidablePred (IsOFG (α := α) (β := β)) := fun z => match z with
  | Sum.inl (Sum.inl _) => isFalse (by rintro ⟨f, hf⟩; cases hf)
  | Sum.inl (Sum.inr f) => isTrue ⟨f, rfl⟩
  | Sum.inr _ => isFalse (by rintro ⟨f, hf⟩; cases hf)

/-- The column `𝟏` on the old active indices. -/
def vG : (α ⊕ β) ⊕ Unit → ℤ := fun z => match z with
  | Sum.inl (Sum.inl _) => 1
  | _ => 0

omit [DecidableEq α] [DecidableEq β] in
lemma vG_nonneg : ∀ z : (α ⊕ β) ⊕ Unit, 0 ≤ vG z := by
  intro z; rcases z with (a | f) | u <;> simp [vG]

/-- The matrix part of the invariant along a prefix without old frozen letters. -/
structure GShape (c : β → ℤ) (M : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ) : Prop where
  skew : GIsSkew M
  gm : ∀ a, M hG (Sum.inl (Sum.inl a)) = 0
  gf : (∀ f, M hG (Sum.inl (Sum.inr f)) = c f) ∨ (∀ f, M hG (Sum.inl (Sum.inr f)) = -c f)

/-- Every old frozen row is nonzero on the old active columns. -/
def NZG (M : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ) : Prop :=
  ∀ f, ∃ a, M (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl a)) ≠ 0

omit [DecidableEq α] [DecidableEq β] in
lemma gShape_attachG {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (c : β → ℤ) :
    GShape c (attachG B c) := ⟨attachG_skew hB c, fun _ => rfl, Or.inl fun _ => rfl⟩

omit [DecidableEq α] [DecidableEq β] in
lemma not_isOFG_cases {k : (α ⊕ β) ⊕ Unit} (hk : ¬ IsOFG k) :
    (∃ b, k = Sum.inl (Sum.inl b)) ∨ k = hG := by
  rcases k with (b | f) | u
  · exact Or.inl ⟨b, rfl⟩
  · exact absurd ⟨f, rfl⟩ hk
  · exact Or.inr rfl

lemma GShape.mut {c : β → ℤ} {M : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ}
    (hM : GShape c M) {k : (α ⊕ β) ⊕ Unit} (hk : ¬ IsOFG k) : GShape c (gmutate k M) := by
  rcases not_isOFG_cases hk with ⟨b, rfl⟩ | rfl
  · refine ⟨hM.skew.gmutate _, fun a => ?_, ?_⟩
    · rw [gmutate_apply]
      split_ifs <;> simp [hM.gm]
    · have e : ∀ f, Tang.gmutate (Sum.inl (Sum.inl b)) M hG (Sum.inl (Sum.inr f)) =
          M hG (Sum.inl (Sum.inr f)) := by
        intro f
        rw [gmutate_apply_of_ne (show (hG : (α ⊕ β) ⊕ Unit) ≠ Sum.inl (Sum.inl b) by simp)
          (show (Sum.inl (Sum.inr f) : (α ⊕ β) ⊕ Unit) ≠ Sum.inl (Sum.inl b) by simp), hM.gm,
          corr_zero_left, add_zero]
      simp only [e]; exact hM.gf
  · refine ⟨hM.skew.gmutate _, fun a => by rw [gmutate_apply_left, hM.gm, neg_zero], ?_⟩
    simp only [gmutate_apply_left]
    rcases hM.gf with h | h
    · right; intro f; rw [h]
    · left; intro f; rw [h, neg_neg]

lemma NZG.mut {c : β → ℤ} {M : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ} (hM : GShape c M)
    (hN : NZG M) {k : (α ⊕ β) ⊕ Unit} (hk : ¬ IsOFG k) : NZG (gmutate k M) := by
  intro f
  rcases not_isOFG_cases hk with ⟨b, rfl⟩ | rfl
  · by_cases hb : M (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl b)) = 0
    · obtain ⟨a, ha⟩ := hN f
      have hab : a ≠ b := fun e => ha (e ▸ hb)
      refine ⟨a, ?_⟩
      rw [gmutate_apply_of_ne
        (show (Sum.inl (Sum.inr f) : (α ⊕ β) ⊕ Unit) ≠ Sum.inl (Sum.inl b) by simp)
        (show (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Unit) ≠ Sum.inl (Sum.inl b) by simpa using hab), hb,
        corr_zero_left, add_zero]
      exact ha
    · exact ⟨b, by rw [gmutate_apply_right]; exact neg_ne_zero.2 hb⟩
  · obtain ⟨a, ha⟩ := hN f
    refine ⟨a, ?_⟩
    rw [gmutate_apply_of_ne (show (Sum.inl (Sum.inr f) : (α ⊕ β) ⊕ Unit) ≠ hG by simp)
      (show (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Unit) ≠ hG by simp), hM.gm, corr_zero_right, add_zero]
    exact ha

/-- `corr` of two numbers of opposite signs vanishes. -/
lemma corr_opp {x y : ℤ} (hx : x ≤ 0) (hy : 0 ≤ y) : corr x y = 0 := by
  rw [corr, pos_of_nonpos hx, pos_of_nonpos (neg_nonpos.2 hy)]; ring

/-- The old block. -/
def oldBlockG (M : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ) : Matrix (α ⊕ β) (α ⊕ β) ℤ :=
  M.submatrix Sum.inl Sum.inl

/-- The old active letter of a letter, if any. -/
def oldAG (z : (α ⊕ β) ⊕ Unit) : Option α := match z with
  | Sum.inl (Sum.inl a) => some a
  | _ => none

lemma oldBlockG_gmutate {c : β → ℤ} (hc : ∀ f, 0 ≤ c f)
    {M : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ} (hM : GShape c M) {k : (α ⊕ β) ⊕ Unit}
    (hk : ¬ IsOFG k) :
    oldBlockG (gmutate k M) = gmutateSeq (((oldAG k).toList).map Sum.inl) (oldBlockG M) := by
  rcases not_isOFG_cases hk with ⟨b, rfl⟩ | rfl
  · exact gmutate_submatrix ⟨Sum.inl, Sum.inl_injective⟩ M (Sum.inl b)
  · simp only [oldAG, Option.toList_none, List.map_nil, gmutateSeq_nil]
    ext x y
    simp only [oldBlockG, submatrix_apply]
    rw [gmutate_apply_of_ne (show (Sum.inl x : (α ⊕ β) ⊕ Unit) ≠ hG by simp)
      (show (Sum.inl y : (α ⊕ β) ⊕ Unit) ≠ hG by simp)]
    have hxh : ∀ x : α ⊕ β, M (Sum.inl x) hG = -M hG (Sum.inl x) := fun x => hM.skew _ _
    rcases x with a | f
    · rw [hxh, hM.gm, neg_zero, corr_zero_left, add_zero]
    · rcases y with a' | g
      · rw [hM.gm, corr_zero_right, add_zero]
      · rw [hxh]
        rcases hM.gf with h | h
        · rw [h, h, corr_opp (by linarith [hc f]) (hc g), add_zero]
        · rw [h, h, neg_neg, corr_eq', pos_of_nonpos (by linarith [hc g] : -c g ≤ 0),
            pos_of_nonpos (by linarith [hc f] : -c f ≤ 0)]
          ring

lemma oldBlockG_gmutateSeq {c : β → ℤ} (hc : ∀ f, 0 ≤ c f) :
    ∀ (ws : List ((α ⊕ β) ⊕ Unit)) {M : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ},
      GShape c M → (∀ z ∈ ws, ¬ IsOFG z) →
      oldBlockG (gmutateSeq ws M) = gmutateSeq ((ws.filterMap oldAG).map Sum.inl) (oldBlockG M)
  | [], _, _, _ => rfl
  | k :: ws, M, hM, hws => by
    have hk : ¬ IsOFG k := hws k (by simp)
    rw [gmutateSeq_cons, oldBlockG_gmutateSeq hc ws (hM.mut hk)
      (fun z hz => hws z (by simp [hz])), oldBlockG_gmutate hc hM hk, ← gmutateSeq_append]
    congr 1
    cases h : oldAG k <;> simp [h]

variable [Fintype α] [Fintype β]

omit [DecidableEq α] [DecidableEq β] in
lemma sum_GI (F : (α ⊕ β) ⊕ Unit → ℤ) :
    ∑ z, F z = ∑ a, F (Sum.inl (Sum.inl a)) + ∑ f, F (Sum.inl (Sum.inr f)) + F hG := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

omit [DecidableEq α] [DecidableEq β] in
lemma mulVec_vG (M : Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ) (z : (α ⊕ β) ⊕ Unit) :
    (M *ᵥ vG) z = ∑ a, M z (Sum.inl (Sum.inl a)) := by
  simp only [mulVec, dotProduct]
  rw [sum_GI]
  simp [vG]

omit [DecidableEq α] [DecidableEq β] in
/-- The guard state is Good for "everything active". -/
theorem good_attachG {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (hev : ∀ x y, Even (B x y))
    {c : β → ℤ} (hce : ∀ f, Even (c f)) (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0) :
    Good (fun _ => True) (⟨attachG B c, vG⟩ : St ((α ⊕ β) ⊕ Unit)) where
  skew := attachG_skew hB c
  even i j _ _ := attachG_even hev hce i j
  frz i hi := absurd trivial hi
  ker z _ := by
    show (attachG B c *ᵥ vG) z = 0
    rw [mulVec_vG]
    rcases z with x | u
    · exact hsum x
    · simp

omit [DecidableEq α] [DecidableEq β] in
theorem inc_attachG (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (c : β → ℤ)
    (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b))) (k : (α ⊕ β) ⊕ Unit) :
    Inc (⟨attachG B c, vG⟩ : St ((α ⊕ β) ⊕ Unit)) k := by
  unfold Inc
  rcases k with (a | f) | u
  · simp only [budget]
    rw [sum_GI]
    simp [vG, hinc a]
  · simp only [vG, mul_zero]; exact budget_nonneg vG_nonneg _
  · simp only [vG, mul_zero]; exact budget_nonneg vG_nonneg _

omit [DecidableEq α] [DecidableEq β] in
/-- At the endpoint, the guard's kernel equation forces every old frozen coordinate to vanish. -/
lemma zero_of_ker_attachG {B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {c : β → ℤ} (hc : ∀ f, 0 < c f)
    {w : (α ⊕ β) ⊕ Unit → ℤ} (hker : (attachG B' c *ᵥ w) hG = 0) (hnn : ∀ z, 0 ≤ w z) (f : β) :
    w (Sum.inl (Sum.inr f)) = 0 := by
  simp only [mulVec, dotProduct] at hker
  rw [sum_GI] at hker
  simp only [attachG_ha, zero_mul, Finset.sum_const_zero, attachG_hf, attachG_hh, add_zero,
    zero_add] at hker
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => mul_nonneg (hc g).le (hnn _))).1 hker f
    (Finset.mem_univ _)
  rcases mul_eq_zero.1 hterm with h | h
  · exact absurd h (hc f).ne'
  · exact h

omit [DecidableEq α] [DecidableEq β] in
/-- A row vanishing against positive coordinates and nonzero somewhere has a positive entry. -/
lemma pos_entry_of_sum_zero {x v : α → ℤ} (hv : ∀ a, 0 < v a) (hs : ∑ a, x a * v a = 0)
    (hne : ∃ a, x a ≠ 0) : ∃ a, 0 < x a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a₀, ha₀⟩ := hne
  have hlt : ∑ a, x a * v a < ∑ _a : α, (0 : ℤ) := by
    refine Finset.sum_lt_sum (fun a _ => mul_nonpos_of_nonpos_of_nonneg (hcon a) (hv a).le)
      ⟨a₀, Finset.mem_univ _, ?_⟩
    exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (hcon a₀) ha₀) (hv a₀)
  simp only [Finset.sum_const_zero] at hlt
  omega

/-- The invariant along a prefix without old frozen letters. -/
structure GInv (c : β → ℤ) (st : St ((α ⊕ β) ⊕ Unit)) : Prop where
  shape : GShape c st.B
  nz : NZG st.B
  vh : st.v hG = 0

lemma GInv.mut {c : β → ℤ} {st : St ((α ⊕ β) ⊕ Unit)} (hI : GInv c st)
    (hvf : ∀ f, st.v (Sum.inl (Sum.inr f)) = 0) {k : (α ⊕ β) ⊕ Unit} (hk : ¬ IsOFG k) :
    GInv c (st.mut k) := by
  refine ⟨hI.shape.mut hk, hI.nz.mut hI.shape hk, ?_⟩
  rcases not_isOFG_cases hk with ⟨b, rfl⟩ | rfl
  · rw [St.mut_v_of_ne (by simp)]; exact hI.vh
  · rw [St.mut_v_self, hI.vh, sub_zero]
    simp only [budget]
    rw [sum_GI]
    have h1 : ∀ a, pos (st.B hG (Sum.inl (Sum.inl a))) * st.v (Sum.inl (Sum.inl a)) = 0 := by
      intro a; rw [hI.shape.gm, pos_zero, zero_mul]
    have h2 : ∀ f, pos (st.B hG (Sum.inl (Sum.inr f))) * st.v (Sum.inl (Sum.inr f)) = 0 := by
      intro f; rw [hvf, mul_zero]
    simp only [h1, h2, Finset.sum_const_zero, zero_add, hI.vh, mul_zero]

/-- **Prop 7.1 with a single guard.** If the endpoint relabelling maps old indices to old indices and fixes
every old frozen index, an ordinary equivalence of the guarded matrices gives an equivalence of the old
matrices by old active mutations, with a relabelling fixing the old frozen indices. -/
theorem unfreeze_forwardG {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {c : β → ℤ} (hB : GIsSkew B)
    (hev : ∀ x y, Even (B x y)) (hc : ∀ f, 0 < c f) (hce : ∀ f, Even (c f))
    (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0) (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b)))
    (hnz : ∀ f, ∃ a, B (Sum.inr f) (Sum.inl a) ≠ 0)
    {ks : List ((α ⊕ β) ⊕ Unit)} {π : Equiv.Perm ((α ⊕ β) ⊕ Unit)}
    (h : gmutateSeq ks (attachG B c) = grelabel π (attachG B' c))
    (hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y)
    (hfr : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f)) :
    ∃ (ks' : List α) (π' : Equiv.Perm α),
      gmutateSeq (ks'.map Sum.inl) B = grelabel (π'.sumCongr 1) B' := by
  have hc0 : ∀ f, 0 ≤ c f := fun f => (hc f).le
  set s₀ : St ((α ⊕ β) ⊕ Unit) := ⟨attachG B c, vG⟩ with hs₀
  have hgood₀ : Good (fun _ => True) s₀ := good_attachG hB hev hce hsum
  obtain ⟨ks', hp, hrun⟩ := normalize hgood₀ vG_nonneg (fun k _ => inc_attachG B c hinc k) ks
    (fun _ _ => trivial)
  have hendB : (s₀.run ks').B = grelabel π (attachG B' c) := by
    rw [hrun, St.run_B]; exact h
  -- old frozen coordinates vanish at the endpoint
  have hend : ∀ f, (s₀.run ks').v (Sum.inl (Sum.inr f)) = 0 := by
    intro f
    have hker : ∀ z, (grelabel π (attachG B' c) *ᵥ (s₀.run ks').v) z = 0 := by
      intro z; rw [← hendB]; exact (hgood₀.run hp.active).ker z trivial
    have hker' : (attachG B' c *ᵥ ((s₀.run ks').v ∘ π.symm)) hG = 0 := by
      have := hker (π.symm hG)
      rwa [mulVec_grelabel, Equiv.apply_symm_apply] at this
    have hnn : ∀ z, 0 ≤ ((s₀.run ks').v ∘ π.symm) z := fun z => hp.nonneg vG_nonneg _
    have := zero_of_ker_attachG hc hker' hnn f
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
  -- the invariant along prefixes without old frozen letters
  have hinv : ∀ ks₁ ks₂, ks' = ks₁ ++ ks₂ → (∀ z ∈ ks₁, ¬ IsOFG z) → GInv c (s₀.run ks₁) := by
    intro ks₁
    induction ks₁ using List.reverseRecOn with
    | nil => intro _ _ _; exact ⟨gShape_attachG hB c, hnz, rfl⟩
    | append_singleton l z ih =>
      intro ks₂ he hno
      have he' : ks' = l ++ (z :: ks₂) := by rw [he]; simp
      have hl := ih (z :: ks₂) he' (fun y hy => hno y (by simp [hy]))
      rw [St.run_concat]
      exact hl.mut (hzero l (z :: ks₂) he') (hno z (by simp))
  -- no letter is an old frozen index
  have hnofr : ∀ z ∈ ks', ¬ IsOFG z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨pre, z, post, he, ⟨f, rfl⟩, hpre⟩ := exists_first IsOFG ks' hcon
    have hI := hinv pre (Sum.inl (Sum.inr f) :: post) he hpre
    set σ := s₀.run pre
    have hnn : ∀ i, 0 ≤ σ.v i := by
      rw [he, NonDecPath.append_iff] at hp
      exact hp.1.nonneg vG_nonneg
    have hmain : ∀ a, 0 < σ.v (Sum.inl (Sum.inl a)) := by
      intro a
      have hp' := hp
      rw [he] at hp'
      have : s₀.v (Sum.inl (Sum.inl a)) ≤ σ.v (Sum.inl (Sum.inl a)) :=
        (hp'.v_le (Sum.inl (Sum.inl a))).1
      have h1 : s₀.v (Sum.inl (Sum.inl a)) = 1 := rfl
      omega
    have hvf : σ.v (Sum.inl (Sum.inr f)) = 0 := hzero pre _ he f
    have hvf' : (σ.mut (Sum.inl (Sum.inr f))).v (Sum.inl (Sum.inr f)) = 0 := by
      have := hzero (pre ++ [Sum.inl (Sum.inr f)]) post (by rw [he]; simp) f
      rwa [St.run_concat] at this
    rw [St.mut_v_self, hvf, sub_zero] at hvf'
    -- the kernel equation of `f`
    have hker : (σ.B *ᵥ σ.v) (Sum.inl (Sum.inr f)) = 0 :=
      (hgood₀.run (fun _ _ => trivial)).ker _ trivial
    simp only [mulVec, dotProduct] at hker
    rw [sum_GI] at hker
    have h2 : ∀ g, σ.B (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr g)) * σ.v (Sum.inl (Sum.inr g)) = 0 := by
      intro g; rw [hzero pre _ he g, mul_zero]
    simp only [h2, Finset.sum_const_zero, add_zero, hI.vh, mul_zero] at hker
    obtain ⟨a, ha⟩ := pos_entry_of_sum_zero hmain hker (hI.nz f)
    have hb : pos (σ.B (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl a))) * σ.v (Sum.inl (Sum.inl a)) ≤
        budget σ.B σ.v (Sum.inl (Sum.inr f)) :=
      Finset.single_le_sum (f := fun y => pos (σ.B (Sum.inl (Sum.inr f)) y) * σ.v y)
        (fun y _ => mul_nonneg (pos_nonneg _) (hnn y)) (Finset.mem_univ _)
    rw [pos_of_nonneg ha.le] at hb
    have := mul_pos ha (hmain a)
    omega
  -- the old block
  have hold' := oldBlockG_gmutateSeq hc0 ks' (gShape_attachG hB c) hnofr
  have hoB : oldBlockG (attachG B c) = B := rfl
  rw [hoB] at hold'
  have hsame : gmutateSeq ks' (attachG B c) = grelabel π (attachG B' c) := by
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
  refine ⟨ks'.filterMap oldAG, π', ?_⟩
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
  simp only [oldBlockG, submatrix_apply, grelabel_apply, hx, hy, attachG_oo]

end Guard

/-! ### Gcd identification -/

section Gcd

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- The final matrix: frozen rows and columns scaled by `2 p_f`, guard weights `4 p_f Q`. -/
def MGd (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (p : β → ℕ) (Q : ℕ) :
    Matrix ((α ⊕ β) ⊕ Unit) ((α ⊕ β) ⊕ Unit) ℤ :=
  attachG (scale (lamG p) B) (cQ p Q)

variable {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Q Kst : ℕ}

omit [DecidableEq α] [DecidableEq β] in
lemma rowGcd_MGd_act (hB : RowHypM B Kst p) (x : α) :
    0 < rowGcd (MGd B p Q) (Sum.inl (Sum.inl x)) ∧ rowGcd (MGd B p Q) (Sum.inl (Sum.inl x)) ≤ Kst := by
  obtain ⟨y, hy0, hyK⟩ := hB.act x
  have he : MGd B p Q (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) = B (Sum.inl x) (Sum.inl y) := by
    simp [MGd]
  have hne : MGd B p Q (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)) ≠ 0 := by rw [he]; exact hy0
  obtain ⟨h1, h2⟩ := rowGcd_pos_le hne
  exact ⟨h1, h2.trans (by rw [he]; exact hyK)⟩

omit [DecidableEq α] [DecidableEq β] in
lemma rowGcd_MGd_frozen (hB : RowHypM B Kst p) (hQ : Odd Q) (f : β) :
    rowGcd (MGd B p Q) (Sum.inl (Sum.inr f)) = 4 * (p f : ℤ) := by
  apply rowGcd_eq_of_dvd (by positivity)
  · intro y
    rcases y with y | u
    · simp only [MGd, attachG_oo, scale_apply, lamG_inr]
      obtain ⟨r, hr⟩ := hB.even (Sum.inr f) y
      rw [hr]
      exact ⟨lamG p y * r, by ring⟩
    · simp only [MGd, attachG_fh, cQ]
      exact ⟨-Q, by ring⟩
  · have hanc : rowGcd (MGd B p Q) (Sum.inl (Sum.inr f)) ∣ 4 * (p f : ℤ) * Q := by
      have := rowGcd_dvd (MGd B p Q) (Sum.inl (Sum.inr f)) hG
      simp only [MGd, attachG_fh, cQ, dvd_neg] at this
      exact this
    have h8 : rowGcd (MGd B p Q) (Sum.inl (Sum.inr f)) ∣ 8 * (p f : ℤ) := by
      rcases hB.fr f with ⟨y, hy⟩ | ⟨g, h, hg, hh, hgh⟩
      · have hd := rowGcd_dvd (MGd B p Q) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl y))
        have he : MGd B p Q (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl y)) =
            2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl y) := by
          simp [MGd]
        rw [he] at hd
        have habs : |2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl y)| = 8 * (p f : ℤ) := by
          rw [abs_mul, hy, abs_of_nonneg (by positivity)]; ring
        rw [← habs]
        exact (dvd_abs _ _).2 hd
      · have hd1 := rowGcd_dvd (MGd B p Q) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr g))
        have hd2 := rowGcd_dvd (MGd B p Q) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr h))
        have he1 : MGd B p Q (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr g)) =
            2 * (p f : ℤ) * (2 * (p g : ℤ)) * B (Sum.inr f) (Sum.inr g) := by
          simp [MGd]
        have he2 : MGd B p Q (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inr h)) =
            2 * (p f : ℤ) * (2 * (p h : ℤ)) * B (Sum.inr f) (Sum.inr h) := by
          simp [MGd]
        rw [he1] at hd1
        rw [he2] at hd2
        have habs1 : |2 * (p f : ℤ) * (2 * (p g : ℤ)) * B (Sum.inr f) (Sum.inr g)| =
            8 * (p f : ℤ) * p g := by
          rw [abs_mul, hg, abs_of_nonneg (by positivity)]; ring
        have habs2 : |2 * (p f : ℤ) * (2 * (p h : ℤ)) * B (Sum.inr f) (Sum.inr h)| =
            8 * (p f : ℤ) * p h := by
          rw [abs_mul, hh, abs_of_nonneg (by positivity)]; ring
        replace hd1 : rowGcd (MGd B p Q) (Sum.inl (Sum.inr f)) ∣ 8 * (p f : ℤ) * p g := by
          rw [← habs1]; exact (dvd_abs _ _).2 hd1
        replace hd2 : rowGcd (MGd B p Q) (Sum.inl (Sum.inr f)) ∣ 8 * (p f : ℤ) * p h := by
          rw [← habs2]; exact (dvd_abs _ _).2 hd2
        have hph : (p h : ℤ) = p g + 1 := by exact_mod_cast hgh
        have e : 8 * (p f : ℤ) = 8 * (p f : ℤ) * p h - 8 * (p f : ℤ) * p g := by rw [hph]; ring
        rw [e]
        exact dvd_sub hd2 hd1
    obtain ⟨t, ht⟩ := hQ
    have e : 4 * (p f : ℤ) = 4 * (p f : ℤ) * Q - t * (8 * (p f : ℤ)) := by
      rw [ht]; push_cast; ring
    rw [e]
    exact dvd_sub hanc (dvd_mul_of_dvd_right h8 _)

omit [DecidableEq α] [DecidableEq β] in
/-- The guard row has gcd at least `4 Q`. -/
lemma rowGcd_MGd_guard [Nonempty β] (hp : ∀ f, 0 < p f) (hQ0 : 0 < Q) :
    4 * (Q : ℤ) ≤ rowGcd (MGd B p Q) hG := by
  have hd : 4 * (Q : ℤ) ∣ rowGcd (MGd B p Q) hG := by
    apply dvd_rowGcd
    intro y
    rcases y with (a | f) | u
    · simp [MGd]
    · simp only [MGd, attachG_hf, cQ]; exact ⟨p f, by ring⟩
    · simp [MGd]
  obtain ⟨f⟩ := ‹Nonempty β›
  have hne : MGd B p Q hG (Sum.inl (Sum.inr f)) ≠ 0 := by
    simp only [MGd, attachG_hf, cQ]
    have := hp f
    positivity
  have hpos := (rowGcd_pos_le hne).1
  exact Int.le_of_dvd hpos hd

/-- **Gcd identification and guard unfreezing.** -/
theorem gMutEquiv_guard_iff [Nonempty β] {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Q Kst : ℕ}
    (hB : RowHypM B Kst p) (hB' : RowHypM B' Kst p)
    (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0) (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b)))
    (hnz : ∀ f, ∃ a, B (Sum.inr f) (Sum.inl a) ≠ 0)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < p f) (hQ : ∀ f, p f < Q) (hQo : Odd Q) :
    GMutEquiv (MGd B p Q) (MGd B' p Q) ↔ MutEquivFixG B B' := by
  have hp0 : ∀ f, 0 < p f := fun f => by have := hbig f; omega
  rw [← mutEquivFixG_scale_iff hp0]
  have hbigZ : ∀ f, (Kst : ℤ) < p f := fun f => by exact_mod_cast hbig f
  have hQZ : ∀ f, (p f : ℤ) < Q := fun f => by exact_mod_cast hQ f
  obtain ⟨f₀⟩ := ‹Nonempty β›
  have hQ0 : 0 < Q := by have := hQ f₀; omega
  have hguard := rowGcd_MGd_guard (B := B) hp0 hQ0
  constructor
  · rintro ⟨ks, π, h⟩
    have hg := rowGcd_of_gmutateSeq_eq h
    have hguard' := rowGcd_MGd_guard (B := B') hp0 hQ0
    have hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y := by
      intro x
      rcases hx : π (Sum.inl x) with y | u
      · exact ⟨y, rfl⟩
      · exfalso
        have e := hg (Sum.inl x)
        rw [hx] at e
        have hu : (Sum.inr u : (α ⊕ β) ⊕ Unit) = hG := rfl
        rw [hu] at e
        rcases x with a | f
        · have := (rowGcd_MGd_act (p := p) (Q := Q) hB a).2
          have := hbigZ f₀
          have := hQZ f₀
          linarith
        · rw [rowGcd_MGd_frozen hB hQo] at e
          have := hQZ f
          linarith
    have hfr : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f) := by
      intro f
      obtain ⟨y, hy⟩ := hold (Sum.inr f)
      have e := hg (Sum.inl (Sum.inr f))
      rw [hy, rowGcd_MGd_frozen hB hQo] at e
      rcases y with a | f'
      · have := (rowGcd_MGd_act (p := p) (Q := Q) hB' a).2
        have := hbigZ f
        linarith
      · rw [rowGcd_MGd_frozen hB' hQo] at e
        have : p f = p f' := by exact_mod_cast (by linarith : (p f : ℤ) = p f')
        rw [hy, hinj this]
    have hc : ∀ f, 0 < cQ p Q f := fun f => by
      have := hbigZ f
      unfold cQ
      exact mul_pos (mul_pos (by norm_num) (by linarith)) (by have := hQZ f; linarith)
    have hsum' : ∀ x, ∑ a, scale (lamG p) B x (Sum.inl a) = 0 := by
      intro x
      simp only [scale_apply, lamG_inl, mul_one]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have hinc' : ∀ a, 2 ≤ ∑ b, pos (scale (lamG p) B (Sum.inl a) (Sum.inl b)) := by
      intro a; simpa [scale_apply] using hinc a
    have hnz' : ∀ f, ∃ a, scale (lamG p) B (Sum.inr f) (Sum.inl a) ≠ 0 := by
      intro f
      obtain ⟨a, ha⟩ := hnz f
      refine ⟨a, ?_⟩
      simp only [scale_apply, lamG_inr, lamG_inl, mul_one]
      exact mul_ne_zero (by have := hp0 f; positivity) ha
    obtain ⟨ks', π', h'⟩ := unfreeze_forwardG (scale_skew hB.skew p) (scale_even hB.even p) hc
      (fun f => ⟨2 * (p f : ℤ) * Q, by unfold cQ; ring⟩) hsum' hinc' hnz' h hold hfr
    exact ⟨ks', π', h'⟩
  · intro h
    exact unfreeze_backwardG (cQ p Q) h

end Gcd

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC.lean`, 2026-11-30): the main theorems of this file depend on
[propext, Classical.choice, Quot.sound].
-/
