import QuiverMutation.CK.Transport

/-!
# Transport data for block-diagonal quivers

For `Q = glue A₁ A₂` (block diagonal) and `X = glue X₁ X₂`:
* real roots of `glue S₁ S₂` live in one block (`isRealRoot_glue`);
* transport data `glue L₁ L₂` restrict to transport data on each block (`isTransport_glue`);
* `upper_split`: an upper labelled quiver with no arrows between a vertex set `S` and its complement
  is relabelled, order-preservingly on each part, as `glue A₁ A₂` with `S` first;
* `card_eq_of_block`: a unimodular matrix that maps the columns in `S'` into the first `k`
  coordinates and the others into the last `m` has `|S'| = k` (trace argument).
-/

namespace QuiverMutation

namespace CK

open Matrix

variable {k m : ℕ}

/-! ### Glue algebra -/

lemma glue_transpose (M1 : Mat k) (M2 : Mat m) : (glue M1 M2)ᵀ = glue M1ᵀ M2ᵀ := by
  ext i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp
    | right j => simp
  | right i => induction j using Fin.addCases with
    | left j => simp
    | right j => simp

lemma glue_mul (M1 N1 : Mat k) (M2 N2 : Mat m) :
    glue M1 M2 * glue N1 N2 = glue (M1 * N1) (M2 * N2) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp [mul_apply]
    | right j => simp
  | right i => induction j using Fin.addCases with
    | left j => simp
    | right j => simp [mul_apply]

lemma glue_inj {M1 N1 : Mat k} {M2 N2 : Mat m} (h : glue M1 M2 = glue N1 N2) :
    M1 = N1 ∧ M2 = N2 := by
  constructor
  · ext a b; have := congrFun (congrFun h (Fin.castAdd m a)) (Fin.castAdd m b); simpa using this
  · ext a b; have := congrFun (congrFun h (Fin.natAdd k a)) (Fin.natAdd k b); simpa using this

lemma castAdd_lt_castAdd_iff' (i j : Fin k) : Fin.castAdd m i < Fin.castAdd m j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def]; rfl

lemma natAdd_lt_natAdd_iff' (i j : Fin m) : Fin.natAdd k i < Fin.natAdd k j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]; omega

lemma castAdd_lt_natAdd' (i : Fin k) (j : Fin m) : Fin.castAdd m i < Fin.natAdd k j := by
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

lemma not_natAdd_lt_castAdd' (i : Fin m) (j : Fin k) : ¬ Fin.natAdd k i < Fin.castAdd m j := by
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega

lemma companion_glue (A1 : Mat k) (A2 : Mat m) :
    companion (glue A1 A2) = glue (companion A1) (companion A2) := by
  ext i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp only [companion, glue_ll, Fin.castAdd_inj, castAdd_lt_castAdd_iff']
    | right j =>
      simp only [companion, glue_lr, if_neg (castAdd_ne_natAdd i j), if_pos (castAdd_lt_natAdd' i j),
        neg_zero]
  | right i => induction j using Fin.addCases with
    | left j =>
      simp only [companion, glue_rl, if_neg (natAdd_ne_castAdd j i),
        if_neg (not_natAdd_lt_castAdd' i j)]
    | right j => simp only [companion, glue_rr, Fin.natAdd_inj, natAdd_lt_natAdd_iff']

/-- A matrix with vanishing off-diagonal blocks is a gluing. -/
lemma eq_glue_of_blocks (M : Mat (k + m)) (h1 : ∀ a b, M (Fin.castAdd m a) (Fin.natAdd k b) = 0)
    (h2 : ∀ a b, M (Fin.natAdd k b) (Fin.castAdd m a) = 0) :
    M = glue (fun a b => M (Fin.castAdd m a) (Fin.castAdd m b))
      (fun a b => M (Fin.natAdd k a) (Fin.natAdd k b)) := by
  ext i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp
    | right j => simp [h1]
  | right i => induction j using Fin.addCases with
    | left j => simp [h2]
    | right j => simp

/-! ### Vectors on the two blocks -/

/-- The first block of a vector. -/
def vl (v : Vec (k + m)) : Vec k := fun i => v (Fin.castAdd m i)

/-- The second block of a vector. -/
def vr (v : Vec (k + m)) : Vec m := fun i => v (Fin.natAdd k i)

@[simp] lemma vl_apply (v : Vec (k + m)) (i : Fin k) : vl v i = v (Fin.castAdd m i) := rfl
@[simp] lemma vr_apply (v : Vec (k + m)) (i : Fin m) : vr v i = v (Fin.natAdd k i) := rfl

lemma vl_sub_smul (v w : Vec (k + m)) (c : ℤ) : vl (v - c • w) = vl v - c • vl w := by
  ext i; simp
lemma vr_sub_smul (v w : Vec (k + m)) (c : ℤ) : vr (v - c • w) = vr v - c • vr w := by
  ext i; simp

lemma vec_ext {v w : Vec (k + m)} (h1 : vl v = vl w) (h2 : vr v = vr w) : v = w := by
  ext i
  induction i using Fin.addCases with
  | left i => exact congrFun h1 i
  | right i => exact congrFun h2 i

lemma vl_glue_mulVec (M1 : Mat k) (M2 : Mat m) (v : Vec (k + m)) :
    vl (glue M1 M2 *ᵥ v) = M1 *ᵥ vl v := by
  ext i; simp [mulVec, dotProduct, Fin.sum_univ_add]

lemma vr_glue_mulVec (M1 : Mat k) (M2 : Mat m) (v : Vec (k + m)) :
    vr (glue M1 M2 *ᵥ v) = M2 *ᵥ vr v := by
  ext i; simp [mulVec, dotProduct, Fin.sum_univ_add]

lemma bil_glue (S1 : Mat k) (S2 : Mat m) (x y : Vec (k + m)) :
    bil (glue S1 S2) x y = bil S1 (vl x) (vl y) + bil S2 (vr x) (vr y) := by
  have h1 := vl_glue_mulVec S1 S2 y
  have h2 := vr_glue_mulVec S1 S2 y
  simp only [bil, dotProduct, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h1]; rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h2]; rfl

lemma vl_simple_left (a : Fin k) : vl (simple (Fin.castAdd m a)) = simple a := by
  ext i; simp [simple, Pi.single_apply, Fin.castAdd_inj]
lemma vr_simple_left (a : Fin k) : vr (simple (Fin.castAdd m a)) = 0 := by
  ext i; simp [simple, natAdd_ne_castAdd]
lemma vl_simple_right (b : Fin m) : vl (simple (Fin.natAdd k b)) = 0 := by
  ext i; simp [simple, castAdd_ne_natAdd]
lemma vr_simple_right (b : Fin m) : vr (simple (Fin.natAdd k b)) = simple b := by
  ext i; simp [simple, Pi.single_apply, Fin.natAdd_inj]

lemma bil_zero_left' (S : Mat k) (y : Vec k) : bil S 0 y = 0 := by simp [bil]
lemma bil_zero_right' (S : Mat k) (x : Vec k) : bil S x 0 = 0 := by simp [bil]

/-! ### Real roots and reflections of a gluing -/

/-- Real roots of a block-diagonal form live in one block. -/
lemma isRealRoot_glue {S1 : Mat k} {S2 : Mat m} {x : Vec (k + m)} (h : IsRealRoot (glue S1 S2) x) :
    (IsRealRoot S1 (vl x) ∧ vr x = 0) ∨ (vl x = 0 ∧ IsRealRoot S2 (vr x)) := by
  induction h with
  | simple c =>
    induction c using Fin.addCases with
    | left a => left; rw [vl_simple_left, vr_simple_left]; exact ⟨.simple a, rfl⟩
    | right b => right; rw [vl_simple_right, vr_simple_right]; exact ⟨rfl, .simple b⟩
  | @reflect c x _ ih =>
    rw [reflMat_mulVec, vl_sub_smul, vr_sub_smul, bil_glue]
    induction c using Fin.addCases with
    | left a =>
      rw [vl_simple_left, vr_simple_left, bil_zero_left', add_zero, smul_zero, sub_zero]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        refine ⟨?_, h2⟩
        rw [← reflMat_mulVec]; exact .reflect a h1
      · right
        rw [h1, bil_zero_right', zero_smul, sub_zero]; exact ⟨rfl, h2⟩
    | right b =>
      rw [vl_simple_right, vr_simple_right, bil_zero_left', zero_add, smul_zero, sub_zero]
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [h2, bil_zero_right', zero_smul, sub_zero]; exact ⟨h1, rfl⟩
      · right
        refine ⟨h1, ?_⟩
        rw [← reflMat_mulVec]; exact .reflect b h2

lemma reflMat_glue_left (S1 : Mat k) (S2 : Mat m) {v : Vec (k + m)} (hv : vr v = 0) :
    reflMat (glue S1 S2) v = glue (reflMat S1 (vl v)) 1 := by
  rw [ext_iff_mulVec]; intro z
  refine vec_ext ?_ ?_
  · rw [vl_glue_mulVec, reflMat_mulVec, reflMat_mulVec, vl_sub_smul, bil_glue, hv, bil_zero_left',
      add_zero]
  · rw [vr_glue_mulVec, reflMat_mulVec, vr_sub_smul, hv, smul_zero, sub_zero, one_mulVec]

lemma reflMat_glue_right (S1 : Mat k) (S2 : Mat m) {v : Vec (k + m)} (hv : vl v = 0) :
    reflMat (glue S1 S2) v = glue 1 (reflMat S2 (vr v)) := by
  rw [ext_iff_mulVec]; intro z
  refine vec_ext ?_ ?_
  · rw [vl_glue_mulVec, reflMat_mulVec, vl_sub_smul, hv, smul_zero, sub_zero, one_mulVec]
  · rw [vr_glue_mulVec, reflMat_mulVec, reflMat_mulVec, vr_sub_smul, bil_glue, hv, bil_zero_left',
      zero_add]

/-- Products of reflections in block vectors are block diagonal. -/
lemma isWgen_glue {S1 : Mat k} {S2 : Mat m} {Γ : Fin (k + m) → Vec (k + m)}
    (hl : ∀ a, vr (Γ (Fin.castAdd m a)) = 0) (hr : ∀ b, vl (Γ (Fin.natAdd k b)) = 0) {M : Mat (k + m)}
    (hM : IsWgen (glue S1 S2) Γ M) : ∃ M1 M2, M = glue M1 M2 ∧
      IsWgen S1 (fun a => vl (Γ (Fin.castAdd m a))) M1 ∧
      IsWgen S2 (fun b => vr (Γ (Fin.natAdd k b))) M2 := by
  induction hM with
  | one => exact ⟨1, 1, glue_one.symm, .one, .one⟩
  | @mul c M _ ih =>
    obtain ⟨M1, M2, rfl, h1, h2⟩ := ih
    induction c using Fin.addCases with
    | left a =>
      refine ⟨reflMat S1 (vl (Γ (Fin.castAdd m a))) * M1, M2, ?_, .mul a h1, h2⟩
      rw [reflMat_glue_left S1 S2 (hl a), glue_mul, Matrix.one_mul]
    | right b =>
      refine ⟨M1, reflMat S2 (vr (Γ (Fin.natAdd k b))) * M2, ?_, h1, .mul b h2⟩
      rw [reflMat_glue_right S1 S2 (hr b), glue_mul, Matrix.one_mul]

/-- **Transport data of a gluing restrict to the blocks.** -/
theorem isTransport_glue {A1 X1 L1 : Mat k} {A2 X2 L2 : Mat m} (hA1 : IsSkew A1) (hA2 : IsSkew A2)
    (h : IsTransport (glue A1 A2) (companion (glue X1 X2)) (glue L1 L2)) :
    IsTransport A1 (companion X1) L1 ∧ IsTransport A2 (companion X2) L2 := by
  obtain ⟨hgram, hroot, hgen⟩ := h
  rw [companion_glue, companion_glue, glue_transpose, glue_mul, glue_mul] at hgram
  obtain ⟨g1, g2⟩ := glue_inj hgram
  rw [CKFin.cartan_glue] at hroot hgen
  have hS1 := isCartanLike_cartan hA1
  have hS2 := isCartanLike_cartan hA2
  have hl : ∀ a, vr (glue L1 L2 *ᵥ simple (Fin.castAdd m a)) = 0 := fun a => by
    rw [vr_glue_mulVec, vr_simple_left, mulVec_zero]
  have hr : ∀ b, vl (glue L1 L2 *ᵥ simple (Fin.natAdd k b)) = 0 := fun b => by
    rw [vl_glue_mulVec, vl_simple_right, mulVec_zero]
  have hl' : ∀ a, vl (glue L1 L2 *ᵥ simple (Fin.castAdd m a)) = L1 *ᵥ simple a := fun a => by
    rw [vl_glue_mulVec, vl_simple_left]
  have hr' : ∀ b, vr (glue L1 L2 *ᵥ simple (Fin.natAdd k b)) = L2 *ᵥ simple b := fun b => by
    rw [vr_glue_mulVec, vr_simple_right]
  have hne1 : ∀ v : Vec k, IsRealRoot (cartan A1) v → v ≠ 0 := fun v hv h0 => by
    have := hv.bil_self hS1; rw [h0, bil_zero_left'] at this; norm_num at this
  have hne2 : ∀ v : Vec m, IsRealRoot (cartan A2) v → v ≠ 0 := fun v hv h0 => by
    have := hv.bil_self hS2; rw [h0, bil_zero_left'] at this; norm_num at this
  have hgl : ∀ a, IsWgen (cartan A1) (fun a => L1 *ᵥ simple a) (reflMat (cartan A1) (simple a)) := by
    intro a
    have h := hgen (Fin.castAdd m a)
    rw [reflMat_glue_left _ _ (vr_simple_left a), vl_simple_left] at h
    obtain ⟨M1, M2, he, h1, -⟩ := isWgen_glue hl hr h
    rw [(glue_inj he).1]
    simpa only [hl'] using h1
  have hgr : ∀ b, IsWgen (cartan A2) (fun b => L2 *ᵥ simple b) (reflMat (cartan A2) (simple b)) := by
    intro b
    have h := hgen (Fin.natAdd k b)
    rw [reflMat_glue_right _ _ (vl_simple_right b), vr_simple_right] at h
    obtain ⟨M1, M2, he, -, h2⟩ := isWgen_glue hl hr h
    rw [(glue_inj he).2]
    simpa only [hr'] using h2
  refine ⟨⟨g1, fun a => ?_, hgl⟩, ⟨g2, fun b => ?_, hgr⟩⟩
  · rcases isRealRoot_glue (hroot (Fin.castAdd m a)) with ⟨h1, -⟩ | ⟨h1, h2⟩
    · rwa [hl'] at h1
    · exact absurd (hl a) (hne2 _ h2)
  · rcases isRealRoot_glue (hroot (Fin.natAdd k b)) with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact absurd (hr b) (hne1 _ h1)
    · rwa [hr'] at h2

/-! ### Counting the blocks -/

/-- **Trace argument.** If `L N = 1 = N L`, `L` maps the coordinates in `S'` into the first block and
the other coordinates into the second block, then `|S'| = k`. -/
theorem card_eq_of_block {L N : Mat (k + m)} (hLN : L * N = 1) (hNL : N * L = 1)
    (S' : Finset (Fin (k + m))) (h1 : ∀ j ∈ S', ∀ b, L (Fin.natAdd k b) j = 0)
    (h2 : ∀ j, j ∉ S' → ∀ a, L (Fin.castAdd m a) j = 0) : S'.card = k := by
  classical
  -- `N` maps the first block into the coordinates of `S'`
  have h3 : ∀ c, c ∉ S' → ∀ i : Fin k, N c (Fin.castAdd m i) = 0 := by
    intro c hc i
    set y : Vec (k + m) := fun c => N c (Fin.castAdd m i) with hy
    set y2 : Vec (k + m) := fun c => if c ∈ S' then 0 else y c with hy2def
    have hLy2 : L *ᵥ y2 = 0 := by
      ext r
      simp only [mulVec, dotProduct, Pi.zero_apply]
      induction r using Fin.addCases with
      | left a =>
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : c ∈ S'
        · simp [y2, hc]
        · rw [h2 c hc a, zero_mul]
      | right b =>
        have e : ∑ c, L (Fin.natAdd k b) c * y2 c = (L * N) (Fin.natAdd k b) (Fin.castAdd m i) := by
          rw [mul_apply]; refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : c ∈ S'
          · simp [y2, hc, h1 c hc b]
          · simp [y2, y, hc]
        rw [e, hLN]; simp [natAdd_ne_castAdd]
    have hy2 : y2 = 0 := by
      have := congrArg (N *ᵥ ·) hLy2
      simpa [mulVec_mulVec, hNL] using this
    have := congrFun hy2 c
    simpa [y2, y, hc] using this
  let A : Matrix (Fin k) S' ℤ := fun i j => L (Fin.castAdd m i) j
  let B : Matrix S' (Fin k) ℤ := fun j i => N j (Fin.castAdd m i)
  have hAB : A * B = 1 := by
    ext i i'
    rw [mul_apply]
    have e : ∑ j : S', A i j * B j i' = ∑ c, L (Fin.castAdd m i) c * N c (Fin.castAdd m i') := by
      rw [Finset.sum_coe_sort S' (fun c => L (Fin.castAdd m i) c * N c (Fin.castAdd m i'))]
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
      rw [h3 c hc i', mul_zero]
    rw [e, ← mul_apply, hLN]
    simp [one_apply, Fin.castAdd_inj]
  have hBA : B * A = 1 := by
    ext j j'
    rw [mul_apply]
    have e : (N * L) j j' = ∑ i : Fin k, B j i * A i j' := by
      rw [mul_apply, Fin.sum_univ_add, Finset.sum_eq_zero (s := Finset.univ)
        (f := fun b => N j (Fin.natAdd k b) * L (Fin.natAdd k b) j')
        (fun b _ => mul_eq_zero_of_right _ (h1 _ j'.2 b)), add_zero]
    rw [← e, hNL, one_apply, one_apply]
    by_cases h : j = j'
    · rw [if_pos h, if_pos (congrArg Subtype.val h)]
    · rw [if_neg h, if_neg (fun e => h (Subtype.ext e))]
  have ht := Matrix.trace_mul_comm A B
  rw [hAB, hBA, Matrix.trace_one, Matrix.trace_one] at ht
  simp only [Fintype.card_fin, Fintype.card_coe] at ht
  exact_mod_cast ht.symm

/-! ### Order-preserving splits -/

section Split

variable {n : ℕ}

/-- **Order-preserving split.** An upper labelled `Q` with no arrows from `S` to its complement is
relabelled, keeping the order inside `S` and inside its complement, with `S` in front. -/
theorem upper_split {Q : Mat n} (hup : UpperLabelled Q) (S : Finset (Fin n))
    (hS : ∀ a b, a ∈ S → b ∉ S → Q a b = 0) :
    ∃ (k m : ℕ) (_ : k + m = n), k = S.card ∧ ∃ π : Equiv.Perm (Fin n),
      (∀ a, π a ∈ S ↔ a.val < k) ∧ UpperLabelled (relabel π Q) ∧
      ∀ i j : Fin n, i.val < k → k ≤ j.val → relabel π Q i j = 0 := by
  classical
  have hkm : S.card + Sᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  set e1 := S.orderEmbOfFin rfl
  set e2 := Sᶜ.orderEmbOfFin rfl
  set f : Fin n → Fin n := fun a =>
    if h : a.val < S.card then e1 ⟨a.val, h⟩
    else e2 ⟨a.val - S.card, by have := a.isLt; omega⟩ with hfdef
  have hmem : ∀ a, f a ∈ S ↔ a.val < S.card := by
    intro a
    by_cases h : a.val < S.card
    · simp only [f, dif_pos h, h, iff_true]; exact Finset.orderEmbOfFin_mem S rfl _
    · simp only [f, dif_neg h, h, iff_false]
      exact Finset.mem_compl.1 (Finset.orderEmbOfFin_mem Sᶜ rfl _)
  have hinj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val < S.card <;> by_cases hb : b.val < S.card
    · simp only [f, dif_pos ha, dif_pos hb] at hab
      have := congrArg Fin.val (e1.injective hab); exact Fin.ext this
    · exfalso; have h1 := (hmem a).2 ha; rw [hab, hmem] at h1; exact hb h1
    · exfalso; have h1 := (hmem b).2 hb; rw [← hab, hmem] at h1; exact ha h1
    · simp only [f, dif_neg ha, dif_neg hb] at hab
      have := congrArg Fin.val (e2.injective hab); simp only at this
      exact Fin.ext (by omega)
  set π := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hπ : ∀ a, π a = f a := fun a => rfl
  refine ⟨S.card, Sᶜ.card, hkm, rfl, π, fun a => by rw [hπ]; exact hmem a, ?_, ?_⟩
  · intro i j hij
    rw [relabel_apply, hπ, hπ]
    rw [Fin.lt_def] at hij
    by_cases hi : i.val < S.card <;> by_cases hj : j.val < S.card
    · apply hup; simp only [f, dif_pos hi, dif_pos hj]
      exact e1.strictMono (Fin.mk_lt_mk.2 hij)
    · rw [hS _ _ ((hmem i).2 hi) (by rw [hmem]; exact hj)]
    · exfalso; omega
    · apply hup; simp only [f, dif_neg hi, dif_neg hj]
      exact e2.strictMono (Fin.mk_lt_mk.2 (by omega))
  · intro i j hi hj
    rw [relabel_apply, hπ, hπ]
    exact hS _ _ ((hmem i).2 hi) (by rw [hmem]; omega)

end Split

end CK

end QuiverMutation
