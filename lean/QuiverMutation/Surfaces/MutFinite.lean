import QuiverMutation.Surfaces.Flip

/-!
# Mutation-finiteness of surface quivers (SURF, milestone M3)

* `gmutate_Bmat_eq_flip`: every single mutation of `B(T)` is, up to simultaneous permutation of rows and columns,
  the matrix of a flip of `T`.  For an unfolded arc this is [FST, Prop 4.8]; for the folded side `a` of a
  self-folded triangle with remaining side `r`, rows and columns `a` and `r` of `B(T)` coincide, so
  `μ_a B(T) = (swap a r) · μ_r B(T) = (swap a r) · B(f_r T)` (this is the mechanism behind tagged arcs,
  [FST, Def 7.2, Def 9.6]).
* `gmutateSeq_Bmat_eq_flipSeq` = [FST, Prop 12.3], inclusion "⊆": every matrix in the mutation class of `B(T)` is
  the signed adjacency matrix of an ideal triangulation obtained from `T` by flips, up to simultaneous permutation
  of rows and columns.
* `mutationClass_finite` = [FST, Cor 12.2]: the mutation class of `B(T)` is finite, and
  `abs_gmutateSeq_Bmat_le_two`: all its matrices have entries in `{0, ±1, ±2}` (the reason given in [FST]).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-! ### Folded arcs -/

lemma Bmat_mk_congr {σ1 σ2 α : D → D} {a1 : ∀ d, σ1 (σ1 (σ1 d)) = d} {b1 : ∀ d, σ1 d ≠ d}
    {a2 : ∀ d, σ2 (σ2 (σ2 d)) = d} {b2 : ∀ d, σ2 d ≠ d} {c : ∀ d, α (α d) = d} (h : σ1 = σ2) :
    (Gluing.mk σ1 α a1 b1 c).Bmat = (Gluing.mk σ2 α a2 b2 c).Bmat := by
  subst h; rfl

lemma Bmat_flip_of_not {G : Gluing D} {e : D} (h : ¬ G.Flippable e) : (G.flip e).Bmat = G.Bmat :=
  Bmat_mk_congr (if_neg h)

section folded

variable (G : Gluing D)

lemma Fold_alpha (x : D) : G.Fold (G.α x) ↔ G.Fold x := by
  have key : ∀ y, G.Fold y → G.Fold (G.α y) := by
    intro y hy
    rcases hy with h | h
    · right; rw [G.α2, h, G.σ3]
    · left; rw [G.α2, h, G.σ3]
  exact ⟨fun h => by simpa [G.α2] using key _ h, key x⟩

/-- `π_T` never takes a folded value. -/
lemma piD_not_fold {d : D} {r : Arc G.α} (hr : G.piD d = some r) : ¬ G.Fold (rep r) := by
  have hfold : ∀ x, arcOf G.α x = some r → ¬ G.Fold x → ¬ G.Fold (rep r) := by
    intro x hx hnx
    rcases eq_or_eq_alpha_of_arcOf hx (arcOf_rep r) with h1 | h1
    · rw [h1]; exact hnx
    · rw [h1, Fold_alpha]; exact hnx
  unfold piD at hr
  split_ifs at hr with h1 h2
  · apply hfold _ hr
    rintro (h | h)
    · -- α (σ² d) = σ³ d = d, so σ² d = α d = σ d
      rw [G.σ3] at h
      have := congrArg G.α h
      rw [G.α2, h1] at this
      exact G.σ_ne_σσ d this.symm
    · rw [G.σ3] at h
      -- α (σ² d) = σ d, and α (σ d) = d, so σ² d = d
      have h' : G.α (G.σ d) = d := by rw [← h1, G.α2]
      have := congrArg G.α h
      rw [G.α2, h'] at this
      exact G.σσ_ne d this
  · apply hfold _ hr
    rintro (h | h)
    · -- α (σ d) = σ² d = α d, so σ d = d
      rw [← h2] at h
      exact G.σne d (G.α_injective h)
    · rw [G.σ3] at h
      have := congrArg G.α h
      rw [G.α2, h2] at this
      exact G.σ_ne_σσ d this
  · exact hfold _ hr (fun h => h.elim h1 h2)

lemma piA_of_not_fold {r : Arc G.α} (hr : ¬ G.Fold (rep r)) : G.piA r = some r := by
  unfold piA piD
  rw [if_neg (fun h => hr (Or.inl h)), if_neg (fun h => hr (Or.inr h))]
  exact arcOf_rep r

lemma Flippable_rep_of_not_fold {r : Arc G.α} (hr : ¬ G.Fold (rep r)) : G.Flippable (rep r) :=
  ⟨(rep_spec r).1, hr⟩

lemma kArc_rep {r : Arc G.α} (h : G.Flippable (rep r)) : kArc h = r := by
  apply Subtype.ext
  exact (rep_spec r).2.symm

lemma chi_eq_of_piA_eq {a r : Arc G.α} (h : G.piA a = G.piA r) : G.chi a = G.chi r := by
  funext d; unfold chi; rw [h]

/-- The matrix entries depend on the arcs only through `chi`. -/
lemma Bmat_congr {a a' b b' : Arc G.α} (ha : G.chi a = G.chi a') (hb : G.chi b = G.chi b') :
    G.Bmat a b = G.Bmat a' b' := by
  unfold Bmat; rw [ha, hb]

/-- If `a` is folded with remaining side the arc `r`, swapping `a` and `r` does not change `B(T)`. -/
lemma grelabel_swap_Bmat {a r : Arc G.α} (hr : G.piA a = some r) (hrr : G.piA r = some r) :
    Tang.grelabel (Equiv.swap a r) G.Bmat = G.Bmat := by
  have hc : ∀ x, G.chi (Equiv.swap a r x) = G.chi x := by
    intro x
    rcases eq_or_ne x a with rfl | hxa
    · rw [Equiv.swap_apply_left]; exact (chi_eq_of_piA_eq G (hr.trans hrr.symm)).symm
    rcases eq_or_ne x r with rfl | hxr
    · rw [Equiv.swap_apply_right]; exact chi_eq_of_piA_eq G (hr.trans hrr.symm)
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxr]
  funext x y
  rw [Tang.grelabel_apply]
  exact Bmat_congr G (hc x) (hc y)

lemma chi_eq_zero_of_piA_none {a : Arc G.α} (ha : G.piA a = none) (d : D) : G.chi a d = 0 := by
  unfold chi; rw [ha, if_neg]; rintro ⟨hs, he⟩; rw [he] at hs; simp at hs

lemma gmutate_Bmat_of_none {a : Arc G.α} (ha : G.piA a = none) : Tang.gmutate a G.Bmat = G.Bmat := by
  have hrow : ∀ y, G.Bmat a y = 0 := by
    intro y; unfold Bmat
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [chi_eq_zero_of_piA_none G ha, chi_eq_zero_of_piA_none G ha]
    split_ifs <;> ring
  have hcol : ∀ x, G.Bmat x a = 0 := by
    intro x
    rw [G.Bmat_skew a x, hrow, neg_zero]
  funext x y
  rw [Tang.gmutate_apply]
  split_ifs with h
  · rcases h with rfl | rfl
    · rw [hrow, neg_zero]
    · rw [hcol, neg_zero]
  · rw [hrow, hcol]; simp [Tang.corr]

/-- Every mutation of `B(T)` is a relabelled flip of `T`. -/
theorem gmutate_Bmat_eq_flip (c : Arc G.α) :
    ∃ (e : D) (π : Equiv.Perm (Arc G.α)), Tang.gmutate c G.Bmat = Tang.grelabel π (G.flip e).Bmat := by
  by_cases hf : G.Fold (rep c)
  · cases hp : G.piA c with
    | none =>
      refine ⟨rep c, 1, ?_⟩
      rw [Bmat_flip_of_not (fun h => h.2 hf), gmutate_Bmat_of_none G hp]
      rfl
    | some r =>
      have hnr : ¬ G.Fold (rep r) := G.piD_not_fold hp
      have hrr := G.piA_of_not_fold hnr
      have hfl := G.Flippable_rep_of_not_fold hnr
      refine ⟨rep r, Equiv.swap c r, ?_⟩
      have h1 := Tang.grelabel_gmutate (Equiv.swap c r) c G.Bmat
      rw [Equiv.swap_apply_left, grelabel_swap_Bmat G hp hrr] at h1
      rw [← h1, flip_Bmat hfl, kArc_rep G hfl]
  · have hfl : G.Flippable (rep c) := ⟨(rep_spec c).1, hf⟩
    refine ⟨rep c, 1, ?_⟩
    rw [flip_Bmat hfl, kArc_rep G hfl]
    rfl

end folded

/-! ### Flip sequences -/

/-- The gluing with the triangles of `H` and the gluing map of `G` (used to keep the index type of arcs
definitionally fixed along flip sequences; `reset G H = H` whenever `H.α = G.α`). -/
def reset (G H : Gluing D) : Gluing D := ⟨H.σ, G.α, H.σ3, H.σne, G.α2⟩

lemma reset_eq {G H : Gluing D} (h : H.α = G.α) : reset G H = H := by
  cases G; cases H; simp only at h; subst h; rfl

/-- Flipping the arcs of the darts in the list `es`, from left to right. -/
def flipSeq (G : Gluing D) (es : List D) : Gluing D := reset G (es.foldl (fun H e => H.flip e) G)

lemma foldl_flip_α (G : Gluing D) (es : List D) : (es.foldl (fun H e => H.flip e) G).α = G.α := by
  induction es generalizing G with
  | nil => rfl
  | cons e es ih => exact (ih (G.flip e)).trans rfl

@[simp] lemma flipSeq_nil (G : Gluing D) : G.flipSeq [] = G := reset_eq rfl

lemma flipSeq_append (G : Gluing D) (es : List D) (e : D) : G.flipSeq (es ++ [e]) = (G.flipSeq es).flip e := by
  unfold flipSeq
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have hH := foldl_flip_α G es
  rw [reset_eq hH, reset_eq (by exact hH)]

lemma Bmat_flipSeq_append (G : Gluing D) (es : List D) (e : D) :
    (G.flipSeq (es ++ [e])).Bmat = ((G.flipSeq es).flip e).Bmat :=
  Bmat_mk_congr (congrArg Gluing.σ (flipSeq_append G es e))

/-- **[FST, Prop 12.3], inclusion "⊆"**: every matrix in the mutation class of `B(T)` is, up to a simultaneous
permutation of rows and columns, the signed adjacency matrix of an ideal triangulation obtained from `T` by
flips. -/
theorem gmutateSeq_Bmat_eq_flipSeq (G : Gluing D) (ks : List (Arc G.α)) :
    ∃ (es : List D) (π : Equiv.Perm (Arc G.α)), Tang.gmutateSeq ks G.Bmat = Tang.grelabel π (G.flipSeq es).Bmat := by
  induction ks using List.reverseRecOn with
  | nil => exact ⟨[], 1, by simp [Tang.gmutateSeq]; rfl⟩
  | append_singleton ks k ih =>
    obtain ⟨es, π, hπ⟩ := ih
    obtain ⟨e, π', hπ'⟩ := (G.flipSeq es).gmutate_Bmat_eq_flip (π k)
    refine ⟨es ++ [e], (show Equiv.Perm (Arc G.α) from π') * π, ?_⟩
    rw [Tang.gmutateSeq_concat, hπ, ← Tang.grelabel_gmutate, Bmat_flipSeq_append]
    funext x y
    have := congrFun (congrFun hπ' (π x)) (π y)
    simp only [Tang.grelabel_apply] at this ⊢
    exact this

/-- The finite set of relabelled signed adjacency matrices of gluings with the gluing map of `G`. -/
lemma finite_range_relabel (G : Gluing D) :
    (Set.range (fun p : Gluing D × Equiv.Perm (Arc G.α) => Tang.grelabel p.2 (reset G p.1).Bmat)).Finite := by
  haveI : Finite (Gluing D) := by
    refine Finite.of_injective (fun H : Gluing D => (H.σ, H.α)) ?_
    intro H1 H2 h
    cases H1; cases H2
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  exact Set.finite_range _

/-- **[FST, Cor 12.2]** The mutation class of the signed adjacency matrix `B(T)` of an ideal triangulation `T`
is finite. -/
theorem mutationClass_finite (G : Gluing D) :
    {M : Matrix (Arc G.α) (Arc G.α) ℤ | ∃ ks : List (Arc G.α), M = Tang.gmutateSeq ks G.Bmat}.Finite := by
  refine (finite_range_relabel G).subset ?_
  rintro M ⟨ks, rfl⟩
  obtain ⟨es, π, hπ⟩ := gmutateSeq_Bmat_eq_flipSeq G ks
  exact ⟨((es.foldl (fun H e => H.flip e) G), π), hπ.symm⟩

/-- All matrices in the mutation class of `B(T)` have entries in `{0, ±1, ±2}` ([FST, Def 4.1 and the proof of
Cor 12.2]). -/
theorem abs_gmutateSeq_Bmat_le_two (G : Gluing D) (ks : List (Arc G.α)) (a b : Arc G.α) :
    |Tang.gmutateSeq ks G.Bmat a b| ≤ 2 := by
  obtain ⟨es, π, hπ⟩ := gmutateSeq_Bmat_eq_flipSeq G ks
  rw [hπ, Tang.grelabel_apply]
  exact (G.flipSeq es).abs_Bmat_le_two _ _

end Gluing

end QuiverMutation.Surfaces
