import QuiverMutation.Tang.SlimGadget

/-!
# The (⟹) direction for slim gadget sets, and the slim Q6 (size reduction, milestone S-A4)

`docs/size-reduction/BLUEPRINT-S.md`, §2.2 (Lemma A.4, Theorem A, "Q6 survives") and §2.3.

**Lemma A.4 (lifting).** An equivalence of the slim matrices `M6S S E X`, `M6S S E Y` (slim
active letters, relabelling fixing the frozen indices) lifts to one of the full matrices `M6 E X`,
`M6 E Y`: the gadget vertices outside the slim range are not adjacent to any slim active vertex,
so the slim word does not touch their entries (T7 locality), and those entries do not depend on the
data rows.
Then the committed (⟹) of §6 (`reach5_of_mutEquivFix`) and Prop 5.1 (`rowOrbit_of_reach5`) apply.

* Helpers: `not_mem_range_embS` (the indices outside the slim range are the gadget vertices of
  non-slim pairs), `gmutateSeq_slim_outside` (slim words do not change entries with such an index),
  `outside_row_eq` (the row of such a vertex is `d`-independent and invariant under the lifted
  relabelling).
* `mutEquivFix_of_mutEquivFixS` (Lemma A.4), **`mutEquivFixS_iff_rowOrbit`** (Theorem A).
* `rowHyp_M6S`: the slim matrix satisfies the row hypotheses of the generic Q6 (`Tang/Q6Gen.lean`).
* `I7S`, `M7S`, `rowOrbit_iff_gMutEquivS`, **`rowOrbit_iff_mutEquivS`**: the slim analogue of the
  intermediate theorem `rowOrbit_iff_mutEquiv`.
-/

namespace Tang

open QuiverMutation Matrix

variable {K R P : Type*}

/-! ### The indices outside the slim range -/

lemma not_mem_range_embS (S : SlimData K R P) {z : I6 K R} (hz : z ∉ Set.range (embS S)) :
    ∃ g : Gad K R, z = gd g ∧ g.1 ∉ Set.range S.ends := by
  rcases z with (a | ⟨q, i⟩) | f
  · exact absurd ⟨Sum.inl (Sum.inl a), rfl⟩ hz
  · refine ⟨(q, i), rfl, ?_⟩
    rintro ⟨p, hp⟩
    exact hz ⟨Sum.inl (Sum.inr (p, i)), by simp [hp]⟩
  · exact absurd ⟨Sum.inr f, rfl⟩ hz

lemma inr_not_mem_range_eAct (S : SlimData K R P) {g : Gad K R} (hg : g.1 ∉ Set.range S.ends) :
    (Sum.inr g : Act K R) ∉ Set.range (eAct S) := by
  rintro ⟨a, ha⟩
  rcases a with b | ⟨p, i⟩
  · simp at ha
  · simp only [eAct_inr, Sum.inr.injEq] at ha
    exact hg ⟨p, by rw [← ha]⟩

variable [DecidableEq K] [DecidableEq R]

/-- A non-slim gadget vertex is not adjacent to any slim active vertex. -/
lemma gadEntry_eAct (S : SlimData K R P) {g : Gad K R} (hg : g.1 ∉ Set.range S.ends)
    (a : ActS K P) : gadEntry g (Sum.inl (eAct S a)) = 0 := by
  rcases a with b | ⟨p, i⟩
  · rfl
  · have hne : g.1 ≠ S.ends p := fun h => hg ⟨p, h.symm⟩
    simp [gadEntry, hne]

/-- **Helper 1.** Words of slim active letters do not change the entries with an index outside the
slim range. -/
lemma gmutateSeq_slim_outside (S : SlimData K R P) (E : Matrix K K ℤ) (d : R → K → ℤ)
    (ks : List (ActS K P)) {x y : I6 K R}
    (hxy : x ∉ Set.range (embS S) ∨ y ∉ Set.range (embS S)) :
    gmutateSeq ((ks.map (eAct S)).map Sum.inl) (M6 E d) x y = M6 E d x y := by
  have hLS : {z : I6 K R | ∃ a, z = Sum.inl (eAct S a)} ⊆ Set.range (embS S) := by
    rintro _ ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩
  have hws : ∀ k ∈ (ks.map (eAct S)).map Sum.inl,
      k ∈ {z : I6 K R | ∃ a, z = Sum.inl (eAct S a)} := by
    intro k hk
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hk
    obtain ⟨a, _, rfl⟩ := hk
    exact ⟨a, rfl⟩
  have hsupp : ∀ k ∈ {z : I6 K R | ∃ a, z = Sum.inl (eAct S a)}, ∀ z ∉ Set.range (embS S),
      M6 E d z k = 0 ∧ M6 E d k z = 0 := by
    rintro _ ⟨a, rfl⟩ z hz
    obtain ⟨g, rfl, hg⟩ := not_mem_range_embS S hz
    rw [M6_gd_row, M6_gd_col, gadEntry_eAct S hg, neg_zero]
    exact ⟨rfl, rfl⟩
  exact (gmutateSeq_local _ _ hLS _ hws (M6 E d) hsupp).1 x y hxy

/-- **Helper 2.** The row of a non-slim gadget vertex is independent of the data rows and invariant
under the lifted relabelling. -/
lemma outside_row_eq [Fintype K] [Fintype P] (S : SlimData K R P) (E : Matrix K K ℤ)
    (X Y : R → K → ℤ) (π : Equiv.Perm (ActS K P)) {g : Gad K R} (hg : g.1 ∉ Set.range S.ends)
    (y : I6 K R) :
    M6 E X (gd g) y = grelabel ((π.viaFintypeEmbedding (eAct S)).sumCongr 1) (M6 E Y) (gd g) y := by
  have hgx : π.viaFintypeEmbedding (eAct S) (Sum.inr g) = Sum.inr g :=
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (inr_not_mem_range_eAct S hg)
  simp only [grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, hgx]
  rw [M6_gd_row, M6_gd_row]
  rcases y with a | f
  · simp only [Sum.map_inl]
    by_cases ha : a ∈ Set.range (eAct S)
    · obtain ⟨a', rfl⟩ := ha
      rw [Equiv.Perm.viaFintypeEmbedding_apply_image, gadEntry_eAct S hg, gadEntry_eAct S hg]
    · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ha]
  · rfl

/-! ### Lemma A.4 and Theorem A -/

/-- **Lemma A.4 (lifting).** A slim equivalence lifts to an equivalence of the full matrices. -/
theorem mutEquivFix_of_mutEquivFixS [Fintype K] [Fintype P] [DecidableEq P] (S : SlimData K R P)
    {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t) (X Y : R → K → ℤ)
    (h : MutEquivFixG (M6S S E X) (M6S S E Y)) : MutEquivFix (M6 E X) (M6 E Y) := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨ks.map (eAct S), π.viaFintypeEmbedding (eAct S), ?_⟩
  have hrel : ∀ x : I6S K R P, ((π.viaFintypeEmbedding (eAct S)).sumCongr 1) (embS S x) =
      embS S ((π.sumCongr 1) x) := by
    rintro (a | f)
    · simp [Equiv.Perm.viaFintypeEmbedding_apply_image]
    · rfl
  ext x y
  by_cases hxy : x ∈ Set.range (embS S) ∧ y ∈ Set.range (embS S)
  · obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := hxy
    have h1 := congrFun (congrFun (gmutateSeq_submatrix (embS S) (ks.map Sum.inl) (M6 E X)) x') y'
    have hmap : (ks.map Sum.inl).map (embS S) = (ks.map (eAct S)).map Sum.inl := by
      simp [Function.comp_def]
    rw [hmap] at h1
    simp only [submatrix_apply] at h1
    rw [h1]
    show gmutateSeq (ks.map Sum.inl) (M6S S E X) x' y' = _
    rw [hks, grelabel_apply, grelabel_apply, hrel, hrel]
    rfl
  · have hxy' : x ∉ Set.range (embS S) ∨ y ∉ Set.range (embS S) := by tauto
    rw [gmutateSeq_slim_outside S E X ks hxy']
    rcases hxy' with hx | hy
    · obtain ⟨g, rfl, hg⟩ := not_mem_range_embS S hx
      exact outside_row_eq S E X Y π hg y
    · obtain ⟨g, rfl, hg⟩ := not_mem_range_embS S hy
      have hskX := M6_skew hE X
      have hskY := M6_skew hE Y
      rw [hskX (gd g) x, outside_row_eq S E X Y π hg x]
      simp only [grelabel_apply]
      rw [hskY, neg_neg]

/-- **Theorem A.** For a slim gadget set, equivalence of the slim matrices (slim active letters,
frozen indices fixed) is the row-orbit relation. -/
theorem mutEquivFixS_iff_rowOrbit [Fintype K] [Fintype R] [Fintype P] [DecidableEq P]
    (S : SlimData K R P) {E : Matrix K K ℤ} (hE : EHyp E) (X Y : R → K → ℤ) :
    MutEquivFixG (M6S S E X) (M6S S E Y) ↔ RowOrbit (Dof E) X Y :=
  ⟨fun h => rowOrbit_of_reach5 hE
      (reach5_of_mutEquivFix hE (mutEquivFix_of_mutEquivFixS S hE.skew X Y h)),
    mutEquivFixS_of_rowOrbit S hE⟩

/-! ### Q6 for the slim matrix -/

/-- The slim matrix satisfies the row hypotheses of the generic Q6, with `K* = Kstar E`. -/
theorem rowHyp_M6S [Fintype K] [Fintype R] (S : SlimData K R P) {E : Matrix K K ℤ} (hE : EHyp E)
    (d : R → K → ℤ) : RowHyp (M6S S E d) (Kstar E) where
  skew x y := M6_skew hE.skew d _ _
  even x y := M6_even hE.even d _ _
  act x := by
    rcases x with a | ⟨p, i⟩
    · obtain ⟨t, _, ht⟩ : ∃ t ∈ Finset.univ, |E a.1 t| ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by have := hE.budget a.1; omega)
      refine ⟨Sum.inl (t, false), ?_, ?_⟩
      · show M6 E d (kp a) (kp (t, false)) ≠ 0
        simp only [M6_kp_kp, B0, sgn_false, mul_one]
        exact mul_ne_zero (by cases a.2 <;> simp) (abs_ne_zero.1 ht)
      · show |M6 E d (kp a) (kp (t, false))| ≤ _
        simp only [M6_kp_kp, B0, sgn_false, mul_one, abs_mul]
        have : |sgn a.2| = 1 := by cases a.2 <;> simp
        rw [this, one_mul]
        exact Kstar_ge E a.1 t
    · refine ⟨Sum.inr (p, i + 1), ?_, ?_⟩
      · show M6 E d (gd (S.ends p, i)) (gd (S.ends p, i + 1)) ≠ 0
        simp [gadP_succ]
      · show |M6 E d (gd (S.ends p, i)) (gd (S.ends p, i + 1))| ≤ _
        simpa [gadP_succ] using two_le_Kstar E
  fr f := by
    obtain ⟨p, hp⟩ := S.touch f
    have hne := S.ne p
    rcases hp with hp | hp
    · subst hp
      refine ⟨Sum.inr (p, 0), ?_⟩
      show |M6 E d (Sum.inr (S.ends p).1) (gd (S.ends p, 0))| = 2
      simp [gadRow, gadQf, hne]
    · subst hp
      refine ⟨Sum.inr (p, 1), ?_⟩
      show |M6 E d (Sum.inr (S.ends p).2) (gd (S.ends p, 1))| = 2
      simp [gadRow, gadQg, hne, Ne.symm hne]

/-- The final index type of the slim instance: `I6S` plus two triangles per frozen index. -/
abbrev I7S (K R P : Type*) := I6S K R P ⊕ Tri (Fr K R)

/-- The slim final matrix: `M6S` scaled, with triangles attached (`M7G` of `Tang/Q6Gen.lean`). -/
def M7S [DecidableEq P] (S : SlimData K R P) (E : Matrix K K ℤ) (p : Fr K R → ℕ)
    (d : R → K → ℤ) : Matrix (I7S K R P) (I7S K R P) ℤ :=
  M7G (M6S S E d) p

/-- The row-orbit relation is ordinary mutation equivalence of the slim final matrices. -/
theorem rowOrbit_iff_gMutEquivS [Fintype K] [Fintype R] [Fintype P] [DecidableEq P]
    (S : SlimData K R P) {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hE : EHyp E) (hp : PHyp E p)
    (X Y : R → K → ℤ) : RowOrbit (Dof E) X Y ↔ GMutEquiv (M7S S E p X) (M7S S E p Y) := by
  rw [M7S, M7S, gMutEquiv_M7G_iff (rowHyp_M6S S hE X) (rowHyp_M6S S hE Y) (le_max_left _ _)
    hp.inj hp.big hp.notSq, mutEquivFixS_iff_rowOrbit S hE]

/-- **Intermediate theorem, slim version.** -/
theorem rowOrbit_iff_mutEquivS [Fintype K] [Fintype R] [Fintype P] [DecidableEq P]
    (S : SlimData K R P) {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hE : EHyp E) (hp : PHyp E p)
    {N : ℕ} (e : I7S K R P ≃ Fin N) (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7S S E p X)) (reindex e e (M7S S E p Y)) := by
  rw [mutEquiv_reindex_iff, rowOrbit_iff_gMutEquivS S hE hp]

end Tang

/-
Axiom check (`lean/scratch-SA/AxiomsA4.lean`, 2026-11-30): `gmutateSeq_slim_outside`,
`outside_row_eq`, `mutEquivFix_of_mutEquivFixS`, `mutEquivFixS_iff_rowOrbit`, `rowHyp_M6S`,
`rowOrbit_iff_gMutEquivS`, `rowOrbit_iff_mutEquivS` depend on [propext, Classical.choice, Quot.sound].
-/
