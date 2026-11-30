import QuiverMutation.Tang.MainComp

/-!
# The pair move and the converse of Prop 5.1 (Track Q, milestone Q2, part 2)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §5, proof of Prop 5.1
(the pair-move calculus and the converse direction). See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.3.

* `gmutate_pair_off`, `gmutate_pair_first`, `gmutate_pair_second`: mutating both members of a pair with
  zero mutual entries, row by row.
* `shape_pairMove`: the complete pair move at `s` keeps `Shape`, with `σ` updated by the swap at `s`
  (so markers keep their form, no sign changes) and the data rows reflected at `s`.
* `reach5_of_rowOrbit`: every word of row reflections is realised by pair moves.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Mutating both members of a pair with zero mutual entries -/

section PairGeneric

variable {ι : Type*} [DecidableEq ι]

/-- Rows off the pair: entries in the pair's columns are negated, the others get both corrections. -/
lemma gmutate_pair_off {B : Matrix ι ι ℤ} {k j x : ι} (hkj : k ≠ j) (h1 : B k j = 0)
    (h2 : B j k = 0) (hxk : x ≠ k) (hxj : x ≠ j) (y : ι) :
    gmutate j (gmutate k B) x y =
      if y = k ∨ y = j then -B x y else B x y + corr (B x k) (B k y) + corr (B x j) (B j y) := by
  by_cases hyj : y = j
  · subst hyj
    rw [if_pos (Or.inr rfl), gmutate_apply_right, gmutate_col_of_zero hkj h1]
  · by_cases hyk : y = k
    · subst hyk
      rw [if_pos (Or.inl rfl), gmutate_apply_of_ne hxj hyj, gmutate_apply_right,
        gmutate_apply_right, h2, neg_zero, corr_zero_right, add_zero]
    · rw [if_neg (by tauto), gmutate_pair_apply hkj h1 h2 ⟨hxk, hxj⟩ ⟨hyk, hyj⟩]

/-- The row of the first mutated index: negated, except the entry at the second index. -/
lemma gmutate_pair_first {B : Matrix ι ι ℤ} {k j : ι} (hkj : k ≠ j) (h1 : B k j = 0) (y : ι) :
    gmutate j (gmutate k B) k y = if y = j then B k j else -B k y := by
  by_cases hyj : y = j
  · subst hyj
    rw [if_pos rfl, gmutate_apply_right, gmutate_apply_left, neg_neg]
  · rw [if_neg hyj, gmutate_apply_of_ne hkj hyj, gmutate_apply_left, gmutate_apply_left, h1,
      neg_zero, corr_zero_left, add_zero]

/-- The row of the second mutated index is negated. -/
lemma gmutate_pair_second {B : Matrix ι ι ℤ} {k j : ι} (hkj : k ≠ j) (h2 : B j k = 0) (y : ι) :
    gmutate j (gmutate k B) j y = -B j y := by
  rw [gmutate_apply_left, gmutate_row_of_zero hkj h2]

end PairGeneric

/-! ### Sign facts for the data -/

section Signs

variable {K : Type*}

lemma B0_not_left (E : Matrix K K ℤ) (s : K) (e : Bool) (y : Kp K) :
    B0 E (s, !e) y = -B0 E (s, e) y := by
  simp only [B0, sgn_not]; ring

lemma B0_not_right (E : Matrix K K ℤ) (x : Kp K) (s : K) (e : Bool) :
    B0 E x (s, !e) = -B0 E x (s, e) := by
  simp only [B0, sgn_not]; ring

lemma B0_true_left (E : Matrix K K ℤ) (s : K) (y : Kp K) : B0 E (s, true) y = -B0 E (s, false) y :=
  B0_not_left E s false y

lemma B0_true_right (E : Matrix K K ℤ) (x : Kp K) (s : K) : B0 E x (s, true) = -B0 E x (s, false) :=
  B0_not_right E x s false

lemma B0_diag {E : Matrix K K ℤ} {s : K} (h : E s s = 0) (b b' : Bool) : B0 E (s, b) (s, b') = 0 := by
  simp [B0, h]

lemma mkRow_not [DecidableEq K] (s' s : K) (e : Bool) : mkRow s' (s, !e) = -mkRow s' (s, e) := by
  simp only [mkRow, sgn_not]; split_ifs <;> ring

lemma mkRow_true [DecidableEq K] (s' s : K) : mkRow s' (s, true) = -mkRow s' (s, false) :=
  mkRow_not s' s false

lemma abs_B0 (E : Matrix K K ℤ) (a b : Kp K) : |B0 E a b| = |E a.1 b.1| := by
  simp only [B0, abs_mul]
  cases a.2 <;> cases b.2 <;> simp

end Signs

/-! ### The pair move -/

variable {K R : Type*} [DecidableEq K] [DecidableEq R]

/-- **Pair move.** Mutating both members `σ⁻¹(s,0)`, `σ⁻¹(s,1)` of the pair at `s` keeps the Shape,
with `σ` updated by the swap at `s` and the data rows reflected at `s` (Tang (3.2)). -/
theorem shape_pairMove {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t)
    {B : Matrix (I6 K R) (I6 K R) ℤ} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ} (h : Shape E B σ d)
    (s : K) :
    Shape E (gmutate (kp (σ.symm (s, true))) (gmutate (kp (σ.symm (s, false))) B))
      (σ.trans (Equiv.swap (s, false) (s, true))) (fun c => rowRefl (Dof E) s (d c)) := by
  set k := σ.symm (s, false) with hk
  set j := σ.symm (s, true) with hj
  have hσk : σ k = (s, false) := by simp [hk]
  have hσj : σ j = (s, true) := by simp [hj]
  have hkj : k ≠ j := by
    intro e; have := congrArg σ e; rw [hσk, hσj] at this; simp at this
  have hEss : E s s = 0 := by have := hE s s; omega
  have hKJne : (kp k : I6 K R) ≠ kp j := by simpa using hkj
  have hKJ : B (kp k) (kp j) = 0 := by rw [h.kk, hσk, hσj, B0_diag hEss]
  have hJK : B (kp j) (kp k) = 0 := by rw [h.kk, hσk, hσj, B0_diag hEss]
  have hk' : (σ.trans (Equiv.swap (s, false) (s, true))) k = (s, true) := by
    simp [Equiv.trans_apply, hσk]
  have hj' : (σ.trans (Equiv.swap (s, false) (s, true))) j = (s, false) := by
    simp [Equiv.trans_apply, hσj]
  have hoth : ∀ a, (σ a).1 ≠ s → (σ.trans (Equiv.swap (s, false) (s, true))) a = σ a := by
    intro a ha
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
    · intro e; exact ha (by rw [e])
    · intro e; exact ha (by rw [e])
  have tri : ∀ a, a = k ∨ a = j ∨ (σ a).1 ≠ s := by
    intro a
    by_cases ha : (σ a).1 = s
    · have hsa : σ a = (s, (σ a).2) := Prod.ext ha rfl
      cases hb : (σ a).2
      · left; rw [hk, Equiv.eq_symm_apply, hsa, hb]
      · right; left; rw [hj, Equiv.eq_symm_apply, hsa, hb]
    · exact Or.inr (Or.inr ha)
  have hne_k : ∀ a, (σ a).1 ≠ s → (kp a : I6 K R) ≠ kp k := by
    intro a ha e
    have : a = k := by simpa using e
    rw [this, hσk] at ha; exact ha rfl
  have hne_j : ∀ a, (σ a).1 ≠ s → (kp a : I6 K R) ≠ kp j := by
    intro a ha e
    have : a = j := by simpa using e
    rw [this, hσj] at ha; exact ha rfl
  have hfr_k : ∀ f : Fr K R, (Sum.inr f : I6 K R) ≠ kp k := by intro f e; cases e
  have hfr_j : ∀ f : Fr K R, (Sum.inr f : I6 K R) ≠ kp j := by intro f e; cases e
  have hgd_k : ∀ g : Gad K R, (gd g : I6 K R) ≠ kp k := by intro g e; simp at e
  have hgd_j : ∀ g : Gad K R, (gd g : I6 K R) ≠ kp j := by intro g e; simp at e
  constructor
  · -- the main component
    intro a b
    rcases tri a with rfl | rfl | ha
    · rw [gmutate_pair_first hKJne hKJ, hk']
      rcases tri b with rfl | rfl | hb
      · rw [if_neg hKJne, h.kk, hσk, hk', B0_diag hEss, B0_diag hEss, neg_zero]
      · rw [if_pos rfl, hKJ, hj', B0_diag hEss]
      · rw [if_neg (hne_j b hb), h.kk, hσk, hoth b hb, B0_true_left]
    · rw [gmutate_pair_second hKJne hJK, hj', h.kk, hσj]
      rcases tri b with rfl | rfl | hb
      · rw [hσk, hk', B0_diag hEss, B0_diag hEss, neg_zero]
      · rw [hσj, hj', B0_diag hEss, B0_diag hEss, neg_zero]
      · rw [hoth b hb, B0_true_left, neg_neg]
    · rw [gmutate_pair_off hKJne hKJ hJK (hne_k a ha) (hne_j a ha), hoth a ha]
      rcases tri b with rfl | rfl | hb
      · rw [if_pos (Or.inl rfl), h.kk, hσk, hk', B0_true_right]
      · rw [if_pos (Or.inr rfl), h.kk, hσj, hj', B0_true_right, neg_neg]
      · rw [if_neg (not_or.mpr ⟨hne_k b hb, hne_j b hb⟩), h.kk, h.kk, h.kk, h.kk, h.kk,
          hσk, hσj, hoth b hb, B0_true_left, B0_true_right, corr_neg_neg]
        ring
  · -- the markers
    intro s' a
    rw [gmutate_pair_off hKJne hKJ hJK (hfr_k _) (hfr_j _)]
    rcases tri a with rfl | rfl | ha
    · rw [if_pos (Or.inl rfl), h.mark, hσk, hk', mkRow_true]
    · rw [if_pos (Or.inr rfl), h.mark, hσj, hj', mkRow_true, neg_neg]
    · rw [if_neg (not_or.mpr ⟨hne_k a ha, hne_j a ha⟩), h.mark, h.mark, h.mark, h.kk, h.kk,
        hσk, hσj, hoth a ha, mkRow_true, B0_true_left, corr_neg_neg]
      ring
  · -- the data rows
    intro c a
    rw [gmutate_pair_off hKJne hKJ hJK (hfr_k _) (hfr_j _)]
    rcases tri a with rfl | rfl | ha
    · rw [if_pos (Or.inl rfl), h.data, hσk, hk']
      simp only [rowRefl_apply, Dof_self]; ring
    · rw [if_pos (Or.inr rfl), h.data, hσj, hj']
      simp only [rowRefl_apply, Dof_self]; ring
    · rw [if_neg (not_or.mpr ⟨hne_k a ha, hne_j a ha⟩), h.data, h.data, h.data, h.kk, h.kk,
        hσk, hσj, hoth a ha, B0_true_left]
      dsimp only
      rw [add_assoc, corr_add_corr_neg, abs_B0]
      simp only [rowRefl_apply, Dof_of_ne E (Ne.symm ha)]
      ring
  · -- no edges to gadgets
    intro a g
    constructor
    · rcases tri a with rfl | rfl | ha
      · rw [gmutate_pair_first hKJne hKJ, if_neg (hgd_j g), (h.gad k g).1, neg_zero]
      · rw [gmutate_pair_second hKJne hJK, (h.gad j g).1, neg_zero]
      · rw [gmutate_pair_off hKJne hKJ hJK (hne_k a ha) (hne_j a ha),
          if_neg (not_or.mpr ⟨hgd_k g, hgd_j g⟩), (h.gad a g).1, (h.gad k g).1,
          (h.gad j g).1]
        simp
    · rw [gmutate_pair_off hKJne hKJ hJK (hgd_k g) (hgd_j g)]
      rcases tri a with rfl | rfl | ha
      · rw [if_pos (Or.inl rfl), (h.gad k g).2, neg_zero]
      · rw [if_pos (Or.inr rfl), (h.gad j g).2, neg_zero]
      · rw [if_neg (not_or.mpr ⟨hne_k a ha, hne_j a ha⟩), (h.gad a g).2, (h.gad k g).2,
          (h.gad j g).2]
        simp

/-- The pair move in the other order (the two mutations commute, `gmutate_comm`). -/
theorem shape_pairMove' {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t)
    {B : Matrix (I6 K R) (I6 K R) ℤ} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ} (h : Shape E B σ d)
    (s : K) :
    Shape E (gmutate (kp (σ.symm (s, false))) (gmutate (kp (σ.symm (s, true))) B))
      (σ.trans (Equiv.swap (s, false) (s, true))) (fun c => rowRefl (Dof E) s (d c)) := by
  have hEss : E s s = 0 := by have := hE s s; omega
  have hkj : (kp (σ.symm (s, false)) : I6 K R) ≠ kp (σ.symm (s, true)) := by simp
  have h1 : B (kp (σ.symm (s, false))) (kp (σ.symm (s, true))) = 0 := by
    rw [h.kk]; simp [B0_diag hEss]
  have h2 : B (kp (σ.symm (s, true))) (kp (σ.symm (s, false))) = 0 := by
    rw [h.kk]; simp [B0_diag hEss]
  rw [← gmutate_comm hkj h1 h2]
  exact shape_pairMove hE h s

/-- **Prop 5.1, converse direction.** A word of row reflections is realised by pair moves. -/
theorem reach5_of_rowOrbit {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t) {X Y : R → K → ℤ}
    (h : RowOrbit (Dof E) X Y) : Reach5 E X Y := by
  obtain ⟨l, hl⟩ := h
  have key : ∀ l : List K, ∃ (ks : List (Kp K)) (σ : Equiv.Perm (Kp K)),
      Shape E (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) σ (fun c => rowAct (Dof E) l (X c)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨[], 1, shape_M6 E X⟩
    | append_singleton l s ih =>
      obtain ⟨ks, σ, hsh⟩ := ih
      refine ⟨ks ++ [σ.symm (s, false), σ.symm (s, true)], σ.trans (Equiv.swap (s, false) (s, true)), ?_⟩
      have e : gmutateSeq ((ks ++ [σ.symm (s, false), σ.symm (s, true)]).map (kp (R := R))) (M6 E X) =
          gmutate (kp (σ.symm (s, true))) (gmutate (kp (σ.symm (s, false)))
            (gmutateSeq (ks.map (kp (R := R))) (M6 E X))) := by
        rw [List.map_append, gmutateSeq_append]; rfl
      rw [e]
      have hd : (fun c => rowAct (Dof E) (l ++ [s]) (X c)) =
          fun c => rowRefl (Dof E) s (rowAct (Dof E) l (X c)) := by
        funext c; rw [rowAct_concat]
      rw [hd]
      exact shape_pairMove hE hsh s
  obtain ⟨ks, σ, hsh⟩ := key l
  refine ⟨ks, σ, ?_⟩
  have : (fun c => rowAct (Dof E) l (X c)) = Y := funext hl
  rwa [this] at hsh

end Tang
