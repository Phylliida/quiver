import QuiverMutation.Tang.Normalize
import QuiverMutation.Tang.PairMove

/-!
# Prop 5.1: the row orbit is realised exactly by mutations of the main component (Track Q, Q3)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §5, Prop 5.1 (forward
direction) and its assembly. See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.3, Steps 1–3.

* `good_M6`, `sInc_M6`: the source state `(M6 E X, v0)` (all-ones column on the main component) is
  Good for the active set `IsKp`, with strict budgets `∑_t |E_st| > 2`.
* `mates_v_eq`, `mates_budget_eq`: at every state with zero marker charges and Shape `σ`, the two
  members of each pair have equal coordinates and equal budgets.
* `decomp`: a strictly increasing word ending in Shape `σ, d` decomposes into complete pair moves;
  hence `d` is in the row orbit of the source data `X`.
* `rowOrbit_of_reach5`, `reach5_iff_rowOrbit` (Prop 5.1).
-/

namespace Tang

open QuiverMutation Matrix

variable {K R : Type*}

/-- The active set of §5: the main component. -/
def IsKp (x : I6 K R) : Prop := ∃ a, x = kp a

/-- The all-ones column on the main component. -/
def v0 : I6 K R → ℤ := fun x => match x with
  | Sum.inl (Sum.inl _) => 1
  | _ => 0

@[simp] lemma v0_kp (a : Kp K) : (v0 (kp a : I6 K R)) = 1 := rfl

lemma isKp_kp (a : Kp K) : IsKp (kp a : I6 K R) := ⟨a, rfl⟩

lemma not_isKp_cases {x : I6 K R} (hx : ¬ IsKp x) :
    (∃ g, x = gd g) ∨ (∃ f, x = Sum.inr f) := by
  rcases x with (a | g) | f
  · exact absurd ⟨a, rfl⟩ hx
  · exact Or.inl ⟨g, rfl⟩
  · exact Or.inr ⟨f, rfl⟩

/-! ### Columns supported on the main component -/

section Support

variable [Fintype K] [Fintype R]

lemma sum_I6_of_support {w : I6 K R → ℤ} (hw : ∀ x, ¬ IsKp x → w x = 0) (F : I6 K R → ℤ) :
    ∑ y, F y * w y = ∑ b : Kp K, F (kp b) * w (kp b) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ g : Gad K R, F (gd g) * w (gd g) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [hw (gd g) (by rintro ⟨a, ha⟩; cases ha), mul_zero]
  have h2 : ∑ f : Fr K R, F (Sum.inr f) * w (Sum.inr f) = 0 := by
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [hw (Sum.inr f) (by rintro ⟨a, ha⟩; cases ha), mul_zero]
  rw [h1, h2]; simp

lemma mulVec_of_support {B : Matrix (I6 K R) (I6 K R) ℤ} {w : I6 K R → ℤ}
    (hw : ∀ x, ¬ IsKp x → w x = 0) (x : I6 K R) :
    (B *ᵥ w) x = ∑ b : Kp K, B x (kp b) * w (kp b) := by
  simp only [mulVec, dotProduct]
  exact sum_I6_of_support hw (B x)

end Support

lemma v0_support : ∀ x : I6 K R, ¬ IsKp x → v0 x = 0 := by
  intro x hx
  rcases not_isKp_cases hx with ⟨g, rfl⟩ | ⟨f, rfl⟩ <;> rfl

lemma v0_nonneg : ∀ x : I6 K R, 0 ≤ v0 x := by
  intro x; rcases x with (a | g) | f <;> simp [v0]

/-! ### The source state -/

lemma sum_B0_row [Fintype K] (E : Matrix K K ℤ) (a : Kp K) : ∑ b : Kp K, B0 E a b = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Fintype.sum_bool, B0_true_right]; ring

lemma sum_pos_B0_row [Fintype K] (E : Matrix K K ℤ) (a : Kp K) : ∑ b : Kp K, pos (B0 E a b) = ∑ t, |E a.1 t| := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, B0_true_right, add_comm, pos_add_pos_neg, abs_B0]

lemma mkRow_self_ne_zero [DecidableEq K] (a : Kp K) : mkRow a.1 a ≠ 0 := by
  rcases a with ⟨t, e⟩; cases e <;> simp [mkRow]

lemma shape_source [DecidableEq K] [DecidableEq R] {E : Matrix K K ℤ} {σ : Equiv.Perm (Kp K)}
    {X d : R → K → ℤ} (h : Shape E (M6 E X) σ d) : σ = 1 ∧ d = X := by
  have hσ : ∀ a, σ a = a := by
    intro a
    have hm := h.mark a.1 a
    simp only [M6_mk_kp] at hm
    have hne := mkRow_self_ne_zero a
    rw [hm] at hne
    unfold mkRow at hm hne
    by_cases h1 : (σ a).1 = a.1
    · rw [if_pos h1, if_pos rfl] at hm
      have h2 : sgn (σ a).2 = sgn a.2 := by linarith
      have h3 : (σ a).2 = a.2 := by
        cases hb : (σ a).2 <;> cases hc : a.2 <;> simp_all
      exact Prod.ext h1 h3
    · rw [if_neg h1] at hne; exact absurd rfl hne
  have hσ1 : σ = 1 := Equiv.ext hσ
  refine ⟨hσ1, ?_⟩
  funext c t
  have hd := h.data c (t, false)
  simp only [M6_dr_kp, hσ] at hd
  linarith

variable [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]

theorem good_M6 {E : Matrix K K ℤ} (hE : EHyp E) (d : R → K → ℤ) :
    Good IsKp (⟨M6 E d, v0⟩ : St (I6 K R)) where
  skew := M6_skew hE.skew d
  even := fun i j _ _ => M6_even hE.even d i j
  frz := v0_support
  ker := by
    rintro _ ⟨a, rfl⟩
    rw [mulVec_of_support v0_support]
    simp only [M6_kp_kp, v0_kp, mul_one]
    exact sum_B0_row E a

omit [DecidableEq K] [DecidableEq R] in
lemma budget_of_support {B : Matrix (I6 K R) (I6 K R) ℤ} {w : I6 K R → ℤ}
    (hw : ∀ x, ¬ IsKp x → w x = 0) (k : I6 K R) :
    budget B w k = ∑ b : Kp K, pos (B k (kp b)) * w (kp b) :=
  sum_I6_of_support hw (fun y => pos (B k y))

theorem sInc_M6 {E : Matrix K K ℤ} (hE : EHyp E) (d : R → K → ℤ) (a : Kp K) :
    SInc (⟨M6 E d, v0⟩ : St (I6 K R)) (kp a) := by
  unfold SInc
  simp only
  rw [budget_of_support v0_support]
  simp only [M6_kp_kp, v0_kp, mul_one]
  rw [sum_pos_B0_row]
  exact hE.budget a.1

/-! ### Mates have equal coordinates and budgets -/

lemma sum_mkRow_comp (σ : Equiv.Perm (Kp K)) (s : K) (w : Kp K → ℤ) :
    ∑ b, mkRow s (σ b) * w b = 4 * w (σ.symm (s, false)) - 4 * w (σ.symm (s, true)) := by
  rw [← Equiv.sum_comp σ.symm (fun b => mkRow s (σ b) * w b)]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Fintype.sum_bool]; simp [mkRow]; ring
  · intro t _ hts
    rw [Fintype.sum_bool]; simp [mkRow, hts]
  · simp

omit [DecidableEq R] in
/-- At a state with zero marker charges and Shape `σ`, mates have equal coordinates. -/
lemma mates_v_eq {E : Matrix K K ℤ} {st : St (I6 K R)} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ}
    (hsh : Shape E st.B σ d) (hw : ∀ x, ¬ IsKp x → st.v x = 0) (s : K)
    (hch : (st.B *ᵥ st.v) (mk s) = 0) :
    st.v (kp (σ.symm (s, false))) = st.v (kp (σ.symm (s, true))) := by
  rw [mulVec_of_support hw] at hch
  simp only [hsh.mark] at hch
  rw [sum_mkRow_comp σ s (fun b => st.v (kp b))] at hch
  linarith

omit [DecidableEq R] in
/-- At a Good state with Shape `σ`, mates have equal budgets (opposite rows, Tang (4.1)). -/
lemma mates_budget_eq {E : Matrix K K ℤ} {st : St (I6 K R)} {σ : Equiv.Perm (Kp K)}
    {d : R → K → ℤ} (hgood : Good IsKp st) (hsh : Shape E st.B σ d) (s : K) :
    budget st.B st.v (kp (σ.symm (s, true))) = budget st.B st.v (kp (σ.symm (s, false))) := by
  rw [budget_eq_neg (hgood.ker _ (isKp_kp _))]
  unfold budget
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : IsKp y
  · obtain ⟨b, rfl⟩ := hy
    rw [hsh.kk, hsh.kk]
    simp only [Equiv.apply_symm_apply, B0_true_left, neg_neg]
  · rw [hgood.frz y hy, mul_zero, mul_zero]

/-! ### The decomposition (reverse induction) -/

/-- The source state. -/
abbrev s0 (E : Matrix K K ℤ) (X : R → K → ℤ) : St (I6 K R) := ⟨M6 E X, v0⟩

theorem decomp {E : Matrix K K ℤ} (hE : EHyp E) (X : R → K → ℤ) :
    ∀ (n : ℕ) (ks : List (I6 K R)) (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ),
      ks.length = n → StrictPath IsKp ks (s0 E X) →
      Shape E ((s0 E X).run ks).B σ d → RowOrbit (Dof E) X d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ks σ d hlen hpath hsh
  have hgood0 : Good IsKp (s0 E X) := good_M6 hE X
  have hnn0 : ∀ i, 0 ≤ (s0 E X).v i := v0_nonneg
  have hinc0 : ∀ k, IsKp k → Inc (s0 E X) k := by
    rintro _ ⟨a, rfl⟩; exact le_of_lt (sInc_M6 hE X a)
  rcases List.eq_nil_or_concat ks with rfl | ⟨ks₀, k, rfl⟩
  · obtain ⟨rfl, rfl⟩ := shape_source hsh
    exact ⟨[], fun c => rfl⟩
  · rw [List.concat_eq_append] at hpath hsh hlen
    have hpath' := hpath
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hpath'
    obtain ⟨hp₀, ⟨a, rfl⟩, hsinc⟩ := hpath'
    set σ' := (s0 E X).run ks₀ with hσ'
    have hgood' : Good IsKp σ' := hgood0.run hp₀.nonDecPath.active
    have hrun : (s0 E X).run (ks₀ ++ [kp a]) = σ'.mut (kp a) := St.run_concat _ _ _
    rw [hrun] at hsh
    have hgoodn : Good IsKp (σ'.mut (kp a)) := hgood'.mut (isKp_kp a)
    have hnnn : ∀ i, 0 ≤ (σ'.mut (kp a)).v i := by
      have := hpath.nonDecPath.nonneg hnn0
      rwa [hrun] at this
    -- the step at `kp a` was a strict increase, so undoing it is a strict decrease
    have hdeca : budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp a) < 2 * (σ'.mut (kp a)).v (kp a) := by
      have := St.excess_mut hgood' (isKp_kp a); unfold SInc at hsinc; linarith
    -- charges at the endpoint
    have hch : ∀ s, ((σ'.mut (kp a)).B *ᵥ (σ'.mut (kp a)).v) (mk s) = 0 := by
      intro s
      have := run_mulVec hgood0 hpath.nonDecPath.active
      rw [hrun] at this
      rw [this, mulVec_of_support v0_support]
      simp only [M6_mk_kp, v0_kp, mul_one]
      have := sum_mkRow_comp (1 : Equiv.Perm (Kp K)) s (fun _ => 1)
      simpa using this
    set s := (σ a).1 with hs
    have hEss : E s s = 0 := by have := hE.skew s s; omega
    -- the mates of the pair at `s`
    have hvm := mates_v_eq hsh hgoodn.frz s (hch s)
    have hbm := mates_budget_eq hgoodn hsh s
    have hsa : σ a = (s, (σ a).2) := Prod.ext rfl rfl
    -- general step, given which member `a` is
    have step : ∀ (k j : Kp K), (k = a) →
        budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp j) < 2 * (σ'.mut (kp a)).v (kp j) →
        (σ'.mut (kp a)).B (kp j) (kp a) = 0 → j ≠ a →
        ((a = σ.symm (s, false) ∧ j = σ.symm (s, true)) ∨
          (a = σ.symm (s, true) ∧ j = σ.symm (s, false))) →
        RowOrbit (Dof E) X d := by
      intro _ j _ hdecj hzja hja hcase
      have hzja' : σ'.B (kp j) (kp a) = 0 := by
        have : (σ'.mut (kp a)).B (kp j) (kp a) = -σ'.B (kp j) (kp a) := by simp
        linarith
      have hja' : (kp a : I6 K R) ≠ kp j := by simpa using Ne.symm hja
      have hdecj' : budget σ'.B σ'.v (kp j) < 2 * σ'.v (kp j) := by
        rw [St.budget_mut_of_zero hja' hzja', St.mut_v_of_ne (by simpa using hja)] at hdecj
        exact hdecj
      obtain ⟨ks'', hp'', hrun'', hlen''⟩ :=
        pull_last hgood0 hnn0 hinc0 ks₀ (kp j) hp₀ (isKp_kp j) hdecj'
      set τ := (s0 E X).run ks'' with hτ
      have hτj : σ' = τ.mut (kp j) := by
        show σ' = ((s0 E X).run ks'').mut (kp j)
        rw [← St.run_concat, hrun'']
      have hpτ : StrictPath IsKp ks'' (s0 E X) := hp''.append_left
      have hgoodτ : Good IsKp τ := hgood0.run hpτ.nonDecPath.active
      have hτB : τ.B = gmutate (kp j) (gmutate (kp a) (σ'.mut (kp a)).B) := by
        have e1 : (σ'.mut (kp a)).mut (kp a) = σ' := St.mut_mut hgood' (isKp_kp a)
        have e2 : σ'.mut (kp j) = τ := by rw [hτj]; exact St.mut_mut hgoodτ (isKp_kp j)
        have : ((σ'.mut (kp a)).mut (kp a)).mut (kp j) = τ := by rw [e1, e2]
        rw [← this]; rfl
      have hshτ : Shape E τ.B (σ.trans (Equiv.swap (s, false) (s, true)))
          (fun c => rowRefl (Dof E) s (d c)) := by
        rw [hτB]
        rcases hcase with ⟨ha1, hj1⟩ | ⟨ha1, hj1⟩
        · have := shape_pairMove hE.skew hsh s
          rw [← ha1, ← hj1] at this; exact this
        · have := shape_pairMove' hE.skew hsh s
          rw [← ha1, ← hj1] at this; exact this
      have hlt : ks''.length < n := by
        rw [← hlen]; simp; omega
      obtain ⟨l, hl⟩ := ih _ hlt ks'' _ _ rfl hpτ hshτ
      refine ⟨l ++ [s], fun c => ?_⟩
      rw [rowAct_concat, hl c, rowRefl_rowRefl (Dof_self E s)]
    -- now split on which member of the pair `a` is
    cases he : (σ a).2
    · -- `a` is the first member
      have ha : a = σ.symm (s, false) := by rw [Equiv.eq_symm_apply, hsa, he]
      set j := σ.symm (s, true) with hj
      have hja : j ≠ a := by
        intro e; have := congrArg σ e; rw [hj, Equiv.apply_symm_apply, hsa, he] at this; simp at this
      have hdecj : budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp j) <
          2 * (σ'.mut (kp a)).v (kp j) := by
        rw [hj, hbm, ← hvm, ← ha]; exact hdeca
      have hzja : (σ'.mut (kp a)).B (kp j) (kp a) = 0 := by
        rw [hsh.kk, hj, Equiv.apply_symm_apply, hsa, he, B0_diag hEss]
      exact step a j rfl hdecj hzja hja (Or.inl ⟨ha, rfl⟩)
    · -- `a` is the second member
      have ha : a = σ.symm (s, true) := by rw [Equiv.eq_symm_apply, hsa, he]
      set j := σ.symm (s, false) with hj
      have hja : j ≠ a := by
        intro e; have := congrArg σ e; rw [hj, Equiv.apply_symm_apply, hsa, he] at this; simp at this
      have hdecj : budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp j) <
          2 * (σ'.mut (kp a)).v (kp j) := by
        rw [hj, ← hbm, hvm, ← ha]; exact hdeca
      have hzja : (σ'.mut (kp a)).B (kp j) (kp a) = 0 := by
        rw [hsh.kk, hj, Equiv.apply_symm_apply, hsa, he, B0_diag hEss]
      exact step a j rfl hdecj hzja hja (Or.inr ⟨ha, rfl⟩)

/-- **Prop 5.1, forward direction.** -/
theorem rowOrbit_of_reach5 {E : Matrix K K ℤ} (hE : EHyp E) {X Y : R → K → ℤ} (h : Reach5 E X Y) :
    RowOrbit (Dof E) X Y := by
  obtain ⟨ks, σ, hsh⟩ := h
  have hks : ∀ x ∈ ks.map (kp (R := R)), IsKp x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact isKp_kp a
  obtain ⟨ks', hp, hrun⟩ := normalize_strict (good_M6 hE X) v0_nonneg
    (by rintro _ ⟨a, rfl⟩; simp) (by rintro _ ⟨a, rfl⟩; exact sInc_M6 hE X a) _ hks
  have hsh' : Shape E ((s0 E X).run ks').B σ Y := by
    rw [hrun, St.run_B]; exact hsh
  exact decomp hE X ks'.length ks' σ Y rfl hp hsh'

/-- **Prop 5.1.** -/
theorem reach5_iff_rowOrbit {E : Matrix K K ℤ} (hE : EHyp E) (X Y : R → K → ℤ) :
    Reach5 E X Y ↔ RowOrbit (Dof E) X Y :=
  ⟨rowOrbit_of_reach5 hE, reach5_of_rowOrbit hE.skew⟩

end Tang
