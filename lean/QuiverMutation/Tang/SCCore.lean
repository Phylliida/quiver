import QuiverMutation.Tang.SCMat
import QuiverMutation.Tang.Normalize
import QuiverMutation.Tang.Q6Gen

/-!
# Prop 5.1 for the self-cancelling matrix (self-cancelling stage 1, milestone SC3)

`docs/size-reduction/SELF-CANCEL.md`, claims 1–3. The old matrix `MSC E M d F` (`Tang/SCMat.lean`) has no
gadgets and only global markers, and the frozen–frozen block `F` is the same at both ends.

* (⟹) `decompSC`: Tang's backward extraction (Lemma 4.1 strict normalisation, `pull_last`, pair moves), with
  **equal mates from `E` injective** (`mates_v_eqSC`: the kernel equation of the main row `σ⁻¹(s, 0)` is
  `(E z)_s = 0` for the mate differences `z`) instead of per-pair marker charges, and the base case from the
  **global markers** separating all main vertices (`shape_sourceSC`); `rowOrbit_of_mutEquivFixG_MSC`.
* (⟸) `mutEquivFixG_MSC_of_pairs`: a word of full four-vertex moves (`fullMv`) realises the row action of
  `l.flatMap pairOf` exactly, including the frozen–frozen block (`fullMove_ff`).
-/

namespace Tang

open QuiverMutation Matrix

variable {K μ R : Type*}

/-- The active set: the main component. -/
def IsMainSC (x : ISC K μ R) : Prop := ∃ a, x = Sum.inl a

/-- The all-ones column on the main component. -/
def v0SC : ISC K μ R → ℤ := fun x => match x with
  | Sum.inl _ => 1
  | Sum.inr _ => 0

@[simp] lemma v0SC_inl (a : Kp K) : (v0SC (Sum.inl a : ISC K μ R)) = 1 := rfl

lemma isMainSC_inl (a : Kp K) : IsMainSC (Sum.inl a : ISC K μ R) := ⟨a, rfl⟩

lemma v0SC_support : ∀ x : ISC K μ R, ¬ IsMainSC x → v0SC x = 0 := by
  intro x hx
  rcases x with a | f
  · exact absurd ⟨a, rfl⟩ hx
  · rfl

lemma v0SC_nonneg : ∀ x : ISC K μ R, 0 ≤ v0SC x := by
  intro x; rcases x with a | f <;> simp [v0SC]

section Support

variable [Fintype K] [Fintype μ] [Fintype R]

lemma sum_ISC_of_support {w : ISC K μ R → ℤ} (hw : ∀ x, ¬ IsMainSC x → w x = 0)
    (F : ISC K μ R → ℤ) : ∑ y, F y * w y = ∑ b : Kp K, F (Sum.inl b) * w (Sum.inl b) := by
  rw [Fintype.sum_sum_type]
  have h2 : ∑ f : μ ⊕ R, F (Sum.inr f) * w (Sum.inr f) = 0 := by
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [hw (Sum.inr f) (by rintro ⟨a, ha⟩; cases ha), mul_zero]
  rw [h2, add_zero]

lemma mulVec_of_supportSC {B : Matrix (ISC K μ R) (ISC K μ R) ℤ} {w : ISC K μ R → ℤ}
    (hw : ∀ x, ¬ IsMainSC x → w x = 0) (x : ISC K μ R) :
    (B *ᵥ w) x = ∑ b : Kp K, B x (Sum.inl b) * w (Sum.inl b) := by
  simp only [mulVec, dotProduct]
  exact sum_ISC_of_support hw (B x)

end Support

variable [Fintype K] [DecidableEq K] [Fintype μ] [DecidableEq μ] [Fintype R] [DecidableEq R]

/-! ### The source state -/

omit [DecidableEq K] [DecidableEq μ] [DecidableEq R] in
theorem good_MSC {E : Matrix K K ℤ} (hE : EHyp E) (M : μ → Kp K → ℤ) (d : R → K → ℤ)
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g) :
    Good IsMainSC (⟨MSC E M d F, v0SC⟩ : St (ISC K μ R)) where
  skew := MSC_skew hE.skew M d hF
  even := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact (hE.even a.1 b.1).mul_left _
  frz := v0SC_support
  ker := by
    rintro _ ⟨a, rfl⟩
    rw [mulVec_of_supportSC v0SC_support]
    simp only [MSC_mm, v0SC_inl, mul_one]
    exact sum_B0_row E a

omit [DecidableEq K] [DecidableEq μ] [DecidableEq R] in
lemma budget_of_supportSC {B : Matrix (ISC K μ R) (ISC K μ R) ℤ} {w : ISC K μ R → ℤ}
    (hw : ∀ x, ¬ IsMainSC x → w x = 0) (k : ISC K μ R) :
    budget B w k = ∑ b : Kp K, pos (B k (Sum.inl b)) * w (Sum.inl b) :=
  sum_ISC_of_support hw (fun y => pos (B k y))

omit [DecidableEq K] [DecidableEq μ] [DecidableEq R] in
theorem sInc_MSC {E : Matrix K K ℤ} (hE : EHyp E) (M : μ → Kp K → ℤ) (d : R → K → ℤ)
    (F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ) (a : Kp K) :
    SInc (⟨MSC E M d F, v0SC⟩ : St (ISC K μ R)) (Sum.inl a) := by
  unfold SInc
  simp only
  rw [budget_of_supportSC v0SC_support]
  simp only [MSC_mm, v0SC_inl, mul_one]
  rw [sum_pos_B0_row]
  exact hE.budget a.1

/-! ### Equal mates from `E` injective, equal budgets -/

omit [Fintype μ] [Fintype R] [DecidableEq K] [DecidableEq μ] [DecidableEq R] in
lemma kernel_row_B0 (E : Matrix K K ℤ) (σ : Equiv.Perm (Kp K)) (w : Kp K → ℤ) (s : K) :
    ∑ b, B0 E (s, false) (σ b) * w b =
      (E *ᵥ fun t => w (σ.symm (t, false)) - w (σ.symm (t, true))) s := by
  rw [← Equiv.sum_comp σ.symm (fun b => B0 E (s, false) (σ b) * w b)]
  simp only [Equiv.apply_symm_apply, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool]
  simp only [B0, sgn_false, sgn_true]
  ring

omit [DecidableEq K] [DecidableEq μ] [DecidableEq R] in
/-- **Equal mates from `E` injective**: at a state with Shape `σ` whose column is supported on the main
component and satisfies the main kernel equations, mates have equal coordinates. -/
lemma mates_v_eqSC {E : Matrix K K ℤ} (hEinj : ∀ z, E *ᵥ z = 0 → z = 0) {M : μ → Kp K → ℤ}
    {st : St (ISC K μ R)} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ} (hsh : ShapeSC E M st.B σ d)
    (hw : ∀ x, ¬ IsMainSC x → st.v x = 0) (hker : ∀ a, (st.B *ᵥ st.v) (Sum.inl a) = 0) (s : K) :
    st.v (Sum.inl (σ.symm (s, false))) = st.v (Sum.inl (σ.symm (s, true))) := by
  have hz : (E *ᵥ fun t => st.v (Sum.inl (σ.symm (t, false))) - st.v (Sum.inl (σ.symm (t, true)))) = 0 := by
    funext t
    have h := hker (σ.symm (t, false))
    rw [mulVec_of_supportSC hw] at h
    simp only [hsh.kk, Equiv.apply_symm_apply] at h
    rw [kernel_row_B0 E σ (fun b => st.v (Sum.inl b)) t] at h
    exact h
  have := congrFun (hEinj _ hz) s
  simp only [Pi.zero_apply] at this
  linarith

omit [DecidableEq K] [DecidableEq μ] [DecidableEq R] in
/-- At a Good state with Shape `σ`, mates have equal budgets (opposite rows). -/
lemma mates_budget_eqSC {E : Matrix K K ℤ} {M : μ → Kp K → ℤ} {st : St (ISC K μ R)}
    {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ} (hgood : Good IsMainSC st) (hsh : ShapeSC E M st.B σ d)
    (s : K) :
    budget st.B st.v (Sum.inl (σ.symm (s, true))) = budget st.B st.v (Sum.inl (σ.symm (s, false))) := by
  rw [budget_eq_neg (hgood.ker _ (isMainSC_inl _))]
  unfold budget
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : IsMainSC y
  · obtain ⟨b, rfl⟩ := hy
    rw [hsh.kk, hsh.kk]
    simp only [Equiv.apply_symm_apply, B0_true_left, neg_neg]
  · rw [hgood.frz y hy, mul_zero, mul_zero]

omit [Fintype K] [Fintype μ] [Fintype R] [DecidableEq K] [DecidableEq μ] [DecidableEq R] in
/-- **Base case from the global markers.** -/
lemma shape_sourceSC {E : Matrix K K ℤ} {M : μ → Kp K → ℤ} (hsep : ∀ a b, (∀ j, M j a = M j b) → a = b)
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} {σ : Equiv.Perm (Kp K)} {X d : R → K → ℤ}
    (h : ShapeSC E M (MSC E M X F) σ d) : σ = 1 ∧ d = X := by
  have hσ : ∀ a, σ a = a := fun a => (hsep _ _ fun j => (h.fr (Sum.inl j) a)).symm
  have hσ1 : σ = 1 := Equiv.ext hσ
  refine ⟨hσ1, ?_⟩
  funext c t
  have hd := h.fr (Sum.inr c) (t, false)
  simp only [MSC_fm, frSC_inr, hσ] at hd
  linarith

/-! ### The decomposition -/

/-- The source state. -/
abbrev s0SC (E : Matrix K K ℤ) (M : μ → Kp K → ℤ) (X : R → K → ℤ) (F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ) :
    St (ISC K μ R) := ⟨MSC E M X F, v0SC⟩

/-- **Backward extraction** (Prop 5.1, forward direction, for the self-cancelling matrix). -/
theorem decompSC {E : Matrix K K ℤ} (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    {M : μ → Kp K → ℤ} (hM : MateAnti M) (hsep : ∀ a b, (∀ j, M j a = M j b) → a = b)
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g) (X : R → K → ℤ) :
    ∀ (n : ℕ) (ks : List (ISC K μ R)) (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ),
      ks.length = n → StrictPath IsMainSC ks (s0SC E M X F) →
      ShapeSC E M ((s0SC E M X F).run ks).B σ d → RowOrbit (Dof E) X d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ks σ d hlen hpath hsh
  have hgood0 : Good IsMainSC (s0SC E M X F) := good_MSC hE M X hF
  have hnn0 : ∀ i, 0 ≤ (s0SC E M X F).v i := v0SC_nonneg
  have hinc0 : ∀ k, IsMainSC k → Inc (s0SC E M X F) k := by
    rintro _ ⟨a, rfl⟩; exact le_of_lt (sInc_MSC hE M X F a)
  rcases List.eq_nil_or_concat ks with rfl | ⟨ks₀, k, rfl⟩
  · obtain ⟨rfl, rfl⟩ := shape_sourceSC hsep hsh
    exact ⟨[], fun c => rfl⟩
  · rw [List.concat_eq_append] at hpath hsh hlen
    have hpath' := hpath
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hpath'
    obtain ⟨hp₀, ⟨a, rfl⟩, hsinc⟩ := hpath'
    set σ' := (s0SC E M X F).run ks₀ with hσ'
    have hgood' : Good IsMainSC σ' := hgood0.run hp₀.nonDecPath.active
    have hrun : (s0SC E M X F).run (ks₀ ++ [Sum.inl a]) = σ'.mut (Sum.inl a) := St.run_concat _ _ _
    rw [hrun] at hsh
    have hgoodn : Good IsMainSC (σ'.mut (Sum.inl a)) := hgood'.mut (isMainSC_inl a)
    have hdeca : budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl a) <
        2 * (σ'.mut (Sum.inl a)).v (Sum.inl a) := by
      have := St.excess_mut hgood' (isMainSC_inl a); unfold SInc at hsinc; linarith
    set s := (σ a).1 with hs
    have hEss : E s s = 0 := by have := hE.skew s s; omega
    -- the mates of the pair at `s`
    have hvm := mates_v_eqSC (st := σ'.mut (Sum.inl a)) hEinj hsh hgoodn.frz
      (fun b => hgoodn.ker _ (isMainSC_inl b)) s
    have hbm := mates_budget_eqSC hgoodn hsh s
    have hsa : σ a = (s, (σ a).2) := Prod.ext rfl rfl
    -- general step, given which member `a` is
    have step : ∀ (j : Kp K),
        budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl j) <
          2 * (σ'.mut (Sum.inl a)).v (Sum.inl j) →
        (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = 0 → j ≠ a →
        ((a = σ.symm (s, false) ∧ j = σ.symm (s, true)) ∨
          (a = σ.symm (s, true) ∧ j = σ.symm (s, false))) →
        RowOrbit (Dof E) X d := by
      intro j hdecj hzja hja hcase
      have hzja' : σ'.B (Sum.inl j) (Sum.inl a) = 0 := by
        have : (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = -σ'.B (Sum.inl j) (Sum.inl a) := by
          simp
        linarith
      have hja' : (Sum.inl a : ISC K μ R) ≠ Sum.inl j := by simpa using Ne.symm hja
      have hdecj' : budget σ'.B σ'.v (Sum.inl j) < 2 * σ'.v (Sum.inl j) := by
        rw [St.budget_mut_of_zero hja' hzja', St.mut_v_of_ne (by simpa using hja)] at hdecj
        exact hdecj
      obtain ⟨ks'', hp'', hrun'', hlen''⟩ :=
        pull_last hgood0 hnn0 hinc0 ks₀ (Sum.inl j) hp₀ (isMainSC_inl j) hdecj'
      set τ := (s0SC E M X F).run ks'' with hτ
      have hτj : σ' = τ.mut (Sum.inl j) := by
        show σ' = ((s0SC E M X F).run ks'').mut (Sum.inl j)
        rw [← St.run_concat, hrun'']
      have hpτ : StrictPath IsMainSC ks'' (s0SC E M X F) := hp''.append_left
      have hgoodτ : Good IsMainSC τ := hgood0.run hpτ.nonDecPath.active
      have hτB : τ.B = gmutate (Sum.inl j) (gmutate (Sum.inl a) (σ'.mut (Sum.inl a)).B) := by
        have e1 : (σ'.mut (Sum.inl a)).mut (Sum.inl a) = σ' := St.mut_mut hgood' (isMainSC_inl a)
        have e2 : σ'.mut (Sum.inl j) = τ := by rw [hτj]; exact St.mut_mut hgoodτ (isMainSC_inl j)
        have : ((σ'.mut (Sum.inl a)).mut (Sum.inl a)).mut (Sum.inl j) = τ := by rw [e1, e2]
        rw [← this]; rfl
      have hshτ : ShapeSC E M τ.B (σ.trans (Equiv.swap (s, false) (s, true)))
          (fun c => rowRefl (Dof E) s (d c)) := by
        rw [hτB]
        rcases hcase with ⟨ha1, hj1⟩ | ⟨ha1, hj1⟩
        · have := shape_pairMoveSC hE.skew hM hsh s
          unfold pairMv at this
          rw [← ha1, ← hj1] at this; exact this
        · have hkj : (Sum.inl (σ.symm (s, false)) : ISC K μ R) ≠ Sum.inl (σ.symm (s, true)) := by
            simp
          have h1 : (σ'.mut (Sum.inl a)).B (Sum.inl (σ.symm (s, false))) (Sum.inl (σ.symm (s, true)))
              = 0 := by rw [hsh.kk]; simp [B0_diag hEss]
          have h2 : (σ'.mut (Sum.inl a)).B (Sum.inl (σ.symm (s, true))) (Sum.inl (σ.symm (s, false)))
              = 0 := by rw [hsh.kk]; simp [B0_diag hEss]
          have := shape_pairMoveSC hE.skew hM hsh s
          unfold pairMv at this
          rw [gmutate_comm hkj h1 h2, ← ha1, ← hj1] at this; exact this
      have hlt : ks''.length < n := by
        rw [← hlen]; simp; omega
      obtain ⟨l, hl⟩ := ih _ hlt ks'' _ _ rfl hpτ hshτ
      refine ⟨l ++ [s], fun c => ?_⟩
      rw [rowAct_concat, hl c, rowRefl_rowRefl (Dof_self E s)]
    -- now split on which member of the pair `a` is
    cases he : (σ a).2
    · have ha : a = σ.symm (s, false) := by rw [Equiv.eq_symm_apply, hsa, he]
      set j := σ.symm (s, true) with hj
      have hja : j ≠ a := by
        intro e; have := congrArg σ e; rw [hj, Equiv.apply_symm_apply, hsa, he] at this; simp at this
      have hdecj : budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl j) <
          2 * (σ'.mut (Sum.inl a)).v (Sum.inl j) := by
        rw [hj, hbm, ← hvm, ← ha]; exact hdeca
      have hzja : (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = 0 := by
        rw [hsh.kk, hj, Equiv.apply_symm_apply, hsa, he, B0_diag hEss]
      exact step j hdecj hzja hja (Or.inl ⟨ha, rfl⟩)
    · have ha : a = σ.symm (s, true) := by rw [Equiv.eq_symm_apply, hsa, he]
      set j := σ.symm (s, false) with hj
      have hja : j ≠ a := by
        intro e; have := congrArg σ e; rw [hj, Equiv.apply_symm_apply, hsa, he] at this; simp at this
      have hdecj : budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl j) <
          2 * (σ'.mut (Sum.inl a)).v (Sum.inl j) := by
        rw [hj, ← hbm, hvm, ← ha]; exact hdeca
      have hzja : (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = 0 := by
        rw [hsh.kk, hj, Equiv.apply_symm_apply, hsa, he, B0_diag hEss]
      exact step j hdecj hzja hja (Or.inr ⟨ha, rfl⟩)

/-- **Prop 5.1, forward direction, self-cancelling version.** -/
theorem rowOrbit_of_shapeSC {E : Matrix K K ℤ} (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    {M : μ → Kp K → ℤ} (hM : MateAnti M) (hsep : ∀ a b, (∀ j, M j a = M j b) → a = b)
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g) {X Y : R → K → ℤ}
    (ks : List (Kp K)) (σ : Equiv.Perm (Kp K))
    (h : ShapeSC E M (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) σ Y) : RowOrbit (Dof E) X Y := by
  have hks : ∀ x ∈ ks.map (Sum.inl : Kp K → ISC K μ R), IsMainSC x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact isMainSC_inl a
  obtain ⟨ks', hp, hrun⟩ := normalize_strict (good_MSC hE M X hF) v0SC_nonneg
    (by rintro _ ⟨a, rfl⟩; simp) (by rintro _ ⟨a, rfl⟩; exact sInc_MSC hE M X F a) _ hks
  have hsh' : ShapeSC E M ((s0SC E M X F).run ks').B σ Y := by
    rw [hrun, St.run_B]; exact h
  exact decompSC hE hEinj hM hsep hF X ks'.length ks' σ Y rfl hp hsh'

/-- **(⟹)**: an equivalence by main mutations fixing the frozen indices gives the row orbit. -/
theorem rowOrbit_of_mutEquivFixG_MSC {E : Matrix K K ℤ} (hE : EHyp E)
    (hEinj : ∀ z, E *ᵥ z = 0 → z = 0) {M : μ → Kp K → ℤ} (hM : MateAnti M)
    (hsep : ∀ a b, (∀ j, M j a = M j b) → a = b) {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ}
    (hF : ∀ f g, F g f = -F f g) {X Y : R → K → ℤ}
    (h : MutEquivFixG (MSC E M X F) (MSC E M Y F)) : RowOrbit (Dof E) X Y := by
  obtain ⟨ks, π, hks⟩ := h
  refine rowOrbit_of_shapeSC hE hEinj hM hsep hF ks π ⟨fun a b => ?_, fun f a => ?_⟩
  · rw [hks]; rfl
  · rw [hks]; rfl

/-! ### (⟸): full moves -/

omit [Fintype μ] [Fintype R] in
/-- **(⟸)**: a word of full moves realises `rowAct (l.flatMap pairOf)` exactly, frozen–frozen block
included. -/
theorem mutEquivFixG_MSC_of_pairs {m : ℕ} {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (hE : ∀ s t, E t s = -E s t) (hblk : ∀ i b b', E (i, b) (i, b') = 0)
    {M : μ → Kp (Fin m × Bool) → ℤ} (hM : MateAnti M)
    (hMabs : ∀ j i e, M j ((i, true), e) = M j ((i, false), e) ∨
      M j ((i, true), e) = -M j ((i, false), e))
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g) {X Y : R → Fin m × Bool → ℤ}
    (hanti : ∀ (l : List (Fin m)) c i, rowAct (Dof E) (l.flatMap pairOf) (X c) (i, true) =
      -rowAct (Dof E) (l.flatMap pairOf) (X c) (i, false))
    (l : List (Fin m)) (hl : ∀ c, rowAct (Dof E) (l.flatMap pairOf) (X c) = Y c) :
    MutEquivFixG (MSC E M X F) (MSC E M Y F) := by
  have key : ∀ l : List (Fin m), ∃ (ks : List (Kp (Fin m × Bool))) (σ : Equiv.Perm (Kp (Fin m × Bool))),
      ShapeSC E M (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) σ
        (fun c => rowAct (Dof E) (l.flatMap pairOf) (X c)) ∧
      ∀ f g, gmutateSeq (ks.map Sum.inl) (MSC E M X F) (Sum.inr f) (Sum.inr g) = F f g := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨[], 1, shape_MSC E M X F, fun _ _ => rfl⟩
    | append_singleton l i ih =>
      obtain ⟨ks, σ, hsh, hff⟩ := ih
      have hB : GIsSkew (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) :=
        (MSC_skew hE M X hF).gmutateSeq _
      refine ⟨ks ++ fullWord σ i, fullPerm σ i, ?_, ?_⟩
      · rw [List.map_append, gmutateSeq_append, ← fullMv_eq]
        have := shape_fullMove hE hM hsh i
        have e : (fun c => rowAct (Dof E) ((l ++ [i]).flatMap pairOf) (X c)) =
            (fun c => rowAct (Dof E) (pairOf i) (rowAct (Dof E) (l.flatMap pairOf) (X c))) := by
          funext c; rw [List.flatMap_append, rowAct_append]; simp
        rw [e]; exact this
      · intro f g
        rw [List.map_append, gmutateSeq_append, ← fullMv_eq,
          fullMove_ff hblk hM hMabs hB hsh (fun c i' => hanti l c i') i f g, hff]
  obtain ⟨ks, σ, hsh, hff⟩ := key l
  have hY : (fun c => rowAct (Dof E) (l.flatMap pairOf) (X c)) = Y := funext hl
  rw [hY] at hsh
  have hB : GIsSkew (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) := (MSC_skew hE M X hF).gmutateSeq _
  refine ⟨ks, σ, ?_⟩
  ext x y
  rcases x with a | f <;> rcases y with b | g
  · exact hsh.kk a b
  · rw [hB, hsh.fr]; rfl
  · exact hsh.fr f b
  · exact hff f g

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC.lean`, 2026-11-30): the main theorems of this file depend on
[propext, Classical.choice, Quot.sound].
-/
