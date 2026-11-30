import QuiverMutation.Tang.Core

/-!
# Orientation separation (mirror variant, milestone M2)

`docs/size-reduction/MIRROR.md`, §"Soundness", (⟹), case **Swap**. The sign-generalised Shape: the
Shape with sign `ε = −1` of `B` is `Shape E (−B)` (main component `−B0 ∘ σ`, markers `−mkRow ∘ σ`, data
rows `−4 d ∘ fst ∘ σ`, no main–gadget edges). Since `μ_k(−B) = −μ_k(B)` (`gmutate_neg`), pair moves
preserve it, and Prop 5.1's backward extraction runs unchanged:

* `gmutate_neg`, `gmutateSeq_neg`, `good_neg`, `budget_neg_of_ker`;
* `not_shapeNeg_M6`: the source `M6 E X` has no reversed Shape (`mkRow = −mkRow ∘ σ` forces `σ` to swap
  the mates of every pair, then `B0 ∘ σ = B0` gives `B0 = −B0`, so `E = 0`, contradicting `EHyp`);
* `decompNeg`: no strictly increasing word from the source ends in a reversed Shape;
* **`not_shapeNeg_reach`** (orientation separation): no main-component word carries `M6 E X` to a
  matrix with a reversed Shape.
-/

namespace Tang

open QuiverMutation Matrix

section Neg

variable {ι : Type*} [DecidableEq ι]

lemma gmutate_neg (k : ι) (B : Matrix ι ι ℤ) : gmutate k (-B) = -gmutate k B := by
  ext i j
  simp only [gmutate_apply, Matrix.neg_apply]
  split_ifs
  · rfl
  · rw [corr_neg_neg]; ring

lemma gmutateSeq_neg (ks : List ι) (B : Matrix ι ι ℤ) : gmutateSeq ks (-B) = -gmutateSeq ks B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => simp only [gmutateSeq_cons, gmutate_neg, ih]

variable [Fintype ι]

omit [DecidableEq ι] in
lemma good_neg {act : ι → Prop} {st : St ι} (h : Good act st) :
    Good act (⟨-st.B, st.v⟩ : St ι) where
  skew i j := by simp [h.skew i j]
  even i j hi hj := (h.even i j hi hj).neg
  frz := h.frz
  ker i hi := by
    show ((-st.B) *ᵥ st.v) i = 0
    rw [Matrix.neg_mulVec, Pi.neg_apply, h.ker i hi, neg_zero]

omit [DecidableEq ι] in
lemma budget_neg_of_ker {B : Matrix ι ι ℤ} {v : ι → ℤ} {k : ι} (hk : (B *ᵥ v) k = 0) :
    budget (-B) v k = budget B v k := by
  rw [budget_eq_neg hk]; rfl

end Neg

variable {K R : Type*}

lemma sgn_ne_zero' (b : Bool) : sgn b ≠ 0 := by cases b <;> simp [sgn]

/-- The source has no reversed Shape. -/
theorem not_shapeNeg_M6 [Fintype K] [DecidableEq K] [DecidableEq R] {E : Matrix K K ℤ}
    (hE : EHyp E) (X : R → K → ℤ) (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ) :
    ¬ Shape E (-(M6 E X)) σ d := by
  intro h
  have hσ : ∀ a, σ a = (a.1, !a.2) := by
    intro a
    have hm := h.mark a.1 a
    simp only [Matrix.neg_apply, M6_mk_kp] at hm
    unfold mkRow at hm
    rw [if_pos rfl] at hm
    by_cases h1 : (σ a).1 = a.1
    · rw [if_pos h1] at hm
      have h2 : sgn (σ a).2 = sgn (!a.2) := by rw [sgn_not]; linarith
      have h3 : (σ a).2 = !a.2 := by
        cases hb : (σ a).2 <;> cases hc : a.2 <;> simp_all [sgn]
      exact Prod.ext h1 h3
    · rw [if_neg h1] at hm
      exact absurd (by linarith : sgn a.2 = 0) (sgn_ne_zero' a.2)
  have hE0 : ∀ s t, E s t = 0 := by
    intro s t
    have hk := h.kk (s, false) (t, false)
    simp only [Matrix.neg_apply, M6_kp_kp, hσ, B0, Bool.not_false, sgn] at hk
    simp at hk
    linarith
  have hne : Nonempty K := Fintype.card_pos_iff.1 (by have := hE.card; omega)
  obtain ⟨s⟩ := hne
  have := hE.budget s
  simp [hE0] at this

variable [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]

/-- **Backward extraction with the reversed Shape**: no strictly increasing word from the source ends
in a reversed Shape (the proof of `decomp` with `B` replaced by `−B` in the Shape). -/
theorem decompNeg {E : Matrix K K ℤ} (hE : EHyp E) (X : R → K → ℤ) :
    ∀ (n : ℕ) (ks : List (I6 K R)) (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ),
      ks.length = n → StrictPath IsKp ks (s0 E X) →
      Shape E (-((s0 E X).run ks).B) σ d → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ks σ d hlen hpath hsh
  have hgood0 : Good IsKp (s0 E X) := good_M6 hE X
  have hnn0 : ∀ i, 0 ≤ (s0 E X).v i := v0_nonneg
  have hinc0 : ∀ k, IsKp k → Inc (s0 E X) k := by
    rintro _ ⟨a, rfl⟩; exact le_of_lt (sInc_M6 hE X a)
  rcases List.eq_nil_or_concat ks with rfl | ⟨ks₀, k, rfl⟩
  · exact not_shapeNeg_M6 hE X σ d hsh
  · rw [List.concat_eq_append] at hpath hsh hlen
    have hpath' := hpath
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hpath'
    obtain ⟨hp₀, ⟨a, rfl⟩, hsinc⟩ := hpath'
    set σ' := (s0 E X).run ks₀ with hσ'
    have hgood' : Good IsKp σ' := hgood0.run hp₀.nonDecPath.active
    have hrun : (s0 E X).run (ks₀ ++ [kp a]) = σ'.mut (kp a) := St.run_concat _ _ _
    rw [hrun] at hsh
    have hgoodn : Good IsKp (σ'.mut (kp a)) := hgood'.mut (isKp_kp a)
    -- the step at `kp a` was a strict increase, so undoing it is a strict decrease
    have hdeca : budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp a) <
        2 * (σ'.mut (kp a)).v (kp a) := by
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
    -- the negated endpoint state
    have hgoodN : Good IsKp (⟨-(σ'.mut (kp a)).B, (σ'.mut (kp a)).v⟩ : St (I6 K R)) :=
      good_neg hgoodn
    have hchN : (((⟨-(σ'.mut (kp a)).B, (σ'.mut (kp a)).v⟩ : St (I6 K R))).B *ᵥ
        (⟨-(σ'.mut (kp a)).B, (σ'.mut (kp a)).v⟩ : St (I6 K R)).v) (mk s) = 0 := by
      show ((-(σ'.mut (kp a)).B) *ᵥ (σ'.mut (kp a)).v) (mk s) = 0
      rw [Matrix.neg_mulVec, Pi.neg_apply, hch s, neg_zero]
    -- the mates of the pair at `s`
    have hvm : (σ'.mut (kp a)).v (kp (σ.symm (s, false))) =
        (σ'.mut (kp a)).v (kp (σ.symm (s, true))) :=
      mates_v_eq (st := ⟨-(σ'.mut (kp a)).B, (σ'.mut (kp a)).v⟩) hsh hgoodn.frz s hchN
    have hbmN : budget (-(σ'.mut (kp a)).B) (σ'.mut (kp a)).v (kp (σ.symm (s, true))) =
        budget (-(σ'.mut (kp a)).B) (σ'.mut (kp a)).v (kp (σ.symm (s, false))) :=
      mates_budget_eq hgoodN hsh s
    have hbm : budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp (σ.symm (s, true))) =
        budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp (σ.symm (s, false))) := by
      rw [← budget_neg_of_ker (hgoodn.ker _ (isKp_kp _)),
        ← budget_neg_of_ker (hgoodn.ker _ (isKp_kp (σ.symm (s, false))))]
      exact hbmN
    have hsa : σ a = (s, (σ a).2) := Prod.ext rfl rfl
    -- general step, given which member `a` is
    have step : ∀ (j : Kp K),
        budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp j) < 2 * (σ'.mut (kp a)).v (kp j) →
        (σ'.mut (kp a)).B (kp j) (kp a) = 0 → j ≠ a →
        ((a = σ.symm (s, false) ∧ j = σ.symm (s, true)) ∨
          (a = σ.symm (s, true) ∧ j = σ.symm (s, false))) → False := by
      intro j hdecj hzja hja hcase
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
      have hshτ : Shape E (-τ.B) (σ.trans (Equiv.swap (s, false) (s, true)))
          (fun c => rowRefl (Dof E) s (d c)) := by
        rw [hτB, ← gmutate_neg, ← gmutate_neg]
        rcases hcase with ⟨ha1, hj1⟩ | ⟨ha1, hj1⟩
        · have := shape_pairMove hE.skew hsh s
          rw [← ha1, ← hj1] at this; exact this
        · have := shape_pairMove' hE.skew hsh s
          rw [← ha1, ← hj1] at this; exact this
      have hlt : ks''.length < n := by
        rw [← hlen]; simp; omega
      exact ih _ hlt ks'' _ _ rfl hpτ hshτ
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
        have := hsh.kk j a
        rw [hj, Equiv.apply_symm_apply, hsa, he, B0_diag hEss, Matrix.neg_apply] at this
        exact neg_eq_zero.1 this
      exact step j hdecj hzja hja (Or.inl ⟨ha, rfl⟩)
    · -- `a` is the second member
      have ha : a = σ.symm (s, true) := by rw [Equiv.eq_symm_apply, hsa, he]
      set j := σ.symm (s, false) with hj
      have hja : j ≠ a := by
        intro e; have := congrArg σ e; rw [hj, Equiv.apply_symm_apply, hsa, he] at this; simp at this
      have hdecj : budget (σ'.mut (kp a)).B (σ'.mut (kp a)).v (kp j) <
          2 * (σ'.mut (kp a)).v (kp j) := by
        rw [hj, ← hbm, hvm, ← ha]; exact hdeca
      have hzja : (σ'.mut (kp a)).B (kp j) (kp a) = 0 := by
        have := hsh.kk j a
        rw [hj, Equiv.apply_symm_apply, hsa, he, B0_diag hEss, Matrix.neg_apply] at this
        exact neg_eq_zero.1 this
      exact step j hdecj hzja hja (Or.inr ⟨ha, rfl⟩)

/-- **Orientation separation.** No main-component word carries `M6 E X` to a matrix whose negation has
a Shape: the original copy can never reach the reversed shape. -/
theorem not_shapeNeg_reach {E : Matrix K K ℤ} (hE : EHyp E) (X : R → K → ℤ) (ks : List (Kp K))
    (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ) :
    ¬ Shape E (-(gmutateSeq (ks.map (kp (R := R))) (M6 E X))) σ d := by
  intro hsh
  have hks : ∀ x ∈ ks.map (kp (R := R)), IsKp x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact isKp_kp a
  obtain ⟨ks', hp, hrun⟩ := normalize_strict (good_M6 hE X) v0_nonneg
    (by rintro _ ⟨a, rfl⟩; simp) (by rintro _ ⟨a, rfl⟩; exact sInc_M6 hE X a) _ hks
  have hsh' : Shape E (-((s0 E X).run ks').B) σ d := by
    rw [hrun, St.run_B]; exact hsh
  exact decompNeg hE X ks'.length ks' σ d rfl hp hsh'

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsM3.lean`, 2026-11-30): `not_shapeNeg_reach` depends on
[propext, Classical.choice, Quot.sound].
-/
