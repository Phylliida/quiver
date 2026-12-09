import QuiverMutation.Tang.SCCore

/-!
# Prop 5.1 without markers (self-cancelling stage 2, milestone SC2-2)

`docs/size-reduction/SELF-CANCEL.md`, claim 6 and the stage-2 Lean plan.

* `decompGen`: Tang's backward extraction for `MSC` with equal mates from `E` injective, **without a base
  case**: a strictly increasing word ending in Shape `σ, d` yields a Shape `σ₀, d₀` of the source with `d` in the
  row orbit of `d₀`; `reach_of_shapeGen`, `reach_of_mutEquivFixG_MSC`.
* `aut_B0`: for `K = Fin m × Bool` (`m ≥ 3`), if off-block entries are nonzero, within-block entries vanish,
  flipping one sign of a block pair changes the magnitude and flipping both keeps it, and the smallest magnitude
  of a block pair identifies the pair, then every automorphism of `B0 E` maps each main vertex into its own pair,
  or each into the pair of the opposite sign in the same block (the **global exchange**).
* `base_pm`: hence the data of a Shape of the source (no markers) are `X` or `−X` (for block-antisymmetric `X`),
  and `rowOrbit_pm_of_mutEquivFixG`: `MutEquivFixG (MSC X) (MSC Y) → RowOrbit X Y ∨ RowOrbit (−X) Y`.
-/

namespace Tang

open QuiverMutation Matrix

variable {K μ R : Type*} [Fintype K] [DecidableEq K] [Fintype μ] [DecidableEq μ] [Fintype R]
  [DecidableEq R]

/-- **Backward extraction without a base case.** -/
theorem decompGen {E : Matrix K K ℤ} (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    {M : μ → Kp K → ℤ} (hM : MateAnti M) {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ}
    (hF : ∀ f g, F g f = -F f g) (X : R → K → ℤ) :
    ∀ (n : ℕ) (ks : List (ISC K μ R)) (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ),
      ks.length = n → StrictPath IsMainSC ks (s0SC E M X F) →
      ShapeSC E M ((s0SC E M X F).run ks).B σ d →
      ∃ (σ₀ : Equiv.Perm (Kp K)) (d₀ : R → K → ℤ), ShapeSC E M (MSC E M X F) σ₀ d₀ ∧
        RowOrbit (Dof E) d₀ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ks σ d hlen hpath hsh
  have hgood0 : Good IsMainSC (s0SC E M X F) := good_MSC hE M X hF
  have hnn0 : ∀ i, 0 ≤ (s0SC E M X F).v i := v0SC_nonneg
  have hinc0 : ∀ k, IsMainSC k → Inc (s0SC E M X F) k := by
    rintro _ ⟨a, rfl⟩; exact le_of_lt (sInc_MSC hE M X F a)
  rcases List.eq_nil_or_concat ks with rfl | ⟨ks₀, k, rfl⟩
  · exact ⟨σ, d, hsh, [], fun c => rfl⟩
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
    have hvm := mates_v_eqSC (st := σ'.mut (Sum.inl a)) hEinj hsh hgoodn.frz
      (fun b => hgoodn.ker _ (isMainSC_inl b)) s
    have hbm := mates_budget_eqSC hgoodn hsh s
    have hsa : σ a = (s, (σ a).2) := Prod.ext rfl rfl
    have step : ∀ (j : Kp K),
        budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl j) <
          2 * (σ'.mut (Sum.inl a)).v (Sum.inl j) →
        (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = 0 → j ≠ a →
        ((a = σ.symm (s, false) ∧ j = σ.symm (s, true)) ∨
          (a = σ.symm (s, true) ∧ j = σ.symm (s, false))) →
        ∃ (σ₀ : Equiv.Perm (Kp K)) (d₀ : R → K → ℤ), ShapeSC E M (MSC E M X F) σ₀ d₀ ∧
          RowOrbit (Dof E) d₀ d := by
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
      obtain ⟨σ₀, d₀, hsh₀, l, hl⟩ := ih _ hlt ks'' _ _ rfl hpτ hshτ
      refine ⟨σ₀, d₀, hsh₀, l ++ [s], fun c => ?_⟩
      rw [rowAct_concat, hl c, rowRefl_rowRefl (Dof_self E s)]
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

/-- From a Shape at the end of a main word to a Shape of the source. -/
theorem reach_of_shapeGen {E : Matrix K K ℤ} (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    {M : μ → Kp K → ℤ} (hM : MateAnti M) {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ}
    (hF : ∀ f g, F g f = -F f g) {X Y : R → K → ℤ} (ks : List (Kp K)) (σ : Equiv.Perm (Kp K))
    (h : ShapeSC E M (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) σ Y) :
    ∃ (σ₀ : Equiv.Perm (Kp K)) (d₀ : R → K → ℤ), ShapeSC E M (MSC E M X F) σ₀ d₀ ∧
      RowOrbit (Dof E) d₀ Y := by
  have hks : ∀ x ∈ ks.map (Sum.inl : Kp K → ISC K μ R), IsMainSC x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact isMainSC_inl a
  obtain ⟨ks', hp, hrun⟩ := normalize_strict (good_MSC hE M X hF) v0SC_nonneg
    (by rintro _ ⟨a, rfl⟩; simp) (by rintro _ ⟨a, rfl⟩; exact sInc_MSC hE M X F a) _ hks
  have hsh' : ShapeSC E M ((s0SC E M X F).run ks').B σ Y := by
    rw [hrun, St.run_B]; exact h
  exact decompGen hE hEinj hM hF X ks'.length ks' σ Y rfl hp hsh'

theorem reach_of_mutEquivFixG_MSC {E : Matrix K K ℤ} (hE : EHyp E)
    (hEinj : ∀ z, E *ᵥ z = 0 → z = 0) {M : μ → Kp K → ℤ} (hM : MateAnti M)
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g) {X Y : R → K → ℤ}
    (h : MutEquivFixG (MSC E M X F) (MSC E M Y F)) :
    ∃ (σ₀ : Equiv.Perm (Kp K)) (d₀ : R → K → ℤ), ShapeSC E M (MSC E M X F) σ₀ d₀ ∧
      RowOrbit (Dof E) d₀ Y := by
  obtain ⟨ks, π, hks⟩ := h
  refine reach_of_shapeGen hE hEinj hM hF ks π ⟨fun a b => ?_, fun f a => ?_⟩
  · rw [hks]; rfl
  · rw [hks]; rfl

/-! ### Automorphisms of the main component -/

section Aut

variable {m : ℕ}

lemma exists_two_ne (hm3 : 3 ≤ m) (i : Fin m) : ∃ j k : Fin m, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
  by_cases h0 : i.val = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by intro e; rw [Fin.ext_iff] at e; simp at e; omega,
      by intro e; rw [Fin.ext_iff] at e; simp at e; omega, by simp⟩
  · by_cases h1 : i.val = 1
    · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by intro e; rw [Fin.ext_iff] at e; simp at e; omega,
        by intro e; rw [Fin.ext_iff] at e; simp at e; omega, by simp⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro e; rw [Fin.ext_iff] at e; simp at e; omega,
        by intro e; rw [Fin.ext_iff] at e; simp at e; omega, by simp⟩

/-- Two distinct Booleans: every Boolean is one of them. -/
lemma bool_cover {x y : Bool} (h : x ≠ y) (c : Bool) : x = c ∨ y = c := by
  cases x <;> cases y <;> cases c <;> simp_all

/-- The two magnitudes only need to differ on the pairs incident with a common block. -/
theorem aut_B0_of_hub (hm3 : 3 ≤ m) (hub : Fin m) {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (hne : ∀ s t : Fin m × Bool, s.1 ≠ t.1 → E s t ≠ 0) (hblk : ∀ i b b', E (i, b) (i, b') = 0)
    (hfl : ∀ i j, i ≠ j → (i = hub ∨ j = hub) → ∀ b', |E (i, true) (j, b')| ≠ |E (i, false) (j, b')|)
    (hfr : ∀ i j, i ≠ j → (i = hub ∨ j = hub) → ∀ b, |E (i, b) (j, true)| ≠ |E (i, b) (j, false)|)
    (sm : Fin m → Fin m → ℤ) (hsml : ∀ i j, i ≠ j → ∀ b b', sm i j ≤ |E (i, b) (j, b')|)
    (hsma : ∀ i j, i ≠ j → ∃ b b', |E (i, b) (j, b')| = sm i j)
    (hsmi : ∀ i j k l, sm i j = sm k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    {σ : Equiv.Perm (Kp (Fin m × Bool))} (hσ : ∀ a b, B0 E (σ a) (σ b) = B0 E a b) :
    (∀ a, (σ a).1 = a.1) ∨ (∀ a, (σ a).1 = (a.1.1, !a.1.2)) := by
  have exne : ∀ i : Fin m, ∃ j, j ≠ i ∧ (i = hub ∨ j = hub) := by
    intro i
    by_cases hi : i = hub
    · obtain ⟨j, _, hj, _, _⟩ := exists_two_ne hm3 i
      exact ⟨j, hj, Or.inl hi⟩
    · exact ⟨hub, Ne.symm hi, Or.inr rfl⟩
  have hzero : ∀ s t : Fin m × Bool, E s t = 0 → s.1 = t.1 := by
    intro s t h; by_contra hc; exact hne s t hc h
  -- step A: rows of images of mates are opposite
  have hrow : ∀ s q, B0 E (σ (s, true)) q = -B0 E (σ (s, false)) q := by
    intro s q
    have h1 := hσ (s, true) (σ.symm q)
    have h2 := hσ (s, false) (σ.symm q)
    rw [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2, B0_true_left]
  have habsrow : ∀ s (u : Fin m × Bool), |E (σ (s, true)).1 u| = |E (σ (s, false)).1 u| := by
    intro s u
    have h := hrow s (u, false)
    have e1 := abs_B0 E (σ (s, true)) (u, false)
    have e2 := abs_B0 E (σ (s, false)) (u, false)
    rw [h, abs_neg] at e1
    simp only at e1 e2
    rw [← e1, e2]
  -- step B: mates go to mates
  have hmate : ∀ s, (σ (s, true)).1 = (σ (s, false)).1 := by
    intro s
    by_contra hc
    set t₁ := (σ (s, true)).1 with ht₁
    set t₀ := (σ (s, false)).1 with ht₀
    have h0 : E t₁ t₀ = 0 := by
      have := habsrow s t₀
      rw [← ht₁, ← ht₀] at this
      have hz : E t₀ t₀ = 0 := by
        obtain ⟨i, b⟩ := t₀; exact hblk i b b
      rw [hz, abs_zero] at this
      exact abs_eq_zero.1 this
    have hblk1 := hzero _ _ h0
    obtain ⟨j, hj, hjHub⟩ := exne t₀.1
    have h1 := habsrow s (j, false)
    rw [← ht₁, ← ht₀] at h1
    obtain ⟨i₁, c₁⟩ := t₁
    obtain ⟨i₀, c₀⟩ := t₀
    simp only at hblk1 hj hjHub hc h1
    subst hblk1
    have hc' : c₁ ≠ c₀ := fun e => hc (by rw [e])
    cases c₁ <;> cases c₀
    · exact hc' rfl
    · exact hfl i₁ j (Ne.symm hj) hjHub false h1.symm
    · exact hfl i₁ j (Ne.symm hj) hjHub false h1
    · exact hc' rfl
  -- step C: the induced permutation of `K`
  set τ : Fin m × Bool → Fin m × Bool := fun s => (σ (s, false)).1 with hτdef
  have hτe : ∀ s e, (σ (s, e)).1 = τ s := by
    intro s e; cases e
    · rfl
    · exact hmate s
  have hτE : ∀ s t, |E (τ s) (τ t)| = |E s t| := by
    intro s t
    have h := hσ (s, false) (t, false)
    have e1 := abs_B0 E (σ (s, false)) (σ (t, false))
    rw [h] at e1
    simp only [B0, sgn_false, mul_one, one_mul] at e1
    exact e1.symm
  have hcov : ∀ s c, ∃ e, σ (s, e) = (τ s, c) := by
    intro s c
    have hne2 : (σ (s, false)).2 ≠ (σ (s, true)).2 := by
      intro h2
      have : σ (s, false) = σ (s, true) := Prod.ext (by rw [hτe, hτe]) h2
      simpa using σ.injective this
    rcases bool_cover hne2 c with h | h
    · exact ⟨false, Prod.ext (hτe s false) h⟩
    · exact ⟨true, Prod.ext (hτe s true) h⟩
  have hτinj : Function.Injective τ := by
    intro s s' h
    obtain ⟨e, he⟩ := hcov s' (σ (s, false)).2
    have : σ (s, false) = σ (s', e) := by rw [he]; exact Prod.ext h rfl
    exact (Prod.ext_iff.1 (σ.injective this)).1
  -- step D: blocks go to blocks
  set β : Fin m → Fin m := fun i => (τ (i, false)).1 with hβdef
  have hβb : ∀ i b, (τ (i, b)).1 = β i := by
    intro i b; cases b
    · rfl
    · have h := hτE (i, false) (i, true)
      rw [hblk, abs_zero] at h
      exact (hzero _ _ (abs_eq_zero.1 h)).symm
  have hβinj : Function.Injective β := by
    intro i i' h
    have h1 : E (τ (i, false)) (τ (i', false)) = 0 := by
      have e : τ (i', false) = (β i, (τ (i', false)).2) := Prod.ext (by rw [hβb]; exact h.symm) rfl
      rw [e]
      have e2 : τ (i, false) = (β i, (τ (i, false)).2) := Prod.ext (hβb i false) rfl
      rw [e2]; exact hblk _ _ _
    have h2 := hτE (i, false) (i', false)
    rw [h1, abs_zero] at h2
    exact hzero _ _ (abs_eq_zero.1 h2.symm)
  have hτcov : ∀ i c, ∃ b, τ (i, b) = (β i, c) := by
    intro i c
    have hne2 : (τ (i, false)).2 ≠ (τ (i, true)).2 := by
      intro h2
      have : τ (i, false) = τ (i, true) := Prod.ext (by rw [hβb, hβb]) h2
      simpa using hτinj this
    rcases bool_cover hne2 c with h | h
    · exact ⟨false, Prod.ext (hβb i false) h⟩
    · exact ⟨true, Prod.ext (hβb i true) h⟩
  have hτform : ∀ i b, τ (i, b) = (β i, (τ (i, b)).2) := fun i b => Prod.ext (hβb i b) rfl
  -- step E: block pairs are fixed
  have hpair : ∀ i j, i ≠ j → sm (β i) (β j) = sm i j := by
    intro i j hij
    have hβij : β i ≠ β j := fun e => hij (hβinj e)
    apply le_antisymm
    · obtain ⟨b, b', hb⟩ := hsma i j hij
      have := hsml (β i) (β j) hβij (τ (i, b)).2 (τ (j, b')).2
      rw [← hτform, ← hτform, hτE, hb] at this
      exact this
    · obtain ⟨c, c', hc⟩ := hsma (β i) (β j) hβij
      obtain ⟨b, hb⟩ := hτcov i c
      obtain ⟨b', hb'⟩ := hτcov j c'
      have := hsml i j hij b b'
      rw [← hτE, hb, hb', hc] at this
      exact this
  -- step F: blocks are fixed
  have hβid : ∀ i, β i = i := by
    intro i
    obtain ⟨j, k, hj, hk, hjk⟩ := exists_two_ne hm3 i
    rcases hsmi _ _ _ _ (hpair i j (Ne.symm hj)) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · rcases hsmi _ _ _ _ (hpair i k (Ne.symm hk)) with ⟨h3, _⟩ | ⟨h3, _⟩
      · exact h3
      · exact absurd (h1.symm.trans h3) hjk
  -- step G: the flips are constant
  set ε : Fin m → Bool := fun i => (τ (i, false)).2 with hεdef
  have hτf : ∀ i, τ (i, false) = (i, ε i) := fun i => Prod.ext (by rw [hβb, hβid]) rfl
  have hτt : ∀ i, τ (i, true) = (i, !ε i) := by
    intro i
    have hne2 : (τ (i, false)).2 ≠ (τ (i, true)).2 := by
      intro h2
      have : τ (i, false) = τ (i, true) := Prod.ext (by rw [hβb, hβb]) h2
      simpa using hτinj this
    refine Prod.ext (by rw [hβb, hβid]) ?_
    exact (by decide : ∀ x y : Bool, x ≠ y → y = !x) _ _ hne2
  have hεhub : ∀ i, ε i = ε hub := by
    intro i
    by_cases hi : i = hub
    · rw [hi]
    · have h := hτE (i, false) (hub, false)
      rw [hτf, hτf] at h
      by_contra hc
      cases hleft : ε i <;> cases hright : ε hub
      · exact hc (by rw [hleft, hright])
      · rw [hleft, hright] at h
        exact hfr i hub hi (Or.inr rfl) false h
      · rw [hleft, hright] at h
        exact hfl i hub hi (Or.inr rfl) false h
      · exact hc (by rw [hleft, hright])
  have hτall : ∀ i b, τ (i, b) = (i, if ε hub then !b else b) := by
    intro i b
    cases b
    · rw [hτf, hεhub i]; cases ε hub <;> rfl
    · rw [hτt, hεhub i]; cases ε hub <;> rfl
  cases hε : ε hub
  · left
    intro a
    rw [hτe a.1 a.2, hτall, hε]
    rfl
  · right
    intro a
    rw [hτe a.1 a.2, hτall, hε]
    rfl

/-- **Automorphisms of `B0`**: the identity on pairs, or the global exchange. -/
theorem aut_B0 (hm3 : 3 ≤ m) {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (hne : ∀ s t : Fin m × Bool, s.1 ≠ t.1 → E s t ≠ 0) (hblk : ∀ i b b', E (i, b) (i, b') = 0)
    (hfl : ∀ i j, i ≠ j → ∀ b', |E (i, true) (j, b')| ≠ |E (i, false) (j, b')|)
    (hfr : ∀ i j, i ≠ j → ∀ b, |E (i, b) (j, true)| ≠ |E (i, b) (j, false)|)
    (sm : Fin m → Fin m → ℤ) (hsml : ∀ i j, i ≠ j → ∀ b b', sm i j ≤ |E (i, b) (j, b')|)
    (hsma : ∀ i j, i ≠ j → ∃ b b', |E (i, b) (j, b')| = sm i j)
    (hsmi : ∀ i j k l, sm i j = sm k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    {σ : Equiv.Perm (Kp (Fin m × Bool))} (hσ : ∀ a b, B0 E (σ a) (σ b) = B0 E a b) :
    (∀ a, (σ a).1 = a.1) ∨ (∀ a, (σ a).1 = (a.1.1, !a.1.2)) :=
  aut_B0_of_hub hm3 ⟨0, by omega⟩ hne hblk
    (fun i j hij _ => hfl i j hij) (fun i j hij _ => hfr i j hij) sm hsml hsma hsmi hσ

end Aut

/-! ### The base case and the (⟹) direction without markers -/

section Pm

variable {m : ℕ}

/-- No markers. -/
def noMark (m : ℕ) : Empty → Kp (Fin m × Bool) → ℤ := fun e => e.elim

lemma noMark_mateAnti : MateAnti (noMark m) := fun e => e.elim

omit [Fintype R] [DecidableEq R] in
/-- **Base case without markers**: a Shape of the source has data `X` or `−X`. -/
theorem base_pm_of_aut {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (haut : ∀ σ : Equiv.Perm (Kp (Fin m × Bool)), (∀ a b, B0 E (σ a) (σ b) = B0 E a b) →
      (∀ a, (σ a).1 = a.1) ∨ (∀ a, (σ a).1 = (a.1.1, !a.1.2)))
    {F : Matrix (Empty ⊕ R) (Empty ⊕ R) ℤ} {X d : R → Fin m × Bool → ℤ}
    (hX : ∀ c i, X c (i, true) = -X c (i, false)) {σ : Equiv.Perm (Kp (Fin m × Bool))}
    (h : ShapeSC E (noMark m) (MSC E (noMark m) X F) σ d) : d = X ∨ d = fun c => -X c := by
  have hσ : ∀ a b, B0 E (σ a) (σ b) = B0 E a b := fun a b => (h.kk a b).symm
  have hdat : ∀ c a, X c a.1 = d c (σ a).1 := by
    intro c a
    have := h.fr (Sum.inr c) a
    simp only [MSC_fm, frSC_inr] at this
    linarith
  rcases haut σ hσ with h1 | h1
  · left
    funext c t
    have := hdat c (t, false)
    rw [h1] at this
    exact this.symm
  · right
    funext c t
    obtain ⟨i, b⟩ := t
    have := hdat c ((i, !b), false)
    rw [h1] at this
    simp only [Bool.not_not] at this
    show d c (i, b) = -X c (i, b)
    rw [← this]
    cases b
    · exact hX c i
    · simp only [Bool.not_true]; rw [hX, neg_neg]

omit [Fintype R] [DecidableEq R] in
/-- **Base case without markers**: a Shape of the source has data `X` or `−X`. -/
theorem base_pm (hm3 : 3 ≤ m) {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (hne : ∀ s t : Fin m × Bool, s.1 ≠ t.1 → E s t ≠ 0) (hblk : ∀ i b b', E (i, b) (i, b') = 0)
    (hfl : ∀ i j, i ≠ j → ∀ b', |E (i, true) (j, b')| ≠ |E (i, false) (j, b')|)
    (hfr : ∀ i j, i ≠ j → ∀ b, |E (i, b) (j, true)| ≠ |E (i, b) (j, false)|)
    (sm : Fin m → Fin m → ℤ) (hsml : ∀ i j, i ≠ j → ∀ b b', sm i j ≤ |E (i, b) (j, b')|)
    (hsma : ∀ i j, i ≠ j → ∃ b b', |E (i, b) (j, b')| = sm i j)
    (hsmi : ∀ i j k l, sm i j = sm k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    {F : Matrix (Empty ⊕ R) (Empty ⊕ R) ℤ} {X d : R → Fin m × Bool → ℤ}
    (hX : ∀ c i, X c (i, true) = -X c (i, false)) {σ : Equiv.Perm (Kp (Fin m × Bool))}
    (h : ShapeSC E (noMark m) (MSC E (noMark m) X F) σ d) : d = X ∨ d = fun c => -X c :=
  base_pm_of_aut (fun _ => aut_B0 hm3 hne hblk hfl hfr sm hsml hsma hsmi) hX h

/-- **(⟹) without markers**: the row orbit of `X` or of `−X`. -/
theorem rowOrbit_pm_of_mutEquivFixG_of_aut {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (haut : ∀ σ : Equiv.Perm (Kp (Fin m × Bool)), (∀ a b, B0 E (σ a) (σ b) = B0 E a b) →
      (∀ a, (σ a).1 = a.1) ∨ (∀ a, (σ a).1 = (a.1.1, !a.1.2)))
    (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    {F : Matrix (Empty ⊕ R) (Empty ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g)
    {X Y : R → Fin m × Bool → ℤ} (hX : ∀ c i, X c (i, true) = -X c (i, false))
    (h : MutEquivFixG (MSC E (noMark m) X F) (MSC E (noMark m) Y F)) :
    RowOrbit (Dof E) X Y ∨ RowOrbit (Dof E) (fun c => -X c) Y := by
  obtain ⟨σ₀, d₀, hsh₀, hro⟩ := reach_of_mutEquivFixG_MSC hE hEinj noMark_mateAnti hF h
  rcases base_pm_of_aut haut hX hsh₀ with rfl | rfl
  · exact Or.inl hro
  · exact Or.inr hro

/-- **(⟹) without markers**: the row orbit of `X` or of `−X`. -/
theorem rowOrbit_pm_of_mutEquivFixG (hm3 : 3 ≤ m) {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    (hne : ∀ s t : Fin m × Bool, s.1 ≠ t.1 → E s t ≠ 0) (hblk : ∀ i b b', E (i, b) (i, b') = 0)
    (hfl : ∀ i j, i ≠ j → ∀ b', |E (i, true) (j, b')| ≠ |E (i, false) (j, b')|)
    (hfr : ∀ i j, i ≠ j → ∀ b, |E (i, b) (j, true)| ≠ |E (i, b) (j, false)|)
    (sm : Fin m → Fin m → ℤ) (hsml : ∀ i j, i ≠ j → ∀ b b', sm i j ≤ |E (i, b) (j, b')|)
    (hsma : ∀ i j, i ≠ j → ∃ b b', |E (i, b) (j, b')| = sm i j)
    (hsmi : ∀ i j k l, sm i j = sm k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    {F : Matrix (Empty ⊕ R) (Empty ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g)
    {X Y : R → Fin m × Bool → ℤ} (hX : ∀ c i, X c (i, true) = -X c (i, false))
    (h : MutEquivFixG (MSC E (noMark m) X F) (MSC E (noMark m) Y F)) :
    RowOrbit (Dof E) X Y ∨ RowOrbit (Dof E) (fun c => -X c) Y :=
  rowOrbit_pm_of_mutEquivFixG_of_aut
    (fun _ => aut_B0 hm3 hne hblk hfl hfr sm hsml hsma hsmi) hE hEinj hF hX h

end Pm

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC2.lean`, 2026-11-30): the main theorems of this file depend on
[propext, Classical.choice, Quot.sound].
-/
