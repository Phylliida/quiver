import QuiverMutation.UserImpl.ZEmptyFrame

/-!
# Theorem C⁺: a run whose Gram matrices take finitely many values is finite (WP7)

`docs/adjacent-descent/fable/REPORT.md` §3.2. Let `Γ` be an infinite run of the adjacent program at the beacon
`ψ = pen v₊ v₋' s`, with unitriangular Gram matrices (visited families) and nonnegative heights. If the Gram
matrices `gram U (Γ t)` take only finitely many values, we reach a contradiction (`cplus`).

* `cplus_core`: the steps 3–7 of the paper proof, for a sequence of times `τ k` at which `Γ (τ k) = M_k Γ(τ 0)`,
  `ψ ∘ M_k = pen (σ_k)`, and `σ_k → x₀ ≠ 0` from one side. The limit orbit `D j` is the eventual value of the
  `j`-th iterate at `pen σ` from `Γ (τ 0)`; its heights at `θ∞ = pen x₀` are permuted along the orbit (their total
  is the limit of the total height); pigeonhole on (Gram, heights) gives an automorphism `Y` fixing `θ∞`, hence
  fixing the whole pencil (Lemma P), so two actual times have equal total height.
* `cplus`: steps 1–2 (a recurring Gram matrix, the automorphisms `M_k` and Lemma P, compactness of the `σ_k`,
  their distinctness, and a one-sided subsequence).
-/

namespace QuiverMutation.UserImpl

open Matrix Filter Topology QuiverMutation.AdjDescent

variable {n : ℕ}

lemma tendsto_ev_pen {σ : ℕ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (h : Tendsto σ atTop (𝓝 x₀)) (v w : Fin n → ℝ)
    (y : Vec n) : Tendsto (fun k => ev (pen v w (σ k)) y) atTop (𝓝 (ev (pen v w x₀) y)) := by
  simp only [ev_pen]; exact (h.mul_const _).add ((h.inv₀ hx₀).mul_const _)

lemma tendsto_totalHeight_pen {σ : ℕ → ℝ} {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (h : Tendsto σ atTop (𝓝 x₀))
    (v w : Fin n → ℝ) (C : Fin n → Vec n) :
    Tendsto (fun k => totalHeight (pen v w (σ k)) C) atTop (𝓝 (totalHeight (pen v w x₀) C)) := by
  unfold totalHeight
  exact tendsto_finset_sum _ fun i _ => tendsto_ev_pen hx₀ h v w (C i)

section Run

variable {U : Mat n} {ψ : Fin n → ℝ} {Γ : ℕ → Fin n → Vec n}

/-- The total height strictly decreases along a run. -/
lemma run_totalHeight_lt (hrun : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1))) {t t' : ℕ}
    (h : t < t') : totalHeight ψ (Γ t') < totalHeight ψ (Γ t) := by
  have hstep : ∀ t, totalHeight ψ (Γ (t + 1)) < totalHeight ψ (Γ t) := fun t => by
    obtain ⟨ab, hab⟩ := hrun t
    have := totalHeight_adjStep hab
    exact this
  have hanti : StrictAnti (fun t => totalHeight ψ (Γ t)) := strictAnti_nat_of_succ_lt hstep
  exact hanti h

lemma run_totalHeight_nonneg (hnn : ∀ t i, 0 ≤ ev ψ (Γ t i)) (t : ℕ) : 0 ≤ totalHeight ψ (Γ t) :=
  Finset.sum_nonneg fun i _ => hnn t i

/-- **Theorem C⁺, steps 3–7.** -/
theorem cplus_core (hU : IsUnitri U) {v w : Fin n → ℝ}
    (hpenAut : ∀ Y, IsAut U Y → ∃ κ : ℝ, κ ≠ 0 ∧ ∀ σ, precomp (pen v w σ) Y = pen v w (σ * κ))
    (hpenInj : ∀ σ τ, pen v w σ = pen v w τ → σ = τ)
    (hrun : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1)))
    (hgram : ∀ t, IsUnitri (gram U (Γ t))) (hnn : ∀ t i, 0 ≤ ev ψ (Γ t i))
    (hfin : (Set.range fun t => gram U (Γ t)).Finite)
    {Cs : Fin n → Vec n} {τ : ℕ → ℕ} (hτ : StrictMono τ) {M : ℕ → Mat n} (hM : ∀ k, IsAut U (M k))
    (hΓM : ∀ k, Γ (τ k) = act (M k) Cs) {σ : ℕ → ℝ} (hσ : ∀ k, precomp ψ (M k) = pen v w (σ k))
    {l : Filter ℝ} {x₀ : ℝ} (hl : OneSided l x₀) (hσl : Tendsto σ atTop l) : False := by
  have hev : ∀ {P : ℝ → Prop}, (∀ᶠ x in l, P x) → ∀ᶠ k in atTop, P (σ k) := fun h => hσl.eventually h
  have hσ0 : Tendsto σ atTop (𝓝 x₀) := hσl.mono_right hl.le_nhds
  set θ := pen v w x₀ with hθ
  -- (a) the limit orbit
  have horb : ∀ j, ∃ D : Fin n → Vec n, (∀ᶠ x in l, adjIter U (pen v w x) j Cs = some D) ∧
      ∀ᶠ k in atTop, act (M k) D = Γ (τ k + j) := by
    intro j
    obtain ⟨r, hr⟩ := adjIter_evEq hl U v w j Cs
    have hk := hev hr
    have key : ∀ k, adjIter U (pen v w (σ k)) j Cs = r → r.map (act (M k)) = some (Γ (τ k + j)) := by
      intro k hk'
      rw [← hk', ← hσ k, ← adjIter_act (hM k), ← hΓM k, adjIter_run hrun]
    obtain ⟨k₀, hk₀⟩ := hk.exists
    cases r with
    | none => exact absurd (key k₀ hk₀) (by simp)
    | some D => exact ⟨D, hr, hk.mono fun k hk' => by simpa using key k hk'⟩
  choose D hDl hDk using horb
  -- (b) the moves of the limit orbit
  have hstep : ∀ j, ∃ m, ∀ᶠ x in l,
      AdjTest U (pen v w x) (D j) m ∧ D (j + 1) = adjResult U (pen v w x) (D j) m := by
    intro j
    obtain ⟨r, hr⟩ := find?_evEq (l := l) (fun x m => AdjTest U (pen v w x) (D j) m) (adjMoves n)
      fun m _ => adjTest_evConst hl U v w (D j) m
    have hs : ∀ᶠ x in l, (adjStep U (pen v w x) (D j)).map Prod.snd = some (D (j + 1)) := by
      filter_upwards [hDl j, hDl (j + 1)] with x h1 h2
      rw [adjIter_succ', h1, Option.bind_some] at h2; exact h2
    cases r with
    | none =>
      obtain ⟨k, hk1, hk2⟩ := (hev (hr.and hs)).exists
      unfold adjStep at hk2
      simp only at hk1
      rw [hk1] at hk2
      simp at hk2
    | some m =>
      refine ⟨m, (hr.and hs).mono fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := hx
      simp only at hx1
      have hx3 := List.find?_some hx1
      refine ⟨of_decide_eq_true hx3, ?_⟩
      unfold adjStep at hx2
      rw [hx1] at hx2
      simp only [Option.map_some, Option.some.injEq] at hx2
      exact hx2.symm
  -- (c) Gram matrices of the limit orbit
  have hDg : ∀ j, ∃ t, gram U (D j) = gram U (Γ t) := fun j => by
    obtain ⟨k, hk⟩ := (hDk j).exists
    exact ⟨τ k + j, by rw [← hk, gram_act (hM k)]⟩
  have hDu : ∀ j, IsUnitri (gram U (D j)) := fun j => by
    obtain ⟨t, ht⟩ := hDg j; rw [ht]; exact hgram t
  -- (d) the total `θ`-height of the limit orbit is the limit of the total height
  set L := ⨅ t, totalHeight ψ (Γ t)
  have hLt : Tendsto (fun t => totalHeight ψ (Γ t)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf (fun t t' h => by
        rcases h.lt_or_eq with h | h
        · exact (run_totalHeight_lt hrun h).le
        · rw [h])
      ⟨0, by rintro _ ⟨t, rfl⟩; exact run_totalHeight_nonneg hnn t⟩
  have hL : ∀ j, totalHeight θ (D j) = L := by
    intro j
    have h1 : Tendsto (fun k => totalHeight ψ (Γ (τ k + j))) atTop (𝓝 L) :=
      hLt.comp (show StrictMono fun k => τ k + j from fun a b h => by
        have := hτ h; show τ a + j < τ b + j; omega).tendsto_atTop
    have h2 := tendsto_totalHeight_pen hl.ne hσ0 v w (D j)
    refine tendsto_nhds_unique (h2.congr' ?_) h1
    filter_upwards [hDk j] with k hk
    rw [← hk, totalHeight_act, hσ k]
  -- (e) the `θ`-heights are permuted along the limit orbit
  set hts : ℕ → Fin n → ℝ := fun j i => ev θ (D j i) with hhts
  have hperm1 : ∀ j, ∃ ρ : Equiv.Perm (Fin n), hts (j + 1) = hts j ∘ ρ := by
    intro j
    obtain ⟨m, hm⟩ := hstep j
    obtain ⟨y, hy⟩ := normalize_evEq hl v w (hurVec U (D j) m)
    obtain ⟨k₀, hk₀⟩ := (hev (hm.and hy)).exists
    obtain ⟨⟨htest, hres⟩, hyk0⟩ := hk₀
    have hyk : normalize (pen v w (σ k₀)) (hurVec U (D j) m) = y := hyk0
    obtain ⟨ρ, k, -, -, hρk, -, hupd⟩ := adjResult_update (ψ := pen v w (σ k₀)) htest.2.1
    rw [hupd, hyk] at hres
    -- the limit inequality
    have hle : |ev θ (hurVec U (D j) m)| ≤ ev θ (D j (movedOf m)) := by
      refine le_of_tendsto_of_tendsto ((continuous_abs.tendsto _).comp
        (tendsto_ev_pen hl.ne hσ0 v w _)) (tendsto_ev_pen hl.ne hσ0 v w _) ?_
      filter_upwards [hev hm] with k hk
      exact hk.1.2.2.le
    have hy0 : 0 ≤ ev θ y := by
      refine ge_of_tendsto (tendsto_ev_pen hl.ne hσ0 v w y) ?_
      filter_upwards [hev hy] with k hk
      have hk' : normalize (pen v w (σ k)) (hurVec U (D j) m) = y := hk
      rw [← hk', ev_normalize]; exact abs_nonneg _
    have hyabs : ev θ y = |ev θ (hurVec U (D j) m)| := by
      have hcase : y = hurVec U (D j) m ∨ y = -hurVec U (D j) m := by
        rw [← hyk]; unfold normalize; split_ifs <;> simp
      rcases hcase with h | h
      · rw [h] at hy0 ⊢; exact (abs_of_nonneg hy0).symm
      · rw [h, ev_neg] at hy0 ⊢; rw [abs_of_nonpos (by linarith)]
    have htot := totalHeight_update_perm θ (D j) ρ k y
    rw [← hres, hL, hL, hρk] at htot
    have heq : ev θ y = ev θ (D j (ρ k)) := by rw [hρk]; linarith
    refine ⟨ρ, ?_⟩
    simp only [hhts]
    rw [hres]
    exact hts_update_perm θ (D j) ρ k y heq
  have hperm : ∀ j, ∃ π : Equiv.Perm (Fin n), hts j = hts 0 ∘ π := by
    intro j
    induction j with
    | zero => exact ⟨1, rfl⟩
    | succ j ih =>
      obtain ⟨π, hπ⟩ := ih
      obtain ⟨ρ, hρ⟩ := hperm1 j
      exact ⟨ρ.trans π, by rw [hρ, hπ]; rfl⟩
  -- (f) pigeonhole
  obtain ⟨j, j', hjj, hF⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun j => (gram U (D j), hts j))
    (t := (Set.range fun t => gram U (Γ t)) ×ˢ Set.range fun π : Equiv.Perm (Fin n) => hts 0 ∘ π)
    (fun j => by
      obtain ⟨t, ht⟩ := hDg j
      obtain ⟨π, hπ⟩ := hperm j
      exact ⟨⟨t, ht.symm⟩, ⟨π, hπ.symm⟩⟩)
    (hfin.prod (Set.finite_range _))
  simp only [Prod.mk.injEq] at hF
  obtain ⟨hFg, hFh⟩ := hF
  -- (g) the automorphism `Y` fixes the pencil
  obtain ⟨Y, hY, hYD⟩ := frame_aut hU (hDu j) hFg.symm
  have hθY : precomp θ Y = θ := by
    refine covec_eq_of_basis (isUnit_det_colMat hU (hDu j)) fun i => ?_
    have := congrFun hFh i
    simp only [hhts] at this
    rw [ev_precomp, ← act_apply, ← hYD, this]
  obtain ⟨κ, hκ0, hκ⟩ := hpenAut Y hY
  have hκ1 : κ = 1 := by
    have h1 := hpenInj _ _ ((hκ x₀).symm.trans hθY)
    have hx := hl.ne
    field_simp at h1
    exact h1
  -- (h) two actual times with the same total height
  obtain ⟨k, hk, hk'⟩ := ((hDk j).and (hDk j')).exists
  have e1 : totalHeight ψ (Γ (τ k + j')) = totalHeight ψ (Γ (τ k + j)) := by
    rw [← hk, ← hk', hYD, ← act_mul, totalHeight_act, totalHeight_act, precomp_mul, hσ k, hκ, hκ1,
      mul_one]
  have e2 := run_totalHeight_lt hrun (show τ k + j < τ k + j' by omega)
  linarith

end Run

/-! ### Real bounds for the compactness step -/

lemma pen_abs_le {a b H x : ℝ} (ha : a ≠ 0) (hH : |x * a + x⁻¹ * b| ≤ H) :
    |x| ≤ max 1 ((H + |b|) / |a|) := by
  rcases le_or_gt |x| 1 with h | h
  · exact h.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hxi : |x⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h.le
    have h1 : |x * a| ≤ H + |b| := by
      calc |x * a| = |(x * a + x⁻¹ * b) - x⁻¹ * b| := by ring_nf
        _ ≤ |x * a + x⁻¹ * b| + |x⁻¹ * b| := abs_sub _ _
        _ ≤ H + 1 * |b| := by
          rw [abs_mul x⁻¹]; gcongr
        _ = H + |b| := by ring
    rw [abs_mul] at h1
    rw [le_div_iff₀ (abs_pos.2 ha)]; exact h1

lemma pen_abs_ge {a b H x : ℝ} (hb : b ≠ 0) (hx : x ≠ 0) (hH0 : 0 < H) (hH : |x * a + x⁻¹ * b| ≤ H) :
    min 1 (|b| / (H + |a|)) ≤ |x| := by
  rcases le_or_gt 1 |x| with h | h
  · exact (min_le_left _ _).trans h
  · refine (min_le_right _ _).trans ?_
    have h1 : |x⁻¹ * b| ≤ H + |a| := by
      calc |x⁻¹ * b| = |(x * a + x⁻¹ * b) - x * a| := by ring_nf
        _ ≤ |x * a + x⁻¹ * b| + |x * a| := abs_sub _ _
        _ ≤ H + 1 * |a| := by
          rw [abs_mul x]; gcongr
        _ = H + |a| := by ring
    have hxpos : 0 < |x| := abs_pos.2 hx
    rw [abs_mul, abs_inv] at h1
    rw [div_le_iff₀ (by positivity)]
    have : |b| = |x| * (|x|⁻¹ * |b|) := by field_simp
    rw [this]
    nlinarith [abs_nonneg x, abs_nonneg a]

/-- **Theorem C⁺.** An infinite run of the adjacent program at the beacon, through families with unitriangular
Gram matrices and nonnegative heights, has infinitely many distinct Gram matrices. -/
theorem cplus {U : Mat n} (hU : IsUnitri U) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm)
    (hsp : ∀ w, w ᵥ* coxR U = lp • w → ∃ a : ℝ, w = a • vp)
    (hsm : ∀ w, w ᵥ* coxR U = lm • w → ∃ a : ℝ, w = a • vm)
    (hlp : lp ^ 2 ≠ 1) (hlm : lm ^ 2 ≠ 1) {s : ℚ} (hs : 0 < s) {ψ : Fin n → ℝ}
    (hψ : ψ = beaconOf U s vp vm) {Γ : ℕ → Fin n → Vec n}
    (hrun : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1)))
    (hgram : ∀ t, IsUnitri (gram U (Γ t))) (hnn : ∀ t i, 0 ≤ ev ψ (Γ t i))
    (hfin : (Set.range fun t => gram U (Γ t)).Finite) : False := by
  set w := vmS U vp vm
  have hψp : ψ = pen vp w (s : ℝ) := by rw [hψ, beaconOf_eq_pen]
  have hpenAut : ∀ Y, IsAut U Y → ∃ κ : ℝ, κ ≠ 0 ∧ ∀ σ, precomp (pen vp w σ) Y = pen vp w (σ * κ) :=
    fun Y hY => pen_aut hU hY he hsp hsm hlp hlm
  have hpenInj : ∀ σ τ, pen vp w σ = pen vp w τ → σ = τ := fun σ τ h => pen_inj he h
  -- step 1: a recurring Gram matrix
  haveI := hfin.to_subtype
  obtain ⟨G, hG⟩ := Finite.exists_infinite_fiber (α := ℕ) (β := Set.range fun t => gram U (Γ t))
    (fun t => ⟨gram U (Γ t), t, rfl⟩)
  have hGinf : {t | gram U (Γ t) = G.1}.Infinite := by
    have := Set.infinite_coe_iff.1 hG
    convert this using 1
    ext t; simp [Subtype.ext_iff]
  obtain ⟨τ, hτ, hτG⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 hGinf)
  set Cs := Γ (τ 0)
  have hframe : ∀ k, ∃ M, IsAut U M ∧ Γ (τ k) = act M Cs := fun k =>
    frame_aut hU (hgram (τ 0)) ((hτG k).trans (hτG 0).symm)
  choose M hM hΓM using hframe
  choose κ hκ0 hκ using fun k => hpenAut (M k) (hM k)
  set σ : ℕ → ℝ := fun k => (s : ℝ) * κ k
  have hσ : ∀ k, precomp ψ (M k) = pen vp w (σ k) := fun k => by rw [hψp, hκ]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hσ0 : ∀ k, σ k ≠ 0 := fun k => mul_ne_zero hs'.ne' (hκ0 k)
  -- heights at the recurring times
  have hht : ∀ k i, ev ψ (Γ (τ k) i) = σ k * ev vp (Cs i) + (σ k)⁻¹ * ev w (Cs i) := by
    intro k i; rw [hΓM, act_apply, ← ev_precomp, hσ, ev_pen]
  set H := totalHeight ψ (Γ 0) + 1
  have hH0 : 0 < H := by have := run_totalHeight_nonneg hnn 0; linarith
  have hbound : ∀ k i, |σ k * ev vp (Cs i) + (σ k)⁻¹ * ev w (Cs i)| ≤ H := by
    intro k i
    rw [← hht, abs_of_nonneg (hnn _ _)]
    have h1 : ev ψ (Γ (τ k) i) ≤ totalHeight ψ (Γ (τ k)) :=
      Finset.single_le_sum (f := fun i => ev ψ (Γ (τ k) i)) (fun j _ => hnn _ j) (Finset.mem_univ i)
    have h2 : totalHeight ψ (Γ (τ k)) ≤ totalHeight ψ (Γ 0) := by
      rcases Nat.eq_zero_or_pos (τ k) with h | h
      · rw [h]
      · exact (run_totalHeight_lt hrun h).le
    linarith
  -- step 2: compactness
  have hCsu := isUnit_det_colMat hU (hgram (τ 0))
  obtain ⟨i₀, hi₀⟩ : ∃ i, ev vp (Cs i) ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact he.1 (covec_eq_of_basis hCsu fun i => by rw [hcon i]; simp [ev])
  obtain ⟨j₀, hj₀⟩ : ∃ i, ev w (Cs i) ≠ 0 := by
    by_contra hcon; push Not at hcon
    have hw0 : w = 0 := covec_eq_of_basis hCsu fun i => by rw [hcon i]; simp [ev]
    rcases vmS_cases U vp vm with h | h
    · exact he.2.2.1 (h.symm.trans hw0)
    · exact he.2.2.1 (neg_eq_zero.1 (h.symm.trans hw0))
  set R := max 1 ((H + |ev w (Cs i₀)|) / |ev vp (Cs i₀)|)
  set r := min 1 (|ev w (Cs j₀)| / (H + |ev vp (Cs j₀)|))
  have hr : 0 < r := lt_min one_pos (div_pos (abs_pos.2 hj₀) (by positivity))
  set K : Set ℝ := {x | r ≤ |x|} ∩ Metric.closedBall 0 R
  have hK : IsCompact K := (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const continuous_abs)
  have hσK : ∀ k, σ k ∈ K := fun k =>
    ⟨pen_abs_ge hj₀ (hσ0 k) hH0 (hbound k j₀), by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact pen_abs_le hi₀ (hbound k i₀)⟩
  obtain ⟨x₀, hx₀K, φ₁, hφ₁, hlim⟩ := hK.tendsto_subseq hσK
  have hx₀ : x₀ ≠ 0 := fun h => by
    have : r ≤ |x₀| := hx₀K.1
    rw [h, abs_zero] at this; linarith
  -- distinctness
  have hdist : ∀ k k', k ≠ k' → σ k ≠ σ k' := by
    intro k k' hne heq
    have htot : ∀ k, totalHeight ψ (Γ (τ k)) = totalHeight (pen vp w (σ k)) Cs := fun k => by
      rw [hΓM, totalHeight_act, hσ]
    have e : totalHeight ψ (Γ (τ k)) = totalHeight ψ (Γ (τ k')) := by rw [htot, htot, heq]
    rcases lt_or_gt_of_ne hne with h | h
    · have := run_totalHeight_lt hrun (hτ h); linarith
    · have := run_totalHeight_lt hrun (hτ h); linarith
  have hne : ∀ᶠ k in atTop, σ (φ₁ k) ≠ x₀ := by
    by_cases hex : ∃ k₀, σ (φ₁ k₀) = x₀
    · obtain ⟨k₀, hk₀⟩ := hex
      filter_upwards [eventually_gt_atTop k₀] with k hk
      rw [← hk₀]; exact hdist _ _ (hφ₁ hk).ne'
    · push Not at hex; exact Eventually.of_forall hex
  have hfreq : (∃ᶠ k in atTop, σ (φ₁ k) < x₀) ∨ ∃ᶠ k in atTop, x₀ < σ (φ₁ k) :=
    frequently_or_distrib.1 (hne.mono fun k hk => lt_or_gt_of_ne hk).frequently
  -- step 3: a one-sided subsequence, and the core argument
  rcases hfreq with hf | hf
  · obtain ⟨φ₂, hφ₂, hlt⟩ := extraction_of_frequently_atTop hf
    refine cplus_core hU hpenAut hpenInj hrun hgram hnn hfin (hτ.comp (hφ₁.comp hφ₂))
      (fun k => hM _) (fun k => hΓM _) (fun k => hσ _) (oneSided_left hx₀) ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hlim.comp hφ₂.tendsto_atTop, Eventually.of_forall hlt⟩
  · obtain ⟨φ₂, hφ₂, hlt⟩ := extraction_of_frequently_atTop hf
    refine cplus_core hU hpenAut hpenInj hrun hgram hnn hfin (hτ.comp (hφ₁.comp hφ₂))
      (fun k => hM _) (fun k => hΓM _) (fun k => hσ _) (oneSided_right hx₀) ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hlim.comp hφ₂.tendsto_atTop, Eventually.of_forall hlt⟩

end QuiverMutation.UserImpl
