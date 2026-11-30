import QuiverMutation.AdjDescent.Moves

/-!
# The structure of an infinite descent run (WP5 of `TERMINATION-LEAN-BLUEPRINT.md`)

TERMINATION.md, Theorem 5.1 (a)–(c), in a form that needs no tracking of particles through reorderings.
A run is a sequence of families with `DStep S φ (Γ t ∘ ρ) (Γ (t + 1))` for some reordering `ρ`; every
adjacent step is one (`AStep.exists_dstep`). Heights are assumed positive along the run.

* `cnt_le_succ`: for every threshold `c`, the number of heights below `c` never decreases.
* `run_structure`: there are a count `z`, a gap `c₀ > 0` and a time `T` such that from `T` on
  * exactly `z` heights are below `c₀`, all of them below `c₀ / 2` (`Zset`);
  * those heights tend to `0`;
  * a step whose replaced vector lies in `Zset` pivots in `Zset` (`α h_j < 2 h_i`);
  * the `ℤ`-span of the vectors at the positions of `Zset` does not change.
-/

namespace QuiverMutation.InfRun

open Matrix

variable {n : ℕ} {S : Mat n} {φ : Fin n → ℝ}

/-- A run of the full descent up to reordering. -/
def IsRun (S : Mat n) (φ : Fin n → ℝ) (Γ : ℕ → Fin n → Vec n) : Prop :=
  ∀ t, ∃ ρ : Equiv.Perm (Fin n), DStep S φ (Γ t ∘ ρ) (Γ (t + 1))

/-- The number of heights below `c`. -/
noncomputable def cnt (φ : Fin n → ℝ) (Δ : Fin n → Vec n) (c : ℝ) : ℕ :=
  Fintype.card {k // ev φ (Δ k) < c}

lemma cnt_le (φ : Fin n → ℝ) (Δ : Fin n → Vec n) (c : ℝ) : cnt φ Δ c ≤ n := by
  unfold cnt; simpa using Fintype.card_subtype_le (fun k => ev φ (Δ k) < c)

lemma cnt_comp_perm (Δ : Fin n → Vec n) (ρ : Equiv.Perm (Fin n)) (c : ℝ) :
    cnt φ (Δ ∘ ρ) c = cnt φ Δ c := by
  unfold cnt
  exact Fintype.card_congr (ρ.subtypeEquiv fun k => by simp)

lemma cnt_mono (Δ : Fin n → Vec n) {c c' : ℝ} (h : c ≤ c') : cnt φ Δ c ≤ cnt φ Δ c' := by
  unfold cnt
  exact Fintype.card_subtype_mono _ _ fun k hk => lt_of_lt_of_le hk h

/-- The data of one step. -/
lemma dstep_data {Δ Δ' : Fin n → Vec n} (h : DStep S φ Δ Δ') :
    ∃ i j : Fin n, i ≠ j ∧ ∃ α : ℤ, 0 < α ∧
      Δ' = Function.update Δ i (normPos φ (Δ i - α • Δ j)) ∧
      |ev φ (Δ i) - α * ev φ (Δ j)| < ev φ (Δ i) := by
  cases h with
  | step i j hij hα hdec => exact ⟨i, j, hij, _, hα, rfl, hdec⟩

/-- The new height is `|h_i − α h_j|`. -/
lemma ev_new (Δ : Fin n → Vec n) (i j : Fin n) (α : ℤ) :
    ev φ (normPos φ (Δ i - α • Δ j)) = |ev φ (Δ i) - α * ev φ (Δ j)| := by
  rw [ev_normPos]; congr 1
  rw [sub_eq_add_neg, ev_add, ← neg_smul, ev_smul]; push_cast; ring

lemma cnt_le_step {Δ Δ' : Fin n → Vec n} (h : DStep S φ Δ Δ') (c : ℝ) : cnt φ Δ c ≤ cnt φ Δ' c := by
  obtain ⟨i, j, -, α, -, rfl, hdec⟩ := dstep_data h
  unfold cnt
  refine Fintype.card_subtype_mono _ _ fun k hk => ?_
  by_cases hki : k = i
  · subst hki
    simp only [Function.update_self]
    rw [ev_new]; exact lt_trans hdec hk
  · simpa [Function.update_of_ne hki] using hk

lemma cnt_le_succ {Γ : ℕ → Fin n → Vec n} (hrun : IsRun S φ Γ) (t : ℕ) (c : ℝ) :
    cnt φ (Γ t) c ≤ cnt φ (Γ (t + 1)) c := by
  obtain ⟨ρ, hρ⟩ := hrun t
  rw [← cnt_comp_perm (Γ t) ρ c]; exact cnt_le_step hρ c

lemma cnt_monotone {Γ : ℕ → Fin n → Vec n} (hrun : IsRun S φ Γ) (c : ℝ) :
    Monotone fun t => cnt φ (Γ t) c :=
  monotone_nat_of_le_succ fun t => cnt_le_succ hrun t c

/-- A bounded monotone sequence of naturals is eventually constant. -/
lemma eventually_const_of_monotone {f : ℕ → ℕ} (hf : Monotone f) {B : ℕ} (hB : ∀ t, f t ≤ B) :
    ∃ T, ∀ t, T ≤ t → f t = f T := by
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t⟩
  obtain ⟨T, hT⟩ := Nat.sSup_mem hne hbdd
  refine ⟨T, fun t ht => le_antisymm ?_ (hf ht)⟩
  rw [hT]; exact le_csSup hbdd ⟨t, rfl⟩

/-- The eventual count below `c`. -/
lemma cnt_eventually {Γ : ℕ → Fin n → Vec n} (hrun : IsRun S φ Γ) (c : ℝ) :
    ∃ T, ∀ t, T ≤ t → cnt φ (Γ t) c = cnt φ (Γ T) c :=
  eventually_const_of_monotone (cnt_monotone hrun c) (fun t => cnt_le φ (Γ t) c)

/-- The positions with height below `c`. -/
noncomputable def Zset (φ : Fin n → ℝ) (Δ : Fin n → Vec n) (c : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun k => ev φ (Δ k) < c

lemma card_Zset (Δ : Fin n → Vec n) (c : ℝ) : (Zset φ Δ c).card = cnt φ Δ c := by
  unfold Zset cnt; rw [Fintype.card_subtype]

/-- **Structure of an infinite run.** -/
theorem run_structure {Γ : ℕ → Fin n → Vec n} (hrun : IsRun S φ Γ) :
    ∃ (z : ℕ) (c₀ : ℝ) (T : ℕ), 0 < c₀ ∧
      (∀ t, T ≤ t → cnt φ (Γ t) c₀ = z ∧ cnt φ (Γ t) (c₀ / 2) = z) ∧
      (∀ ε, 0 < ε → ∃ T', ∀ t, T' ≤ t → ∀ k, ev φ (Γ t k) < c₀ → ev φ (Γ t k) < ε) := by
  -- the eventual count along thresholds `1/(m+1)`
  choose Tc hTc using fun c : ℝ => cnt_eventually hrun c
  set N : ℝ → ℕ := fun c => cnt φ (Γ (Tc c)) c with hN
  have hNmono : ∀ c c', c ≤ c' → N c ≤ N c' := by
    intro c c' hcc
    set t := max (Tc c) (Tc c')
    have h1 := hTc c t (le_max_left _ _)
    have h2 := hTc c' t (le_max_right _ _)
    simp only [hN]; rw [← h1, ← h2]; exact cnt_mono _ hcc
  set g : ℕ → ℕ := fun m => N (1 / ((m : ℝ) + 1))
  have hg : Antitone g := by
    refine antitone_nat_of_succ_le fun m => hNmono _ _ ?_
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  -- an antitone sequence of naturals is eventually constant
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ m, m₀ ≤ m → g m = g m₀ := by
    have hne : (Set.range g).Nonempty := ⟨g 0, 0, rfl⟩
    obtain ⟨m₀, hm⟩ := Nat.sInf_mem hne
    refine ⟨m₀, fun m hm' => le_antisymm (hg hm') ?_⟩
    rw [hm]; exact Nat.sInf_le ⟨m, rfl⟩
  set c₀ : ℝ := 1 / ((m₀ : ℝ) + 1) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set z := g m₀
  -- every threshold in `(0, c₀]` has eventual count `z`
  have hNz : ∀ c, 0 < c → c ≤ c₀ → N c = z := by
    intro c hc hcc
    refine le_antisymm (hNmono _ _ hcc) ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
    have hm' : 1 / ((max m m₀ : ℕ) + 1 : ℝ) ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      have : (m : ℝ) ≤ (max m m₀ : ℕ) := by exact_mod_cast le_max_left m m₀
      rw [div_lt_iff₀ hc] at hm; nlinarith
    have := hNmono _ _ hm'
    have hgm := hm₀ (max m m₀) (le_max_right _ _)
    simp only [g] at hgm; rwa [hgm] at this
  refine ⟨z, c₀, max (Tc c₀) (Tc (c₀ / 2)), hc₀pos, fun t ht => ?_, fun ε hε => ?_⟩
  · have h1 := hTc c₀ t (le_trans (le_max_left _ _) ht)
    have h2 := hTc (c₀ / 2) t (le_trans (le_max_right _ _) ht)
    exact ⟨h1.trans (hNz c₀ hc₀pos le_rfl), h2.trans (hNz (c₀ / 2) (by positivity) (by linarith))⟩
  · set ε' := min ε c₀
    have hε' : 0 < ε' := lt_min hε hc₀pos
    refine ⟨max (Tc ε') (Tc c₀), fun t ht k hk => ?_⟩
    have h1 := hTc ε' t (le_trans (le_max_left _ _) ht)
    have h2 := hTc c₀ t (le_trans (le_max_right _ _) ht)
    have hcard : (Zset φ (Γ t) ε').card = (Zset φ (Γ t) c₀).card := by
      rw [card_Zset, card_Zset, h1, h2]
      exact (hNz ε' hε' (min_le_right _ _)).trans (hNz c₀ hc₀pos le_rfl).symm
    have hsub : Zset φ (Γ t) ε' ⊆ Zset φ (Γ t) c₀ := by
      intro x hx; simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_of_lt_of_le hx (min_le_right _ _)
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hkZ : k ∈ Zset φ (Γ t) c₀ := by simp [Zset, hk]
    rw [← heq] at hkZ
    simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] at hkZ
    exact lt_of_lt_of_le hkZ (min_le_left _ _)

/-! ### Steps after the gap: pivots and the span of the vanishing positions -/

/-- **One step after the gap.** If the counts below `c₀` agree before and after the step, all heights are
positive, and the vanishing positions of `Δ` are all below `c₀ / 2`, then the vanishing positions do not change,
a replaced vanishing vector pivots on a vanishing vector, and the `ℤ`-span of the vanishing vectors is
unchanged. -/
lemma step_after_gap {Δ Δ' : Fin n → Vec n} (h : DStep S φ Δ Δ') {c₀ : ℝ}
    (hpos : ∀ k, 0 ≤ ev φ (Δ k)) (hcnt : cnt φ Δ' c₀ = cnt φ Δ c₀)
    (hhalf : ∀ k, ev φ (Δ k) < c₀ → ev φ (Δ k) < c₀ / 2) :
    Zset φ Δ' c₀ = Zset φ Δ c₀ ∧
      Submodule.span ℤ (Δ' '' (Zset φ Δ' c₀ : Set (Fin n))) =
        Submodule.span ℤ (Δ '' (Zset φ Δ c₀ : Set (Fin n))) := by
  obtain ⟨i, j, hij, α, hα, rfl, hdec⟩ := dstep_data h
  set v := normPos φ (Δ i - α • Δ j)
  have hv : ev φ v = |ev φ (Δ i) - α * ev φ (Δ j)| := ev_new Δ i j α
  have hsame : ∀ k, k ≠ i → (k ∈ Zset φ (Function.update Δ i v) c₀ ↔ k ∈ Zset φ Δ c₀) := by
    intro k hk; simp [Zset, Function.update_of_ne hk]
  by_cases hiZ : ev φ (Δ i) < c₀
  · -- the replaced vector vanishes: it stays, and its pivot vanishes too
    have hj : ev φ (Δ j) < c₀ := by
      have h1 := hhalf i hiZ
      have h2 : (α : ℝ) * ev φ (Δ j) < 2 * ev φ (Δ i) := by
        have := (abs_lt.1 hdec).1; linarith
      have h3 : (1 : ℝ) ≤ α := by exact_mod_cast hα
      have h4 := hpos j
      nlinarith
    have hZ : Zset φ (Function.update Δ i v) c₀ = Zset φ Δ c₀ := by
      ext k
      by_cases hk : k = i
      · subst hk
        simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, hv]
        exact ⟨fun _ => hiZ, fun _ => lt_trans hdec hiZ⟩
      · exact hsame k hk
    refine ⟨hZ, ?_⟩
    rw [hZ]
    have hjZ : j ∈ (Zset φ Δ c₀ : Set (Fin n)) := by simp [Zset, hj]
    have hiZ' : i ∈ (Zset φ Δ c₀ : Set (Fin n)) := by simp [Zset, hiZ]
    obtain ⟨ε, hε, hvε0⟩ := normPos_eq φ (Δ i - α • Δ j)
    have hvε : v = ε • (Δ i - α • Δ j) := hvε0
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self]
        change v ∈ _
        rw [hvε]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨k, hk, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjZ, rfl⟩)))
      · rw [Function.update_of_ne hki]; exact Submodule.subset_span ⟨k, hk, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      by_cases hki : k = i
      · subst hki
        have hvmem : v ∈ Submodule.span ℤ (Function.update Δ k v '' (Zset φ Δ c₀ : Set (Fin n))) :=
          Submodule.subset_span ⟨k, hk, by simp⟩
        have hjmem : Δ j ∈ Submodule.span ℤ (Function.update Δ k v '' (Zset φ Δ c₀ : Set (Fin n))) :=
          Submodule.subset_span ⟨j, hjZ, by simp [Function.update_of_ne (Ne.symm hij)]⟩
        have hrepr : Δ k = ε • v + α • Δ j := by
          rw [hvε, smul_smul]
          rcases hε with rfl | rfl <;> simp
        rw [hrepr]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hvmem) (Submodule.smul_mem _ _ hjmem)
      · exact Submodule.subset_span ⟨k, hk, by simp [Function.update_of_ne hki]⟩
  · -- the replaced vector does not vanish: it stays out, and nothing else changes
    have hnew : ¬ ev φ v < c₀ := by
      intro hlt
      have hsub : insert i (Zset φ Δ c₀) ⊆ Zset φ (Function.update Δ i v) c₀ := by
        intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · simp [Zset, hlt]
        · have hkc : ev φ (Δ k) < c₀ := by
            simpa only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] using hk
          have hki : k ≠ i := fun e => hiZ (e ▸ hkc)
          exact (hsame k hki).2 hk
      have hiZ' : i ∉ Zset φ Δ c₀ := by simp [Zset, hiZ]
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hiZ', card_Zset, card_Zset, hcnt] at this
      omega
    have hZ : Zset φ (Function.update Δ i v) c₀ = Zset φ Δ c₀ := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [Zset, hnew, hiZ]
      · exact hsame k hk
    refine ⟨hZ, ?_⟩
    rw [hZ]
    congr 1
    apply Set.image_congr
    intro k hk
    have hkc : ev φ (Δ k) < c₀ := by
      simpa only [Finset.mem_coe, Zset, Finset.mem_filter, Finset.mem_univ, true_and] using hk
    have hki : k ≠ i := fun e => hiZ (e ▸ hkc)
    exact Function.update_of_ne hki _ _

/-- Reordering does not change the vanishing vectors. -/
lemma span_Zset_comp_perm (Δ : Fin n → Vec n) (ρ : Equiv.Perm (Fin n)) (c : ℝ) :
    Submodule.span ℤ ((Δ ∘ ρ) '' (Zset φ (Δ ∘ ρ) c : Set (Fin n))) =
      Submodule.span ℤ (Δ '' (Zset φ Δ c : Set (Fin n))) := by
  congr 1
  ext x; constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨ρ k, by simpa [Zset] using hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨ρ.symm k, by simpa [Zset] using hk, by simp⟩

/-- **The span of the vanishing vectors is eventually constant**, and from then on the vanishing heights are
exactly the `z` smallest ones (below `c₀ / 2`, all others `≥ c₀`) and tend to `0`. -/
theorem run_span {Γ : ℕ → Fin n → Vec n} (hrun : IsRun S φ Γ) (hpos : ∀ t k, 0 ≤ ev φ (Γ t k)) :
    ∃ (z : ℕ) (c₀ : ℝ) (T : ℕ), 0 < c₀ ∧
      (∀ t, T ≤ t → (Zset φ (Γ t) c₀).card = z ∧
        (∀ k, ev φ (Γ t k) < c₀ → ev φ (Γ t k) < c₀ / 2) ∧
        Submodule.span ℤ (Γ t '' (Zset φ (Γ t) c₀ : Set (Fin n))) =
          Submodule.span ℤ (Γ T '' (Zset φ (Γ T) c₀ : Set (Fin n)))) ∧
      (∀ ε, 0 < ε → ∃ T', ∀ t, T' ≤ t → ∀ k, ev φ (Γ t k) < c₀ → ev φ (Γ t k) < ε) := by
  obtain ⟨z, c₀, T, hc₀, hcnt, hvan⟩ := run_structure hrun
  have hhalf : ∀ t, T ≤ t → ∀ k, ev φ (Γ t k) < c₀ → ev φ (Γ t k) < c₀ / 2 := by
    intro t ht k hk
    have hsub : Zset φ (Γ t) (c₀ / 2) ⊆ Zset φ (Γ t) c₀ := by
      intro x hx; simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; linarith
    have hcard : (Zset φ (Γ t) c₀).card ≤ (Zset φ (Γ t) (c₀ / 2)).card := by
      rw [card_Zset, card_Zset, (hcnt t ht).1, (hcnt t ht).2]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hkZ : k ∈ Zset φ (Γ t) c₀ := by simp [Zset, hk]
    rw [← heq] at hkZ; simpa [Zset] using hkZ
  have hstep : ∀ t, T ≤ t → Submodule.span ℤ (Γ (t + 1) '' (Zset φ (Γ (t + 1)) c₀ : Set (Fin n))) =
      Submodule.span ℤ (Γ t '' (Zset φ (Γ t) c₀ : Set (Fin n))) := by
    intro t ht
    obtain ⟨ρ, hρ⟩ := hrun t
    have hc : cnt φ (Γ (t + 1)) c₀ = cnt φ (Γ t ∘ ρ) c₀ := by
      rw [cnt_comp_perm, (hcnt (t + 1) (by omega)).1, (hcnt t ht).1]
    have := (step_after_gap hρ (fun k => hpos t (ρ k)) hc
      (fun k hk => hhalf t ht (ρ k) hk)).2
    rw [this, span_Zset_comp_perm]
  refine ⟨z, c₀, T, hc₀, fun t ht => ⟨by rw [card_Zset]; exact (hcnt t ht).1, hhalf t ht, ?_⟩, hvan⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [hstep t ht, ih]

end QuiverMutation.InfRun
