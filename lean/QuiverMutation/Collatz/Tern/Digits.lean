import QuiverMutation.Collatz.Tern.DistanceMain
import QuiverMutation.Collatz.Tern.ExtWalk

/-!
# `Δ(n)` dominates the digit complexity `𝒮(n)`

`docs/collatz/BAND-BLUEPRINT.md`, §6 (corollaries). With `𝒮(n) = Σ_{i ≤ T(n)} (1 + ⌊log₃ n_i⌋)` the total number of
ternary digits along the trajectory:

* the potential `Φ(x) = Σ_{i < τ(x)} w(C^i x)` (`τ` the hitting time of the cycle `{1, 2, 4}`, `w(m) = 2 λ(m/2) + 1`
  the weight of the edge `m → C(m)`) satisfies `Φ(x) ≤ w` along every weighted walk (each step changes `Φ` by at
  most the weight of the edge it crosses), so **`phi_le_deltaW : Φ(n) ≤ Δ(n)`**;
* `w(m) ≥ 1 + ⌊log₃ m⌋` for `m ≥ 3` (`lam3_ge_log`), so **`digits_le_deltaW : 𝒮(n) ≤ Δ(n) + 6`**;
* **`tern_distance_digits_of_band`**: from the band count, `8 𝒮(n) ≤ d + 44`.
-/

namespace Collatz.Tern

open Tang WordProblem QuiverMutation Collatz

/-- The terminal cycle. -/
def Cyc : Set ℤ := {1, 2, 4}

theorem Cint_mem_cyc {x : ℤ} (hx : x ∈ Cyc) : Cint x ∈ Cyc := by
  simp only [Cyc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> simp [Cint]

/-- `x` reaches the cycle. -/
def ReachCyc (x : ℤ) : Prop := ∃ i : ℕ, Cint^[i] x ∈ Cyc

theorem reachCyc_of_mem {x : ℤ} (hx : x ∈ compOne) : ReachCyc x := by
  obtain ⟨i, j, h⟩ := (eqvGen_iff_of_functional Cint CStep cStep_iff x 1).1 hx
  refine ⟨i, ?_⟩
  rw [h]
  clear h
  induction j with
  | zero => simp [Cyc]
  | succ j ih => rw [Function.iterate_succ_apply']; exact Cint_mem_cyc ih

theorem reachCyc_Cint {x : ℤ} (h : ReachCyc x) : ReachCyc (Cint x) := by
  obtain ⟨i, hi⟩ := h
  rcases i with _ | i
  · exact ⟨0, Cint_mem_cyc hi⟩
  · exact ⟨i, by rwa [← Function.iterate_succ_apply]⟩

theorem reachCyc_of_Cint {x : ℤ} (h : ReachCyc (Cint x)) : ReachCyc x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rwa [Function.iterate_succ_apply]⟩

open Classical in
/-- The hitting time of the cycle. -/
noncomputable def tau (x : ℤ) (h : ReachCyc x) : ℕ := Nat.find h

/-- The weight of the edge `m → C(m)`. -/
noncomputable def wtI (m : ℤ) : ℕ := 2 * lam3 (m / 2) + 1

/-- The potential `Φ(x) = Σ_{i < τ(x)} w(C^i x)`. -/
noncomputable def Phi (x : ℤ) (h : ReachCyc x) : ℕ :=
  ∑ i ∈ Finset.range (tau x h), wtI (Cint^[i] x)

theorem tau_cyc {x : ℤ} (h : ReachCyc x) (hx : x ∈ Cyc) : tau x h = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' h hx)

theorem Phi_cyc {x : ℤ} (h : ReachCyc x) (hx : x ∈ Cyc) : Phi x h = 0 := by
  simp [Phi, tau_cyc h hx]

theorem tau_step {x : ℤ} (h : ReachCyc x) (hx : x ∉ Cyc) : tau x h = tau (Cint x) (reachCyc_Cint h) + 1 := by
  classical
  have h2 : ∃ i, Cint^[i + 1] x ∈ Cyc := by
    obtain ⟨i, hi⟩ := h
    rcases i with _ | i
    · exact absurd hi hx
    · exact ⟨i, hi⟩
  have e1 : tau x h = Nat.find h2 + 1 := Nat.find_comp_succ h h2 hx
  have e2 : tau (Cint x) (reachCyc_Cint h) = Nat.find h2 := by
    unfold tau
    congr 1
  rw [e1, e2]

theorem Phi_step {x : ℤ} (h : ReachCyc x) (hx : x ∉ Cyc) :
    Phi x h = wtI x + Phi (Cint x) (reachCyc_Cint h) := by
  rw [Phi, Phi, tau_step h hx, Finset.sum_range_succ', add_comm]
  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]

theorem Phi_Cint_le {x : ℤ} (h : ReachCyc x) : Phi (Cint x) (reachCyc_Cint h) ≤ Phi x h := by
  by_cases hx : x ∈ Cyc
  · rw [Phi_cyc _ (Cint_mem_cyc hx)]; exact Nat.zero_le _
  · rw [Phi_step h hx]; omega

theorem Phi_le_step {x : ℤ} (h : ReachCyc x) : Phi x h ≤ wtI x + Phi (Cint x) (reachCyc_Cint h) := by
  by_cases hx : x ∈ Cyc
  · rw [Phi_cyc h hx]; exact Nat.zero_le _
  · rw [Phi_step h hx]

theorem cStepW_weight {m n : ℤ} {e : ℕ} (hs : CStepW m n e) : n = Cint m ∧ e = wtI m := by
  refine ⟨(cStep_iff m n).1 (cStepW_cStep hs).1, ?_⟩
  rcases hs with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩
  · simp [wtI]
  · have hk : (2 * k + 1) / 2 = k := by omega
    simp only [wtI, hk]

/-- **The potential is bounded by every weighted walk.** -/
theorem phi_le_of_wwithin {w : ℕ} {x : ℤ} (hw : WWithin w x) (h : ReachCyc x) : Phi x h ≤ w := by
  induction hw with
  | base => rw [Phi_cyc h (by simp [Cyc])]
  | mono _ ih => exact (ih h).trans (Nat.le_succ _)
  | @step w e y x' hy hadj ih =>
    rcases hadj with hs | hs
    · -- `x' = C(y)`
      obtain ⟨rfl, -⟩ := cStepW_weight hs
      have hyr : ReachCyc y := reachCyc_of_Cint h
      exact (Phi_Cint_le hyr).trans ((ih hyr).trans (Nat.le_add_right _ _))
    · -- `y = C(x')`
      obtain ⟨rfl, rfl⟩ := cStepW_weight hs
      have := ih (reachCyc_Cint h)
      have h2 := Phi_le_step h
      omega

/-- **`Φ(n) ≤ Δ(n)`.** -/
theorem phi_le_deltaW {n : ℤ} (hn : n ∈ compOne) : Phi n (reachCyc_of_mem hn) ≤ DeltaW n :=
  phi_le_of_wwithin (deltaW_spec ((exists_wwithin_iff n).2 hn)) _

/-! ### Digits -/

/-- `𝒮(n) = Σ_{i ≤ T(n)} (1 + ⌊log₃ n_i⌋)`: the total number of ternary digits along the trajectory. -/
noncomputable def digitsSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (collatzStop n + 1), (Nat.log 3 (collatz^[i] n) + 1)

theorem Cint_natCast (m : ℕ) : Cint (m : ℤ) = ((collatz m : ℕ) : ℤ) := by
  unfold Cint collatz
  by_cases h : m % 2 = 0
  · rw [if_pos (by omega), if_pos h]; push_cast; omega
  · rw [if_neg (by omega), if_neg h]; push_cast; ring

theorem Cint_iterate_natCast (i m : ℕ) : Cint^[i] (m : ℤ) = ((collatz^[i] m : ℕ) : ℤ) := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Cint_natCast, ih]

theorem collatz_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ collatz m := by
  unfold collatz; split_ifs <;> omega

theorem wtI_ge (m : ℕ) (hm : 3 ≤ m) : Nat.log 3 m + 1 ≤ wtI (m : ℤ) := by
  have hdiv : (m : ℤ) / 2 = ((m / 2 : ℕ) : ℤ) := by push_cast; omega
  have hl := lam3_ge_log ((m / 2 : ℕ) : ℤ) (by omega)
  rw [Int.natAbs_natCast] at hl
  have hlog : Nat.log 3 m ≤ Nat.log 3 (m / 2) + 1 := by
    have h1 : m ≤ m / 2 * 3 := by omega
    have h2 : Nat.log 3 m ≤ Nat.log 3 (m / 2 * 3) := Nat.log_mono_right h1
    rwa [Nat.log_mul_base (by norm_num) (by omega)] at h2
  have hpos : 1 ≤ Nat.log 3 m := Nat.log_pos (by norm_num) hm
  rw [wtI, hdiv]
  omega

/-- **`𝒮(n) ≤ Δ(n) + 6`.** -/
theorem digits_le_deltaW (n : ℕ) (h : ∃ k, collatz^[k] n = 1) : digitsSum n ≤ DeltaW n + 6 := by
  have hn : (n : ℤ) ∈ compOne := (natCast_mem_compOne_iff n).2 h
  have hr := reachCyc_of_mem hn
  have hΦ := phi_le_deltaW hn
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · obtain ⟨k, hk⟩ := h
      have : ∀ k, collatz^[k] 0 = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [this] at hk; omega
    · exact hp
  have hpos : ∀ i, 1 ≤ collatz^[i] n := by
    intro i; induction i with
    | zero => exact hn1
    | succ i ih => rw [Function.iterate_succ_apply']; exact collatz_pos ih
  set τ := tau (n : ℤ) hr with hτ
  set T := collatzStop n
  -- the orbit before `τ` avoids the cycle; at `τ` it is in the cycle
  have hbefore : ∀ i < τ, Cint^[i] (n : ℤ) ∉ Cyc := by
    classical
    intro i hi
    exact Nat.find_min hr hi
  have hat : Cint^[τ] (n : ℤ) ∈ Cyc := by
    classical
    exact Nat.find_spec hr
  have hτT : τ ≤ T := by
    classical
    refine Nat.find_min' hr ?_
    rw [Cint_iterate_natCast, collatzStop_spec h]
    simp [Cyc]
  have hTτ : T ≤ τ + 2 := by
    rw [Cint_iterate_natCast] at hat
    simp only [Cyc, Set.mem_insert_iff, Set.mem_singleton_iff] at hat
    have hc : ∀ j, collatz^[τ + j] n = collatz^[j] (collatz^[τ] n) := by
      intro j; rw [add_comm, Function.iterate_add_apply]
    rcases hat with h1 | h1 | h1
    · have : collatz^[τ] n = 1 := by exact_mod_cast h1
      exact (collatzStop_le this).trans (by omega)
    · have : collatz^[τ] n = 2 := by exact_mod_cast h1
      have h2 : collatz^[τ + 1] n = 1 := by rw [hc, this]; rfl
      exact (collatzStop_le h2).trans (by omega)
    · have : collatz^[τ] n = 4 := by exact_mod_cast h1
      have h2 : collatz^[τ + 2] n = 1 := by rw [hc, this]; rfl
      exact (collatzStop_le h2).trans (by omega)
  -- split the sum at `τ`
  have hsplit : digitsSum n = ∑ i ∈ Finset.range τ, (Nat.log 3 (collatz^[i] n) + 1) +
      ∑ i ∈ Finset.Ico τ (T + 1), (Nat.log 3 (collatz^[i] n) + 1) := by
    rw [digitsSum, Finset.sum_range_add_sum_Ico _ (by omega)]
  -- the head is dominated by `Φ`
  have hhead : ∑ i ∈ Finset.range τ, (Nat.log 3 (collatz^[i] n) + 1) ≤ Phi (n : ℤ) hr := by
    rw [Phi]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hnc := hbefore i hi'
    rw [Cint_iterate_natCast] at hnc ⊢
    have h3 : 3 ≤ collatz^[i] n := by
      have := hpos i
      simp only [Cyc, Set.mem_insert_iff, Set.mem_singleton_iff] at hnc
      omega
    exact wtI_ge _ h3
  -- the tail has at most three terms, each at most `2`
  have htail : ∑ i ∈ Finset.Ico τ (T + 1), (Nat.log 3 (collatz^[i] n) + 1) ≤ 6 := by
    have hterm : ∀ i ∈ Finset.Ico τ (T + 1), Nat.log 3 (collatz^[i] n) + 1 ≤ 2 := by
      intro i hi
      have hi' := Finset.mem_Ico.1 hi
      have hcyc : Cint^[i] (n : ℤ) ∈ Cyc := by
        have : i = τ + (i - τ) := by omega
        rw [this, add_comm, Function.iterate_add_apply]
        clear this
        induction (i - τ) with
        | zero => exact hat
        | succ j ih => rw [Function.iterate_succ_apply']; exact Cint_mem_cyc ih
      rw [Cint_iterate_natCast] at hcyc
      simp only [Cyc, Set.mem_insert_iff, Set.mem_singleton_iff] at hcyc
      have hle : collatz^[i] n ≤ 4 := by
        rcases hcyc with h1 | h1 | h1 <;> (have := h1; omega)
      have : Nat.log 3 (collatz^[i] n) ≤ 1 := by
        calc Nat.log 3 (collatz^[i] n) ≤ Nat.log 3 4 := Nat.log_mono_right hle
          _ = 1 := by decide
      omega
    calc ∑ i ∈ Finset.Ico τ (T + 1), (Nat.log 3 (collatz^[i] n) + 1)
        ≤ ∑ _i ∈ Finset.Ico τ (T + 1), 2 := Finset.sum_le_sum hterm
      _ = 2 * (T + 1 - τ) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
      _ ≤ 6 := by omega
  rw [hsplit]
  omega

/-- **Digit complexity bounds the mutation distance**, from the band count: `8 𝒮(n) ≤ d + 44`. -/
theorem tern_distance_digits_of_band (hB : BandLower) (n : ℕ) (h : ∃ k, collatz^[k] n = 1)
    (ks : List (Fin 620)) (π : Equiv.Perm (Fin 620)) (hw : mutateSeq ks srcT = relabel π (tgtT n)) :
    8 * digitsSum n ≤ ks.length + 44 := by
  have h1 := tern_distance_lower_of_band hB n h ks π hw
  have h2 := digits_le_deltaW n h
  omega

end Collatz.Tern
