import QuiverMutation.Collatz.Map

/-!
# Collatz distance and stopping time (milestone D2)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §3.

* `CAdj`: undirected adjacency of the Collatz graph on `ℤ` (`CStep m n` means `n = C(m)`);
* `Within ℓ n`: `n` is at undirected distance `≤ ℓ` from `1`; `ball ρ = {n | Within ρ n}`; `Within` is monotone in
  `ℓ` and each adjacency costs one;
* `exists_within_iff : (∃ ℓ, Within ℓ n) ↔ n ∈ compOne`;
* `cdist n` (`δ(n)`, the undirected distance to `1`) and `collatzStop n` (`T(n)`, the stopping time);
* **`cdist_le_collatzStop`** (`δ ≤ T`) and **`collatzStop_le_cdist_succ`** (`T ≤ δ + 1`).

`T ≤ δ + 1` uses the invariant "some natural `p = n` reaches `1` in at most `ℓ + 1` steps", which survives
every edge: a forward edge `n → C(n)` costs one step less, unless `n = 1` (then `C(1) = 4` reaches `1` in two
steps), and a backward edge costs one step more.
-/

namespace Collatz

/-- Undirected adjacency. -/
def CAdj (m n : ℤ) : Prop := CStep m n ∨ CStep n m

/-- `n` is at undirected distance at most `ℓ` from `1`. -/
inductive Within : ℕ → ℤ → Prop
  | base : Within 0 1
  | mono {ℓ : ℕ} {n : ℤ} : Within ℓ n → Within (ℓ + 1) n
  | step {ℓ : ℕ} {n n' : ℤ} : Within ℓ n → CAdj n n' → Within (ℓ + 1) n'

/-- The ball of radius `ρ` around `1`. -/
def ball (ρ : ℕ) : Set ℤ := {n | Within ρ n}

theorem Within.le {ℓ ℓ' : ℕ} {n : ℤ} (h : Within ℓ n) (hle : ℓ ≤ ℓ') : Within ℓ' n := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem ball_mono {ρ ρ' : ℕ} (h : ρ ≤ ρ') : ball ρ ⊆ ball ρ' := fun _ hn => Within.le hn h

theorem ball_adj {ρ : ℕ} {n n' : ℤ} (hn : n ∈ ball ρ) (h : CAdj n n') : n' ∈ ball (ρ + 1) :=
  Within.step hn h

theorem one_mem_ball (ρ : ℕ) : (1 : ℤ) ∈ ball ρ := Within.le Within.base (Nat.zero_le ρ)

/-- Finite distance is membership in the component of `1`. -/
theorem exists_within_iff (n : ℤ) : (∃ ℓ, Within ℓ n) ↔ n ∈ compOne := by
  have key : ∀ a b : ℤ, Relation.EqvGen CStep a b → ((∃ ℓ, Within ℓ a) ↔ ∃ ℓ, Within ℓ b) := by
    intro a b h
    induction h with
    | rel a b hab =>
      exact ⟨fun ⟨ℓ, hl⟩ => ⟨ℓ + 1, hl.step (Or.inl hab)⟩, fun ⟨ℓ, hl⟩ => ⟨ℓ + 1, hl.step (Or.inr hab)⟩⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  constructor
  · rintro ⟨ℓ, h⟩
    induction h with
    | base => exact one_mem_compOne
    | mono _ ih => exact ih
    | step _ hadj ih =>
      rcases hadj with h | h
      · exact (mem_compOne_of_step h).1 ih
      · exact (mem_compOne_of_step h).2 ih
  · intro h
    exact (key n 1 h).2 ⟨0, Within.base⟩

/-! ### Distance and stopping time -/

open Classical in
/-- `δ(n)`: the undirected distance from `n` to `1` (`0` off the component of `1`). -/
noncomputable def cdist (n : ℤ) : ℕ := if h : ∃ ℓ, Within ℓ n then Nat.find h else 0

open Classical in
/-- `T(n)`: the Collatz stopping time (`0` if the orbit never reaches `1`). -/
noncomputable def collatzStop (n : ℕ) : ℕ := if h : ∃ k, collatz^[k] n = 1 then Nat.find h else 0

theorem within_cdist {n : ℤ} (h : ∃ ℓ, Within ℓ n) : Within (cdist n) n := by
  classical
  rw [cdist, dif_pos h]
  exact Nat.find_spec h

theorem cdist_le {ℓ : ℕ} {n : ℤ} (h : Within ℓ n) : cdist n ≤ ℓ := by
  classical
  rw [cdist, dif_pos ⟨ℓ, h⟩]
  exact Nat.find_min' _ h

theorem collatzStop_spec {n : ℕ} (h : ∃ k, collatz^[k] n = 1) : collatz^[collatzStop n] n = 1 := by
  classical
  rw [collatzStop, dif_pos h]
  exact Nat.find_spec h

theorem collatzStop_le {n k : ℕ} (h : collatz^[k] n = 1) : collatzStop n ≤ k := by
  classical
  rw [collatzStop, dif_pos ⟨k, h⟩]
  exact Nat.find_min' _ h

/-- A trajectory is a path. -/
theorem within_of_iterate : ∀ (k p : ℕ), collatz^[k] p = 1 → Within k (p : ℤ)
  | 0, p, h => by
    simp only [Function.iterate_zero, id] at h
    subst h
    exact Within.base
  | k + 1, p, h => by
    rw [Function.iterate_succ_apply] at h
    exact (within_of_iterate k (collatz p) h).step (Or.inr (cstep_collatz p))

/-- `CStep` out of a natural number is the Collatz map. -/
theorem cstep_nat {p : ℕ} {n : ℤ} (h : CStep (p : ℤ) n) : n = (collatz p : ℤ) := by
  rcases h with h | ⟨k, h1, h2⟩
  · have hp : p % 2 = 0 := by omega
    rw [collatz_of_even hp]; omega
  · have hp : p % 2 = 1 := by omega
    rw [collatz_of_odd hp]; push_cast; omega

/-- `CStep` into a natural number comes from a natural number. -/
theorem cstep_into_nat {m : ℤ} {p : ℕ} (h : CStep m (p : ℤ)) : ∃ q : ℕ, (q : ℤ) = m ∧ collatz q = p := by
  rcases h with h | ⟨k, h1, h2⟩
  · refine ⟨2 * p, by push_cast; omega, ?_⟩
    rw [collatz_of_even (by omega)]; omega
  · refine ⟨(m.toNat), by omega, ?_⟩
    have hq : m.toNat % 2 = 1 := by omega
    rw [collatz_of_odd hq]; omega

/-- **The invariant**: within distance `ℓ`, some natural `p = n` reaches `1` in at most `ℓ + 1` steps. -/
theorem iterate_of_within {ℓ : ℕ} {n : ℤ} (h : Within ℓ n) :
    ∃ p : ℕ, (p : ℤ) = n ∧ ∃ k, k ≤ ℓ + 1 ∧ collatz^[k] p = 1 := by
  induction h with
  | base => exact ⟨1, rfl, 0, by omega, rfl⟩
  | mono _ ih =>
    obtain ⟨p, hp, k, hk, hit⟩ := ih
    exact ⟨p, hp, k, by omega, hit⟩
  | @step ℓ n n' _ hadj ih =>
    obtain ⟨p, rfl, k, hk, hit⟩ := ih
    rcases hadj with h | h
    · -- forward edge `n' = C(p)`
      rw [cstep_nat h]
      rcases k with _ | k
      · simp only [Function.iterate_zero, id] at hit
        subst hit
        refine ⟨collatz 1, rfl, 2, by omega, ?_⟩
        decide
      · rw [Function.iterate_succ_apply] at hit
        exact ⟨collatz p, rfl, k, by omega, hit⟩
    · -- backward edge `C(n') = p`
      obtain ⟨q, rfl, hq⟩ := cstep_into_nat h
      refine ⟨q, rfl, k + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply, hq, hit]

/-- **`δ(n) ≤ T(n)`.** -/
theorem cdist_le_collatzStop {n : ℕ} (h : ∃ k, collatz^[k] n = 1) : cdist n ≤ collatzStop n :=
  cdist_le (within_of_iterate _ n (collatzStop_spec h))

/-- **`T(n) ≤ δ(n) + 1`.** -/
theorem collatzStop_le_cdist_succ {n : ℕ} (h : ∃ k, collatz^[k] n = 1) : collatzStop n ≤ cdist n + 1 := by
  have hw : ∃ ℓ, Within ℓ (n : ℤ) := ⟨_, within_of_iterate _ n (collatzStop_spec h)⟩
  obtain ⟨p, hp, k, hk, hit⟩ := iterate_of_within (within_cdist hw)
  have : p = n := by exact_mod_cast hp
  subst this
  exact (collatzStop_le hit).trans hk

/-- The ball membership of the natural numbers that reach `1`. -/
theorem mem_ball_cdist {n : ℕ} (h : ∃ k, collatz^[k] n = 1) : (n : ℤ) ∈ ball (cdist n) :=
  within_cdist ⟨_, within_of_iterate _ n (collatzStop_spec h)⟩

end Collatz
