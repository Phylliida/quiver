import QuiverMutation.UserImpl.ZEmptyFrame
import QuiverMutation.UserImpl.RulesFlip

/-!
# Particles of an infinite run (WP7, bounded Gram, part 1)

A move of the adjacent program reorders the family and replaces the mover. Following each vector through the
reorderings gives a *particle chain* `Φ t = Γ t ∘ Q t` (particles are indexed by `Fin n`), in which a step only
replaces the mover particle `s t`, using the pivot particle `p t` (`PChain`). The rule Flip, evaluated at the
selected move, becomes a statement about the mover, the pivot and the other particles (`PChain.flip`).

* `step_data`: one `adjStep` in this form, from a family with unitriangular Gram matrix where Flip is silent;
* `particle_chain`: the particle chain of an infinite run.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- A particle chain: at time `t` the mover particle `s t` is replaced by the normalization of
`Φ s − α Φ p`, `α = A(Φ s, Φ p) > 0`, `A = U + Uᵀ`; the height of the mover drops; all vectors have `χ = 1`; and
the rule Flip is silent at every step. -/
structure PChain (U : Mat n) (ψ : Fin n → ℝ) (Φ : ℕ → Fin n → Vec n) (s p : ℕ → Fin n) : Prop where
  ne : ∀ t, s t ≠ p t
  apos : ∀ t, 0 < bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t))
  dec : ∀ t, |ev ψ (Φ t (s t)) - bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) * ev ψ (Φ t (p t))| <
    ev ψ (Φ t (s t))
  next : ∀ t, Φ (t + 1) = Function.update (Φ t) (s t)
    (normalize ψ (Φ t (s t) - bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) • Φ t (p t)))
  diag : ∀ t k, bil (U + Uᵀ) (Φ t k) (Φ t k) = 2
  flip : ∀ t, ev ψ (Φ t (s t) - bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) • Φ t (p t)) < 0 →
    2 ≤ bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) → ∀ k, k ≠ s t → k ≠ p t →
    bil (U + Uᵀ) (Φ t (p t)) (Φ t k) ≤ -2 →
    bil (U + Uᵀ) (2 • Φ t (s t) - bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) • Φ t (p t)) (Φ t (p t) + Φ t k) ≤ 0

lemma bilA_symm (U : Mat n) (x y : Vec n) : bil (U + Uᵀ) x y = bil (U + Uᵀ) y x := by
  rw [AdjDescent.bil_add_transpose, AdjDescent.bil_add_transpose, add_comm]

lemma bilA_self {U : Mat n} {x : Vec n} (h : bil U x x = 1) : bil (U + Uᵀ) x x = 2 := by
  rw [AdjDescent.bil_add_transpose, h]; rfl

/-- **One step**, in the form used by the particle chain. -/
theorem step_data {U : Mat n} {ψ : Fin n → ℝ} {C C' : Fin n → Vec n} (hg : IsUnitri (gram U C))
    {ab : Fin n × Fin n} (h : adjStep U ψ C = some (ab, C')) (hfl : ¬ FlipFires U ψ C) :
    ∃ (ρ : Equiv.Perm (Fin n)) (k₀ i j : Fin n), i ≠ j ∧ ρ k₀ = i ∧
      0 < bil (U + Uᵀ) (C i) (C j) ∧
      |ev ψ (C i) - bil (U + Uᵀ) (C i) (C j) * ev ψ (C j)| < ev ψ (C i) ∧
      C' = Function.update (C ∘ ρ) k₀ (normalize ψ (C i - bil (U + Uᵀ) (C i) (C j) • C j)) ∧
      (ev ψ (C i - bil (U + Uᵀ) (C i) (C j) • C j) < 0 → 2 ≤ bil (U + Uᵀ) (C i) (C j) →
        ∀ k, k ≠ i → k ≠ j → bil (U + Uᵀ) (C j) (C k) ≤ -2 →
        bil (U + Uᵀ) (2 • C i - bil (U + Uᵀ) (C i) (C j) • C j) (C j + C k) ≤ 0) := by
  classical
  unfold adjStep at h
  obtain ⟨mv, hfind, hme⟩ := Option.map_eq_some_iff.1 h
  have htest : AdjTest U ψ C mv := by
    have h1 := List.find?_some hfind
    simpa using h1
  simp only [Prod.mk.injEq] at hme
  obtain ⟨-, hC'⟩ := hme
  obtain ⟨ρ, k₀, k', hkk, hρk₀, hρk', hres⟩ := adjResult_update (ψ := ψ) htest.2.1
  have hab : mv.1 < mv.2.1 := htest.2.1.1
  -- `A(m, p) = α`
  have h0 : bil U (C mv.2.1) (C mv.1) = 0 := by
    have := hg.lower mv.2.1 mv.1 hab; rwa [gram_apply] at this
  have hA : bil (U + Uᵀ) (C (movedOf mv)) (C (pivotOf mv)) = adjGram U C mv.1 mv.2.1 := by
    rw [adjGram_apply, AdjDescent.bil_add_transpose]
    unfold movedOf pivotOf; split_ifs
    · rw [h0, zero_add]
    · rw [h0, add_zero]
  have hhur : hurVec U C mv = C (movedOf mv) - bil (U + Uᵀ) (C (movedOf mv)) (C (pivotOf mv)) •
      C (pivotOf mv) := by rw [hA]; rfl
  refine ⟨ρ, k₀, movedOf mv, pivotOf mv, ?_, hρk₀, ?_, ?_, ?_, ?_⟩
  · rw [← hρk₀, ← hρk']; exact fun e => hkk (ρ.injective e)
  · rw [hA]; exact htest.1
  · have := htest.2.2
    rw [hhur, ev_sub_smul] at this; exact this
  · rw [← hC', hres, hhur]
  · intro hneg h2 k hki hkj hk
    by_contra hpos
    push Not at hpos
    refine hfl ⟨mv, hfind, by rw [hhur]; exact hneg, by rw [← hA]; exact h2, k, hki, hkj, hk, ?_⟩
    rw [← hA]; exact hpos

/-- **The particle chain of an infinite run.** -/
theorem particle_chain {U : Mat n} {ψ : Fin n → ℝ} {Γ : ℕ → Fin n → Vec n}
    (hrun : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1)))
    (hgram : ∀ t, IsUnitri (gram U (Γ t))) (hfl : ∀ t, ¬ FlipFires U ψ (Γ t)) :
    ∃ (Q : ℕ → Equiv.Perm (Fin n)) (s p : ℕ → Fin n), PChain U ψ (fun t => Γ t ∘ Q t) s p := by
  have hd : ∀ t, ∃ (ρ : Equiv.Perm (Fin n)) (k₀ i j : Fin n), i ≠ j ∧ ρ k₀ = i ∧
      0 < bil (U + Uᵀ) (Γ t i) (Γ t j) ∧
      |ev ψ (Γ t i) - bil (U + Uᵀ) (Γ t i) (Γ t j) * ev ψ (Γ t j)| < ev ψ (Γ t i) ∧
      Γ (t + 1) = Function.update (Γ t ∘ ρ) k₀
        (normalize ψ (Γ t i - bil (U + Uᵀ) (Γ t i) (Γ t j) • Γ t j)) ∧
      (ev ψ (Γ t i - bil (U + Uᵀ) (Γ t i) (Γ t j) • Γ t j) < 0 → 2 ≤ bil (U + Uᵀ) (Γ t i) (Γ t j) →
        ∀ k, k ≠ i → k ≠ j → bil (U + Uᵀ) (Γ t j) (Γ t k) ≤ -2 →
        bil (U + Uᵀ) (2 • Γ t i - bil (U + Uᵀ) (Γ t i) (Γ t j) • Γ t j) (Γ t j + Γ t k) ≤ 0) :=
    fun t => by
      obtain ⟨ab, hab⟩ := hrun t
      exact step_data (hgram t) hab (hfl t)
  choose ρ k₀ i j hij hρ hα hdec hnext hflip using hd
  let Q : ℕ → Equiv.Perm (Fin n) := fun t => Nat.rec 1 (fun t Qt => Qt.trans (ρ t).symm) t
  have hQ : ∀ t, Q (t + 1) = (Q t).trans (ρ t).symm := fun t => rfl
  refine ⟨Q, fun t => (Q t).symm (i t), fun t => (Q t).symm (j t), ?_⟩
  have hΦ : ∀ t (k : Fin n), (Γ t ∘ Q t) ((Q t).symm k) = Γ t k := fun t k => by simp
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t k => ?_, fun t => ?_⟩
  · exact fun e => hij t ((Q t).symm.injective e)
  · rw [hΦ, hΦ]; exact hα t
  · rw [hΦ, hΦ]; exact hdec t
  · rw [hΦ, hΦ]
    funext x
    simp only [Function.comp_apply, hQ, Equiv.trans_apply]
    rw [hnext t]
    by_cases hx : x = (Q t).symm (i t)
    · subst hx
      have : (ρ t).symm (i t) = k₀ t := by rw [← hρ t]; simp
      rw [Equiv.apply_symm_apply, this, Function.update_self, Function.update_self]
    · have hne : (ρ t).symm (Q t x) ≠ k₀ t := by
        intro e
        apply hx
        rw [← hρ t, ← e]; simp
      rw [Function.update_of_ne hne, Function.update_of_ne hx]
      simp
  · refine bilA_self ?_
    have := (hgram t).diag (Q t k)
    rw [AdjDescent.gram_apply] at this; exact this
  · intro hneg h2 k hks hkp hk
    simp only [hΦ] at hneg h2 hk ⊢
    simp only [Function.comp_apply] at hk ⊢
    exact hflip t hneg h2 (Q t k) (fun e => hks (by rw [← e]; simp)) (fun e => hkp (by rw [← e]; simp)) hk

/-- Rule Pair, silent at every family, in particle form. -/
lemma pair_particles {U : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n} (h : ¬ PairFires U ψ C)
    (Q : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    0 < ev ψ (C (Q a)) ^ 2 + ev ψ (C (Q b)) ^ 2 -
      bil (U + Uᵀ) (C (Q a)) (C (Q b)) * ev ψ (C (Q a)) * ev ψ (C (Q b)) := by
  by_contra hle
  push Not at hle
  exact h ⟨Q a, Q b, fun e => hab (Q.injective e), hle⟩

end QuiverMutation.UserImpl
