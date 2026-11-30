import QuiverMutation.UserImpl.ZEmptyBound
import QuiverMutation.UserImpl.ZEmptyCPlus
import QuiverMutation.UserImpl.InfRun

/-!
# WP7: the regime `Z = ∅` is caught by Pair and Flip

`TERMINATION-LEAN-BLUEPRINT.md` WP7. Along an infinite run of the adjacent program through visited families,
with heights `≥ 0` everywhere and `≥ c > 0` from some time on, if Pair and Flip never fire then:
* the Gram matrices take finitely many values (`zempty_gram_finite`, from `pchain_bounded`);
* this contradicts Theorem C⁺ (`cplus`) at the beacon `beaconOfR U s v₊ v₋` (`zempty_caught`).
Genericity of the beacon is not used.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **Bounded Gram.** With Pair and Flip silent and heights eventually `≥ c > 0`, the Gram matrices of an
infinite run take finitely many values. -/
theorem zempty_gram_finite {U : Mat n} {ψ : Fin n → ℝ} {Γ : ℕ → Fin n → Vec n}
    (hgram : ∀ t, IsUnitri (gram U (Γ t))) (hnn : ∀ t k, 0 ≤ ev ψ (Γ t k))
    {c : ℝ} (hc : 0 < c) {T : ℕ} (hT : ∀ t, T ≤ t → ∀ k, c ≤ ev ψ (Γ t k))
    (hsil : ∀ t, ¬ PairFires U ψ (Γ t) ∧ ¬ FlipFires U ψ (Γ t))
    (hsucc : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1))) :
    (Set.range fun t => gram U (Γ t)).Finite := by
  obtain ⟨Q, s, p, hch⟩ := particle_chain hsucc hgram fun t => (hsil t).2
  obtain ⟨T₁, B, hB⟩ := pchain_bounded hch (fun t k => hnn t (Q t k)) hc (fun t ht k => hT t ht (Q t k))
    (fun t a b hab => pair_particles (hsil t).1 (Q t) hab)
  set E : ℕ := ⌈max 1 B⌉₊
  have hE1 : (1 : ℝ) ≤ E := (le_max_left 1 B).trans (Nat.le_ceil _)
  have hEB : B ≤ E := (le_max_right 1 B).trans (Nat.le_ceil _)
  -- late Gram matrices have bounded entries
  have hlate : ∀ t, T₁ ≤ t → EntriesLe E (fun a b => gram U (Γ t) a b) := by
    intro t ht a b
    show |AdjDescent.gram U (Γ t) a b| ≤ (E : ℤ)
    rcases lt_trichotomy a b with hab | rfl | hab
    · have h0 : bil U (Γ t b) (Γ t a) = 0 := by
        have := (hgram t).lower b a hab; rwa [AdjDescent.gram_apply] at this
      have hA : gram U (Γ t) a b = bil (U + Uᵀ) (Γ t a) (Γ t b) := by
        rw [AdjDescent.gram_apply, AdjDescent.bil_add_transpose, h0, add_zero]
      have hne : (Q t).symm a ≠ (Q t).symm b := fun e => hab.ne ((Q t).symm.injective e)
      have h1 := hB t ht ((Q t).symm a) ((Q t).symm b) hne
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      rw [hA]
      have : ((|bil (U + Uᵀ) (Γ t a) (Γ t b)| : ℤ) : ℝ) ≤ (E : ℝ) := by
        rw [Int.cast_abs]; linarith
      exact_mod_cast this
    · have := (hgram t).diag a
      rw [this]; simp only [abs_one]; exact_mod_cast hE1
    · have := (hgram t).lower a b hab
      rw [this]; simp
  refine ((Finset.range T₁).image fun t => gram U (Γ t)).finite_toSet.union
    ((entriesLe_finite E).image fun C => Matrix.of C) |>.subset ?_
  rintro _ ⟨t, rfl⟩
  rcases lt_or_ge t T₁ with ht | ht
  · left; simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]; exact ⟨t, ht, rfl⟩
  · right; exact ⟨fun a b => gram U (Γ t) a b, hlate t ht, by ext a b; rfl⟩

/-- **WP7: `Z = ∅` is caught by Pair and Flip.** There is no infinite run of the adjacent program at the beacon
`beaconOfR U s v₊ v₋` (`s > 0`) through visited families, with heights `≥ 0`, eventually `≥ c > 0`, on which
Pair and Flip never fire. -/
theorem zempty_caught {U : Mat n} (hU : IsUnitri U) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm)
    (hsp : ∀ w, w ᵥ* coxR U = lp • w → ∃ a : ℝ, w = a • vp)
    (hsm : ∀ w, w ᵥ* coxR U = lm • w → ∃ a : ℝ, w = a • vm)
    (hlp : lp ^ 2 ≠ 1) (hlm : lm ^ 2 ≠ 1) {s : ℝ} (hs : 0 < s) {ψ : Fin n → ℝ}
    (hψ : ψ = beaconOfR U s vp vm) {Γ : ℕ → Fin n → Vec n}
    (_hrun : InfRun.IsRun (U + Uᵀ) ψ Γ) (hvis : ∀ t, Visited U ψ (Γ t))
    (hnn : ∀ t k, 0 ≤ ev ψ (Γ t k))
    (hc : ∃ c : ℝ, 0 < c ∧ ∃ T, ∀ t, T ≤ t → ∀ k, c ≤ ev ψ (Γ t k))
    (hsil : ∀ t, ¬ PairFires U ψ (Γ t) ∧ ¬ FlipFires U ψ (Γ t))
    (hsucc : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1))) : False := by
  have hgram : ∀ t, IsUnitri (gram U (Γ t)) := fun t => ((hvis t).reach hU).2
  obtain ⟨c, hc0, T, hT⟩ := hc
  exact cplus hU he hsp hsm hlp hlm hs hψ hsucc hgram hnn
    (zempty_gram_finite hgram hnn hc0 hT hsil hsucc)

end QuiverMutation.UserImpl
