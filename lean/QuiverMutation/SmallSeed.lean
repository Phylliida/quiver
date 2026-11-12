import QuiverMutation.SmallWild
import QuiverMutation.SmallFinite

/-!
# Small seeds (formerly the axiom `smallSeed`)

A mutation-acyclic quiver `B` is, up to relabelling, the exchange matrix of a seed of the cluster
pattern of an upper labelled acyclic quiver `B⁰`, with `B⁰` and the `C`-matrix of the seed bounded
in terms of `n` and `β = max |b_ij|`. Connected case: the wild case is `wild_small` (via
Speyer–Thomas), the Dynkin/affine case is `smallSeed_finite`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma isSkew_relabel {B : Mat n} (hB : IsSkew B) (σ : Equiv.Perm (Fin n)) : IsSkew (relabel σ B) :=
  fun i j => hB (σ i) (σ j)

/-- From mutation-acyclicity to an acyclic initial quiver. -/
lemma exists_acyclic_seed {B : Mat n} (hB : IsSkew B) (h : MutationAcyclic B) :
    ∃ (Q0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), IsSkew Q0 ∧ UpperLabelled Q0 ∧
      mutateSeq ks Q0 = relabel π B ∧ MutEquiv B Q0 := by
  obtain ⟨ks0, σ0, hup0⟩ := h
  set Q0 := relabel σ0 (mutateSeq ks0 B)
  have hmut : MutEquiv B Q0 := ⟨ks0, σ0.symm, (relabel_symm σ0 _).symm⟩
  obtain ⟨ks, π, hks⟩ := hmut.symm
  exact ⟨Q0, ks, π, isSkew_relabel (mutateSeq_isSkew ks0 hB) σ0, hup0, hks, hmut⟩

/-- **Small seeds, connected case.** -/
theorem smallSeed_connected {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (h : MutationAcyclic B) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) :
    ∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
      IsSkew B0 ∧ UpperLabelled B0 ∧ (∀ i j, (|B0 i j| : ℝ) ≤ max (wT n β : ℝ) 2) ∧
      mutateSeq ks B0 = relabel π B ∧
      ∀ i j, (|(seedOf B0 ks).C i j| : ℝ) ≤ max (wR n β) ((3 ^ (5 ^ (n * n)) : ℕ) : ℝ) := by
  obtain ⟨Q0, ks, π, hQskew, hQup, hks, ks0, σ0, hmut⟩ := exists_acyclic_seed hB h
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn hmut
  by_cases hw : IsWild Q0
  · obtain ⟨sd0⟩ := spectralData_nonempty hQskew hQup hQconn hw
    obtain ⟨D⟩ := derivedModel_nonempty hQskew hQup hQconn hw
    obtain ⟨c, hc, hB0, hr⟩ := D.wild_small hQskew hQup hQconn hw hks sd0 hB hβ
    obtain ⟨ks', π', hks', hC⟩ := hc.exists_seed_C
    refine ⟨c.B0, ks', π', hc.skew, hc.upper, fun i j => ?_, hks', fun i j => ?_⟩
    · have := hB0 i j
      exact le_trans (by exact_mod_cast this) (le_max_left _ _)
    · obtain ⟨a, ha⟩ := hC i j
      rw [ha]; exact (hr a i).trans (le_max_left _ _)
  · obtain ⟨ks', hQ2, hks', hC⟩ := smallSeed_finite hQskew hQup hQconn hw hks
    refine ⟨Q0, ks', π, hQskew, hQup, fun i j => ?_, hks', fun i j => ?_⟩
    · have := hQ2 i j
      exact le_trans (by exact_mod_cast this) (le_max_right _ _)
    · have := hC i j
      exact le_trans (by exact_mod_cast this) (le_max_right _ _)

end QuiverMutation
