import QuiverMutation.Checker
import QuiverMutation.Axioms.Claims

/-!
# Mutation-acyclicity is decidable

Writeup Theorem D, in the following form. `decideMA` is an explicit, computable Lean function: it
searches all certificates whose entries are bounded by `certBound n (maxAbs B)` and runs the
checker on each. It is hopelessly slow, but it is a decision procedure:

* a `true` answer is correct by Theorem A (axioms `speyerThomas`, `exchange_eq_cT_mul_mul_c`);
* a mutation-acyclic quiver gets the answer `true` by the claim `smallSeed` (writeup Theorem D)
  together with the "only if" half of `speyerThomas`, `exchange_eq_cT_mul_mul_c` and
  `realRoot_nonneg_or_nonpos` (completeness of the checker).

The practical decision procedure is Algorithm 1 of the writeup (`mutation_acyclic.py`). Its
`YES` answers can be checked in Lean with `Certificate.check` (see `Examples.lean`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The integers in `[-K, K]` (computably). -/
def intBox (K : ℕ) : Finset ℤ := ((List.range (2 * K + 1)).map fun i : ℕ => (i : ℤ) - K).toFinset

lemma mem_intBox {K : ℕ} {x : ℤ} : x ∈ intBox K ↔ |x| ≤ K := by
  simp only [intBox, List.mem_toFinset, List.mem_map, List.mem_range, abs_le]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(x + K).toNat, by omega, by omega⟩

/-- Integer matrices with entries in `[-K, K]`. -/
def matBox (n K : ℕ) : Finset (Fin n → Fin n → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => intBox K

lemma mem_matBox {K : ℕ} {M : Fin n → Fin n → ℤ} : M ∈ matBox n K ↔ ∀ i j, |M i j| ≤ K := by
  simp [matBox, Fintype.mem_piFinset, mem_intBox]

/-- Is there a certificate for `B` with entries in `[-K, K]`? -/
def certSearch (K : ℕ) (B : Mat n) : Bool :=
  decide (∃ B0 ∈ matBox n K, ∃ r ∈ matBox n K,
    ∃ σ : Equiv.Perm (Fin n), (Certificate.mk B0 r σ).check B = true)

/-- The decision procedure: search all certificates with entries bounded by `certBound`. -/
def decideMA (B : Mat n) : Bool := certSearch (certBound n (maxAbs B)) B

/-- Soundness of the search, for any box: uses only `speyerThomas` and
`exchange_eq_cT_mul_mul_c`. -/
theorem mutationAcyclic_of_certSearch {K : ℕ} {B : Mat n} (h : certSearch K B = true) :
    MutationAcyclic B := by
  simp only [certSearch, decide_eq_true_eq] at h
  obtain ⟨B0, -, r, -, σ, hc⟩ := h
  exact Certificate.mutationAcyclic_of_check hc

theorem mutationAcyclic_of_decideMA {B : Mat n} (h : decideMA B = true) : MutationAcyclic B :=
  mutationAcyclic_of_certSearch h

/-- A mutation-acyclic quiver has a valid certificate with entries bounded by `certBound`. -/
theorem exists_small_certificate {B : Mat n} (hB : IsSkew B) (h : MutationAcyclic B) :
    ∃ c : Certificate n, c.Valid B ∧ c.B0 ∈ matBox n (certBound n (maxAbs B)) ∧
      c.r ∈ matBox n (certBound n (maxAbs B)) := by
  obtain ⟨B0, ks, π, hskew, hup, hB0, hks, hC⟩ := smallSeed B hB h
  set t := seedOf B0 ks
  obtain ⟨hroots, hob, τ, hpos, hcox⟩ :=
    (speyerThomas B0 hskew hup t.cvec).1 ⟨ks, 1, fun a => rfl⟩
  have hNZ := exchange_eq_cT_mul_mul_c B0 hskew hup ks
  refine ⟨⟨B0, t.cvec ∘ τ, τ.trans π⟩, ⟨hskew, hup, fun a => hroots (τ a), ?_, hpos, hcox, ?_⟩,
    mem_matBox.2 hB0, mem_matBox.2 fun i j => hC j (τ i)⟩
  · intro a b hab
    exact hob (τ a) (τ b) (τ.injective.ne hab)
  · intro a b
    have := congrFun (congrFun hNZ (τ a)) (τ b)
    rw [transpose_mul_mul_apply] at this
    change B (π (τ a)) (π (τ b)) = _
    rw [← relabel_apply π B, ← hks, ← seedOf_B]
    exact this

/-- **Theorem D (decidability).** For skew-symmetric `B`, `decideMA B = true` if and only if `B`
is mutation-acyclic. -/
theorem decideMA_iff {B : Mat n} (hB : IsSkew B) : decideMA B = true ↔ MutationAcyclic B := by
  refine ⟨mutationAcyclic_of_decideMA, fun h => ?_⟩
  obtain ⟨c, hc, hB0, hr⟩ := exists_small_certificate hB h
  simp only [decideMA, certSearch, decide_eq_true_eq]
  exact ⟨c.B0, hB0, c.r, hr, c.σ, Certificate.check_complete hc⟩

end QuiverMutation
