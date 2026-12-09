import QuiverMutation.CMatDichotomy.SeedRE

/-!
# The C-matrix dichotomy (generic form)

`docs/formalization-survey/misc/PLAN.md`; source: `docs/kernel-descent/FLAT-DECIDABILITY.md` (queue item 1,
"¬(seed membership decidable ∧ C-matrices computably bounded)"), wiki `DECIDABILITY.md`.

Fix `B₀ : Mat n` whose mutation class is undecidable. Principal-coefficient seed membership
("is `(B; C)` a seed of `B₀` with principal coefficients?") is r.e. (`rePred_isPrincipalSeed`). The theorem:
it is **not both** decidable **and** accompanied by a computable bound on the C-matrices needed, i.e. a computable
`f : Mat n → ℕ` such that every exchange matrix `B` of the pattern occurs in some seed `(B; C)` with all
`|c_ij| ≤ f B` (`CMatBoundedBy`). The bound may be any computable function of the whole matrix `B`, so this covers
bounds in `matSize B` or in the largest entry, and any computable choice `B ↦ C`.

*Proof.* With both, `B ∼ B₀` iff some relabelling `B_π` and some `C` in the box `|c_ij| ≤ f B_π` give a seed
`(B_π; C)`: a finite search, so the class would be decidable.

Main results: **`cmat_dichotomy`** (labelled seeds), **`cmat_dichotomy_upTo`** (seeds up to relabelling, i.e. the
exchange graph proper), and the r.e. companions `cmat_dichotomy_re`, `cmat_dichotomy_upTo_re`.
No sign-coherence is used.
-/

namespace CMatDichotomy

open QuiverMutation Tang KDesc

variable {n : ℕ}

/-- **The C-matrices of `B₀` are bounded by `f`**: every exchange matrix `B = mutateSeq ks B₀` of the
principal-coefficient pattern of `B₀` occurs in some seed `(B; C)` of `B₀` with all `|c_ij| ≤ f B`. -/
def CMatBoundedBy (B₀ : Mat n) (f : Mat n → ℕ) : Prop :=
  ∀ ks : List (Fin n), ∃ C, InBox (f (mutateSeq ks B₀)) C ∧ IsPrincipalSeed B₀ (mutateSeq ks B₀) C

/-- **The C-matrices of `B₀` are bounded by `f`, up to relabelling**: every `B ∼ B₀` occurs in some seed of `B₀`
up to relabelling, `(B; C)`, with all `|c_ij| ≤ f B`. -/
def CMatBoundedUpTo (B₀ : Mat n) (f : Mat n → ℕ) : Prop :=
  ∀ B, MutEquiv B₀ B → ∃ C, InBox (f B) C ∧ IsPrincipalSeedUpTo B₀ B C

/-! ### The reductions -/

/-- With a C-bound `f`, mutation equivalence is a bounded search for labelled seeds. -/
theorem mutEquiv_iff_search {B₀ : Mat n} {f : Mat n → ℕ} (hb : CMatBoundedBy B₀ f) (B : Mat n) :
    MutEquiv B₀ B ↔ ∃ π : Equiv.Perm (Fin n), ∃ C ∈ boxList n (f (relabel π B)),
      IsPrincipalSeed B₀ (relabel π B) C := by
  constructor
  · rintro ⟨ks, π, h⟩
    obtain ⟨C, hC, hs⟩ := hb ks
    rw [h] at hC hs
    exact ⟨π, C, mem_boxList.2 hC, hs⟩
  · rintro ⟨π, C, -, ks, hs⟩
    exact ⟨ks, π, by rw [← seedOf_B, hs]⟩

/-- With a C-bound `f` up to relabelling, mutation equivalence is a bounded search for seeds up to
relabelling. -/
theorem mutEquiv_iff_searchUpTo {B₀ : Mat n} {f : Mat n → ℕ} (hb : CMatBoundedUpTo B₀ f) (B : Mat n) :
    MutEquiv B₀ B ↔ ∃ C ∈ boxList n (f B), IsPrincipalSeedUpTo B₀ B C := by
  constructor
  · intro h
    obtain ⟨C, hC, hs⟩ := hb B h
    exact ⟨C, mem_boxList.2 hC, hs⟩
  · rintro ⟨C, -, hs⟩
    exact hs.mutEquiv

/-- **Decidable seed membership plus a computable C-bound decide the mutation class.** -/
theorem computablePred_mutEquiv_of_seed {B₀ : Mat n}
    (hdec : ComputablePred fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2)
    {f : Mat n → ℕ} (hf : Computable f) (hb : CMatBoundedBy B₀ f) :
    ComputablePred fun B : Mat n => MutEquiv B₀ B := by
  have hπ : ∀ π : Equiv.Perm (Fin n), ComputablePred fun B : Mat n =>
      ∃ C ∈ boxList n (f (relabel π B)), IsPrincipalSeed B₀ (relabel π B) C := by
    intro π
    have hR : ComputablePred fun p : Mat n × Mat n => IsPrincipalSeed B₀ (relabel π p.1) p.2 :=
      ComputablePred.computable_of_manyOneReducible
        ⟨fun p => (relabel π p.1, p.2),
          Computable.pair ((primrec_relabel π).to_comp.comp Computable.fst) Computable.snd,
          fun _ => Iff.rfl⟩ hdec
    exact computablePred_exists_mem
      (primrec_boxList.to_comp.comp (hf.comp (primrec_relabel π).to_comp)) hR
  exact (computablePred_exists_fintype hπ).of_eq fun B => (mutEquiv_iff_search hb B).symm

/-- **Decidable seed membership up to relabelling plus a computable C-bound decide the mutation class.** -/
theorem computablePred_mutEquiv_of_seedUpTo {B₀ : Mat n}
    (hdec : ComputablePred fun p : Mat n × Mat n => IsPrincipalSeedUpTo B₀ p.1 p.2)
    {f : Mat n → ℕ} (hf : Computable f) (hb : CMatBoundedUpTo B₀ f) :
    ComputablePred fun B : Mat n => MutEquiv B₀ B :=
  (computablePred_exists_mem (primrec_boxList.to_comp.comp hf) hdec).of_eq fun B =>
    (mutEquiv_iff_searchUpTo hb B).symm

/-! ### The dichotomy -/

/-- **The C-matrix dichotomy** (`docs/kernel-descent/FLAT-DECIDABILITY.md`, queue item 1). If the mutation class
of `B₀` is undecidable, then principal-coefficient seed membership for `B₀` is not both decidable and
accompanied by a computable bound on the C-matrices needed. -/
theorem cmat_dichotomy {B₀ : Mat n} (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    ¬ (ComputablePred (fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2) ∧
      ∃ f : Mat n → ℕ, Computable f ∧ CMatBoundedBy B₀ f) := by
  rintro ⟨hdec, f, hf, hb⟩
  exact hund (computablePred_mutEquiv_of_seed hdec hf hb)

/-- **The C-matrix dichotomy for the exchange graph** (seeds up to relabelling). -/
theorem cmat_dichotomy_upTo {B₀ : Mat n} (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    ¬ (ComputablePred (fun p : Mat n × Mat n => IsPrincipalSeedUpTo B₀ p.1 p.2) ∧
      ∃ f : Mat n → ℕ, Computable f ∧ CMatBoundedUpTo B₀ f) := by
  rintro ⟨hdec, f, hf, hb⟩
  exact hund (computablePred_mutEquiv_of_seedUpTo hdec hf hb)

/-- **The C-matrix dichotomy with the r.e. half**: seed membership is r.e., but not both decidable and
C-bounded. -/
theorem cmat_dichotomy_re {B₀ : Mat n} (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    REPred (fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2) ∧
      ¬ (ComputablePred (fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2) ∧
        ∃ f : Mat n → ℕ, Computable f ∧ CMatBoundedBy B₀ f) :=
  ⟨rePred_isPrincipalSeed B₀, cmat_dichotomy hund⟩

/-- The r.e. form of the dichotomy for seeds up to relabelling. -/
theorem cmat_dichotomy_upTo_re {B₀ : Mat n} (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    REPred (fun p : Mat n × Mat n => IsPrincipalSeedUpTo B₀ p.1 p.2) ∧
      ¬ (ComputablePred (fun p : Mat n × Mat n => IsPrincipalSeedUpTo B₀ p.1 p.2) ∧
        ∃ f : Mat n → ℕ, Computable f ∧ CMatBoundedUpTo B₀ f) :=
  ⟨rePred_isPrincipalSeedUpTo B₀, cmat_dichotomy_upTo hund⟩

/-- **Busy-Beaver form**: if seed membership is decidable, no computable function bounds the C-matrices needed.
(A restatement of `cmat_dichotomy`.) -/
theorem not_computable_cmat_bound {B₀ : Mat n} (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B)
    (hdec : ComputablePred fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2) :
    ¬ ∃ f : Mat n → ℕ, Computable f ∧ CMatBoundedBy B₀ f :=
  fun h => cmat_dichotomy hund ⟨hdec, h⟩

/-- Up-to-relabelling version of `not_computable_cmat_bound`. -/
theorem not_computable_cmat_bound_upTo {B₀ : Mat n}
    (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B)
    (hdec : ComputablePred fun p : Mat n × Mat n => IsPrincipalSeedUpTo B₀ p.1 p.2) :
    ¬ ∃ f : Mat n → ℕ, Computable f ∧ CMatBoundedUpTo B₀ f :=
  fun h => cmat_dichotomy_upTo hund ⟨hdec, h⟩

end CMatDichotomy
