import QuiverMutation.SkewP.UnitRestrictS
import QuiverMutation.UnitCompSys

/-!
# The companion system of a skew-symmetrizable input of finite or affine type (SKEWP, M3)

Symmetrizable version of `UnitCompSys.lean`. `CompSysS d B` packages what the correctness proof of the one-vertex
extension algorithm uses about `B`: a symmetrized companion `S ms` (diagonal `2d`) for every mutation sequence,
admissible (`AdmissibleS`), symmetric, positive semidefinite, keeping `RadAt` away from the vertex and the pivot
form along the second source game, with `RadAt` somewhere at the start. `compSysS_of_st` builds it from the
c-vector companions `cGramS` (staged on `STAllS`).
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ}

/-- The companions along all mutation sequences from `B`, with the invariants the algorithm needs. -/
structure CompSysS (d : Fin n → ℤ) (B : Mat n) where
  S : List (Fin n) → Mat n
  adm : ∀ ms, AdmissibleS d (S ms) (mutateSeq ms B)
  sym : ∀ ms i j, S ms i j = S ms j i
  psd : ∀ ms (x : Vec n), 0 ≤ bil (S ms) x x
  rad : ∀ ms (k v : Fin n), k ≠ v → RadAt (S ms) v → RadAt (S (ms ++ [k])) v
  dform : ∀ ms (π k : Fin n), k ≠ π → (∀ j, j ≠ π → mutateSeq ms B j k ≤ 0) → 0 ≤ mutateSeq ms B π k →
    DFormS d (S ms) (mutateSeq ms B) π → DFormS d (S (ms ++ [k])) (mutateSeq (ms ++ [k]) B) π
  base : ∃ v, RadAt (S []) v

/-! ### Relabelling -/

lemma admissible_relabelS {S B : Mat n} (hadm : AdmissibleS d S B) (σ : Equiv.Perm (Fin n)) :
    AdmissibleS (d ∘ σ) (relabel σ S) (relabel σ B) := by
  obtain ⟨hd, habs, hcyc⟩ := hadm
  refine ⟨fun i => by simp [hd], fun i j hij => by simpa using habs _ _ (σ.injective.ne hij), fun ℓ w hw => ?_⟩
  have hw' : IsChordlessCycle B (σ ∘ w) :=
    ⟨hw.three, σ.injective.comp hw.inj, fun i => by simpa using hw.adj i,
      fun i j h1 h2 h3 => by simpa using hw.chordless i j h1 h2 h3⟩
  have := hcyc ℓ (σ ∘ w) hw'
  simpa [IsFwd, IsBwd, Function.comp] using this

lemma DmatS_relabel (B : Mat n) (σ : Equiv.Perm (Fin n)) (π : Fin n) :
    DmatS (d ∘ σ) (relabel σ B) π = relabel σ (DmatS d B (σ π)) := by
  funext a b
  simp only [DmatS, relabel_apply, σ.injective.eq_iff, Function.comp_apply]

lemma dformS_relabel {S B : Mat n} {σ : Equiv.Perm (Fin n)} {π : Fin n} :
    DFormS (d ∘ σ) (relabel σ S) (relabel σ B) π ↔ DFormS d S B (σ π) := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨fun i => ε (σ.symm i), fun i => hε _, fun i j => ?_⟩
    have := h (σ.symm i) (σ.symm j)
    simpa [DmatS_relabel] using this
  · rintro ⟨ε, hε, h⟩
    refine ⟨fun a => ε (σ a), fun a => hε _, fun a b => ?_⟩
    rw [DmatS_relabel]; simpa using h (σ a) (σ b)

/-! ### The instance -/

/-- **Inputs of finite or affine type have a companion system** (skew-symmetrizable; staged on `STAllS`): if
`mutateSeq ks Q₀ = relabel π B` for a connected upper labelled skew-symmetrizable `Q₀` (symmetrizer `d`) with
`symz d Q₀` positive semidefinite, then `B` has a companion system for the symmetrizer `d ∘ π⁻¹`. -/
theorem compSysS_of_st (hST : STAllS) {d : Fin n → ℤ} {B Q0 : Mat n} (h : IsSymz d Q0) (hup : UpperLabelled Q0)
    (hconn : IsConnected Q0) (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) (hn : 0 < n) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks Q0 = relabel π B) : Nonempty (CompSysS (d ∘ π.symm) B) := by
  set σ := π.symm with hσ
  have hBseq : ∀ ms, mutateSeq ms B = relabel σ (seedOf Q0 (ks ++ ms.map σ)).B := fun ms => by
    have hB : B = relabel σ (mutateSeq ks Q0) := by rw [hks, hσ, relabel_symm]
    rw [seedOf_B, mutateSeq_append, relabel_mutateSeq, ← hB]
  have hL : ∀ ms (k : Fin n), ks ++ (ms ++ [k]).map σ = (ks ++ ms.map σ) ++ [σ k] := fun ms k => by simp
  refine ⟨{
    S := fun ms => relabel σ (cGramS d Q0 (ks ++ ms.map σ))
    adm := fun ms => by rw [hBseq]; exact admissible_relabelS (cGramS_admissible_st hST h hup _) σ
    sym := fun ms i j => by
      show cGramS d Q0 _ (σ i) (σ j) = cGramS d Q0 _ (σ j) (σ i)
      exact cGramS_symm h _ _ _
    psd := fun ms x => by rw [bil_relabel]; exact cGramS_psd _ hpsd _
    rad := fun ms k v hkv hr => by
      show RadAt (relabel σ (cGramS d Q0 (ks ++ (ms ++ [k]).map σ))) v
      rw [hL, radAt_relabel_iff]
      exact rad_mutateS h _ (σ.injective.ne hkv) (radAt_relabel_iff.1 hr)
    dform := fun ms π' k hk hsrc hπk hD => by
      show DFormS (d ∘ σ) (relabel σ (cGramS d Q0 (ks ++ (ms ++ [k]).map σ))) _ π'
      rw [hBseq] at hsrc hπk hD ⊢
      rw [hL] at ⊢
      rw [dformS_relabel] at hD ⊢
      refine dform_mutateS hST h hup _ (σ.injective.ne hk) (fun j hj => ?_) (by simpa using hπk) hD
      have := hsrc (σ.symm j) (fun h => hj (by rw [← h]; simp))
      simpa using this
    base := by
      obtain ⟨v0, hv0⟩ := rad_baseS h ks hconn hpsd hn
      refine ⟨σ.symm v0, ?_⟩
      show RadAt (relabel σ (cGramS d Q0 (ks ++ ([] : List (Fin n)).map σ))) _
      rw [radAt_relabel_iff]; simpa using hv0 }⟩

end QuiverMutation.SkewP
