import QuiverMutation.UnitRestrict

/-!
# The companion system of an input of finite or affine type

`CompSys B` packages what the correctness proof of the one-vertex extension algorithm uses about an input `B`:
a companion `S ms` for every mutation sequence `ms` applied to `B`, which is admissible, symmetric and positive
semidefinite, keeps `RadAt` under mutations away from the vertex, keeps the pivot form along the second source
game, and has `RadAt` somewhere at the start.

`compSys_of` builds it whenever `mutateSeq ks Q₀ = relabel π B` for a connected upper labelled `Q₀` with positive
semidefinite Cartan matrix: `S ms` is the c-vector companion of the seed `ks ++ ms.map π⁻¹`, relabelled by `π⁻¹`.
The transport lemmas (`admissible_relabel`, `bil_relabel`, `radAt_relabel_iff`, `dform_relabel`) do the
relabelling.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The companions along all mutation sequences from `B`, with the invariants the algorithm needs. -/
structure CompSys (B : Mat n) where
  S : List (Fin n) → Mat n
  adm : ∀ ms, Admissible (S ms) (mutateSeq ms B)
  sym : ∀ ms i j, S ms i j = S ms j i
  psd : ∀ ms (x : Vec n), 0 ≤ bil (S ms) x x
  rad : ∀ ms (k v : Fin n), k ≠ v → RadAt (S ms) v → RadAt (S (ms ++ [k])) v
  dform : ∀ ms (π k : Fin n), k ≠ π → (∀ j, j ≠ π → mutateSeq ms B j k ≤ 0) → 0 ≤ mutateSeq ms B π k →
    DForm (S ms) (mutateSeq ms B) π → DForm (S (ms ++ [k])) (mutateSeq (ms ++ [k]) B) π
  base : ∃ v, RadAt (S []) v

/-! ### Relabelling -/

lemma admissible_relabel {S B : Mat n} (hadm : Admissible S B) (σ : Equiv.Perm (Fin n)) :
    Admissible (relabel σ S) (relabel σ B) := by
  obtain ⟨hd, habs, hcyc⟩ := hadm
  refine ⟨fun i => by simp [hd], fun i j hij => by simpa using habs _ _ (σ.injective.ne hij), fun ℓ w hw => ?_⟩
  have hw' : IsChordlessCycle B (σ ∘ w) :=
    ⟨hw.three, σ.injective.comp hw.inj, fun i => by simpa using hw.adj i,
      fun i j h1 h2 h3 => by simpa using hw.chordless i j h1 h2 h3⟩
  have := hcyc ℓ (σ ∘ w) hw'
  simpa [IsFwd, IsBwd, Function.comp] using this

lemma bil_relabel (S : Mat n) (σ : Equiv.Perm (Fin n)) (x : Vec n) :
    bil (relabel σ S) x x = bil S (fun i => x (σ.symm i)) (fun i => x (σ.symm i)) := by
  rw [bil_eq_sum, bil_eq_sum]
  refine Fintype.sum_equiv σ _ _ fun a => ?_
  refine Fintype.sum_equiv σ _ _ fun b => ?_
  simp

lemma radAt_relabel_iff {S : Mat n} {σ : Equiv.Perm (Fin n)} {v : Fin n} :
    RadAt (relabel σ S) v ↔ RadAt S (σ v) := by
  constructor
  · intro h y hy hq hyv
    set x : Vec n := fun a => y (σ a) with hx
    have hx0 : x ≠ 0 := fun h0 => hy <| funext fun i => by
      have := congrFun h0 (σ.symm i); simpa [hx] using this
    have hqx : bil (relabel σ S) x x = 0 := by rw [bil_relabel]; simpa [hx] using hq
    exact h x hx0 hqx (by simpa [hx] using hyv)
  · intro h x hx hq hxv
    set y : Vec n := fun i => x (σ.symm i) with hy
    have hy0 : y ≠ 0 := fun h0 => hx <| funext fun a => by
      have := congrFun h0 (σ a); simpa [hy] using this
    have hqy : bil S y y = 0 := by rw [← bil_relabel]; exact hq
    exact h y hy0 hqy (by simpa [hy] using hxv)

lemma Dmat_relabel (B : Mat n) (σ : Equiv.Perm (Fin n)) (π : Fin n) :
    Dmat (relabel σ B) π = relabel σ (Dmat B (σ π)) := by
  funext a b
  simp only [Dmat, relabel_apply, σ.injective.eq_iff]

lemma dform_relabel {S B : Mat n} {σ : Equiv.Perm (Fin n)} {π : Fin n} :
    DForm (relabel σ S) (relabel σ B) π ↔ DForm S B (σ π) := by
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨fun i => ε (σ.symm i), fun i => hε _, fun i j => ?_⟩
    have := h (σ.symm i) (σ.symm j)
    simpa [Dmat_relabel] using this
  · rintro ⟨ε, hε, h⟩
    refine ⟨fun a => ε (σ a), fun a => hε _, fun a b => ?_⟩
    rw [Dmat_relabel]; simpa using h (σ a) (σ b)

/-! ### The instance -/

/-- **Inputs of finite or affine type have a companion system.** -/
theorem compSys_of {B Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0) (hconn : IsConnected Q0)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan Q0) x x) (hn : 0 < n) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks Q0 = relabel π B) : Nonempty (CompSys B) := by
  set σ := π.symm with hσ
  have hBseq : ∀ ms, mutateSeq ms B = relabel σ (seedOf Q0 (ks ++ ms.map σ)).B := fun ms => by
    have hB : B = relabel σ (mutateSeq ks Q0) := by rw [hks, hσ, relabel_symm]
    rw [seedOf_B, mutateSeq_append, relabel_mutateSeq, ← hB]
  have hL : ∀ ms (k : Fin n), ks ++ (ms ++ [k]).map σ = (ks ++ ms.map σ) ++ [σ k] := fun ms k => by simp
  refine ⟨{
    S := fun ms => relabel σ (cGram Q0 (ks ++ ms.map σ))
    adm := fun ms => by rw [hBseq]; exact admissible_relabel (cGram_admissible hskew hup _) σ
    sym := fun ms i j => by
      show cGram Q0 _ (σ i) (σ j) = cGram Q0 _ (σ j) (σ i)
      exact aT_symm hskew hup _ _ _
    psd := fun ms x => by rw [bil_relabel]; exact cGram_psd _ hpsd _
    rad := fun ms k v hkv h => by
      show RadAt (relabel σ (cGram Q0 (ks ++ (ms ++ [k]).map σ))) v
      rw [hL, radAt_relabel_iff]
      exact rad_mutate hskew hup _ (σ.injective.ne hkv) (radAt_relabel_iff.1 h)
    dform := fun ms π' k hk hsrc hπk hD => by
      show DForm (relabel σ (cGram Q0 (ks ++ (ms ++ [k]).map σ))) _ π'
      rw [hBseq] at hsrc hπk hD ⊢
      rw [hL] at ⊢
      rw [dform_relabel] at hD ⊢
      refine dform_mutate hskew hup _ (σ.injective.ne hk) (fun j hj => ?_) (by simpa using hπk) hD
      have := hsrc (σ.symm j) (fun h => hj (by rw [← h]; simp))
      simpa using this
    base := by
      obtain ⟨v0, hv0⟩ := rad_base hskew hup ks hconn hpsd hn
      refine ⟨σ.symm v0, ?_⟩
      show RadAt (relabel σ (cGram Q0 (ks ++ ([] : List (Fin n)).map σ))) _
      rw [radAt_relabel_iff]; simpa using hv0 }⟩

end QuiverMutation
