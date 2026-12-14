import QuiverMutation.IceComp.BlockDec
import QuiverMutation.IceComp.Growth
import QuiverMutation.IceComp.PrimBP

/-!
# The upper bound and Theorem A (`ICEC-PROOF.md` §9)

* `iceReach_iff_qs`: `C` is ice-reachable from `B_P` iff one of the finitely many matrices `μ_w C`
  (`w` over the principal indices, `|w| ≤ 8 (1 + Σ_{principal v,w} |C_vw|)`) is a whole-block image of `B_P`
  (Corollary 6.2, `search_bound`).
* **`iceReach_le_wp`**: `IceReach ≤_T WP(P)` for every finite presentation, by the chain
  `IceReach ≤ BlockReach ≤ InW ≤ N ≤ K ≤ WP(G)`.
* **`theoremA`**: Theorem A, both directions, with the primitive recursive construction.
-/

namespace IceComp

open QuiverMutation Tang Matrix

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- The principal vertices, listed. -/
noncomputable def alphV (m : ℕ) : List (Vx m) := (Finset.univ : Finset (Vx m)).toList

/-- Principal vertex ↦ index of `Fin (8m+1)`. -/
def phiV (v : Vx (mP R)) : Fin (8 * mP R + 1) := eqv (mP R) (some v)

/-- The principal arrow sum of a matrix. -/
noncomputable def asumF (C : Mat (8 * mP R + 1)) : ℤ :=
  ((alphV (mP R)).map fun v => ((alphV (mP R)).map fun w => |C (phiV R v) (phiV R w)|).sum).sum

lemma asumF_eq (C : Mat (8 * mP R + 1)) :
    asumF R C = asum (prin ((Matrix.reindex (eqv (mP R)) (eqv (mP R))).symm C)) := by
  unfold asumF alphV asum
  rw [Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_map_toList]
  rfl

/-- The candidate matrices `μ_w C`. -/
noncomputable def qsF (C : Mat (8 * mP R + 1)) : List (Mat (8 * mP R + 1)) :=
  (allW (alphV (mP R)) (8 * (1 + (asumF R C).toNat))).map fun w => mutateSeq (w.map (phiV R)) C

lemma reindex_mu (C' : Matrix (Idx (mP R)) (Idx (mP R)) ℤ) (w : List (Vx (mP R))) :
    mutateSeq (w.map (phiV R)) (Matrix.reindex (eqv _) (eqv _) C') =
      Matrix.reindex (eqv _) (eqv _) (gmutateSeq (w.map some) C') := by
  rw [reindex_gmutateSeq, List.map_map]; rfl

/-- **Corollary 6.2 at the level of `Fin (8m+1)`**. -/
theorem iceReach_iff_qs (C : Mat (8 * mP R + 1)) :
    IceSlice.IceReach (Fin.last (8 * mP R)) (BP R) C ↔ ∃ Y ∈ qsF R C, BRF R Y := by
  set C' := (Matrix.reindex (eqv (mP R)) (eqv (mP R))).symm C
  have hC : C = Matrix.reindex (eqv _) (eqv _) C' := by simp [C']
  rw [show BP R = Matrix.reindex (eqv _) (eqv _) (BI R) from rfl]
  constructor
  · intro h
    rw [hC, iceReach_reindex] at h
    obtain ⟨ks, hks, hks'⟩ := h
    obtain ⟨ks', rfl⟩ := exists_map_some ks hks
    obtain ⟨w, hw, β, hβ⟩ := search_bound (pairHyp R) (isOrient_oP _) (big R) (xP R) ks'
    change gmutateSeq (ks'.map some) (BI R) = C' at hks'
    rw [show baseM (AP R) (LP R) (oP (mP R)) (xP R) = BI R from rfl, hks'] at hw hβ
    refine ⟨mutateSeq (w.map (phiV R)) C, List.mem_map.2 ⟨w, mem_allW _ _ _ ?_ fun v _ => ?_, rfl⟩, β, ?_⟩
    · rw [← asumF_eq] at hw
      have h0 : 0 ≤ asumF R C := by rw [asumF_eq]; exact asum_nonneg _
      omega
    · simp [alphV]
    · rw [hC, reindex_mu, hβ]
  · rintro ⟨Y, hY, β, hβ⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hY
    rw [hC, reindex_mu] at hβ
    have e := (Matrix.reindex (eqv (mP R)) (eqv (mP R))).injective hβ
    rw [hC, iceReach_reindex]
    refine ⟨bw β ++ (w.map some).reverse, ?_, ?_⟩
    · rw [List.mem_append, not_or]
      exact ⟨none_not_mem_bw β, by simp⟩
    · rw [gmutateSeq_append, ← e, gmutateSeq_reverse]

lemma primrec_asumF : Primrec (asumF R) := by
  have hφ : Primrec (phiV R) := Primrec.dom_finite _
  have hin : Primrec fun p : Mat (8 * mP R + 1) × Vx (mP R) =>
      ((alphV (mP R)).map fun w => |p.1 (phiV R p.2) (phiV R w)|).sum :=
    pr_lsum (Primrec.list_map (Primrec.const _) (pr_abs (Primrec.fin_app.comp (Primrec.fin_app.comp
      (Primrec.fst.comp Primrec.fst) (hφ.comp (Primrec.snd.comp Primrec.fst))) (hφ.comp Primrec.snd))).to₂)
  exact pr_lsum (Primrec.list_map (Primrec.const _) (hin.comp (Primrec.pair (Primrec.fst) Primrec.snd)).to₂)

lemma primrec_qsF : Primrec (qsF R) := by
  have hφ : Primrec (phiV R) := Primrec.dom_finite _
  have hn : Primrec fun C : Mat (8 * mP R + 1) => 8 * (1 + (asumF R C).toNat) :=
    Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp (Primrec.const 1)
      (primrec_int_toNat.comp (primrec_asumF R)))
  exact Primrec.list_map ((primrec_allW _).comp hn) ((primrec_mutateSeq _).comp
    (Primrec.list_map Primrec.snd (hφ.comp Primrec.snd).to₂) Primrec.fst).to₂

/-- `IceReach ≤_T BlockReach`. -/
theorem iceReach_le_brf :
    TuringReducible (CEFam.chiP (IceSlice.IceReach (Fin.last (8 * mP R)) (BP R))) (CEFam.chiP (BRF R)) :=
  turing_of_or (primrec_qsF R) (iceReach_iff_qs R)

/-- **Theorem A, upper bound** (`ICEC-PROOF.md` §9): for every finite presentation `P = (k, R)`, the labelled
one-frozen-vertex orbit of `B_P` (frozen index `8 m_P`, all other indices mutable, arbitrary target) is Turing
reducible to the word problem of `P`. -/
theorem iceReach_le_wp (k : ℕ) (R : List (WordProblem.Word k)) :
    TuringReducible (CEFam.chiP (IceSlice.IceReach (Fin.last (8 * mP R)) (BP R)))
      (CEFam.chiP (WordProblem.IsTrivial R)) :=
  (iceReach_le_brf R).trans ((brf_le_inw R).trans ((inw_le_nmem R).trans ((nmem_le_kmem R).trans
    (kmem_le_wp R))))

/-- **Theorem A** (`ICEC-PROOF.md` §0): `P ↦ B_P` is primitive recursive (for each number of generators `k`;
`m_P` and the entries of `B_P`), `B_P` is skew-symmetric, and for every finite presentation `P = (k, R)` the set
`{C : IceReach f_P B_P C}` (`f_P = 8 m_P`, the last index) is Turing equivalent to the word problem of `P`. -/
theorem theoremA (k : ℕ) :
    Primrec (mP (k := k)) ∧ Primrec (fun p : List (WordProblem.Word k) × ℕ × ℕ => BPf p.1 p.2.1 p.2.2) ∧
      ∀ R : List (WordProblem.Word k), IsSkew (BP R) ∧
        TuringEquivalent (CEFam.chiP (IceSlice.IceReach (Fin.last (8 * mP R)) (BP R)))
          (CEFam.chiP (WordProblem.IsTrivial R)) :=
  ⟨primrec_mP, primrec_BPf, fun R => ⟨isSkew_BP R, iceReach_le_wp k R, wp_le_iceReach k R⟩⟩

end IceComp
