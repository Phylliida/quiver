import QuiverMutation.CounterSim.CopyWalk
import Mathlib.Data.FinEnum.Option

/-!
# The P6 theorem: exact mutation distance for counter machines

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, Theorem (P6), parts (equivalence) and (distance).

For every counter machine `M` (`m` counters, states `Fin (s+1)`, HALT `= Fin.last s`) and every
configuration `C`, with `B(C) = Bmat M C` (natural vertex type) and `BN M C` its explicit computable
reindexing to `Fin (5m + 930s + 239)` (all-even, skew-symmetric):
* `lower_bound`: every word carrying `B(C)` to a relabelling of `B(C_*)` has length `≥ 368 T(C)`,
  where the run from `C` halts after `T(C)` steps (in particular it halts);
* `gmutEquiv_iff_halts`, `P6_mutEquiv_iff`: `B(C) ~ B(C_*)` iff the run from `C` halts;
* `distance_eq`, `P6_distance`: if it halts after `T` steps, the mutation distance is exactly `368 T`
  (attained with the identity relabelling).
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ} (M : Machine m s)

/-- **Lower bound (§§4–5).** A word carrying `B(C)` to a relabelling of `B(C_*)` forces the run from
`C` to halt, after `T` steps with `368 T ≤ |word|`. -/
theorem lower_bound {C : Config m s} {ks : List (Vtx m s)} {π : Equiv.Perm (Vtx m s)}
    (h : gmutateSeq ks (Bmat M C) = grelabel π (Bmat M terminal)) :
    ∃ T, M.HaltsIn C T ∧ 368 * T ≤ ks.length := by
  have hπ := perm_fix_out M h
  obtain ⟨u, d, hlen, hlet, hrows, hcopy⟩ := extract_copies M h
  obtain ⟨n0, h0, hw0⟩ := copy_walk M hπ hcopy (hlet false) (hrows false)
  obtain ⟨n1, h1, hw1⟩ := copy_walk M hπ hcopy (hlet true) (hrows true)
  have hU : ∀ {n : ℕ}, M.LWalk n (liftC C) (liftC terminal) → ∃ t ≤ n, M.HaltsIn C t := by
    intro n hw
    have := hw.proj
    rw [proj_liftC, liftC_terminal, (proj_eq_terminal_iff _).2 rfl] at this
    exact this.haltsIn
  obtain ⟨t0, ht0, hT0⟩ := hU hw0
  obtain ⟨t1, ht1, hT1⟩ := hU hw1
  have := M.haltsIn_unique hT0 hT1
  exact ⟨t0, hT0, by omega⟩

lemma grelabel_one {ι : Type*} (B : Matrix ι ι ℤ) : grelabel (1 : Equiv.Perm ι) B = B := rfl

/-- **P6, equivalence (natural vertex type).** -/
theorem gmutEquiv_iff_halts (C : Config m s) :
    GMutEquiv (Bmat M C) (Bmat M terminal) ↔ M.Halts C := by
  constructor
  · rintro ⟨ks, π, h⟩
    obtain ⟨T, hT, _⟩ := lower_bound M h
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    obtain ⟨ks, _, hks⟩ := upper_bound M C T hT
    exact ⟨ks, 1, by rw [hks, grelabel_one]⟩

/-- **P6, exact distance (natural vertex type).** If the run from `C` halts after `T` steps, some
word of length `368 T` carries `B(C)` to `B(C_*)` exactly, and every word carrying `B(C)` to a
relabelling of `B(C_*)` has length at least `368 T`. -/
theorem distance_eq (C : Config m s) (T : ℕ) (hT : M.HaltsIn C T) :
    (∃ ks : List (Vtx m s), ks.length = 368 * T ∧ gmutateSeq ks (Bmat M C) = Bmat M terminal) ∧
      ∀ (ks : List (Vtx m s)) (π : Equiv.Perm (Vtx m s)),
        gmutateSeq ks (Bmat M C) = grelabel π (Bmat M terminal) → 368 * T ≤ ks.length := by
  refine ⟨upper_bound M C T hT, fun ks π h => ?_⟩
  obtain ⟨T', hT', hle⟩ := lower_bound M h
  rw [M.haltsIn_unique hT hT']
  exact hle

/-! ### Reindexing to `Fin (5m + 930s + 239)` -/

instance instFinEnumBool : FinEnum Bool := FinEnum.ofList [false, true] (by intro x; cases x <;> simp)

lemma card_vtx : FinEnum.card (Vtx m s) = 5 * m + 930 * s + 239 := by
  rw [FinEnum.card_eq_fintypeCard]
  simp only [Vtx, Site, Row, Gate, Br, LSite, Coord, LState, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  ring

/-- The explicit computable numbering of the vertices. -/
def vtxEquiv : Vtx m s ≃ Fin (5 * m + 930 * s + 239) :=
  (FinEnum.equiv).trans (finCongr card_vtx)

/-- **`B(C)` on `Fin N`**, `N = 5m + 930s + 239`. -/
def BN (C : Config m s) : Mat (5 * m + 930 * s + 239) := reindex vtxEquiv vtxEquiv (Bmat M C)

theorem BN_skew (C : Config m s) : IsSkew (BN M C) := by
  intro i j
  simp only [BN, reindex_apply, submatrix_apply]
  exact Bst_skew M (enc (liftC C)) 0 ∅ (vtxEquiv.symm i) (vtxEquiv.symm j)

theorem BN_even (C : Config m s) (i j : Fin (5 * m + 930 * s + 239)) : Even (BN M C i j) := by
  simp only [BN, reindex_apply, submatrix_apply]
  exact Bst_even M (enc (liftC C)) (vtxEquiv.symm i) (vtxEquiv.symm j)

/-- **P6 (i).** `B(C)` and `B(C_*)` are mutation equivalent iff the run from `C` halts. -/
theorem P6_mutEquiv_iff (C : Config m s) : MutEquiv (BN M C) (BN M terminal) ↔ M.Halts C :=
  (mutEquiv_reindex_iff vtxEquiv _ _).trans (gmutEquiv_iff_halts M C)

/-- **P6 (ii).** If the run from `C` halts after `T` steps, the mutation distance from `B(C)` to
`B(C_*)` (up to relabelling) is exactly `368 T`, attained with the identity relabelling. -/
theorem P6_distance (C : Config m s) (T : ℕ) (hT : M.HaltsIn C T) :
    (∃ ks : List (Fin (5 * m + 930 * s + 239)), ks.length = 368 * T ∧
        mutateSeq ks (BN M C) = BN M terminal) ∧
      ∀ (ks : List (Fin (5 * m + 930 * s + 239))) (σ : Equiv.Perm (Fin (5 * m + 930 * s + 239))),
        mutateSeq ks (BN M C) = relabel σ (BN M terminal) → 368 * T ≤ ks.length := by
  obtain ⟨⟨ks, hlen, hks⟩, hlow⟩ := distance_eq M C T hT
  refine ⟨⟨ks.map vtxEquiv, by rw [List.length_map, hlen], ?_⟩, fun ks σ h => ?_⟩
  · unfold BN; rw [← reindex_gmutateSeq, hks]
  · set e : Vtx m s ≃ Fin (5 * m + 930 * s + 239) := vtxEquiv
    have h' : gmutateSeq (ks.map e.symm) (Bmat M C) = grelabel (e.permCongr.symm σ) (Bmat M terminal) := by
      apply (reindex e e).injective
      rw [reindex_gmutateSeq, List.map_map, reindex_grelabel, Equiv.apply_symm_apply]
      have : (e ∘ e.symm) = id := by funext x; simp
      rw [this, List.map_id]
      exact h
    have := hlow _ _ h'
    rwa [List.length_map] at this

end CounterSim
