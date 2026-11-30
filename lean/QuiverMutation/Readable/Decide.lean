import QuiverMutation.Readable.Complete
import QuiverMutation.SmallFinite
import QuiverMutation.Axioms.FiniteType
import QuiverMutation.DecideTop

/-!
# A readable proof that mutation-acyclicity is decidable

`docs/adjacent-descent/DECIDABILITY-OUTLINE.md` §4 and `docs/lean-ug/READABLE-DECIDE-BLUEPRINT.md` (version 3: the
descent is not run; the candidates are tested directly).

## The procedure (connected skew-symmetric `B`; `Readable/Defs.lean`)

1. **Box search** (`BoxYes`): breadth-first search (`reach 2 B`) over the quivers reached from `B` inside the box
   `|b_ij| ≤ 2`; YES if one of them is acyclic.
2. **Certified orders** (`OrderCertifies B σ`), for each of the `n!` orders `σ`: with spectral data at
   `U = U(B, σ)` (`SpecData`) and the beacon `ψ` at `s = sageS n` (`beacon`), some candidate `(N, S)` compatible with
   the start family (`Cand0`, a finite set) certifies (`CandCertifies`): at the first time `m*` at which the rows
   `S c_U^m e_k` are strictly sign-coherent with the pattern `± sgn v₊` (`IsFirstCoherent`), the rows (up to a
   global sign) pass the test of Theorem A (`RowsCertify`).
3. YES (`ReadableYes B`) iff step 1 or step 2 succeeds. For disconnected `B`, split off the connected component of
   vertex `0` and recurse (`ReadableYesAll`).

## Map from the paper's steps to the Lean statements

| paper step | Lean |
|---|---|
| Setup: companions, Coxeter matrix `c_U`, beacon, transport | `companionAt`, `coxU`, `beacon`, `SpecData`, `IsTransport` |
| Theorem A: a certificate proves mutation equivalence | `theoremA_core`, `Certificate.Valid.exists_seed` ⟹ `candCertifies_sound` |
| (S) soundness of a certified order | `orderCertifies_sound` (`Defs.lean`) |
| Box search soundness | `boxYes_sound` (`exists_seq_of_mem_reach`) |
| Search rule, finiteness of candidates | `cand0_finite'` (from `cand0_finite`: trace bound, `J`, one row) |
| Existence of the first coherent time `m*` (Perron limit) | `exists_firstCoherent` (`window_plus`, `cand_connected`, `cand_wild`, `cand_rho`) |
| Theorem `select` (a seed order passes the `λ₊` sign test) | `select_exists_lambda_cls`, used in `wild_complete` |
| Eigen data and genericity at `s = sageS n` | `beaconOK_exists`, `vp_eq_transport`, `eigenLines_of_charpoly`, `sage_transport` |
| (SC) slice chamber: the slice basis is a candidate, its rows are real roots | `axis_chamber`, `SecFrame.sliceChamber` ⟹ `slice_candidate` |
| (C) wild completeness: some order certifies | `wild_complete` (`Complete.lean`) |
| Indefinite Cartan form ⟹ wild | `isWild_of_not_psd` |
| (F) finite/affine: entries stay `≤ 2`, the box search succeeds | `entries_le_two` (from `weights_le_two_of_psd`), `boxYes_of_le_two` |
| (D) decision, connected case | `readableYes_iff` |
| (D) decision, general case (components) | `readableYesAll_iff` (`mutationAcyclic_iff_split`) |
| (H) halting: finitely many orders, candidates, and a unique `m*` each | `readable_halts` |

The statements are relational: `ReadableYes` is a `Prop` built from finite checks; the checks themselves (Sage's
eigen data, real-root membership) are not implemented here.

Standard axioms only. The import closure of this file contains no `Wide` module, no module in `UserImpl/Cap/`, and
no `UserImpl/Term*` module (`python3 scripts/check_closure.py QuiverMutation.Readable.Decide`).
-/

namespace QuiverMutation.Readable

open Matrix QuiverMutation.UserImpl

variable {n : ℕ}

/-! ### From mutation-acyclicity to an acyclic upper labelled seed -/

/-- An upper labelled acyclic quiver in the class of a mutation-acyclic `B`, with mutation sequences both ways. -/
lemma acyclic_seed {B : Mat n} (hB : IsSkew B) (h : MutationAcyclic B) :
    ∃ (Q0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)) (ks' : List (Fin n))
      (π' : Equiv.Perm (Fin n)), IsSkew Q0 ∧ UpperLabelled Q0 ∧ mutateSeq ks Q0 = relabel π B ∧
      mutateSeq ks' B = relabel π' Q0 := by
  obtain ⟨ks0, σ0, hup⟩ := h
  refine ⟨relabel σ0 (mutateSeq ks0 B), ks0.reverse.map σ0.symm, σ0, ks0, σ0.symm,
    fun i j => mutateSeq_isSkew ks0 hB (σ0 i) (σ0 j), hup, ?_, (relabel_symm σ0 _).symm⟩
  rw [← relabel_mutateSeq, List.map_map, Equiv.self_comp_symm, List.map_id, mutateSeq_reverse]

/-! ### (F) The finite/affine branch -/

/-- **(F) In a class with an acyclic quiver of positive semidefinite Cartan form, all entries are `≤ 2`.** -/
theorem entries_le_two {B Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0) (hpsd : IsPSD (cartan Q0))
    {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks Q0 = relabel π B) :
    ∀ (l : List (Fin n)) (i j : Fin n), |mutateSeq l B i j| ≤ 2 := by
  intro l i j
  have h := relabel_mutateSeq π (l.map π.symm) B
  rw [List.map_map, Equiv.self_comp_symm, List.map_id, ← hks, ← mutateSeq_append] at h
  have := weights_le_two_of_psd hskew hup hpsd (ks ++ l.map π.symm) (π.symm i) (π.symm j)
  rw [← h, relabel_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact this

/-- If the whole class of `B` stays in the box `|b_ij| ≤ 2`, every mutation of `B` is reached by the box search. -/
lemma boxReach_of_le_two {B : Mat n} (h : ∀ (l : List (Fin n)) (i j : Fin n), |mutateSeq l B i j| ≤ 2) :
    ∀ l : List (Fin n), BoxReach 2 B (mutateSeq l B) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact BoxReach.refl (mem_matBox.2 fun i j => by exact_mod_cast h [] i j)
  | append_singleton l k ih =>
    have hk : mutateSeq (l ++ [k]) B = mutate k (mutateSeq l B) := by
      rw [mutateSeq_append]; rfl
    rw [hk]
    exact ih.step k (mem_matBox.2 fun i j => by rw [← hk]; exact_mod_cast h (l ++ [k]) i j)

/-- **(F) The box search succeeds** on a mutation-acyclic class with all entries `≤ 2`. -/
theorem boxYes_of_le_two {B : Mat n} (h : ∀ (l : List (Fin n)) (i j : Fin n), |mutateSeq l B i j| ≤ 2)
    (hma : MutationAcyclic B) : BoxYes B := by
  obtain ⟨ks, hac⟩ := hma
  exact ⟨mutateSeq ks B, mem_reach (boxReach_of_le_two h ks), hac⟩

/-! ### (D) The decision -/

/-- **(D) The readable procedure decides mutation-acyclicity of a connected skew-symmetric quiver.** -/
theorem readableYes_iff {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    ReadableYes B ↔ MutationAcyclic B := by
  refine ⟨readableYes_sound hB, fun h => ?_⟩
  obtain ⟨Q0, ks, π, ks', π', hQs, hQu, hks, hks'⟩ := acyclic_seed hB h
  have hQc : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn hks'
  by_cases hpsd : IsPSD (cartan Q0)
  · exact Or.inl (boxYes_of_le_two (entries_le_two hQs hQu hpsd hks) h)
  · exact Or.inr (wild_complete hQs hQu hQc (isWild_of_not_psd Q0 hQs hQu hQc hpsd) hks)

/-- The readable answer for an arbitrary quiver: the component of vertex `0` by `ReadableYes`, the rest
recursively. -/
def ReadableYesAll : (n : ℕ) → Mat n → Prop
  | 0, _ => True
  | _ + 1, B => ReadableYes (Comp.subM B (Comp.closure B 0)) ∧
      ReadableYesAll _ (Comp.subM B (Comp.closure B 0)ᶜ)
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

/-- **(D) The readable procedure decides mutation-acyclicity of every skew-symmetric quiver.** -/
theorem readableYesAll_iff : ∀ (n : ℕ) (B : Mat n), IsSkew B → (ReadableYesAll n B ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [ReadableYesAll]
    exact iff_of_true trivial ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [ReadableYesAll, readableYes_iff (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0),
      ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _),
      Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)]

/-! ### (H) Halting -/

/-- The first coherent time is unique. -/
lemma isFirstCoherent_unique {U S : Mat n} {vp : Fin n → ℝ} {m m' : ℕ} (h : IsFirstCoherent U S vp m)
    (h' : IsFirstCoherent U S vp m') : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hlt
  · exact absurd h.1 (h'.2 m hlt)
  · exact heq
  · exact absurd h'.1 (h.2 m' hlt)

/-- **(H) Halting.** At every order with spectral data the candidates compatible with the start family are finitely
many, and each of them has a unique first coherent time `m*` (found by testing `m = 0, 1, 2, …`), at which the test
of Theorem A is a finite check. With the `n!` orders and the finite box search, the procedure is a finite
disjunction of terminating checks. (The statements are relational: the individual checks — Sage's eigen data, the
real-root test, decided e.g. by `rootTestC_iff` in `RootTest.lean`, which is not imported here — are standard finite
computations whose implementation is not formalized in this file.) -/
theorem readable_halts {B : Mat n} (σ : Equiv.Perm (Fin n)) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (hd : SpecData (companionAt B σ) lp lm vp vm) :
    (Cand0 (companionAt B σ) (beacon (companionAt B σ) vp vm)).Finite ∧
      ∀ p ∈ Cand0 (companionAt B σ) (beacon (companionAt B σ) vp vm),
        ∃! m, IsFirstCoherent (companionAt B σ) p.2 vp m := by
  refine ⟨cand0_finite' (companion_isUnitri _) hd, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := exists_firstCoherent hd hp.1
  exact ⟨m, hm, fun m' hm' => isFirstCoherent_unique hm' hm⟩

end QuiverMutation.Readable
