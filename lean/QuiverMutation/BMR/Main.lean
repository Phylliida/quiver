import QuiverMutation.BMR.Restrict
import QuiverMutation.BMR.EndState

/-!
# The Buan–Marsh–Reiten theorem: full subquivers of mutation-acyclic quivers

`docs/formalization-survey/bmr/BLUEPRINT.md` §4 (Corollary R6) and §6 (assembly).

* `exists_mutations_noHomPair` (**Corollary R6**): from a seed realized by a noncrossing family,
  mutations at vertices of `range f` reach a seed realized by a family with no Hom-pair inside
  `range f` (strong induction on `sizeIn`, Theorem R1).
* `bmr_seed` (**Theorem 1.4**): for a seed `t` of an upper labelled skew `B₀` and any
  `f : Fin m ↪ Fin n`, some mutation sequence (at vertices of `Fin m`) makes `t.B.submatrix f f`
  acyclic.
* **`buanMarshReiten`**: every full subquiver of a skew mutation-acyclic quiver is
  mutation-acyclic.
-/

namespace QuiverMutation.BMR

open Matrix QuiverMutation.ST

variable {n : ℕ} {B0 : Mat n}

/-- **Corollary R6** (BLUEPRINT §4): starting from a seed `t` realized by a noncrossing family `V`
with real-root classes, some mutations at vertices of `range f` reach a seed realized by a
noncrossing family with no Hom-pair inside `range f`. -/
theorem exists_mutations_noHomPair (hskew : IsSkew B0) (hup : UpperLabelled B0) {m : ℕ}
    (f : Fin m ↪ Fin n) :
    ∀ (N : ℕ) (t : Seed n) (V : Fin n → SRep ℚ B0),
      sizeIn V (Finset.univ.map f) < N → IsNoncrossing V →
      (∀ a, IsRealRoot (cartan B0) (V a).cls) → IsSkew t.B → t.B = t.Cᵀ * B0 * t.C →
      (∀ a, t.cvec a = (V a).cls) →
      ∃ (ls : List (Fin m)) (V' : Fin n → SRep ℚ B0), IsNoncrossing V' ∧
        ((ls.map f).foldl (fun t k => t.mutate k) t).B =
          ((ls.map f).foldl (fun t k => t.mutate k) t).Cᵀ * B0 *
            ((ls.map f).foldl (fun t k => t.mutate k) t).C ∧
        (∀ a, ((ls.map f).foldl (fun t k => t.mutate k) t).cvec a = (V' a).cls) ∧
        ∀ a b, ¬ IsHomPair V' (f a) (f b) := by
  set I := Finset.univ.map f with hI
  intro N
  induction N with
  | zero => intro t V hN; omega
  | succ N ih =>
    intro t V hN hV hroot htB hB hc
    by_cases hH : (homPairSetIn V I).Nonempty
    · obtain ⟨c, hcd⟩ := exists_isRelDescentIndex hH
      have hcI : c ∈ I := hcd.mem
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hcI
      have hlt := sizeIn_ncMut_lt hskew hup hV hroot hcd
      obtain ⟨hV', hroot', hB', hc'⟩ := hV.seed_mutate hskew hup hroot htB hB hc (f a)
      obtain ⟨ls, V'', h1, h2, h3, h4⟩ := ih (t.mutate (f a)) (ST.ncMut V (f a)) (by omega) hV'
        hroot' (mutate_isSkew htB) hB' hc'
      exact ⟨a :: ls, V'', h1, h2, h3, h4⟩
    · refine ⟨[], V, hV, hB, hc, fun a b hab => hH ⟨f a, ?_⟩⟩
      exact homPair_left_memIn hab (Finset.mem_map_of_mem f (Finset.mem_univ a))
        (Finset.mem_map_of_mem f (Finset.mem_univ b))

/-- **Theorem 1.4** (BLUEPRINT §3, seed form of BMR): for a seed of an upper labelled skew `B₀` and
an embedding `f : Fin m ↪ Fin n`, some mutation sequence makes the full subquiver on `range f`
acyclic. -/
theorem bmr_seed (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) {m : ℕ}
    (f : Fin m ↪ Fin n) :
    ∃ ls : List (Fin m), IsAcyclic (mutateSeq ls ((seedOf B0 ks).B.submatrix f f)) := by
  obtain ⟨V, hV, hroot, hB, hc⟩ := exists_noncrossing_of_seed (k := ℚ) hskew hup ks
  have htB : IsSkew (seedOf B0 ks).B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
  obtain ⟨ls, V', hV', hB', hc', hno⟩ := exists_mutations_noHomPair hskew hup f
    (sizeIn V (Finset.univ.map f) + 1) (seedOf B0 ks) V (Nat.lt_succ_self _) hV hroot htB hB hc
  refine ⟨ls, ?_⟩
  have h := isAcyclic_submatrix_of_no_homPair hskew hup hV' hB' hc' f hno
  rwa [foldl_seed_B, submatrix_mutateSeq_map] at h

/-- **Buan–Marsh–Reiten** (A. B. Buan, R. J. Marsh, I. Reiten, *Cluster mutation via quiver
representations*, Comment. Math. Helv. 83 (2008), 143–177, **Corollary 5.3**; arXiv
math/0412077): every full subquiver of a quiver that is mutation equivalent to an acyclic quiver is
again mutation equivalent to an acyclic quiver.

Here `B.submatrix e e` is the full subquiver on the vertex set `range e`. The proof is the relative
descent of `docs/formalization-survey/bmr/BLUEPRINT.md` (no cluster categories): the mutation
sequence that makes the subquiver acyclic uses only its own vertices. -/
theorem buanMarshReiten {m : ℕ} (B : Mat n) (hskew : IsSkew B) (hB : MutationAcyclic B)
    (e : Fin m ↪ Fin n) : MutationAcyclic (B.submatrix e e) := by
  obtain ⟨B0, σ, ks, hs, hup, hrel⟩ := exists_seed_of_mutationAcyclic hskew hB
  rw [submatrix_relabel σ B e, hrel]
  exact bmr_seed hs hup ks _

/-- The contrapositive form used as a filter (e.g. the 3- and 4-vertex subquiver filters of
`mutation_acyclic.py`): a skew quiver with a non-mutation-acyclic full subquiver is not
mutation-acyclic. -/
theorem not_mutationAcyclic_of_submatrix {m : ℕ} (B : Mat n) (hskew : IsSkew B)
    (e : Fin m ↪ Fin n) (h : ¬ MutationAcyclic (B.submatrix e e)) : ¬ MutationAcyclic B :=
  fun hB => h (buanMarshReiten B hskew hB e)

end QuiverMutation.BMR
