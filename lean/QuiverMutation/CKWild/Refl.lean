import QuiverMutation.CKFin.Transport
import QuiverMutation.ReflClass
import QuiverMutation.RelCert
import QuiverMutation.SecRefl
import QuiverMutation.WindingOrder

/-!
# Caldero–Keller, wild case: combinatorial preliminaries (blueprint M1–M3)

`docs/formalization-survey/ck-wild/BLUEPRINT.md`.

* **M1** `inLambda_refl_of_upper`: for an upper labelled quiver the identity order lies in `Λ(R)`
  (no oriented cycles, and every arrow points forward, so all winding numbers vanish).
* **M2** the algebra of `ReflEquiv`: reversal of sink/source paths (`reflPathOK_reverse`),
  `reflWithin_symm`, `reflEquiv_iff_reflWithin` (symmetry and transitivity of `ReflEquiv`:
  `CKFin.reflEquiv_symm`, `CKFin.reflEquiv_trans`).
* **M3** `reflTrans_secQ`: every section quiver `secQ B k` is reached from `B` by reflections at
  sinks and sources (each section move reverses the arrows at a sink or a source).
-/

namespace QuiverMutation

namespace CKWild

variable {n : ℕ}

/-! ### M1: the identity order is in `Λ` -/

/-- **Lemma 1** of the blueprint: for upper labelled `R` the identity order lies in `Λ(R)` (the case
`o = 1` of `CKFin.inLambda_of_upper`). -/
theorem inLambda_refl_of_upper {R : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R) :
    InLambda R (Equiv.refl (Fin n)) :=
  CKFin.inLambda_of_upper hskew (o := 1) (by rwa [relabel_one])

/-! ### M2: the algebra of reflection equivalence -/

lemma isSinkOrSource_mutate_self {B : Mat n} {k : Fin n} (h : IsSinkOrSource B k) :
    IsSinkOrSource (mutate k B) k := by
  rcases h with h | h
  · right; intro j; rw [mutate_apply_k_left]; have := h j; omega
  · left; intro j; rw [mutate_apply_k_left]; have := h j; omega

/-- A sink/source path read backwards from its end is again a sink/source path. -/
lemma reflPathOK_reverse (B : Mat n) (ks : List (Fin n)) (h : reflPathOK B ks = true) :
    reflPathOK (mutateSeq ks B) ks.reverse = true := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    simp only [reflPathOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.reverse_cons, reflPathOK_append, mutateSeq_cons, ih _ h.2, Bool.true_and,
      mutateSeq_reverse]
    simp only [reflPathOK, Bool.and_true, decide_eq_true_eq]
    exact isSinkOrSource_mutate_self h.1

lemma reflWithin_symm {L : ℕ} {Y X : Mat n} (h : ReflWithin L Y X) : ReflWithin L X Y := by
  obtain ⟨p, π, hp, hok, rfl⟩ := h
  refine ⟨p.reverse.map π.symm, π.symm, by simpa using hp, ?_, ?_⟩
  · rw [← reflPathOK_relabel, relabel_symm]
    exact reflPathOK_reverse Y p hok
  · rw [relabel_mutateSeq, relabel_symm, mutateSeq_reverse]

/-- `ReflEquiv` is reflection equivalence in the sense of `ReflWithin` for some length. -/
lemma reflEquiv_iff_reflWithin {B B' : Mat n} : ReflEquiv B B' ↔ ∃ L, ReflWithin L B B' := by
  constructor
  · rintro ⟨π, h⟩
    obtain ⟨ks, hok, heq⟩ := reach_iff.1 h
    refine ⟨ks.length, ks, π.symm, le_refl _, hok, ?_⟩
    rw [heq, relabel_symm]
  · rintro ⟨L, p, π, -, hok, rfl⟩
    refine ⟨π.symm, reach_iff.2 ⟨p, hok, ?_⟩⟩
    rw [relabel_symm]

lemma reflWithin_reflEquiv {L : ℕ} {B B' : Mat n} (h : ReflWithin L B B') : ReflEquiv B B' :=
  reflEquiv_iff_reflWithin.2 ⟨L, h⟩

/-! ### M3: section quivers are reached by sink/source reflections -/

/-- At a section move at `i`, the vertex `i` is a source (move up) or a sink (move down) of the
section quiver. -/
lemma isSinkOrSource_of_move {B : Mat n} (hskew : IsSkew B) {k k' : Fin n → ℤ} {i : Fin n}
    (h : IsMove B k k' i) : IsSinkOrSource (secQ B k) i := by
  have hii : secQ B k i i = 0 := by
    simp only [secQ, if_true]; have := hskew i i; omega
  rcases h.2.2 with hk | hk
  · have hki : k' i = k i + 1 := by rw [hk, Function.update_self]
    left; intro b
    by_cases hb : b = i
    · rw [hb, hii]
    rcases lt_trichotomy (B i b) 0 with hlt | hz | hgt
    · have hbi : 0 < B b i := by have := hskew i b; omega
      obtain ⟨-, hl⟩ := (h.levels hskew (b := b)).1 hbi
      rcases hl with ⟨-, e2⟩ | ⟨e1, -⟩
      · omega
      · simp only [secQ]; rw [if_neg (by omega)]; omega
    · simp only [secQ, hz, neg_zero, ite_self, le_refl]
    · obtain ⟨-, hl⟩ := (h.levels hskew (b := b)).2 hgt
      rcases hl with ⟨e1, -⟩ | ⟨-, e2⟩
      · simp only [secQ]; rw [if_pos e1.symm]; omega
      · omega
  · have hki : k' i = k i - 1 := by rw [hk, Function.update_self]
    right; intro b
    by_cases hb : b = i
    · rw [hb, hii]
    rcases lt_trichotomy (B i b) 0 with hlt | hz | hgt
    · have hbi : 0 < B b i := by have := hskew i b; omega
      obtain ⟨-, hl⟩ := (h.levels hskew (b := b)).1 hbi
      rcases hl with ⟨e1, -⟩ | ⟨-, e2⟩
      · simp only [secQ]; rw [if_pos e1.symm]; omega
      · omega
    · simp only [secQ, hz, neg_zero, ite_self, le_refl]
    · obtain ⟨-, hl⟩ := (h.levels hskew (b := b)).2 hgt
      rcases hl with ⟨-, e2⟩ | ⟨e1, -⟩
      · omega
      · simp only [secQ]; rw [if_neg (by omega)]; omega

/-- **Lemma 3** of the blueprint: a section quiver is reached from `B` by sink/source reflections. -/
theorem reflTrans_secQ {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) : Relation.ReflTransGen ReflStep B (secQ B k) :=
  section_induction (P := fun k => Relation.ReflTransGen ReflStep B (secQ B k)) hskew hup
    (isSection_zero B) (by simp only [secQ_zero]; exact .refl)
    (fun _ _ i hm ih => ih.tail ⟨i, isSinkOrSource_of_move hskew hm, hm.secQ_mutate hskew⟩) hk

end CKWild

end QuiverMutation
