import QuiverMutation.WordProblem.TwoGen

/-!
# A generic Tietze lemma for `IsTrivial` (bit-size reduction, milestone B-W1)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.4 (reduction R4).

Two finite presentations `rels` on `Fin k` and `rels'` on `Fin k'` with substitutions
`ι : Fin k → Word k'` (old letters as new words) and `π : Fin k' → Word k` (new letters as old words):
if relators go to trivial words in both directions and `ι ∘ π` is the identity in the new group, then
the two presentations have the same word problem along `π`.

* `substGen σ w` (substitute the word `σ i` for every letter `i`), `evalW_substGen`;
* `isTrivial_iff_evalW_of`: `IsTrivial` as evaluation in the presented group;
* **`isTrivial_tietze`**;
* `substGen_single` (substituting single letters), `substGen_append`, `substGen_invWord`.
-/

namespace WordProblem

variable {k k' : ℕ}

/-- Substitute the word `σ i` for every letter `i`. -/
def substGen (σ : Fin k → Word k') (w : Word k) : Word k' :=
  w.flatMap fun p => if p.2 then σ p.1 else invWord (σ p.1)

theorem evalW_substGen {Q : Type*} [Group Q] (g : Fin k' → Q) (σ : Fin k → Word k') (w : Word k) :
    evalW g (substGen σ w) = evalW (fun i => evalW g (σ i)) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    show evalW g ((if b then σ i else invWord (σ i)) ++ substGen σ w) = _
    rw [evalW_append, ih, evalW_cons]
    cases b <;> simp [evalW_invWord]

/-- `IsTrivial` through evaluation in the presented group. -/
theorem isTrivial_iff_evalW_of (rels : List (Word k)) (w : Word k) :
    IsTrivial rels w ↔ evalW (PresentedGroup.of (rels := relSet rels)) w = 1 := by
  rw [isTrivial_iff_mk, evalW_of]

/-- **Tietze lemma.** -/
theorem isTrivial_tietze (rels : List (Word k)) (rels' : List (Word k'))
    (ι : Fin k → Word k') (π : Fin k' → Word k)
    (h1 : ∀ r ∈ rels, IsTrivial rels' (substGen ι r))
    (h2 : ∀ r ∈ rels', IsTrivial rels (substGen π r))
    (h3 : ∀ j : Fin k', IsTrivial rels' (substGen ι (π j) ++ [(j, false)]))
    (w : Word k') : IsTrivial rels' w ↔ IsTrivial rels (substGen π w) := by
  have hP : ∀ r ∈ relSet rels',
      FreeGroup.lift (fun j => evalW (PresentedGroup.of (rels := relSet rels)) (π j)) r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [lift_mk_eq_evalW, ← evalW_substGen]
    exact (isTrivial_iff_evalW_of rels _).1 (h2 r hr)
  have hI : ∀ r ∈ relSet rels,
      FreeGroup.lift (fun i => evalW (PresentedGroup.of (rels := relSet rels')) (ι i)) r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [lift_mk_eq_evalW, ← evalW_substGen]
    exact (isTrivial_iff_evalW_of rels' _).1 (h1 r hr)
  let Pm := PresentedGroup.toGroup hP
  let I := PresentedGroup.toGroup hI
  have hIg : ∀ i, I (PresentedGroup.of i) = evalW PresentedGroup.of (ι i) :=
    fun i => PresentedGroup.toGroup.of hI
  have hPg : ∀ j, Pm (PresentedGroup.of j) = evalW PresentedGroup.of (π j) :=
    fun j => PresentedGroup.toGroup.of hP
  have hIP : ∀ j, I (Pm (PresentedGroup.of j)) = PresentedGroup.of j := by
    intro j
    rw [hPg, ← evalW_hom, show (fun i => I (PresentedGroup.of i)) =
      fun i => evalW PresentedGroup.of (ι i) from funext hIg, ← evalW_substGen]
    have := (isTrivial_iff_evalW_of rels' _).1 (h3 j)
    rw [evalW_append] at this
    simpa [mul_inv_eq_one] using this
  rw [isTrivial_iff_evalW_of, isTrivial_iff_evalW_of, evalW_substGen]
  constructor
  · intro h
    have := congrArg Pm h
    rw [← evalW_hom, map_one] at this
    rwa [show (fun i => Pm (PresentedGroup.of i)) =
      fun i => evalW PresentedGroup.of (π i) from funext hPg] at this
  · intro h
    have := congrArg I h
    rw [← evalW_hom, map_one] at this
    rw [← this]
    congr 1
    funext j
    rw [← hPg j, hIP j]

theorem substGen_append (σ : Fin k → Word k') (w w' : Word k) :
    substGen σ (w ++ w') = substGen σ w ++ substGen σ w' := by
  simp [substGen, List.flatMap_append]

theorem substGen_cons (σ : Fin k → Word k') (p : Fin k × Bool) (w : Word k) :
    substGen σ (p :: w) = (if p.2 then σ p.1 else invWord (σ p.1)) ++ substGen σ w := rfl

/-- Substituting a single letter for each letter (a renaming). -/
theorem substGen_single (f : Fin k → Fin k') (w : Word k) :
    substGen (fun i => [(f i, true)]) w = w.map fun p => (f p.1, p.2) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    rw [substGen_cons, ih]
    cases b <;> simp [invWord]

theorem invWord_append (w w' : Word k) : invWord (w ++ w') = invWord w' ++ invWord w := by
  simp [invWord, List.map_append, List.reverse_append]

theorem invWord_invWord (w : Word k) : invWord (invWord w) = w := by
  simp [invWord, List.map_reverse, Function.comp_def]

theorem substGen_invWord (σ : Fin k → Word k') (w : Word k) :
    substGen σ (invWord w) = invWord (substGen σ w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    rw [invWord_cons, substGen_append, ih, substGen_cons σ (i, b) w, invWord_append]
    cases b <;> simp [substGen, invWord_invWord]

end WordProblem

/-
Axiom check (`lean/scratch-BF/AxiomsW1.lean`, 2026-11-30): `isTrivial_tietze` depends on
[propext, Classical.choice, Quot.sound]; `evalW_substGen`, `substGen_single` on [propext];
`substGen_invWord` on [propext, Quot.sound].
-/
