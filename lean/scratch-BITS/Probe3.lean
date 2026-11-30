import QuiverMutation.WordProblem.TwoGen

/-!
Probe 3 (BLUEPRINT-BITS, milestone B-W1): a generic Tietze lemma for `IsTrivial`.
Two presentations with substitutions `ι` (old → new) and `π` (new → old) such that relators go to
trivial words both ways and `ι ∘ π` is the identity in the new group have the same word problem
along `π`.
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

end WordProblem
