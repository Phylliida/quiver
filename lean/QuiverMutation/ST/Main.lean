import QuiverMutation.ST.Descent

/-!
# Speyer–Thomas, Theorem 1.4, proved

`speyerThomas'` has exactly the statement of the former axiom `speyerThomas`
(`Axioms/Literature.lean`), which is now a theorem defined from it.

* "only if": `ST.speyerThomas_onlyIf` (`ST/OnlyIf.lean`): the `c`-vectors of a seed are the classes
  of a noncrossing family (induction along the mutation sequence, [ST, L 4.18]), and noncrossing
  families satisfy conditions (1)–(3) (`ST/Noncrossing.lean`).
* "if": `ST.speyerThomas_if_of_connected` (`ST/Reach.lean`): vectors satisfying (1)–(3) are the
  classes of a noncrossing family (Hurwitz transitivity and braid lifting, `ST/Hurwitz.lean`,
  `ST/Braid.lean`), and every noncrossing family with real-root classes is reached from a
  signed-simple one (`ST.ncConnected`, the descent lemma of
  `docs/st-formalization/descent.md`, `ST/Descent.lean`).

The proof uses only Lean's standard axioms and imports nothing that depends on `Axioms.Literature`.
-/

namespace QuiverMutation

/-- **Speyer–Thomas, Theorem 1.4** (D. Speyer, H. Thomas, *Acyclic cluster algebras revisited*,
Abel Symp. 8 (2013); arXiv:1203.0277), with the statement of the former axiom `speyerThomas`. -/
theorem speyerThomas' {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) :
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) ↔
    ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0)) :=
  ⟨ST.speyerThomas_onlyIf B0 hskew hup v,
    ST.speyerThomas_if_of_connected hskew hup (ST.ncConnected hskew hup) v⟩

end QuiverMutation
