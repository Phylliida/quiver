import QuiverMutation.Seeds

/-!
# Fu–Keller from sign-coherence: definitions (Phase I, M1)

Blueprint: `docs/fk-formalization/BLUEPRINT.md`. Notation of Nakanishi–Zelevinsky [NZ]: the
principal-coefficient pattern **rooted at** a seed with exchange matrix `R` is `seedOf R`; its
`C`-matrix at the seed reached by `q` is `(seedOf R q).C = C_t^{R;t₀}`.

* `RootSC R`: every `c`-vector of the pattern rooted at `R` is sign-coherent.
* `SCBoth R`: `RootSC` at every root of the mutation classes of `R` and `-R` (the hypothesis of
  [NZ]; [DWZ II, Thm 1.7] + [FZ IV, Prop 5.6] for acyclic classes).
* `SCMutAcyclic`: sign-coherence at every seed of an acyclic mutation class (the Phase II gap).
* `gMut`, `backFrom`: verbatim copies of `QuiverMutation.gMut` (`Axioms/FuKeller.lean`) and
  `QuiverMutation.backFrom` (`FKChain.lean`), which could not be imported here (both files are
  archived in `lean/old/` since 2026-11-20).
* `oppC R q = C_{t₀}^{-B_t;t}`: the pattern rooted at `t` (the end of `q`) with exchange matrix
  `-B_t`, evaluated at the original root `t₀` (reached from `t` by `q.reverse`).

[NZ] T. Nakanishi, A. Zelevinsky, *On tropical dualities in cluster algebras*, arXiv:1101.3736.
-/

namespace QuiverMutation.FK

variable {n : ℕ}

/-- Sign-coherence of the `c`-vectors of the principal-coefficient pattern rooted at `R`. -/
def RootSC (R : Mat n) : Prop :=
  ∀ (q : List (Fin n)) (a : Fin n), (∀ i, 0 ≤ (seedOf R q).C i a) ∨ (∀ i, (seedOf R q).C i a ≤ 0)

/-- Sign-coherence at every root of the mutation classes of `R` and of `-R`. -/
def SCBoth (R : Mat n) : Prop := ∀ ks, RootSC (mutateSeq ks R) ∧ RootSC (mutateSeq ks (-R))

/-- The Phase II statement (the gap): sign-coherence of `c`-vectors for every initial seed of an
acyclic mutation class ([DWZ II, Thm 1.7] + [FZ IV, Prop 5.6]). -/
def SCMutAcyclic : Prop :=
  ∀ (m : ℕ) (B0 : Mat m), IsSkew B0 → IsAcyclic B0 → ∀ ks, RootSC (mutateSeq ks B0)

/-- The piecewise-linear transformation of [FK, Thm 6.3(e)] (verbatim copy of
`QuiverMutation.gMut`). -/
def gMut (b : Mat n) (l : Fin n) (g : Vec n) : Vec n := fun j =>
  if j = l then -g l else g j + pos (b j l) * g l - b j l * min (g l) 0

/-- The backward composition of the maps `φ (b_t) k` along `p`, starting from the exchange matrix
`B` at the beginning of `p` (verbatim copy of `QuiverMutation.backFrom`). -/
def backFrom (φ : Mat n → Fin n → Vec n → Vec n) : Mat n → List (Fin n) → Vec n → Vec n
  | _, [], v => v
  | B, k :: p, v => φ (mutate k B) k (backFrom φ (mutate k B) p v)

/-- `C_{t₀}^{-B_t;t}`: the `C`-matrix at `t₀` of the pattern rooted at `t` (reached from `t₀` by
`q`) with exchange matrix `-B_t`. -/
def oppC (R : Mat n) (q : List (Fin n)) : Mat n := (seedOf (-(mutateSeq q R)) q.reverse).C

@[simp] lemma oppC_nil (R : Mat n) : oppC R [] = 1 := rfl

@[simp] lemma backFrom_nil (φ : Mat n → Fin n → Vec n → Vec n) (B : Mat n) (v : Vec n) :
    backFrom φ B [] v = v := rfl

lemma backFrom_cons (φ : Mat n → Fin n → Vec n → Vec n) (B : Mat n) (k : Fin n)
    (p : List (Fin n)) (v : Vec n) :
    backFrom φ B (k :: p) v = φ (mutate k B) k (backFrom φ (mutate k B) p v) := rfl

end QuiverMutation.FK
