import QuiverMutation.DecideCost

/-!
# Computations with an isomorphism oracle

`OCosted α` extends the step counter `Costed` of `DecideCost.lean` by the list of oracle queries made, in order.
A query is a size `m` and two `m × m` integer matrices. The oracle itself is a function argument
`iso : (m : ℕ) → Mat m → Mat m → Bool`; `ask iso m A A'` returns its answer, logs the query, and charges `2 m²`
steps for writing the query down. Oracle answers are not charged otherwise: `cost` counts the steps of the
reduction, `queries` the oracle calls with their inputs.

`IsoOracle iso`: `iso` decides isomorphism of weighted quivers (skew-symmetric integer matrices up to a
relabelling of the vertices). This is the specification of the oracle in an oracle reduction.
-/

namespace QuiverMutation

namespace GIUp

/-- An oracle query: a size and two matrices of that size. -/
abbrev Query := Σ m : ℕ, Mat m × Mat m

/-- A value, the steps spent outside the oracle, and the oracle queries made. -/
structure OCosted (α : Type) where
  val : α
  cost : ℕ
  queries : List Query

namespace OCosted

instance : Monad OCosted where
  pure a := ⟨a, 0, []⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost, x.queries ++ (f x.val).queries⟩

variable {α β : Type}

@[simp] lemma val_pure (a : α) : (pure a : OCosted α).val = a := rfl
@[simp] lemma cost_pure (a : α) : (pure a : OCosted α).cost = 0 := rfl
@[simp] lemma queries_pure (a : α) : (pure a : OCosted α).queries = [] := rfl
@[simp] lemma val_bind (x : OCosted α) (f : α → OCosted β) : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma cost_bind (x : OCosted α) (f : α → OCosted β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] lemma queries_bind (x : OCosted α) (f : α → OCosted β) :
    (x >>= f).queries = x.queries ++ (f x.val).queries := rfl

end OCosted

open OCosted

/-- `k` steps, no query. -/
def otick (k : ℕ) : OCosted Unit := ⟨(), k, []⟩

@[simp] lemma val_otick (k : ℕ) : (otick k).val = () := rfl
@[simp] lemma cost_otick (k : ℕ) : (otick k).cost = k := rfl
@[simp] lemma queries_otick (k : ℕ) : (otick k).queries = [] := rfl

/-- A computation without oracle calls. -/
def liftC {α : Type} (x : Costed α) : OCosted α := ⟨x.val, x.cost, []⟩

@[simp] lemma val_liftC {α : Type} (x : Costed α) : (liftC x).val = x.val := rfl
@[simp] lemma cost_liftC {α : Type} (x : Costed α) : (liftC x).cost = x.cost := rfl
@[simp] lemma queries_liftC {α : Type} (x : Costed α) : (liftC x).queries = [] := rfl

/-- **An oracle call**: the answer of `iso`, the query logged, `2 m²` steps to write it. -/
def ask (iso : (m : ℕ) → Mat m → Mat m → Bool) (m : ℕ) (A A' : Mat m) : OCosted Bool :=
  ⟨iso m A A', 2 * m * m, [⟨m, (A, A')⟩]⟩

@[simp] lemma val_ask (iso : (m : ℕ) → Mat m → Mat m → Bool) (m : ℕ) (A A' : Mat m) :
    (ask iso m A A').val = iso m A A' := rfl
@[simp] lemma cost_ask (iso : (m : ℕ) → Mat m → Mat m → Bool) (m : ℕ) (A A' : Mat m) :
    (ask iso m A A').cost = 2 * m * m := rfl
@[simp] lemma queries_ask (iso : (m : ℕ) → Mat m → Mat m → Bool) (m : ℕ) (A A' : Mat m) :
    (ask iso m A A').queries = [⟨m, (A, A')⟩] := rfl

/-- **The oracle specification**: on skew-symmetric inputs (weighted quivers), `iso` decides whether `A'` is a
relabelling of `A`, i.e. whether the two weighted quivers are isomorphic. -/
def IsoOracle (iso : (m : ℕ) → Mat m → Mat m → Bool) : Prop :=
  ∀ (m : ℕ) (A A' : Mat m), IsSkew A → IsSkew A' → (iso m A A' = true ↔ ∃ π : Equiv.Perm (Fin m), relabel π A = A')

end GIUp

end QuiverMutation
