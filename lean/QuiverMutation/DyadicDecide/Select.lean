import QuiverMutation.DyadicDecide.Exact
import QuiverMutation.DyadicDecide.LinExt
import QuiverMutation.DyadicDecide.Winding

/-!
# Dyadic decision procedure: `_select(B)` (writeup page 3, step 2; DYAD2)

Python (`mutation_acyclic_dyadic.py`):
```
def _select(B):
    initial = ma.winding_order(B)
    if initial is None: return None
    base = ma.ExactOrder(B, initial, dominance=False)
    if base.type != 'wild': return None
    signs = [base.R.sign(p) for p in ma.perron_vectors(base)[0]]
    if 0 in signs: return None
    edges = [(i, j) if signs[i] == signs[j] else (j, i) for i, j in ma.orientation(B, initial)]
    order = ma.linear_extension(len(B), edges)
    if order is None: return None
    selected = ma.ExactOrder(B, order, dominance=False)
    if selected.type == 'wild' and ma.sign_test(selected, selected.lp): return selected
    return None
```
`perron_vectors(base)[0]` is `z = U⁻ᵀλ₊` in vertex coordinates (`z[order[a]] = Σ_k Ui[k][a] λ₊[k]`), i.e.
`Sel.zPoly (adjL U) U⁻¹ r₊ (o.symm x)` at the vertex `x`; `sign_test(od, lam)` is `E2E.A.lamTest` on the signs of
`λ₊` (no zero, `StOk(U, ±sgn)`).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-- The exact signs of `z = U⁻ᵀλ₊` at the vertices, for the order `o` with data `e`. -/
def zSigns (o : Equiv.Perm (Fin n)) (e : EO n) (x : Fin n) : SignType :=
  sgnR e.U (Sel.zPoly (adjL e.U) e.Ui e.rp (o.symm x))

/-- **`_select(B)`**: the selected order and its `ExactOrder` data. -/
def selectD (B : Mat n) : Option (Equiv.Perm (Fin n) × EO n) :=
  match Wind.windingOrder B with
  | none => none
  | some o0 =>
    match exactOrder B o0 with
    | none => none
    | some e0 =>
      if ∃ x, zSigns o0 e0 x = 0 then none else
      match linExt B o0 (zSigns o0 e0) with
      | none => none
      | some σ =>
        match exactOrder B σ with
        | none => none
        | some e => if E2E.A.lamTest e.U (rowSigns e.U e.rp) then some (σ, e) else none

/-- What a successful selection guarantees on every input. -/
theorem selectD_sound {B : Mat n} {σ : Equiv.Perm (Fin n)} {e : EO n} (h : selectD B = some (σ, e)) :
    e.U = companionAt B σ ∧ (∃ r : ℝ, 1 < r ∧ (toReal (phiU e.U)).charpoly.IsRoot r) ∧
      E2E.A.lamTest e.U (rowSigns e.U e.rp) = true := by
  unfold selectD at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  split_ifs at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  rename_i σ' hσ' e' he'
  split_ifs at h with hl
  cases h
  exact ⟨(exactOrder_sound he').1, (exactOrder_sound he').2, hl⟩

end QuiverMutation.Dyadic
