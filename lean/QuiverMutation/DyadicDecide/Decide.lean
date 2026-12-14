import QuiverMutation.DyadicDecide.Heights
import QuiverMutation.DyadicDescent.Spec
import QuiverMutation.UserImpl.Cap.CapConst
import QuiverMutation.UnitAlgoSound

/-!
# The dyadic decision procedure `decideDyadic` (writeup page 3; DYAD2)

Python (`mutation_acyclic_dyadic.py`):
```
def _connected(B):
    if ma.is_acyclic(B) or _extension_succeeds(B): return True
    order = _select(B)
    if order is None: return False
    n = len(B); beta = max(abs(x) for row in B for x in row)
    exponent = (2*n**6 + 6*n**5 + 30*n**4 + 15*n**3 + 3) // 4
    limit = (2*n).bit_length() + exponent * (n*(1 + beta)).bit_length()
    bits = min(64, limit)
    while True:
        weights = _heights(order, bits)
        try:
            frame = _Frame(order.U, weights, int(bits < limit))
            return ma.is_connected(ma.sym(frame.reduce()))
        except _Obstruction: return False
        except _MorePrecision:
            if bits == limit: return False
            bits = min(2*bits, limit)

def decide(B):
    return all(_connected([[B[i][j] for j in component] for i in component]) for component in ma.components(B))
```
`decideDyadic` follows this control flow (components `decideCompD`, `isAcyclicB`, `decideUnitC` =
`_extension_succeeds`, `selectD`, `heightsD`, DYAD1's descent `DyadicDescent.reduceD`, `isConnectedB`), with the
real-algebraic primitives realized by the library's oracle (DECIDE-SPEC §3). The precision loop has fuel `limit + 1`
(`bits ≥ 1` strictly increases until `limit`).

**Soundness** (`decideDyadic_sound_of`): from DYAD1's `SoundStmt`, every YES is correct (`wild_yes`).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-- `limit = (2n).bit_length() + exponent * (n(1+β)).bit_length()`, `exponent = capExp n`. -/
def limitD (B : Mat n) : ℕ := Nat.size (2 * n) + capExp n * Nat.size (n * (1 + maxAbs B))

/-- **The precision loop** (`bits` from `min(64, limit)`, doubling, capped at `limit`). -/
def precLoop (e : EO n) (limit : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, bits =>
    match heightsD e bits with
    | none => false
    | some w =>
      match DyadicDescent.reduceD e.U w (if bits < limit then 1 else 0) with
      | .ok V => isConnectedB (V + Vᵀ)
      | .obstruct => false
      | .more => if bits = limit then false else precLoop e limit f (min (2 * bits) limit)

/-- The wild branch of `_connected`. -/
def wildD (B : Mat n) : Bool :=
  match selectD B with
  | none => false
  | some (_, e) => precLoop e (limitD B) (limitD B + 1) (min 64 (limitD B))

/-- **`_connected(B)`**. -/
def connectedD (B : Mat n) : Bool := isAcyclicB B || (decideUnitC B).val || wildD B

/-- **`decide(B)`**: the components, each by `connectedD`. -/
def decideDyadic (B : Mat n) : Bool := decideCompD (fun B => connectedD B) n B

/-! ### Soundness -/

section Sound

variable (hS : DyadicDescent.SoundStmt)
include hS

theorem precLoop_sound {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)} {e : EO n}
    (hsel : selectD B = some (σ, e)) (L : ℕ) :
    ∀ (f bits : ℕ), precLoop e L f bits = true → MutationAcyclic B := by
  obtain ⟨hU, hroot, hlam⟩ := selectD_sound hsel
  intro f
  induction f with
  | zero => intro bits h; simp [precLoop] at h
  | succ f ih =>
    intro bits h
    simp only [precLoop] at h
    split at h
    · exact absurd h (by simp)
    rename_i w _
    split at h
    · rename_i V hV
      have hUu : IsUnitri e.U := by rw [hU]; exact companion_isUnitri _
      obtain ⟨hVu, hob, Lf, hgram, hroots⟩ := hS e.U w _ V hUu hV
      rw [hU] at hgram hroot hlam
      exact wild_yes hB σ hVu hob hgram hroots h hroot e.rp hlam
    · exact absurd h (by simp)
    · split_ifs at h
      exact ih _ h

theorem connectedD_sound {B : Mat n} (hB : IsSkew B) (h : connectedD B = true) : MutationAcyclic B := by
  simp only [connectedD, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact ⟨[], by simpa using (isAcyclicB_iff hB).1 h⟩
  · exact decideUnitC_sound B hB h
  · unfold wildD at h
    split at h
    · exact absurd h (by simp)
    · rename_i σ e hsel
      exact precLoop_sound hS hB hsel _ _ _ h

end Sound

/-- Soundness of the component split for a sound connected-case decider. -/
theorem decideCompD_sound (D : ∀ {m : ℕ}, Mat m → Bool)
    (hD : ∀ {m : ℕ} (B : Mat m), IsSkew B → D B = true → MutationAcyclic B) :
    ∀ (n : ℕ) (B : Mat n), IsSkew B → decideCompD D n B = true → MutationAcyclic B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB h
  cases n with
  | zero => exact ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompD, Bool.and_eq_true] at h
    exact (Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)).2
      ⟨hD _ (Comp.subM_skew hB _) h.1, ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _) h.2⟩

/-- **Soundness of `decideDyadic`**, given the descent's soundness statement. -/
theorem decideDyadic_sound_of (hS : DyadicDescent.SoundStmt) {B : Mat n} (hB : IsSkew B)
    (h : decideDyadic B = true) : MutationAcyclic B :=
  decideCompD_sound (fun B => connectedD B) (fun B hB h => connectedD_sound hS hB h) n B hB h

end QuiverMutation.Dyadic
