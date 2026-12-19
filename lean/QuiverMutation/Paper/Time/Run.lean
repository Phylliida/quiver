import QuiverMutation.Paper.Time.FPoly
import QuiverMutation.DyadicDecide.LinExt

/-!
# A computable run of Algorithm 8.1 (values)

`runV D B` is the value of the computable run of steps 1 and 3–6 of Algorithm 8.1 on `B : Mat (m + 1)`, with the
descent of step 6 and its final check supplied by `D : DescOps` (PAPG's `descentVC`, `checkC`). Every real number of
Algorithm 8.1 is replaced by an exact rational computation:

* `f` is the list `fList B` (`fCheck`: monic of degree `n`);
* the precision is `p = ⌈(4n+8) log₂ 𝓗⌉ = Nat.clog 2 (𝓗^{4n+8})` (`precP`); the bisection grid has `2^{p+1}` in
  the denominator; `ρ̂ = x(lo)` (`rhoHat`), with `ρ ∈ (ρ̂, ρ̂ + 2^{-p}]`;
* an entry `γ` of `adj M(ρ)` or `K(U)` is decided from its value at `ρ̂` with the margin `θ = 𝓗^{1-n}/2`
  (`sgnQ`): Lemma 6.2(b) and the Lipschitz bounds make this exact;
* the order is Kahn's linear extension of the relation of `U_*` (`topoOrd`, `none` iff it has a cycle);
* the check `det(U + tUᵀ) = f(t)` is done at `t = 0, …, n` (`detCheck`);
* the trial rows are `w_j = round(𝓜(x(ρ̂) - t_j y(ρ̂)))` (`trialQ`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly

variable {n m : ℕ}

/-- One trial row of step 6: run Algorithm 5.2 on `(U, w)` and check its output (PAPG's `runCheckC`). -/
structure DescOps where
  row : ∀ {n : ℕ}, Mat n → Vec n → Costed Bool
  row_val : ∀ {n : ℕ} {U : Mat n} {w : Vec n}, IsUnitri U → (∀ ℓ, w ℓ ≠ 0) →
    ((row U w).val = true ↔ ∃ W, Outputs U w W ∧ GoodV (Wᵀ * U * W))

/-! ### The rational quantities -/

/-- The precision `p = ⌈(4n+8) log₂ 𝓗⌉` of §8.3. -/
def precP (n β : ℕ) : ℕ := Nat.clog 2 (Hn n β ^ (4 * n + 8))

/-- The grid exponent `P = p + 1`. -/
def gridP (n β : ℕ) : ℕ := precP n β + 1

/-- `ρ̂ = x(lo)`. -/
def rhoHat (P lo : ℕ) : ℚ := (gridN P lo : ℚ) / 2 ^ P

/-- The margin `θ = 𝓗^{1-n}/2`. -/
def theta (n β : ℕ) : ℚ := 1 / (2 * (Hn n β : ℚ) ^ (n - 1))

/-- The sign of `γ` decided from an approximation `a`: `0` below the margin. -/
def sgnQ (θ a : ℚ) : SignType := if θ ≤ |a| then (if 0 < a then 1 else -1) else 0

/-- The matrix `M(t)` over `ℚ`. -/
def pencilQ (B : Mat n) (k : Fin n → Fin n → ℤ) (t : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if i = j then 1 + t
    else if 0 < B i j then -(B i j : ℚ) * (-t) ^ k i j
    else if B i j < 0 then (B j i : ℚ) * (-t) ^ (1 - k j i)
    else 0

/-- `adj M(ρ̂)`. -/
def adjMQ (B : Mat (m + 1)) (t : ℚ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  (pencilQ B (Plane.Laurent.coeff B) t).adjugate

/-- The first column with an entry above the margin. -/
def colQ (θ : ℚ) (A : Matrix (Fin n) (Fin n) ℚ) : Option (Fin n) :=
  (List.finRange n).find? fun c => (List.finRange n).any fun i => decide (θ ≤ |A i c|)

/-- `±1` of a sign (`0 ↦ -1`, as `sgnZ`). -/
def sZ (s : SignType) : ℤ := if s = 1 then 1 else -1

/-- `U_* = ½(J S J - B)` for the signs `s`. -/
def ustarZ (B : Mat (m + 1)) (s : Fin (m + 1) → ℤ) : Mat (m + 1) :=
  fun i j => (s i * Smat B i j * s j - B i j) / 2

/-- The relation of `U_*`. -/
def relZ (B : Mat (m + 1)) (s : Fin (m + 1) → ℤ) (i j : Fin (m + 1)) : Prop := i ≠ j ∧ ustarZ B s i j ≠ 0

instance (B : Mat (m + 1)) (s : Fin (m + 1) → ℤ) : DecidableRel (relZ B s) :=
  fun i j => by unfold relZ; infer_instance

/-- Kahn's algorithm: a linear extension, or `none` if the relation has a cycle. -/
def topoOrd (E : Fin n → Fin n → Prop) [DecidableRel E] : Option (Equiv.Perm (Fin n)) :=
  match Dyadic.kahnK E n Finset.univ 0 (fun _ => 0) with
  | none => none
  | some key => some (Sel.sortBy fun v => (key v : ℤ))

/-- The check `det(U + tUᵀ) = f(t)` at `t = 0, …, n`. -/
def detCheck (U : Mat n) (F : List ℤ) : Bool :=
  (List.range (n + 1)).all fun t => decide ((U + (t : ℤ) • Uᵀ).det = LP.eval (t : ℤ) F)

/-- An integer matrix over `ℚ`. -/
def toQ (U : Mat n) : Matrix (Fin n) (Fin n) ℚ := U.map fun x : ℤ => (x : ℚ)

/-- `K(U)` at a rational point. -/
def KQ (U : Mat n) (t : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  -(toQ U)ᵀ * (toQ U + t • (toQ U)ᵀ).adjugate * toQ U

/-- The checks of step 5 from the decided signs. -/
def step5Q (U : Mat (m + 1)) (θ t : ℚ) : Bool :=
  decide (sgnQ θ (KQ U t 0 0) ≠ 0) && (List.finRange (m + 1)).all (fun i => decide (sgnQ θ (KQ U t i 0) ≠ 0)) &&
    (decide (StOk U fun i => sZ (sgnQ θ (KQ U t i 0))) ||
      decide (StOk U fun i => -sZ (sgnQ θ (KQ U t i 0))))

/-- The trial row `w_j` of (6.3). -/
def trialQ (U : Mat (m + 1)) (θ t : ℚ) (Mq : ℚ) (j : ℕ) : Vec (m + 1) :=
  fun i => round (Mq * (KQ U t i 0 - (tj (m + 1) t j : ℚ) * (-(sZ (sgnQ θ (KQ U t 0 0)) : ℚ) * KQ U t 0 i)))

/-- Step 6 with the trial rows. -/
def step6V (D : DescOps) (U : Mat (m + 1)) (θ t Mq : ℚ) : Bool :=
  (List.range' 1 (m + 2)).any fun j =>
    (List.finRange (m + 1)).all (fun i => decide (trialQ U θ t Mq j i ≠ 0)) &&
      (D.row U (trialQ U θ t Mq j)).val

/-- **Steps 1 and 3–6 of Algorithm 8.1** (values). -/
def runV (D : DescOps) (B : Mat (m + 1)) : Bool :=
  if fCheck B = false then false else
  let β := betaB B
  let P := gridP (m + 1) β
  let θ := theta (m + 1) β
  match rootLo (fList B) P with
  | none => false
  | some lo =>
    let t := rhoHat P lo
    match colQ θ (adjMQ B t) with
    | none => false
    | some c =>
      if (List.finRange (m + 1)).any (fun i => decide (sgnQ θ (adjMQ B t i c) = 0)) then false else
      let s : Fin (m + 1) → ℤ := fun i => sZ (sgnQ θ (adjMQ B t i c))
      match topoOrd (relZ B s) with
      | none => false
      | some o =>
        let U := companionAt B o
        if detCheck U (fList B) = false then false else
        if step5Q U θ t = false then false else
        step6V D U θ t (Mn (m + 1) β)

/-- **Algorithm 8.1** (values): step 2 if `S` is positive semidefinite, else steps 1 and 3–6. -/
def algV (D : DescOps) (B : Mat (m + 1)) : Bool :=
  if PSD.psdQ (m + 1) (smatQ B) then (List.finRange (m + 1)).any fun v => runV D (leaf B v)
  else runV D B

end QuiverMutation.Paper
