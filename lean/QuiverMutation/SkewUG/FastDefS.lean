import QuiverMutation.SkewUG.CompS
import QuiverMutation.SkewUG.FamilyS
import QuiverMutation.Affine.Solve

/-!
# The affine fast path for the fold of a component (definitions, SKEWAFF)

Component matrices in the convention of `IsRR`: `R : Matrix (Fin m) (Fin m) ℤ` (`R a b = ⟨c_a^∨, c_b⟩`); positions
`P : Fin m → ℤ` are played with `fireG Rᵀ` (`p_b ↦ p_b - r_ab p_a`). The fast path (`fastS R P`) returns the fired
totals of a word that, on affine data at negative level, acts like a sort of `P`:

1. `nullV`: a null vector of `R` (Gaussian elimination with last coordinate `1`, denominators cleared, divided
   by the gcd); checked positive, null, and with `Σ δ ≤ Dcap m`.
2. the level `ℓ = Σ δ_a P_a < 0` (checked).
3. `shearOf`: for each node `a < m - 1`, the least `k ∈ [1, K]` such that the greedy descent of `e_a + kδ`
   reaches a simple root `e_i` (`descW`, letters `l`); the shear word `W_a = a :: (l ++ [i] ++ l.reverse)` acts on
   roots as `z ↦ z - k ⟨e_a^∨, z⟩ δ`.
4. coefficients: `Σ_a cvS_a r_a = Σδ P - ℓ 1` on the coordinates `< m - 1` (`gsolve`), exponents
   `s_a = -round(cvS_a / (Σδ k_a |ℓ|))`; the prefix `E = Π_a W_a^{s_a}` with totals in closed form (`powTot`).
5. the tail: greedy firing of lexicographically positive coordinates of `(p, β)` (`β` the image of `-1`),
   with fuel `Ftail m`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

/-! ### Words acting on vectors and totals -/

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The word `w` repeated `n` times. -/
def repW (w : List ι) : ℕ → List ι
  | 0 => []
  | n + 1 => w ++ repW w n

end Words

/-! ### Constants -/

/-- The period bound `K = 4 (m+1)^{10}`. -/
def Kper (m : ℕ) : ℕ := 4 * (m + 1) ^ 10

/-- The cap on `Σ δ`. -/
def Dcap (m : ℕ) : ℕ := 13 * (m + 1) ^ 10

/-- The descent fuel for `e_a + kδ`. -/
def Fk (m k : ℕ) : ℕ := (k + 2) * (m + 1) ^ 10

/-- The tail fuel. -/
def Ftail (m : ℕ) : ℕ := (2 * m * Kper m * Dcap m + 1) * (m + 1) ^ 10 + 1

section Fast

variable {m : ℕ} (R : Matrix (Fin m) (Fin m) ℤ)

/-! ### The null vector -/

/-- The principal submatrix of `R` (indices `< m - 1`). -/
def subA (i j : Fin (m - 1)) : ℚ := (R (emb i) (emb j) : ℚ)

/-- Its transpose. -/
def subAT (i j : Fin (m - 1)) : ℚ := (R (emb j) (emb i) : ℚ)

/-- The entry in the last column (`0` if `m = 0`). -/
def lastCol (a : Fin m) : ℤ := ∑ b : Fin m, if m - 1 ≤ b.val then R a b else 0

/-- A rational null vector with last coordinate `1`. -/
def nullQ : Fin m → ℚ :=
  let s := gsolve (m - 1) (subA R) (fun i => -(lastCol R (emb i) : ℚ))
  fun a => if h : a.val < m - 1 then s ⟨a.val, h⟩ else 1

/-- The lcm of the denominators. -/
def denL (v : Fin m → ℚ) : ℕ := (List.finRange m).foldl (fun acc a => Nat.lcm acc (v a).den) 1

/-- Denominators cleared. -/
def clearD (v : Fin m → ℚ) : Fin m → ℤ := fun a => (v a).num * ((denL v : ℤ) / (v a).den)

/-- The gcd of the entries. -/
def gcdL (v : Fin m → ℤ) : ℤ := (List.finRange m).foldl (fun acc a => (Int.gcd acc (v a) : ℤ)) 0

/-- Divided by the gcd. -/
def primV (v : Fin m → ℤ) : Fin m → ℤ := fun a => v a / gcdL v

/-- **The null vector.** -/
def nullV : Fin m → ℤ := primV (clearD (nullQ R))

/-- The checks on the null vector. -/
def nullOK (δ : Fin m → ℤ) : Bool :=
  decide ((∀ a, 0 < δ a) ∧ (∀ a, ∑ j, R a j * δ j = 0) ∧ ∑ a, δ a ≤ (Dcap m : ℤ))

/-! ### Shears -/

/-- Greedy descent recording the letters: `some (letters, i)` when the simple root `e_i` is reached. -/
def descW : ℕ → (Fin m → ℤ) → Option (List (Fin m) × Fin m)
  | 0, x => ((List.finRange m).find? fun i => decide (x = UGFinite.e i)).map fun i => ([], i)
  | f + 1, x =>
    match (List.finRange m).find? (fun i => decide (x = UGFinite.e i)) with
    | some i => some ([], i)
    | none =>
      match firstPos R x with
      | none => none
      | some j => (descW f (rr R j x)).map fun r => (j :: r.1, r.2)

/-- The shear data of node `a`: the least `k ∈ [1, K]` with a successful descent of `e_a + kδ`, and the shear
word. -/
def shearOf (δ : Fin m → ℤ) (a : Fin m) : Option (ℕ × List (Fin m)) :=
  (List.range (Kper m)).findSome? fun k0 =>
    (descW R (Fk m (k0 + 1)) (UGFinite.e a + ((k0 + 1 : ℕ) : ℤ) • δ)).map fun r =>
      (k0 + 1, a :: (r.1 ++ [r.2] ++ r.1.reverse))

/-! ### Powers of a word in closed form -/

/-- Totals and end functional of `w^n` from `q`, when the shift `S = playG Rᵀ q w - q` is fixed by `w`
(checked: `playG Rᵀ S w = S`). -/
def powTot (w : List (Fin m)) (n : ℕ) (q : Fin m → ℤ) : Option ((Fin m → ℤ) × (Fin m → ℤ)) :=
  let S := playG R.transpose q w - q
  if playG R.transpose S w = S then
    some ((n : ℤ) • regG R.transpose q w + ((n * (n - 1) / 2 : ℕ) : ℤ) • regG R.transpose S w, q + (n : ℤ) • S)
  else none

/-- Signed powers: `w^s` for `s ≥ 0`, `(w.reverse)^{-s}` for `s < 0`; totals and end functional. -/
def spowTot (w : List (Fin m)) (s : ℤ) (q : Fin m → ℤ) : Option ((Fin m → ℤ) × (Fin m → ℤ)) :=
  if 0 ≤ s then powTot R w s.toNat q else powTot R w.reverse (-s).toNat q

/-- The signed power as a word. -/
def spowW (w : List (Fin m)) (s : ℤ) : List (Fin m) :=
  if 0 ≤ s then repW w s.toNat else repW w.reverse (-s).toNat

/-! ### The tail -/

/-- Lexicographic positivity of `p + ε β`. -/
def lexPos (p β : ℤ) : Bool := decide (0 < p ∨ (p = 0 ∧ 0 < β))

/-- Greedy firing of lexicographically positive coordinates; the fired totals of `p`. -/
def tailT : ℕ → (Fin m → ℤ) → (Fin m → ℤ) → Option (Fin m → ℤ)
  | 0, p, β => if ∀ j, lexPos (p j) (β j) = false then some 0 else none
  | f + 1, p, β =>
    match (List.finRange m).find? (fun j => lexPos (p j) (β j)) with
    | none => some 0
    | some j => (tailT f (fireG R.transpose p j) (fireG R.transpose β j)).map fun T => Pi.single j (p j) + T

/-! ### The prefix -/

/-- The prefix: signed powers of the shear words of the nodes `a < m - 1`, in order. Returns the totals and the
end functionals `(p, β)`. -/
def prefixTot (W : Fin (m - 1) → List (Fin m)) (s : Fin (m - 1) → ℤ) (p β : Fin m → ℤ) :
    Option ((Fin m → ℤ) × (Fin m → ℤ) × (Fin m → ℤ)) :=
  (List.finRange (m - 1)).foldl (fun acc a => acc.bind fun t =>
    (spowTot R (W a) (s a) t.2.1).bind fun r =>
      (spowTot R (W a) (s a) t.2.2).map fun r' => (t.1 + r.1, r.2, r'.2)) (some (0, p, β))

/-- The prefix as a word. -/
def prefixW (W : Fin (m - 1) → List (Fin m)) (s : Fin (m - 1) → ℤ) : List (Fin m) :=
  ((List.finRange (m - 1)).map fun a => spowW (W a) (s a)).flatten

/-! ### The fast path -/

/-- **The affine fast path**: the fired totals, or `none`. -/
def fastS (P : Fin m → ℤ) : Option (Fin m → ℤ) :=
  let δ := nullV R
  if nullOK R δ = false then none else
  let ℓ := ∑ a, δ a * P a
  if 0 ≤ ℓ then none else
  if hsh : ∀ a : Fin (m - 1), (shearOf R δ (emb a)).isSome then
    let sh : Fin (m - 1) → ℕ × List (Fin m) := fun a => (shearOf R δ (emb a)).get (hsh a)
    let Sd : ℤ := ∑ a, δ a
    let cvS := gsolve (m - 1) (subAT R) (fun i => ((Sd * P (emb i) - ℓ : ℤ) : ℚ))
    let s : Fin (m - 1) → ℤ := fun a => -round (cvS a / ((Sd * (sh a).1 * (-ℓ) : ℤ) : ℚ))
    (prefixTot R (fun a => (sh a).2) s P (fun _ => -1)).bind fun r =>
      (tailT R (Ftail m) r.2.1 r.2.2).map fun T => r.1 + T
  else none

end Fast

/-! ### Folding a component of a vector -/

section Fold

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

/-- The nodes of `c` in increasing order. -/
def csOf (c : Finset (Fin n)) : List (Fin n) := c.sort (· ≤ ·)

/-- The node of index `a`. -/
def gtOf (c : Finset (Fin n)) (a : Fin (csOf c).length) : Fin n := (csOf c).get a

/-- The component matrix (convention of `IsRR` for the coroot side): `R a b = A (c_b) (c_a)`; positions are
played with `fireG Rᵀ`, `p_b ↦ p_b - A (c_b) (c_a) p_a`. -/
def compR (c : Finset (Fin n)) : Matrix (Fin (csOf c).length) (Fin (csOf c).length) ℤ :=
  fun a b => A (gtOf c b) (gtOf c a)

/-- The positions on the component. -/
def posC (c : Finset (Fin n)) (x : Fin n → ℤ) : Fin (csOf c).length → ℤ := fun a => pairC A x (gtOf c a)

/-- Subtract fired totals. -/
def subTot (c : Finset (Fin n)) (x : Fin n → ℤ) (Rt : Fin (csOf c).length → ℤ) : Fin n → ℤ :=
  x - ∑ a, Rt a • UGFinite.e (gtOf c a)

/-- The PD simulation on the component: greedy firing with fuel; `true` when finished. -/
def simC (c : Finset (Fin n)) : ℕ → (Fin n → ℤ) → (Fin n → ℤ) × Bool
  | 0, x => (x, decide (∀ a, pairC A x (gtOf c a) ≤ 0))
  | f + 1, x =>
    match (List.finRange (csOf c).length).find? (fun a => decide (0 < pairC A x (gtOf c a))) with
    | none => (x, true)
    | some a => simC c f (rr A (gtOf c a) x)

/-- **Fold of a component**: the PD simulation, then the fast path from where it stopped. -/
def foldC (c : Finset (Fin n)) (x : Fin n → ℤ) : Option (Fin n → ℤ) :=
  let r := simC A c ((n + 1) ^ 8 + 1) x
  if r.2 then some r.1 else
    (fastS (compR A c) (posC A c r.1)).map fun Rt => subTot c r.1 Rt

/-- **Fold of `T`**: fold the component of each node of `T` in turn. -/
def foldT (T : Finset (Fin n)) (x : Fin n → ℤ) : Option (Fin n → ℤ) :=
  (List.finRange n).foldl (fun ox σ => ox.bind fun x => if σ ∈ T then foldC A (compS A T σ) x else some x)
    (some x)

end Fold

end SkewUG

end QuiverMutation
