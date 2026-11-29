import QuiverMutation.Affine.Algo

/-!
# The affine macro (computable)

For a component given by a node list `cs` (indices `Fin m`, `m = cs.length`), `fastC` runs the elementary
affine macro of prover round 13 (`prover-logs-12.txt`, l. 246–332; `affine_elem.py`):

1. the component matrix `M = compM`, its null vector `δ = kernelVec`, the checks that `M` is a connected
   symmetric GCM with `δ > 0`, `M δ = 0` (otherwise `none`); the initial flag test;
2. `b ∈ {1,2}^m` (`chooseB`), the family `Qfam t = q(t) − ε b`, `q(t) = −b/b(δ) + t v`, `v = p − ℓ b/b(δ)`;
3. the shear data (`shearData`) and the coefficients `cv` of `v` in the basis `d_j`;
4. the upper end `U` (`1/|ℓ|` if `ℓ < 0`; otherwise from the height exponent `heightExpC`, an oracle search);
5. random access (`raC`): pre-apply shear powers rounding `t·cv`, then sort the tail (`tailSort`);
6. if the state at `U` is not flagged: return it when `ℓ < 0` and the component is exhausted; otherwise bisect
   (`bisectC`) keeping an unflagged left end, and finish with the final block (`blockC`), stopping at the
   first flagged state.

Every height decision is an oracle query (`flagC`, `heightExpC`). The result is `none` whenever a step
fails; its soundness (`Correct.lean`) does not depend on the searches, only on the checks.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ} (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n)

/-! ### The choice of `b` -/

/-- The candidates `(1,…,1)` and `(1,…,2,…,1)`. -/
def bCands (m : ℕ) : List (Fin m → ℤ) :=
  (fun _ => 1) :: (List.finRange m).map fun k i => if i = k then 2 else 1

/-- `b ∈ {1,2}^m` with `v = p − ℓ b/b(δ) ≠ 0`, if any. -/
def chooseB {m : ℕ} (p δ : Fin m → ℤ) : Fin m → ℤ :=
  ((bCands m).find? fun b => decide (vvec p b δ ≠ 0)).getD fun _ => 1

lemma chooseB_pos {m : ℕ} (p δ : Fin m → ℤ) (i : Fin m) : 0 < chooseB p δ i := by
  have hc : ∀ b ∈ bCands m, 0 < b i := by
    intro b hb
    simp only [bCands, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hb
    rcases hb with rfl | ⟨k, rfl⟩
    · norm_num
    · show 0 < if i = k then (2 : ℤ) else 1
      split_ifs <;> norm_num
  unfold chooseB
  rcases h : (bCands m).find? (fun b => decide (vvec p b δ ≠ 0)) with _ | b
  · simp
  · simp only [Option.getD_some]; exact hc b (List.mem_of_find?_eq_some h)

/-! ### The height exponent -/

/-- `2^k φ(Γ c_a) > φ(Γ y)` for every node of the component. -/
def ExpOK (O : RawO n) (y : Fin n) (cs : List (Fin n)) (Γ : Fin n → Vec n) (k : ℕ) : Prop :=
  ∀ a : Fin cs.length, (O.lin ((2 ^ k : ℤ) • Γ (cs.get a) - Γ y)).val = SignType.pos

instance (O : RawO n) (y : Fin n) (cs : List (Fin n)) (Γ : Fin n → Vec n) :
    DecidablePred (ExpOK O y cs Γ) := fun k => by
  unfold ExpOK; infer_instance

lemma exists_expOK (cs : List (Fin n)) (Γ : Fin n → Vec n)
    (h : ∀ a : Fin cs.length, (O.lin (Γ (cs.get a))).val = SignType.pos) : ∃ k, ExpOK O y cs Γ k := by
  have hpos : ∀ a : Fin cs.length, 0 < ev φ (Γ (cs.get a)) := fun a => by
    have := h a; rwa [O.lin_spec, sign_eq_pos_iff'] at this
  have hk : ∀ a : Fin cs.length, ∃ k : ℕ, ev φ (Γ y) < 2 ^ k * ev φ (Γ (cs.get a)) := by
    intro a
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ev φ (Γ y) / ev φ (Γ (cs.get a))) (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, by rwa [div_lt_iff₀ (hpos a)] at hk⟩
  choose K hK using hk
  refine ⟨∑ a, K a, fun a => ?_⟩
  rw [O.lin_spec, sign_eq_pos_iff', ev_sub', ev_smul, sub_pos]
  have hle : (2 : ℝ) ^ K a ≤ 2 ^ (∑ b, K b) :=
    pow_le_pow_right₀ (by norm_num) (Finset.single_le_sum (fun b _ => Nat.zero_le (K b)) (Finset.mem_univ a))
  push_cast
  calc ev φ (Γ y) < 2 ^ K a * ev φ (Γ (cs.get a)) := hK a
    _ ≤ 2 ^ (∑ b, K b) * ev φ (Γ (cs.get a)) := mul_le_mul_of_nonneg_right hle (hpos a).le

/-- The height exponent: the least `k` with `2^k φ(Γ c_a) > φ(Γ y)` for all nodes, found by an oracle search
(linear in `k`); `0` if some node has nonpositive height. The cost counts every query. -/
def heightExpC (cs : List (Fin n)) (Γ : Fin n → Vec n) : Costed ℕ :=
  if h : ∀ a : Fin cs.length, (O.lin (Γ (cs.get a))).val = SignType.pos then
    let K := Nat.find (exists_expOK O y cs Γ h)
    ⟨K, ∑ a : Fin cs.length, (O.lin (Γ (cs.get a))).cost +
      ∑ k ∈ Finset.range (K + 1), ∑ a : Fin cs.length,
        ((O.lin ((2 ^ k : ℤ) • Γ (cs.get a) - Γ y)).cost + 3 * n)⟩
  else ⟨0, ∑ a : Fin cs.length, (O.lin (Γ (cs.get a))).cost⟩

/-! ### The upper end and the bisection length -/

/-- The upper end in the unlimited case: `⌊(1 + N D)/v(z)⌋ + 1` for `z = ±e_{i₀}`, `v(z) > 0`, and
`D = |d_j(z)| ≠ 0`. -/
def Ubig {m : ℕ} (v : Fin m → ℚ) (d : List (Fin m → ℤ)) (N : ℕ) : ℚ :=
  match (List.finRange m).find? (fun i => decide (v i ≠ 0)) with
  | none => 1
  | some i0 =>
    let sgn : ℤ := if 0 < v i0 then 1 else -1
    let D : ℕ := ((d.map fun dj => (sgn * dj i0).natAbs).find? (· ≠ 0)).getD 1
    ((⌊(1 + (N : ℚ) * D) / |v i0|⌋ : ℤ) + 1 : ℚ)

/-- The separation bound `H` on the denominators of event times (from the coordinate bound `1 + 2M` on
representatives of root images). -/
def sepBound {m : ℕ} (p b δ : Fin m → ℤ) : ℕ :=
  ((bdel b δ).natAbs * ∑ a, (p a).natAbs + 2 * m * (lev p δ).natAbs) * (1 + 2 * classBound m) + 1

/-- The number of bisection steps: interval width below `1/H²`. -/
def bisectLen {m : ℕ} (U : ℚ) (p b δ : Fin m → ℤ) : ℕ :=
  Nat.log2 (⌈U⌉₊ * sepBound p b δ ^ 2) + 2

/-- Fuel for the sorting tail of random access (polynomially many candidate roots per image). -/
def tailFuel (m : ℕ) (k : ℤ) : ℕ :=
  classBound m * (4 * (m + 1) * (1 + 2 * classBound m) + 2 * m * k.natAbs + 4)

/-! ### Random access -/

/-- The shear prefix for parameter `t`: powers rounding `t·cv` (inverse words for positive exponents). -/
def shearPre {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (words : List (List (Fin m))) (cv : List ℚ)
    (t : ℚ) : EMat (Fin m) :=
  (words.zip cv).foldl (fun acc wc =>
    let e : ℤ := round (t * wc.2)
    acc * (if 0 < e then powSq (mats M wc.1.reverse) e.toNat else powSq (mats M wc.1) (-e).toNat)) 1

/-- Random access to the sorting action of `Q`: shear prefix, then the sorting tail. -/
def raC {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (words : List (List (Fin m))) (cv : List ℚ) (fuel : ℕ)
    (t : ℚ) (Q : Fin m → LQ) : Option (EMat (Fin m)) :=
  tailSort M (actS (shearPre M words cv t) Q) fuel (shearPre M words cv t)

/-- The step count of one random access (unit-cost model): the words, `O(log e)` products of extended
matrices per power (`4m³` steps each), the action on `Q`, and the tail (`4m² + 4m` per letter). -/
def raCost {m : ℕ} (words : List (List (Fin m))) (cv : List ℚ) (fuel : ℕ) (t : ℚ) : ℕ :=
  ((words.zip cv).map fun wc =>
    (wc.1.length + 1) * 4 * m ^ 2 + (2 * Nat.log2 (round (t * wc.2)).natAbs + 3) * 4 * m ^ 3).sum +
    4 * m ^ 2 + fuel * (4 * m ^ 2 + 4 * m)

/-! ### Bisection and the final block -/

/-- Bisection on `[tL, tR]` keeping an unflagged left end: `k` steps. -/
def bisectC {m : ℕ} (ra : ℚ → Option (EMat (Fin m))) (rc : ℚ → ℕ) (flagOf : EMat (Fin m) → Costed Bool) :
    ℕ → ℚ → EMat (Fin m) → ℚ → Costed (Option (ℚ × EMat (Fin m) × ℚ))
  | 0, tL, XL, tR => pure (some (tL, XL, tR))
  | k + 1, tL, XL, tR => do
    tick (rc ((tL + tR) / 2) + 4)
    match ra ((tL + tR) / 2) with
    | none => pure none
    | some Xm => do
      let f ← flagOf Xm
      if f then bisectC ra rc flagOf k tL XL ((tL + tR) / 2)
      else bisectC ra rc flagOf k ((tL + tR) / 2) Xm tR

/-- The final block: sort `R` letter by letter, applying each move to the actual state, and stop at the first
flagged state. -/
def blockC (A : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) :
    (Fin m → LQ) → (Fin n → Vec n) → ℕ → Costed (Option (Fin n → Vec n))
  | _, _, 0 => pure none
  | R, Γc, f + 1 => match firstPos R with
    | none => pure none
    | some a => do
      tick (2 * n * n + 4 * n + 4 * m)
      let Γ' := fireAt A Γc y (c a)
      let fl ← flagC A O S y Γ'
      if fl then pure (some Γ') else blockC A O S y M c (fireG M R a) Γ' f

/-! ### The fast path on one component -/

/-- Steps for the component data and the precomputation (searches over at most `classBound m + 1` images,
linear algebra of size `m`). -/
def preCost (n m : ℕ) : ℕ := 4 * m ^ 2 * n ^ 2 + 100 * (classBound m + 2) ^ 2 * (m + 1) ^ 4

/-- **The elementary affine macro on one component** (`none` if a check or a search fails). -/
def fastC (cs : List (Fin n)) (Γ : Fin n → Vec n) : Costed (Option (Fin n → Vec n)) :=
  if hm : 0 < cs.length then
    if gcmCheck (compM A Γ cs) && connCheck (compM A Γ cs) &&
        nullCheck (compM A Γ cs) (kernelVec cs.length (compM A Γ cs)) then do
      tick (preCost n cs.length)
      let f0 ← flagC A O S y Γ
      if f0 then pure (some Γ) else
      let M := compM A Γ cs
      let p := posV A Γ y cs
      let δ := kernelVec cs.length M
      let b := chooseB p δ
      let ℓ := lev p δ
      match shearData M δ ⟨0, hm⟩ (classBound cs.length + 1) with
      | none => pure none
      | some sd => do
        let cv := basisCoeffs sd.d (vvec p b δ)
        let K ← heightExpC O y cs Γ
        let U : ℚ := if ℓ < 0 then 1 / (-(ℓ : ℚ)) else max 0 (Ubig (vvec p b δ) sd.d (2 ^ K + 1))
        let fuel := tailFuel cs.length sd.k
        let ra := fun t : ℚ => raC M sd.words cv fuel t (Qfam p b δ t)
        let rc := raCost sd.words cv fuel
        tick (rc U)
        match ra U with
        | none => pure none
        | some XU => do
          let fU ← flagC A O S y (stateOf A Γ y cs XU)
          if !fU then
            pure (if decide (ℓ < 0 ∧ ∀ a, posR A (stateOf A Γ y cs XU) y (cs.get a) ≤ 0)
              then some (stateOf A Γ y cs XU) else none)
          else do
            let r ← bisectC ra rc (fun X => flagC A O S y (stateOf A Γ y cs X)) (bisectLen U p b δ) 0 1 U
            match r with
            | none => pure none
            | some (_, XL, tR) =>
              blockC A O S y M cs.get (actS XL (Qfam p b δ tR)) (stateOf A Γ y cs XL)
                (classBound cs.length + 1)
    else pure none
  else pure none

/-! ### Components, the fallback and the macro -/

/-- The nodes of `P`, in increasing order. -/
def nodesOf (P : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∈ P)

/-- The component of `i` in `P`: `n` rounds of closure under nonzero pairings, as a node list. -/
def compOf (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) : List (Fin n) :=
  nodesOf ((fun C : Finset (Fin n) => C ∪ P.filter fun τ => ∃ σ ∈ C, bil A (Γ σ) (Γ τ) ≠ 0)^[n]
    (if i ∈ P then {i} else ∅))

/-- One component: a short simulation (enough on positive definite components), then the fast path from
where it stopped. -/
def compRun (cs : List (Fin n)) (Γ : Fin n → Vec n) : Costed (Fin n → Vec n) := do
  let r ← simP A O S cs.toFinset y ((cs.length + 1) ^ 3 + 1) Γ
  if r.2 then pure r.1 else do
    let o ← fastC A O S y cs r.1
    pure (o.getD r.1)

/-- Phase 1: every component of `P` in turn. -/
def phase1 (P : Finset (Fin n)) : List (Fin n) → (Fin n → Vec n) → Costed (Fin n → Vec n)
  | [], Γ => pure Γ
  | i :: l, Γ => do
    tick (n ^ 3 + n * n)
    let Γ' ← compRun A O S y (compOf A Γ P i) Γ
    phase1 P l Γ'

/-- The end test: a T-position, or no node of `P` positive. -/
def endC (A : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n) (P : Finset (Fin n)) (Γ : Fin n → Vec n) : Costed Bool := do
  let t ← tposC O A S y Γ
  tick (n * n * n)
  pure (t || decide (∀ σ ∈ P, posR A Γ y σ ≤ 0))

/-- The fallback: if the end is not reached, simulate with fuel `2^K + 1`, where `2^K φ(Γ σ) > φ(Γ y)` for
all `σ ∈ P` (an oracle search). Never used when phase 1 reaches the end. -/
def naiveFinish (P : Finset (Fin n)) (Γ : Fin n → Vec n) : Costed (Fin n → Vec n) := do
  let e ← endC A O S y P Γ
  if e then pure Γ else do
    let K ← heightExpC O y (nodesOf P) Γ
    let r ← simP A O S P y (2 ^ K + 1) Γ
    pure r.1

/-- **The affine macro** for the reduction of `y` modulo `S`, on a set `P ⊆ S`. -/
def affMacro (Γ : Fin n → Vec n) (P : Finset (Fin n)) : Costed (Fin n → Vec n) := do
  let Γ1 ← phase1 A O S y P (nodesOf P) Γ
  naiveFinish A O S y P Γ1

end Affine

end QuiverMutation
