import QuiverMutation.DyadicDecide.Select

/-!
# Dyadic decision procedure: `_heights(order, bits)` (writeup page 4; DYAD2)

Python (`mutation_acyclic_dyadic.py`):
```
def _heights(order, bits):
    rho = order.R; degree = order.n + 1; scale = 1 << bits; work = bits + 8
    plus, minus = order.lp, order.lm
    a = next(p for p in plus if rho.sign(p)); b = next(p for p in minus if rho.sign(p))
    a, b = ma.pscale(a, rho.sign(a)), ma.pscale(b, rho.sign(b))
    pairs = [(rho.reduce(ma.pmul(x, b)), rho.reduce(ma.pmul(y, a))) for x, y in zip(plus, minus)]
    while True:
        rho.refine_to(work)
        upper = ma.iroot_ceil(1 << (work*degree + 1), degree)
        t = (Fraction(upper - 1, 1 << work), Fraction(upper, 1 << work))
        bounds = []
        for x, y in pairs:
            lo, hi = ma.iv_mul(t, rho.bounds(x), work)
            left, right = rho.bounds(y)
            bounds.append((lo + left, hi + right))
        size = max(max(-lo, hi) for lo, hi in bounds)
        if size and all(4*scale*(hi - lo) <= size for lo, hi in bounds):
            return [round(scale*lo / size) for lo, hi in bounds]
        work *= 2
```
Lean: `λ₊ = lpRow e`, `λ₋ = lmRow e` (with the relative sign `ε`), `a, b` their first entries of nonzero sign, made
positive (`absP`); the pairs are not reduced modulo the minimal polynomial (Python reduces modulo `h`; the value at
`ρ` is the same, only the enclosures differ). `refine_to(work)` is realized by `kW e W = W + size(S)` bisections of
`[0, S]` with `rootTest` (width `S/2^k ≤ 2^{-W}`); `boundsP` is `Rho.bounds` (monotone evaluation on `[lo, hi]`,
`lo ≥ 0`), `ivMul` is `iv_mul` (outward rounding to `2^{-W}`), `irootCeil` is `iroot_ceil` (binary search for the
least `r` with `r^p ≥ x`), `roundHE` is Python's `round` on a `Fraction` (half to even). The loop has fuel `hFuel`
(Python loops until success).
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-! ### Arithmetic helpers -/

/-- Binary search for the least `r` with `r^p ≥ x`, keeping `lo^p < x ≤ hi^p`. -/
def irootLoop (x p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else if x ≤ ((lo + hi) / 2) ^ p then irootLoop x p f lo ((lo + hi) / 2)
    else irootLoop x p f ((lo + hi) / 2) hi

/-- **`iroot_ceil(x, p)`**: the least `r ≥ 0` with `r^p ≥ x` (`p ≥ 1`). -/
def irootCeil (x p : ℕ) : ℕ := if x ≤ 1 then x else irootLoop x p (Nat.size x + 1) 0 x

/-- `Rho.bounds(p)` on the bracket `[lo, hi]` (`0 ≤ lo`): coefficients `c > 0` take `lo^i` in the lower bound,
`c < 0` take `hi^i`. -/
def boundsAux (lo hi : ℚ) : ℕ → List ℤ → ℚ × ℚ
  | _, [] => (0, 0)
  | i, c :: l =>
    let r := boundsAux lo hi (i + 1) l
    if 0 < c then ((c : ℚ) * lo ^ i + r.1, (c : ℚ) * hi ^ i + r.2)
    else ((c : ℚ) * hi ^ i + r.1, (c : ℚ) * lo ^ i + r.2)

/-- `Rho.bounds(p)`. -/
def boundsP (lo hi : ℚ) (p : List ℤ) : ℚ × ℚ := boundsAux lo hi 0 p

/-- `_rd(x, P)`, `_ru(x, P)`. -/
def rdP (x : ℚ) (P : ℕ) : ℚ := (⌊x * 2 ^ P⌋ : ℚ) / 2 ^ P

def ruP (x : ℚ) (P : ℕ) : ℚ := (⌈x * 2 ^ P⌉ : ℚ) / 2 ^ P

/-- **`iv_mul(a, b, P)`**. -/
def ivMul (a b : ℚ × ℚ) (P : ℕ) : ℚ × ℚ :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (rdP (min (min p1 p2) (min p3 p4)) P, ruP (max (max p1 p2) (max p3 p4)) P)

/-- Python's `round` on a `Fraction`: nearest integer, ties to even. -/
def roundHE (q : ℚ) : ℤ :=
  let f := ⌊q⌋
  if q - f < 1 / 2 then f else if 1 / 2 < q - f then f + 1 else if f % 2 = 0 then f else f + 1

/-! ### The beacon row -/

/-- `λ₊` (Python `order.lp`). -/
def lpRow (e : EO n) (k : Fin n) : List ℤ := lpPoly e.U e.rp k

/-- `λ₋` after the relative sign (Python `order.lm`). -/
def lmRow (e : EO n) (k : Fin n) : List ℤ := LP.scale e.eps (lmPoly e.U e.rm k)

/-- The first entry of nonzero sign (Python `next(p for p in plus if rho.sign(p))`). -/
def firstNZ (U : Mat n) (P : Fin n → List ℤ) : Option (Fin n) :=
  (List.finRange n).find? fun k => sgnR U (P k) != 0

/-- `pscale(a, rho.sign(a))`. -/
def absP (U : Mat n) (p : List ℤ) : List ℤ := if sgnR U p = SignType.neg then LP.scale (-1) p else p

/-- The pairs `(x·|b|, y·|a|)`. -/
def pairsOf (e : EO n) : Option (Fin n → List ℤ × List ℤ) :=
  match firstNZ e.U (lpRow e), firstNZ e.U (lmRow e) with
  | some i, some j =>
    let a := absP e.U (lpRow e i)
    let b := absP e.U (lmRow e j)
    some fun k => (LP.mul (lpRow e k) b, LP.mul (lmRow e k) a)
  | _, _ => none

/-- The number of bisections for `refine_to(W)`. -/
def kW (e : EO n) (W : ℕ) : ℕ := W + Nat.size (rowS (phiU e.U))

/-- The enclosure `t ∈ [(u−1)/2^W, u/2^W]`, `u = iroot_ceil(2^{W(n+1)+1}, n+1)`. -/
def tIv (n W : ℕ) : ℚ × ℚ :=
  let u := irootCeil (2 ^ (W * (n + 1) + 1)) (n + 1)
  (((u : ℚ) - 1) / 2 ^ W, (u : ℚ) / 2 ^ W)

/-- The enclosures of the cleared beacon row at precision `W`. -/
def boundsAt (e : EO n) (pr : Fin n → List ℤ × List ℤ) (W : ℕ) (k : Fin n) : ℚ × ℚ :=
  let br := rhoBracket e.U (kW e W)
  let X := ivMul (tIv n W) (boundsP br.1 br.2 (pr k).1) W
  let Y := boundsP br.1 br.2 (pr k).2
  (X.1 + Y.1, X.2 + Y.2)

/-- `size = max(max(-lo, hi) for lo, hi in bounds)`. -/
def sizeAt (e : EO n) (pr : Fin n → List ℤ × List ℤ) (W : ℕ) : ℚ :=
  (List.finRange n).foldl (fun s k => max s (max (-(boundsAt e pr W k).1) (boundsAt e pr W k).2)) 0

/-- One trial of the loop at precision `W`. -/
def hTry (e : EO n) (pr : Fin n → List ℤ × List ℤ) (bits W : ℕ) : Option (Fin n → ℤ) :=
  let size := sizeAt e pr W
  if size ≠ 0 ∧ ∀ k, 4 * (2 : ℚ) ^ bits * ((boundsAt e pr W k).2 - (boundsAt e pr W k).1) ≤ size then
    some fun k => roundHE ((2 : ℚ) ^ bits * (boundsAt e pr W k).1 / size)
  else none

/-- `work *= 2` until a trial succeeds (fuel `f`). -/
def hLoop (e : EO n) (pr : Fin n → List ℤ × List ℤ) (bits : ℕ) : ℕ → ℕ → Option (Fin n → ℤ)
  | 0, _ => none
  | f + 1, W =>
    match hTry e pr bits W with
    | some w => some w
    | none => hLoop e pr bits f (2 * W)

/-- `‖p‖₁ · (len p + 1) · S^{len p}`: bounds `|p(r)|` and `len p · ‖p‖₁ · S^{len p}` for `0 ≤ r ≤ S`. -/
def cPol (S : ℕ) (p : List ℤ) : ℕ := (Exact.lnorm p).toNat * (p.length + 1) * S ^ p.length

/-- The width constant: every enclosure at precision `W` has width `≤ cTot · 2^{-W}`. -/
def cTot (e : EO n) (pr : Fin n → List ℤ × List ℤ) : ℕ :=
  ∑ k, (4 * cPol (rowS (phiU e.U)) (pr k).1 + cPol (rowS (phiU e.U)) (pr k).2 + 2)

/-- The Liouville constant: `|ω F(l) + G(l)| ≤ xTot` for every eigenvalue `l` and `ω^{n+1} = 2`. -/
def xTot (e : EO n) (pr : Fin n → List ℤ × List ℤ) : ℕ :=
  ∑ k, (2 * cPol (rowS (phiU e.U)) (pr k).1 + cPol (rowS (phiU e.U)) (pr k).2) + 1

/-- A sufficient precision: `2^{-W} cTot ≤ xTot^{1-n(n+1)} / (4·2^bits)`. -/
def wNeed (e : EO n) (pr : Fin n → List ℤ × List ℤ) (bits : ℕ) : ℕ :=
  bits + 2 + Nat.size (cTot e pr) + (n * (n + 1)) * Nat.size (xTot e pr)

/-- The fuel of the loop (`work` doubles each round, starting at `bits + 8 ≥ 1`). -/
def hFuel (e : EO n) (bits : ℕ) : ℕ :=
  match pairsOf e with
  | none => 0
  | some pr => Nat.size (wNeed e pr bits) + 1

/-- **`_heights(order, bits)`**. -/
def heightsD (e : EO n) (bits : ℕ) : Option (Fin n → ℤ) :=
  match pairsOf e with
  | none => none
  | some pr => hLoop e pr bits (hFuel e bits) (bits + 8)

end QuiverMutation.Dyadic
