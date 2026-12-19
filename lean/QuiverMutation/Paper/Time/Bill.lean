import QuiverMutation.Paper.Time.Correct2
import QuiverMutation.Paper.TimeFast.Step6

/-!
# The cost model of Theorem 8.3 for steps 1–5 (charging rules)

Paper: "Recognizing mutation-acyclic quivers in polynomial time", proof of Theorem 8.3 (`thm:time`): "We count bit
operations, with schoolbook arithmetic: multiplying an `a`-bit integer by a `b`-bit integer costs `O(ab)`."

The cost is the `cost` field of the `Costed` monad (`DecideCost.lean`); every charge is an explicit `tick`. The rules
are those of step 6 (PAPG, `Paper/TimeD/Defs.lean`), with `bits a = (Int.natAbs a).size`:

* **multiplication and division** of an `a`-bit and a `b`-bit integer: `mb (a + 1) (b + 1)`, where `mb` is the
  multiplication bill (`MonoBill`); Theorem 8.3 uses PAPG's `mulBill a b = a · b` (schoolbook). Every multiplication
  and division of steps 1–5 is charged through `mb`;
* **addition, subtraction, comparison, negation, shift** of `a`- and `b`-bit integers: `a + b + 1`;
* `opB mb a b = mb (a + 1) (b + 1) + a + b + 1`: one multiplication or division and one addition;
* **moving data** (reading an entry, building a list, a vector, a matrix) and control flow are free.

Where the program computes a value directly (a determinant, an adjugate, a pseudo-remainder, a content), the tick
charges a standard algorithm computing the same value, at operand sizes that are proved for its inputs and are
standard for its intermediate quantities:

* `elimBill mb k b`: fraction-free (Bareiss) elimination on a `k × k` integer matrix with entries of at most `b`
  bits, applied to `[A | I]` (`k` steps, at most `2k²` entries updated per step, each by two multiplications,
  one subtraction and one exact division): `8k³` operations on minors of order at most `k` of `[A | I]`, which have
  at most `k(b + size k) + 1` bits (Hadamard). It computes `det A`, `adj A`, and the pivots of the symmetric
  elimination used for semidefiniteness;
* `fBill mb n s` (step 1, the paper's method): the rows of `M(t)` multiplied by `tⁿ` have degree at most `2n`, so
  `det` has degree less than `2n²`; evaluation at the `N = 2n²` points `t = 0, …, N − 1` (entries of at most
  `s + 2n·size N + 2` bits), `N` eliminations, and Newton interpolation (`4N²` operations on numbers of at most
  `B + 2N·size N` bits, `B` the bound for the values); the exponents `k_ij` (`n⁵` additions of `size n + 1`-bit
  integers, paper: "`O(n⁵)` operations on small integers");
* `nextRemBill mb la lb sa sb` (step 3, one element of the Sturm sequence): pseudo-division of an `la`-term
  polynomial with `sa`-bit coefficients by an `lb`-term one with `sb`-bit coefficients (at most `la` steps; after `j`
  steps the coefficients have at most `sa + j(sb + 2)` bits), the content by Euclid's algorithm (at most `2B + 2`
  division steps per gcd), and the exact division by the content;
* `hvalC` (step 3, the Sturm counts): Horner's rule for `2^{P·deg} s(N/2^P)`, each step charged at the actual sizes
  of its operands (one multiplication by `N`, one shift and one addition).
-/

namespace QuiverMutation.Paper

open Matrix

/-- One multiplication or division and one addition of `a`- and `b`-bit integers. -/
def opB (mb : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ := mb (a + 1) (b + 1) + a + b + 1

/-- The bound `k(b + size k) + 1` on the bits of minors of order at most `k`. -/
def minorBits (k b : ℕ) : ℕ := k * (b + Nat.size k) + 1

/-- Fraction-free elimination on a `k × k` matrix with `b`-bit entries. -/
def elimBill (mb : ℕ → ℕ → ℕ) (k b : ℕ) : ℕ := 8 * k ^ 3 * opB mb (minorBits k b) (minorBits k b)

/-- The number of evaluation points `N = 2n²` in step 1. -/
def nPts (n : ℕ) : ℕ := 2 * n ^ 2

/-- Bits of the entries of the cleared pencil at the evaluation points. -/
def ptBits (n s : ℕ) : ℕ := s + 2 * n * Nat.size (nPts n) + 2

/-- Bits of the interpolation data. -/
def interpBits (n s : ℕ) : ℕ := minorBits n (ptBits n s) + 2 * nPts n * Nat.size (nPts n)

/-- **Step 1**: the exponents `k_ij` and `f` by evaluation, elimination and interpolation. -/
def fBill (mb : ℕ → ℕ → ℕ) (n s : ℕ) : ℕ :=
  n ^ 5 * (2 * Nat.size n + 3) + n ^ 2 * (s + 1) + nPts n * elimBill mb n (ptBits n s) +
    4 * nPts n ^ 2 * opB mb (interpBits n s) (interpBits n s)

/-- **Step 2**: the semidefiniteness test of `S` (entries of at most `s + 2` bits). -/
def psdBill (mb : ℕ → ℕ → ℕ) (n s : ℕ) : ℕ := elimBill mb n (s + 2)

/-- The precision constants: `D`, `𝓗`, `𝓗^{4n+8}`, `p`, `θ`, `𝓜` by repeated squaring. -/
def precBill (mb : ℕ → ℕ → ℕ) (n β : ℕ) : ℕ :=
  (2 * n + 8 * Nat.size (4 * n + 8) + 2 * Nat.size (2 * n ^ 2)) *
    opB mb (Nat.size (Hn n β ^ (4 * n + 8))) (Nat.size (Hn n β ^ (4 * n + 8))) +
      Nat.size (Hn n β ^ (4 * n + 8)) + 2

/-- The maximal bit length of the entries of a list. -/
def maxBits (l : List ℤ) : ℕ := l.foldr (fun a m => max (Nat.size a.natAbs) m) 0

/-- The bits of the pseudo-division intermediates. -/
def premBits (la lb sa sb : ℕ) : ℕ := sa + la * (sb + 2) + lb

/-- **One element of the Sturm sequence**: pseudo-division, content, exact division, sign. -/
def nextRemBill (mb : ℕ → ℕ → ℕ) (la lb sa sb : ℕ) : ℕ :=
  (2 * la ^ 2 + la * (2 * premBits la lb sa sb + 2) + la) *
      opB mb (premBits la lb sa sb) (premBits la lb sa sb) +
    la * (premBits la lb sa sb + 1) + la * (sa + 1) + lb * (sb + 1)

/-- The derivative of an `l`-term polynomial with `s`-bit coefficients. -/
def derivBill (mb : ℕ → ℕ → ℕ) (l s : ℕ) : ℕ := l * opB mb (Nat.size l) s

/-- **Step 3, the column**: `adj M(ρ̂)` (cleared by `N^{n-2} 2^{P(n-1)}`, entries of at most
`s + 2n(size N + P)` bits) and the comparisons with the margin `θ`. -/
def adjBill (mb : ℕ → ℕ → ℕ) (n s P sN SP : ℕ) : ℕ :=
  elimBill mb n (s + 2 * n * (sN + P)) +
    2 * n ^ 2 * opB mb (minorBits n (s + 2 * n * (sN + P)) + n * SP) (minorBits n (s + 2 * n * (sN + P)) + n * SP)

/-- **Step 4, the order**: `U_*`, Kahn's algorithm, the companion. -/
def orderBill (mb : ℕ → ℕ → ℕ) (n s : ℕ) : ℕ := n ^ 2 * (2 * opB mb 2 (s + 2)) + n ^ 3 * (Nat.size n + 1)

/-- **Step 4, the check** `det(U + tUᵀ) = f(t)` at `t = 0, …, n`. -/
def detCheckBill (mb : ℕ → ℕ → ℕ) (n s sF : ℕ) : ℕ :=
  (n + 1) * (elimBill mb n (s + Nat.size n + 2) +
    (n + 1) * opB mb (Nat.size n + 1) (sF + (n + 1) * (Nat.size n + 1)) +
      2 * (minorBits n (s + Nat.size n + 2) + sF + (n + 1) * (Nat.size n + 1)))

/-- The bits of the entries of `K(U)` at `ρ̂` (cleared by `2^{P(n-1)}`). -/
def kBits (n s P sN : ℕ) : ℕ := minorBits n (s + sN + P + 1) + 2 * Nat.size n + s

/-- **Step 5**: `K(U)` at `ρ̂`, the sign decisions, the sign test. -/
def step5Bill (mb : ℕ → ℕ → ℕ) (n s P sN SP : ℕ) : ℕ :=
  elimBill mb n (s + sN + P + 1) + 2 * n ^ 3 * opB mb (kBits n s P sN) (s + 1) +
    2 * n ^ 2 * opB mb (kBits n s P sN + n * SP) (kBits n s P sN + n * SP) + 2 * n ^ 2 * (2 * s + 4)

/-- The bits of the operands of the trial rows. -/
def trialBits (n s P sN SP : ℕ) : ℕ := kBits n s P sN + 4 * (sN + P) + 2 * SP + Nat.size n + 8

/-- **The trial rows** `w_j = round(𝓜(x - t_j y))`, `j = 1, …, n + 1`. -/
def trialBill (mb : ℕ → ℕ → ℕ) (n s P sN SP : ℕ) : ℕ :=
  (n + 1) * n * (8 * opB mb (trialBits n s P sN SP) (trialBits n s P sN SP) + trialBits n s P sN SP + 1)

/-- **The component split** of a quiver on `n` vertices: the closure of vertex `0` (`n` rounds of `n²` scans),
the two submatrices. -/
def splitBill (n s : ℕ) : ℕ := n ^ 3 + 2 * n ^ 2 * (s + 1)

end QuiverMutation.Paper
