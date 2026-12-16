# The as-released prefix-only algorithm: a fixed-rank bit bound

Working argument, not Lean-checked. This concerns **exactly** the default
`uncapped.py` of the [original note](README.md), with the nonhalving-flip
rejection and the height-prefix checks at epoch starts. No extra local
projection tests, history tests or numeric cutoffs are imposed. In particular
it is different from `projected.py`.

**Claim.** Let `s` be the bit length of the largest initial arrow weight,
and n the rank. There is a computable function F of n alone such that the
entry bit lengths, log positive height losses and number of epochs of **any**
run, also a failed trial, are at most `F(n)(1+s)`. One can take
`F(n) = (n+2)^{O(2^n)}`. This is fixed-parameter polynomial bit time by
rank, **not** a polynomial bound uniform in n. No mutation-acyclicity
assumption occurs in the proof.

We discuss the indefinite trial; the preliminary arithmetic and the other
branch have the usual polynomial bounds. A positive height means strictly
positive. Fixed powers of n and changing absolute constants will be
absorbed in `K = (n+2)^{O(1)}`. All logarithms are base two. Norms below
are coordinate one-norms in the *original* integral input basis.

## 1. Three elementary size facts

Take `L≥1` large enough to bound `log(2+|z|)` for all input Euler entries,
for every conjugate of every initial height, and for n. We can take
`L ≤ K(1+s)`: the passed characteristic polynomial is monic integral of
degree n, an eigenvalue is bounded at every embedding by the maximum
absolute row sum of the integral Coxeter matrix, and the height is an
integral adjugate expression of degree ≤n with coefficients of polynomial
bit length. Reduction modulo the monic polynomial does not affect these
evaluations. In particular all heights are algebraic integers in the same
field of degree ≤n. In the following, let `D≥L` also bound the log sizes
of current integral columns. We will repeatedly use:

* Pairings and all conjugates of current heights have log size `≤KD`. A
  nonzero height or height difference at this point has absolute value
  `≥2^(−KD)`, by the algebraic norm. Thus **one** further crossing,
  including a proposed division or a step producing a zero, has log size
  `≤KD`; in particular this holds for the quotient and all probes during
  doubling/bisection. This argument is used only for individual boundary
  steps, not iterated along every crossing.
* If a subset S of the columns has positive shadow energy `J_S`, then
  `J_S ≥ 2^(−KD)`. Indeed the off-diagonal entries of the unit triangular
  restriction E have `O(D)` bits, and its inverse is a sum of increasing
  paths of length less than n. Its entries, the integer trace parameter b
  and all conjugates of the quadratic energy have `O(n(D+log(n+1)))` bits.
  Use the norm once more. If `b≥0` then `log(2+w) ≤ KD` for the path
  multiplier in the README.
* Consequently, if S is a tested height prefix at another time with the
  **same** `J_S,b`, then at that time `max_{i∈S} h_i ≥ 2^(−KD)`. This
  follows from `J_S ≤ n²(1+w) max h_i²`. For a one-element prefix use
  `J_S=h_i²`, `b=0` directly. The bound uses D from the old time, not
  the size of coordinates at the new time.

On **failed trials too** the stored upper unitriangular matrix is the
actual restriction of the initial Euler form to the current vectors in
physical order. To see this, the old two-slot block in pivot/target
coordinates is `[[1,c],[0,1]]` or its transpose. With the former block,
ordinary subtraction gives `χ(pivot, ±(target−c pivot))=0`, as required
after the swap. For division put `c=2`, with new columns `(1+k,−k)` and
`(−2−k,1+k)`; their pairing in that order is `(1+k)k−k(1+k)=0`.
The new self-pairings are one and the changes are unimodular. With the
transposed block the zero is transposed too. Zero-contact swaps are
immediate. No exterior slot intervenes, so the other lower entries stay
zero. This justifies the subsequent lattice-invariance argument without
a root-frame hypothesis.

## 2. Frozen crossings do not compound

First restrict to a segment with exactly the same frozen labels. The
frozen vectors are fixed. Write `R≥L` for a log size bound at segment
entry. Normalize a positive-height column v by reflecting it in *each
frozen column strictly to its right*, in physical order, nearest first.
This amounts to moving all frozen labels to the front, always keeping the
frozen pivot. The normalization is only for the proof.

* Crossing a frozen label does not change the normalized positive column:
  one copy of the very same involution is inserted or cancelled. This
  includes ordinary swaps at zero contact. Two frozen labels can swap
  only at zero contact, when their reflections commute. Their forbidden
  positive tie cannot be an executed move.
* At a crossing of two positive labels the two normalizing isometries are
  the same, before and after the crossing. Thus **the same two-by-two
  linear operation** acts on the normalized pair, with the actual contact
  and no change in heights. All other normalized positive labels stay fixed.
* A frozen reflection in z is `v ↦ v − (v,z) z`, with operator one-norm
  at most `1 + n² max|G| · ‖z‖₁²`, using the original input G. Each
  normalizer and its inverse use at most n such maps, so both cost only
  `O(nR)` bits. There is no per-crossing factor for stationary exchanges.

Consider a prefix of this segment throughout which each positive height is
at least `2^(−T)`, `T≥0`. Let M be the maximum of `norm(normalized v)/h(v)`
over those labels, and let P be the product of their heights. For one step
write `r=P_before/P_after ≥1`. Then

```
M_after ≤ M_before · r³.
```

For ordinary subtraction of `c` copies of height a from height b, the
multiplier is at most `(b+ca)/(b−ca) ≤ r²`. For a flip, `ca−b≤b/2`
gives `r≥2`, and the multiplier is `(b+ca)/(ca−b) ≤ 5r/2 ≤ r³`.
For a division write `d=b−a`, `k=floor(a/d)`, `u=a−kd`, `v=d−u`,
`t=min(u,v)`. Here the outputs are positive because the frozen set is
fixed. Since `0<d<a`, the two new norms are at most
`M[(k+2)a+(k+1)b] ≤ 7M a²/d`. Furthermore `r=ab/(uv) ≥ a²/(dt)`
and `r≥4` because `uv ≤ d²/4`. Thus the multiplier is at most `7r≤r³`.

Now `log(P_entry/P) ≤ n(L+T)`. The entry heights are at least `2^(−T)`
and at most `2^L`; normalizing once at entry and undoing it at the end
proves that **all raw log column sizes on this prefix are at most
`K(R+T)`**. In particular this is a linear estimate, not a power of T.

## 3. An induction on free labels

Consider any finite segment of consecutive **passed epoch starts** with
constant frozen set. There are p positive labels, `p>0`; all intermediate
crossings keep this same frozen set by persistence. Fix `T≥0` and
`t=2^(−T)`. Call the positive labels with height less than t at the last
start free. We show that if at most k are free, every positive height
through the segment is at least

```
2^(−C_k (R+T)),    C_0=1,    C_k ≤ K C_{k−1}².
```

For k zero use monotonicity. Otherwise, if at most k−1 positive labels
are below `t/4` at the end, apply induction with `T+2`. In the remaining
case exactly k are below `t/4` there; every other positive label must be
**at least t**, not merely at least `t/4`. This is the reason for using
two thresholds. Let I be these k labels, and S their union with the frozen
set. Let e be the first epoch start where all of I are below `t/4`.

* If e is not the initial start of the segment, the preceding epoch start
  has at most k−1 positives below `t/4`. By induction applied to that
  **shorter prefix**, its minimum is bounded with exponent
  `C_{k−1}(R+T+2)`. Within the following epoch, before its interrupting
  crossing, every positive height exceeds half its own reference value.
  Thus §2 bounds log column sizes right up to that crossing. The one-step
  bound in §1 handles the interrupt itself, regardless of how far it
  overshoots the threshold. We have proved the size estimate
  `D_e ≤ K C_{k−1}(R+T)` **at e**. It also holds trivially if e is the
  initial start.
* From e to the end, S stays a height prefix with a factor-four gap.
  Outside heights are at least t throughout, by monotonicity. An exchange
  across this gap leaves the small column fixed: there is no division,
  and the smaller label must be the pivot. Internal moves are unimodular,
  and exterior moves do not touch S. Thus the restricted lattice is
  unchanged, so its Euler form and height change by simultaneous integral
  congruence. Both b and `J_S` are invariant. S contains positive labels
  and passed its test at e and at the end. By §1 its largest final height
  is at least `2^(−K D_e)`.
* Put `T′=max(T,K D_e)`. Among **all** positives at the end at most k−1
  are below `2^(−T′)`: the nonfree labels are already high enough, and
  one member of I is now accounted for. Apply the k−1 statement again,
  this time to the **whole segment** at `T′`. The result is at most
  `C_{k−1}(R+T′) ≤ K C_{k−1}²(R+T)` in the exponent, as required.

There is no circularity: the two invocations of induction both have smaller
k, and only the first is used in constructing `T′`. For `k=p` and `T=0`
this yields a floor with `C_p ≤ K^(2^p−1)`. It applies even if S is the
whole set, or if frozen columns are present at every epoch start.

## 4. End effects and the rate

The last incomplete epoch of any such segment satisfies the same factor-two
bound until its last crossing. If that crossing freezes a label, fails a
check, or leads to a failed prefix test, §1 bounds the one further step.
A failing shadow calculation itself uses polynomial-length arithmetic in the
entry size at that step. Thus one fixed-frozen-set segment, including its
exit, multiplies the log size by at most `K^(O(2^p))` using §§2–3. A run
has at most n changes of frozen set, and p strictly decreases on each change.
The case with no positive labels cannot restart. This gives in particular
the stated `F(n)(1+s)` bound (even the sum of `2^p` over the segments is
`<2^(n+1)`). By monotonicity each label accounts for at most this many
positive halvings up to constants, and can drop to zero just once. The
first-repetition argument of the README then bounds all sweeps, including
an unsuccessful last one. These bounds apply to every finite prefix,
so there is no prior assumption of halting.

For the bit-time interpretation, height polynomials are reduced modulo the
same monic integral polynomial initially and thereafter combined linearly
with exactly the column operations. Their coefficient sizes obey the
column bounds. Shadow energies and other sign arguments are reduced after
at most quadratic polynomial products. Their degrees, coefficient widths,
and required exact root-refinement precisions are polynomial in n and in
the preceding bit bounds by algebraic norms and the usual integer polynomial
root separation estimates. This statement is about mathematical arithmetic,
not the cost of emitting or rendering debug traces.

**Outstanding.** The two consecutive invocations of the k−1 bound square
its coefficient. This argument controls fixed-rank complexity without
changing the solver; it does not resolve uniform polynomial bit time for
prefix-only tests.
