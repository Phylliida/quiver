# When the decision procedure stops: precise statement and pseudocode

*2026-11-28. Part A is the polynomial-time decision procedure that the proof of Conjecture UG
(`prover-logs/prover-logs-8.txt`) completes. Part B lists the structural stopping rules of the user's
adjacent-descent program `user-impl/is_mutation_acyclic_adj.sage`, which is a different algorithm.*

**Summary.**
* **Part A.** The procedure stops because every accelerated descent is cut off by an explicit macro-step
  cap `T_cap(n, β)` and an entry cap `E_*(n, β)`. Both caps are polynomial in `n` and in the bit size
  `log β`.
* **Why the caps are safe.** At the one parameter value the completeness proof uses, the descent
  provably finishes within the caps, so stopping there never turns a YES into a NO.
* **What made this possible.** Conjecture UG with a polynomial `c(r)` (round 9) turns the old step count,
  which was only polynomial at each fixed `n`, into one polynomial in `n` as well.

Notation: `B` is an integer skew-symmetric `n × n` matrix, `β = max |b_ij|`, `A = 1 + β`, `Θ = n·Aⁿ`,
`lg = ln(nA)`. "Writeup" means `writeup/acyclicity.tex`.

---

## Part A. The polynomial-time procedure

### A.1 The caps

```
# depend only on n and β; computed once, as exact integers
R_star := H_star / h_star            # writeup Lemma caps (H* = 2ΘX₁, h* from Lemma heights); log R_* ≤ 5n⁴·lg
X_star := ceil(log2(R_star))         # simple valid choice: ceil(5 · n^4 · log2(n·A))
E_star := n! · R_star^n              # entry cap; log E_* ≤ 6n⁵·lg

M      := 10! · 3^10                                      # = 214,277,011,200
c(r)   := (r+1)·(r²+122)·(1 + ceil(10·M·(1 + ln M))·(r+1)^10)   # UG bound per unit of X (round 9)

T_cap  := n·X_star + (n·X_star + 1) · Σ_{r=1}^{n−1} c(r)·(X_star + 1)    # macro-step cap
```

`T_cap` is the count of Theorem `accelr` (writeup; formalized in Lean as `accel_count`), with
`U_r(X) = c(r)(X + 1)` from UG and `X ≤ X_star` at a δ-good grid value (writeup Lemmas `heights`, `caps`).
For fixed `r` it is `O(r¹³)` with a constant near `10¹³`, so `T_cap = O(n¹⁵ X_star²)`: polynomial, but
far from practical. In experiments ACCEL-R needed at most 654 macro-steps for `n = 4`.

### A.2 Top level

```
procedure DECIDE(B):
    if B is disconnected: return AND of DECIDE(component) over the connected components
    if n ≤ 2 or B is acyclic up to relabelling: return YES
    # ---- SELECT (writeup Algorithm `select`, lines 1–9); each step is polynomial (Prop. `selectpoly`)
    λ0 := WINDING_ORDER(B)                    # Prop. `windingorder`; may report Λ(B) = ∅
    if λ0 = NONE: return NO
    (type, ρ, λ₊, λ₋) := SPECTRAL(orientation of λ0)   # test only that ρ is a simple root
    if type = OTHER: return NO                # no simple real root ρ > 1, not UNIT
    if type = UNIT:  return FINITE_TYPE_CASE(B)        # see A.6
    for ± in {+, −}:
        z := X_{O0}^{−T} λ±
        if z has a zero entry: return NO       # Cor. `perronNO`
        O± := O0 with arrows between opposite signs of z reversed
        if O± has no flip potential relative to O0, or fails its λ± test: return NO
    # ---- descents at O⁺ (the stopping condition lives here)
    bad := 0
    for j in 0 .. 2n:
        s := ρ^(j / (2n+1))                   # grid values, Lemma `goods`
        (outcome, Γ) := ACCEL_DESCENT(X_{O+}, φ := s·λ₊ + s⁻¹·λ₋)
        if outcome = ZERO_HEIGHT:              # s is non-generic; at most n grid values are
            bad := bad + 1                     # non-generic on a mutation-acyclic input
            if bad ≥ n + 1: return NO          # Cor. `R2`
        if outcome = OBTUSE:
            if Gram(Γ) is not triangular in some order, or Q_Γ is disconnected: return NO   # Lemma `R1`
            m := least m ≥ 0 with s²ρ^(2m) ∈ G(O⁺), or NONE      # Lemma `gset`, finitely many endpoints
            if m ≠ NONE: return YES with certificate CERTIFY(X_{O+}, Γ, m)
            return NO                          # Lemma `certexists`
        # outcome = ABANDONED (a cap was hit, or no progress): this value of s is dropped; continue
    return NO                                  # every descent hit a cap
```

### A.3 One accelerated descent, with the caps

```
procedure ACCEL_DESCENT(L, φ):
    Γ := rows of L, each signed so that φ(γ) > 0
    steps := 0                                  # global macro-step counter for this descent
    try:
        ACCEL_R(Γ, I = {1..n})
    except CapExceeded or NoProgress:  return (ABANDONED, Γ)
    except ZeroHeight:                 return (ZERO_HEIGHT, Γ)
    return (OBTUSE, Γ)          # ACCEL_R returns only when no pairing is positive

procedure TICK():                               # called once per macro-step
    steps := steps + 1
    if steps > T_cap: raise CapExceeded
    if some entry of some γ ∈ Γ has |entry| > E_star: raise CapExceeded
    if some φ(γ) = 0: raise ZeroHeight          # non-generic s

procedure ACCEL_R(Γ, I):                        # writeup §`rank4`, Theorem `accelr`
    loop:
        if I contains no positive pair (⟨γ_a, γ_b⟩ > 0, a ≠ b in I): return
        if some positive pair {x, y} ⊆ I has a THICK macro-move:
            apply it; TICK(); continue
        y := the element of I of maximal φ-height
        before := Γ
        ACCEL_R(Γ, I \ {y})                     # recursive call: afterwards I \ {y} has no positive pair
        REDUCE(y, S := I \ {y})                 # the numbers game of A.4 (an "episode")
        if Γ = before: raise NoProgress         # cannot happen at a generic s on a YES input
                                                # (Lean `no_fresh_finish`), so dropping s is safe

# macro-move of a positive pair x, y with α = ⟨x, y⟩ > 0 and φ(x) < φ(y):
#   if α = 2 and φ(y) < 2φ(x):  Euclidean division: δ := y − x, k := floor(φ(x)/φ(δ)),
#                               (x, y) ← (x − kδ, δ − (x − kδ))
#   otherwise:                  y ← ±(y − αx), sign making the height positive
# it is THICK if it at least halves the product of the two moved heights.
```

### A.4 The reduction of `y` modulo `S`: the strategy from the proof of UG

`S` has pairwise nonpositive pairings, so `G = Gram(S)` is a symmetric generalized Cartan matrix.
**Positions** are `p_σ = ⟨y, σ⟩` and **heights** are `φ`.

```
procedure T_POSITION(y, S):
    return (all p_σ ≤ 0)  or  (exists σ ∈ S with p_σ > 0 and p_σ·φ(σ) ≥ φ(y))

procedure FIRE(y, σ):                           # only called when allowed
    y ← y − p_σ·σ;  TICK()

procedure REDUCE(y, S):
    loop:                                       # one iteration = one phase
        P := ∅
        loop:
            if T_POSITION(y, S): return
            i := least σ ∈ S with p_σ > 0       # exists, since not a T-position
            FIRE(y, i);  P := P ∪ {i}            # allowed, since not a T-position
            if G restricted to P is not positive semidefinite:
                break                           # end the phase; start a new one with P = ∅
            C := connected component of i in G restricted to P   # finite or affine type
            if C is of finite type:
                while some σ ∈ C has p_σ > 0:
                    if T_POSITION(y, S): return
                    FIRE(y, least such σ)       # at most |Φ⁺(C)| ≤ max(r², 120) firings
            else:                               # C affine: Ã_k, D̃_k, Ẽ_6, Ẽ_7, Ẽ_8
                AFFINE_MACRO(y, C);  TICK()      # one macro-step
                if T_POSITION(y, S): return
```

`AFFINE_MACRO(y, C)` plays only nodes of `C`, starting at the current position, until no node of `C` is
positive or the first T-position (tested in all of `S`) is reached, and returns that endpoint in closed form.
The method (round 9, §4):
1. Locate the alcove in the affine Weyl group of `C` by rounding in the coroot lattice.
2. Follow a rational ray in the alcove model.
3. Find the crossing at which the first T-position occurs by binary search on the crossing index, with
   counts given by floor sums over at most `|Φ⁺| + 1` arithmetic progressions.
4. Apply the corresponding group element to `y` by Kac's translation formula
   `t_b(v) = v + ⟨v,δ⟩b − (⟨v,b⟩ + ½⟨b,b⟩⟨v,δ⟩)δ` and reflections.

Each call is polynomial in `r`, `X` and the bit sizes.

**Why REDUCE uses at most `c(r)(X + 1)` macro-steps** (round 9, checked by hand here):
* **Cost of a phase.** At most `r` selections, each followed by at most `max(r², 120)` finite firings or
  one affine macro. So a phase costs at most `(r+1)(r²+122)` steps.
* **Charging a phase.** A phase that ends because `G|_P` is not PSD contains a minimal non-PSD subset
  `K`, every node of which fired during the phase.
  * `G|_K` is connected and hyperbolic, so `|K| ≤ 10`, and there are at most `(r+1)^{10}` such `K`.
  * Each has an integral `v` with `1 ≤ v_i ≤ M` and `−G_K v ≥ 1`.
* **The charging scalar.** `L = Σ_{i∈K} v_i p_i` never decreases, and grows by at least the fired value at
  each firing in `K`.
* **Two-sided estimate.** Over a phase in which all of `K` fires, with `D` the sum of fired values on `K`:
  `L_start ≤ M·D` (first firings) and `L_end ≥ −M·D` (last firings), with `D < 2^X`.
* **Count per witness.** So the phases charged to one `K` push `|L|` geometrically, by a factor
  `1 + 1/M`, within `[1, M·2^X]`. That allows at most `10M(1 + ln M)(X + 1)` of them.

### A.5 What the stopping condition guarantees

* **Halting.** Every descent stops within `T_cap` macro-steps. `DECIDE` therefore makes at most
  `(2n + 1)·T_cap` macro-steps, plus the polynomial SELECT steps and certificate step.
* **Polynomial size.** Every vector held has entries at most `E_star` (`O(n⁵ lg)` bits), so each
  macro-step costs polynomially many bit operations. The certificate exponent `m` and the entries of
  `c^m` also have polynomial bit size (writeup proof of Theorem `rank4`).
* **YES answers** are certified exactly (Theorem A); the caps play no role in soundness.
* **NO answers are correct.** If `B` is mutation-acyclic and wild, take the δ-good generic grid value `s`
  of the completeness proof.
  * There `X ≤ X_star`, and every state vector is a root of `P_φ` of height at most `H₀`, so its entries are
    at most `E_star`.
  * By Theorem `accelr` (Lean) and UG, ACCEL-R reaches the simple system within
    `nX + (nX + 1)Σ U_r(X) ≤ T_cap` macro-steps.
  * So that descent ends OBTUSE inside the caps and certifies (Theorem `selectdecide`).
  * Aborting at any other `s` is harmless.

**What the NO answers rest on:** the writeup's Theorem `selectdecide` (Cor. `Lambda`, (H5), [FST],
Cor. `perronNO`, Cor. `R2`, Lemmas `R1` and `certexists`, hence Theorem M), Lemmas `heights` and `caps`,
Theorem `accelr` (Lean), and UG (round 9).

### A.6 Caveats

1. **The finite-type branch is not yet polynomial in `n`.** When `SPECTRAL` returns UNIT (Dynkin or affine
   acyclic class), the writeup calls `FINITE_TYPE_CASE = FiniteSearch`, a breadth-first search of the
   mutation class. That class can be exponentially large in `n`. It is polynomial in `log β` (here `β ≤ 2`)
   but not in `n`. A polynomial-time recognizer for mutation classes of Dynkin and affine type, for example
   via block decompositions for the surface types plus the finitely many exceptional ones, would close this.
   It is not in the writeup.
2. **The round-9 proof of UG** was checked by hand here: the phase strategy, the witness bound, the
   charging scalar and the count. The closed-form affine macro is specified in detail but **not
   implemented or audited**.
3. **No code yet.** No implementation of ACCEL-R with this REDUCE exists. The moonshot code
   (`docs/moonshots/thmg`, `ugr`) implements ACCEL-R with the straight-line play instead. An exact
   implementation and a test against `Descent` at `O⁺` are the natural next step.

---

## Part B. The structural stopping rules of `adj.sage` (different algorithm)

The adjacent descent (first-found adjacent Hurwitz move toward `ψ = sλ₊ + λ₋/s`, `s = 2^{1/(2(n+1))}`) is
**not** accelerated, so it is not polynomial: it needs about `β/2` steps on some YES inputs. Its stopping
rules are proved sound and complete: every run halts, with no cap needed (PROVER-INSIGHTS rounds 5–6). They
give no useful step bound. At each state, with `h_i = ψ(γ_i)`, `G = (A(γ_i, γ_j))` and
`E = (χ(γ_i, γ_j))`:

```
before the loop:  if ρ < 0: return NO
at every state, answer NO if any of:
    PAIR:      h_i² + h_j² − G_ij·h_i·h_j ≤ 0 for some i < j
    TS:        some principal 3×3 submatrix of G has ≤ 1 positive eigenvalue
    ICC:       two of {γ_i + γ_j : G_ij ≤ −2} ∪ {±(γ_i − γ_j), oriented to ψ > 0 : G_ij = 2} have A > 0
    for S in (height-sorted prefixes of every size ≥ 2) ∪ (all triples), taken in state order:
        P := E_S⁻¹;  J := h_S P h_Sᵀ;  b := |S| − tr(P E_Sᵀ);  H := Σ_{i∈S} h_i²
        J ≤ 0                                                    # Euler inverse
        b < 0
        Σ_{i<j}(w − P_ij) h_i h_j < 0,  w := m(1+m)^{|S|−2}, m := isqrt(b)    # path shadow
        (|S|−1)^{|S|−1}·J² > (|S|+b)^{|S|−1}·H²                  # quotient
at the selected move m → v with pivot p and coefficient α:
    FLIP:      v = αp − m, α ≥ 2, and some other k has A(p,k) ≤ −2 and A(2m − αp, p + k) > 0
backstop:  an entry exceeds E = (n(1+max|U|))^{⌈n⁶/2+3n⁵/2+15n⁴/2+15n³/4⌉}   (sound; not needed for halting)
```

These rules are what `shadow_fires` and `flip_fires` implement in the patched `adj.sage`.
