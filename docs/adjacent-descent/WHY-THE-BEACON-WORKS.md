# Why the beacon works

This note explains why the Perron eigenvectors of the Coxeter matrix give a height function whose
descent ends at an acyclic quiver. It follows the writeup (`writeup/acyclicity.tex`, §§ Perron,
axis, Theorem M, slices, `prop:descent`) and only reorganizes it for reading. The notation is the
program's: `U` is the upper unitriangular companion, `χ(x,y) = xᵀUy`, `A = U + Uᵀ`, `c = −U⁻¹Uᵀ`,
and `ψ = s·λ₊ + λ₋/s` is the beacon.

## 0. The short version

1. **`c` is an invariant of the descent.** Every state of the descent has the same Coxeter
   transformation. So `ψ`, built from `c`'s eigenvectors, is one fixed functional on the lattice. Its
   "height" `ψ(w)` of a vector does not depend on the state the vector is in.
2. **At a seed order, `c` *is* the Auslander–Reiten translation `τ`** of the acyclic quiver `Q₀`, written
   in coordinates.
3. **The Perron eigenvectors turn `τ` into a clock.** The ratio `u = p/q` of the two Perron functionals
   gets multiplied by exactly `ρ²` under `τ`, uniformly on every `τ`-orbit. So `log u` is a time
   coordinate on the transjective component.
4. **Theorem M: the clock runs forward along maps.** If `Hom(X,Y) ≠ 0` for distinct `X, Y`, then
   `u(X) > u(Y)`.
5. **The beacon cuts the clock at one time.** It is positive exactly on the objects after the cut and on
   all regular roots. By 4, the set after the cut is closed under maps, so it is a **slice**.
6. **A slice is an acyclic seed.** Its heart is `mod kQ_Σ` for a quiver `Q_Σ` obtained from `Q₀` by
   sink/source reflections. The simple roots of the beacon's chamber are the simples of `Q_Σ`, whose
   Gram matrix is an acyclic Euler matrix.
7. **The descent finds those simple roots.** Heights strictly decrease, windows are finite, and the only
   obtuse generating set of positive roots is the simple system (Dyer).

Without the clock (3) and Theorem M (4), a generic functional still has a chamber and a simple system.
But that simple system need not be an exceptional sequence in any order, because `χ` is not
`W`-invariant. The eigenvector choice is what makes the chamber a *slice* chamber.

---

## 1. Fact 1: `c` is the same for every state

A state is an ordered basis `(w_1,…,w_n)` of `Zⁿ` whose Gram matrix `G_ab = χ(w_a,w_b)` is upper
unitriangular. Every `w_a` is a real root, so `A(w_a,w_a) = 2`. Write `s_v(x) = x − A(v,x)·v` for the
reflection in `v`.

**Coxeter element.** `c = −U⁻¹Uᵀ = s_{e_1} s_{e_2} ⋯ s_{e_n}`, acting on column vectors. (This is easy
to check with sympy.)

**Hurwitz invariance.** A program move on a wiggle-adjacent pair `a < b` with `α = G_ab = A(w_a,w_b)`
replaces `w_b` by `w_b − αw_a = s_{w_a}(w_b)`, or `w_a` by `s_{w_b}(w_a)`. It then reorders the pair.
The product of the reflections is unchanged:
```
s_{s_a(b)} · s_a = (s_a s_b s_a) · s_a = s_a s_b,      s_b · s_{s_b(a)} = s_b · (s_b s_a s_b) = s_a s_b.
```
* Sign flips do not change reflections.
* The wiggle reordering only swaps vectors with `A = 0`, whose reflections commute.

So **the product `s_{w_1}⋯s_{w_n}` is the same linear map `c` for every state.** Its left eigenvectors
`λ₊` (for `ρ`) and `λ₋` (for `1/ρ`) are fixed functionals on `Zⁿ`, and so is `ψ`.

The descent therefore has a single fixed compass. Each move swaps a vector for a reflected copy with
strictly smaller `|ψ|`, so the total height strictly decreases.

Fact 1 alone does not say *where* the descent ends. The rest of the note answers that.

## 2. Fact 2: at a seed order, `c` is `τ`

Assume `B` is mutation equivalent to an acyclic `Q₀`. By Speyer–Thomas, a seed `t` gives a noncrossing
exceptional sequence `(V_1,…,V_n)` in `D^b(kQ₀)`. Put `w_a = [V_a]`. Ordering the labels as in the
sequence gives the **seed order** `σ` (Prop. `seedorder`). It has three properties:
* `χ₀(w_a,w_b) = U(B^t,σ)_ab`, where `χ₀` is the Euler form of `Q₀`;
* the reflections `s_{w_a}` generate the Weyl group `W` of `Q₀`;
* the **transport map** `L : e_a ↦ w_a` satisfies `χ₀(Lx,Ly) = χ_U(x,y)` and `L c_U L⁻¹ = Φ`.

Here `Φ = −U₀⁻¹U₀ᵀ` is the Coxeter matrix of `Q₀`, and on classes of objects `Φ[X] = [τX]`, where `τ` is
the Auslander–Reiten translation. So, up to the change of coordinates `L`, **`c` is `τ`**.

**Picture of `D^b(kQ₀)`** (hypotheses H1–H4 of the writeup):
* The **transjective component** `T = {τᵐP_i : m ∈ Z}` consists of `n` bi-infinite `τ`-orbits, one per
  vertex. Its AR quiver is `ZQ₀ᵒᵖ`. For `m ≤ 0` its objects are preprojective modules, and for
  `m ≥ 1` they are shifted preinjectives `I[−1]`.
* The **regular** modules `Rg` live elsewhere, in their own components.
* Every positive real root is the class of an exceptional module, so `Δ = ±[T] ∪ ±[Rg^exc]`.

## 3. Fact 3: Perron–Frobenius makes `τ` a clock

Let `Q₀` be connected and wild (Case A forces this: Prop. 1.2 of TERMINATION.md). By (H5)
(Ringel, A'Campo; proved in Lean without axioms), `Φ` has a simple, strictly dominant eigenvalue
`ρ > 1`, with positive eigenvectors `Φy⁺ = ρy⁺` and `Φy⁻ = ρ⁻¹y⁻`. The **Perron functionals** are
```
p = −χ₀(y⁻, ·),     q = −χ₀(y⁺, ·)                              (Lemma perron)
```
They satisfy:
* (a) `p(τX) = ρ·p(X)` and `q(τX) = ρ⁻¹·q(X)`;
* (b) `p, q > 0` on `[T]`;
* (e) `p(R) < 0 < q(R)` for every regular `R` (de la Peña–Takane).

**The clock.** On `T` put `u(X) = p(X)/q(X) > 0`. By (a), `u(τX) = ρ²·u(X)`, so
```
u(τ^{−m} P_i) = ρ^{−2m} · u(P_i).
```
One step along *any* `τ`-orbit multiplies `u` by exactly `ρ^{−2}`, in all `n` orbits at once. So
`log u` is a time coordinate on `T`: it ticks uniformly, and it runs toward 0 in the preprojective
direction.

**Why it has to be eigenvectors.** Suppose a functional `f` is to scale uniformly under `τ`, that is,
`f(τX) = κ·f(X)` for all `X ∈ T`. The classes of `T` span the lattice, so `f∘Φ = κf`: `f` is a left
eigenvector of `Φ`. Positivity on `T` (b) singles out the Perron pair. Read back through Fact 2, these
are `λ₊` and `λ₋` of `c`.

## 4. Fact 4 (Theorem M): the clock runs forward along maps

**Theorem M.** Let `Q₀` be connected and wild. If `X, Y ∈ T`, `X ≇ Y` and `Hom(X,Y) ≠ 0`, then
`u(X) > u(Y)`. In particular, along every arrow `X → Y` of the AR quiver,
`ρ^{−2}u(X) < u(Y) < u(X)`.

This is the deep step. The clock comes from linear algebra (eigenvectors), while maps come from the
category, and nothing a priori links them. There are two proofs.
* **Categorical** (the writeup).
  * A violation `u(X) ≤ u(Y)` can be pushed to an exceptional pair with a one-dimensional Hom: the
    Kronecker lemma rules out dimension `≥ 2`.
  * Coning the pair and shifting by `τ⁻¹` gives a new violation, worse by a factor `ρ²`.
  * Violations are bounded (Lemma `levels`), so no violation exists.
* **Elementary** (Remark `Melem`; the form formalized in Lean as `arrow_ineq` / `tu_arrow`). Put
  `θ_i = y⁻_i / y⁺_i`. Theorem M is then equivalent to the finitely many inequalities
  ```
  θ_k < θ_l < ρ²·θ_k      for every arrow k → l of Q₀,
  ```
  and these follow from a flow argument on the eigen-equations of `y⁺` and `y⁻`.

The elementary form says something concrete: **the ratio of the two Perron eigenvectors increases
along every arrow, by less than a factor `ρ²`.**

## 5. The beacon is a cut of the clock

For `u > 0` the **Coxeter axis** is the functional `φ_u = u·q − p`. Lemma `axis` gives its signs:
```
φ_u([X]) = q(X)·(u − u(X))   for X ∈ T     → positive iff u(X) < u, i.e. X lies after time u
φ_u([R]) = u·q(R) − p(R) > 0  for regular R → always positive, for every u
```
So, when `φ_u` is generic (`u` is not one of the values `u(X)`):
```
P_{φ_u} = {[R] : R ∈ Rg^exc}  ∪  {[X] : X ∈ T, u(X) < u}  ∪  {−[X] : X ∈ T, u(X) > u}.
```
Its inversion set is finite, so `φ_u` lies in the Tits cone.

**The beacon is on the axis** (Lemma `transport`). For a seed order with transport map `L`,
```
ψ ∘ L⁻¹ = (s·λ₊ + s⁻¹·λ₋) ∘ L⁻¹ = η · φ_{u(s)},     u(s) = |κ₋| / (|κ₊| s²).
```
Here `λ_± ∘ L⁻¹ = κ_± ℓ^±`, with `ℓ⁺ = −p` and `ℓ⁻ = −q`. Two remarks:
* **The sign rule** is the check `w·x > 0`, which flips `λ₋` if needed. It makes `χ_U(x,x) > 0`, and that
  forces `κ₊κ₋ < 0`, so the combination is `uq − p` and not `uq + p`. The other sign would be positive on
  all of `T`, and nothing above controls its sign on regular roots.
* **`s` slides the cut** along the clock, since `u(s) ∝ 1/s²`. Multiplying `u` by `ρ^{−2}` is the same as
  composing with `τ`: `φ_{ρ^{−2}u} = ρ^{−1}·φ_u∘Φ` (Lemma `axis`(c)). So every generic `s` is equally
  good.

**Genericity of the default `s`.** `φ_u` fails to be generic only when `u = u(τ^{−m}P_i)`, and these
values lie in `Q(ρ)`.
* At `s² = 2^{1/(n+1)}`, the number `u(s)` lies outside `Q(ρ)`: `s²` has degree `n+1`, while
  `[Q(ρ):Q] ≤ n`.
* For rational `s²`, irrationality of `ρ^{2k}` allows at most one bad value per orbit, so at most `n`
  bad values in all.

## 6. Cuts of the clock are slices, and slices are acyclic seeds

Put `S'_u = {X ∈ T : u(X) < u}`.
* By **Theorem M**, `S'_u` is closed under successors: a map out of `X` lands at a smaller `u`.
* By the clock, `S'_u` meets every orbit in a nonempty proper tail.

So `S'_u = T_{≥Σ}` for a **section** `Σ` (Lemma `section`), and Cor. `slicechamber` applies. Slice
hearts (Happel, Ringel) then give the following.
* `T_Σ = ⊕_{x∈Σ} x` is tilting, and its heart `A_Σ ≅ mod kQ_Σ`.
* `Q_Σ` is obtained from `Q₀` by reflections at sinks and sources (APR tilts), so `Q_Σ` is acyclic and
  mutation equivalent to `Q₀`.
* The positive roots of `A_Σ` are `T_{≥Σ} ∪ Rg^exc ∪ −T_{<Σ}`. **This is exactly `P_{φ_u}`.**
* So the simple system `Π` of the beacon's chamber is the set of classes of the simples of `Q_Σ`. Its
  `χ`-Gram matrix, in a topological order, is the Euler matrix of `Q_Σ`: unitriangular with
  nonpositive off-diagonal entries. That is an acyclic quiver.

**Why regular positivity matters.** The axis never crosses a regular wall, since `φ_u(R) > 0` for every
`u`. The only walls it crosses are transjective ones, and crossing one of those moves a single object
across the cut: a sink/source reflection, which is a mutation.

A generic functional off the axis also crosses regular walls. Its chamber is still `w·C` for some
`w ∈ W`, with a simple system `w{e_i}`. But that simple system is a basis on which the form `A` looks
like the Cartan matrix, and nothing makes the asymmetric form `χ` triangular on it. In general it is
not an exceptional sequence, and certainly not an acyclic seed.

## 7. The descent finds `Π`

* **Lemma `tits`.** For generic `φ` with finite inversion set:
  * `P_φ = wΔ⁺`, with simple system `Π_φ = w{e_i}`;
  * every positive root is a nonnegative integer combination of `Π_φ`;
  * the window `{β ∈ P_φ : φ(β) ≤ C}` is finite for every `C`.
* **Dyer's theorem (last clause).** A finite obtuse set of positive roots whose reflections generate
  `W` *is* `w{e_i}`, the simple system.
* **Prop. `descent`.**
  * All vectors stay in `P_φ`, and the reflections they generate stay equal to `W` (Fact 1).
  * Each step strictly lowers one height, and windows are finite, so the run terminates.
  * Lemma `nostuck` makes the outcome obtuse.
  * Dyer then gives `LΓ = Π = Γ_Σ`.

For the user's adjacent program, the same chain at the best class is what `AdjNo.lean`
(`adj_no_best_class_capped`) relies on.

**One consequence worth knowing.** The chamber of `ψ` is the open simplicial cone
`{f : f(π) > 0 for all π ∈ Π}`, because every positive root is a nonnegative combination of `Π`. So
any functional that is positive on the `n` vectors of `Π` has the same positive system, the same
chamber and the same `Π`. This is what makes perturbing the beacon safe (§10).

## 8. From braid equivalence to mutation equivalence

The descent only uses Hurwitz moves, so it shows that `U` is *braid* equivalent to the Euler form of
`Q_Π`. At a seed order this is enough, because `Q_Π = Q_Σ` is reflection equivalent to `Q₀`. At an
arbitrary order it is not: braid equivalence does not imply mutation equivalence (the Fomin–Neville
pair). So the program's final step certifies the window (Theorem A), and that step turns braid
equivalence into mutation equivalence.

## 9. NO inputs: what the beacon cannot see

On a NO input, `c` still has a Perron pair, and `ψ` is still a fixed functional (Fact 1). But there is
no hereditary category behind it, so Facts 2–6 are gone. Here is what remains.

**The blind subspace `V`.** Let `f` be the irreducible factor of `χ_c` with root `ρ`, and write
`χ_c = f·g`.
* `λ_±` have entries in `Q(ρ)`, so on rational vectors they vanish exactly on `V = ker g(c)`.
  `V` is rational and `c`-invariant, with `dim V = n − deg f`.
* `ψ_s` vanishes on `V` for every `s` and every normalization.
* `V = 0` iff `χ_c` is irreducible.
* `ker B = ker(c+1) ⊆ V`, since `cv = −v ⇔ Bv = 0`.

**Every known non-terminating run is a structure inside `V`.**
* **D, D′, D″, E.** A Markov block whose alternating vector `β` lies in `ker B ⊆ V`. Then
  `K = ψ(β) = 0`, and the block runs the Euclidean algorithm forever (TERMINATION §§9–10).
* **U8, U9, U10.** A tubular semidefinite block with `(1−c_M)M ⊆ V` (EVASION.md). U10 has
  `ker B = 0`; its `V` comes from a different factor of `χ_c`.

**Noncrossing states on the loops** (`nc_on_loops.py`; 300 first-found steps at `s = 2^{1/(2(n+1))}`;
noncrossing = the Speyer–Thomas sign-split test of `descent_graph.py`, relative to the input `U`):

| loop | noncrossing steps | after the transient |
|---|---|---|
| D, D′, D″ | none (not even step 0) | none |
| E | 0, 3 | none in steps 4–299 |
| U8 | 1, 3, 5, 8 | none in steps 9–299 |
| U10 | 1, 2, 4, 6, 8, 11, 14 | none in steps 15–299 |

* Noncrossing states appear only in the transient, before the trap block locks in.
* The Markov triple *alone* is noncrossing at every step: it always has exactly one positive
  `A`-pairing, so a 2|1 split works. What kills noncrossing is how the growing block vectors pair with
  the fixed outside vectors.
* The noncrossing states of E carry the Markov triangle as a rank-1 triple: at step 3, positions 3–5
  have `G`-entries `2, −2, −2`.

## 10. Perturbing the beacon

No functional built from `c`'s Perron pair can see `V`, whatever `s` or normalization. So a perturbation
has to leave that family: `ψ' = ψ + ε·η` with `η` rational and nonzero on `V`.

* **YES side (best class).** By the remark at the end of §7, `ψ'` has the same chamber and the same
  `Π` as `ψ` as soon as `ε·|η(π)| < ψ(π)` for the `n` vectors `π ∈ Π`. The entries of `Π` are bounded by
  CAP's `E`, and its heights by CAP's `h_*` from below, so `ε < h_* / (n·E·max|η_i|)` suffices.
  * Same chamber means `ψ'` is generic, its inversion set is finite, its windows are finite, and it has
    the same `Π`.
  * As far as I can see, the YES/NO proofs use `ψ` only through these properties. This still has to be
    checked against the Lean statements before relying on it.
* **NO side.**
  * For generic `η`, the rational kernel of `ψ'` is 0.
  * In D/E-type loops, `K = ψ'(β) = ε·η(β) ≠ 0`, and Prop. 9.2 of TERMINATION.md says first-found
    terminates on an isolated Markov block unless `K = 0`.
  * In tubular loops, Thm 3.1 needs the functional to vanish on `(1−c_M)M`, which `ψ'` does not.
  * What remains open is exactly Question 1 of TERMINATION.md (termination when the rational kernel
    is 0). The entry cap still bounds every run.
