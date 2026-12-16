The interesting thing is that **v6.1 is genuinely a different algorithm from v1**, not just a cleaner proof of the same algorithm. But the underlying idea of recovering a real-root basis by accelerated adjacent exchanges has survived almost unchanged.

I'd describe the evolution as going from **dyadic descent in a carefully chosen generic direction** to **exact descent directly in the Coxeter plane**.

I've compared both manuscripts and their actual Python implementations.

## 1. Overview

| | v1 | v6.1 |
|---|---|---|
| Finite/affine detection | Try the extension game with every possible last vertex | Test positive semidefiniteness of \(M(1)\) |
| Finite/affine algorithm | Up to \(n\) attempts at the extension procedure | One attempt using a suitable deletion cofactor |
| Initial ordering | Solve winding equations and difference constraints | No initial ordering needed |
| Final ordering | Perron sign flips from the initial ordering | Directly from a Laurent matrix nullvector |
| Spectral computation | Performed at two different orders | Recover the order from a single order-independent pencil |
| Height construction | Generic irrational combination of eigenrows | Canonically normalized sum of eigenrows |
| Height arithmetic | Rounded integers with propagated error bounds | Exact algebraic numbers |
| Insufficient precision | Restart reduction with more precision | Refine individual comparisons |
| Zero heights | Must be avoided | Allowed and exploited |
| Priorities | Binary lengths of heights | Actual heights at the beginning of an epoch |
| Restart condition | A height loses a bit | A positive reference height halves |
| Polynomial bound | Hidden chamber and rounding estimates | Signed areas in the Coxeter plane |
| Overall bit complexity | Polynomial | Polynomial |

The three biggest mathematical changes are the ordering, the heights, and the treatment of zero-height roots.

## 2. Choosing the ordering

### V1

In v1, before doing any spectral calculations, we need to find some compatible order \(o\in\Lambda(B)\).

This involves:

1. Constructing a spanning tree.
2. Finding suitable chordless cycles.
3. Solving a linear system for winding numbers.
4. Solving a system of difference constraints.
5. Recovering an ordering from the resulting residues.

Then we construct \(U\) in that order, compute its spectral information, and use the signs of

\[
z=U^{-T}\lambda_+^T
\]

to determine which edges of the ordering need to be reversed.

Finally, we topologically sort again and repeat the spectral computation in the new order.

### V6.1

We bypass the intermediate order altogether.

Construct the Laurent matrix \(M(t)\) directly from \(B\), using a spanning tree and recursively splitting cycles along chords.

The crucial properties are

\[
M(-1)=-B,\qquad S=M(1),
\]

and, whenever a compatible order exists, \(M(t)\) is diagonally conjugate to the corresponding ordered pencil \(U+tU^T\).

Now take the largest real determinant root \(\rho>1\), compute a right nullvector \(z\) of \(M(\rho)\), and put

\[
J=\operatorname{diag}(\operatorname{sgn}z_i).
\]

The desired companion is simply

\[
\boxed{U_*=\frac{JSJ-B}{2}.}
\]

Topologically sort its off-diagonal support, and we're done with order selection.

We still perform the necessary polynomial and sign checks.

**Conceptually, v1 finds an arbitrary representative of the compatible ordering class and then corrects it. V6.1 works directly with an object representing that class.**

It's a much more intrinsic construction.

## 3. The biggest change: choosing the heights

This is where I think the mathematics has improved the most.

### V1: deliberately avoid every wall

Recall that v1 computes eigenrows \(\lambda_+,\lambda_-\) corresponding to \(\rho,\rho^{-1}\).

After fixing their relative signs and normalizing their scales, it uses a height of the form

\[
h=t\widehat{\lambda}_++\widehat{\lambda}_-,
\qquad
t=2^{1/(n+1)}.
\]

Why that rather strange number?

Because

\[
[\mathbb Q(\rho):\mathbb Q]\le n,
\]

whereas \(t\) has degree \(n+1\).

Consequently, a relation

\[
t\alpha+\beta=0,\qquad
\alpha,\beta\in\mathbb Q(\rho)
\]

forces \(\alpha=\beta=0\).

This guarantees that our height functional avoids the walls corresponding to real roots.

We then approximate these heights by integers at increasing precisions, beginning at 64 bits, and restart if the accumulated errors become too large.

A substantial amount of v1's mathematics is devoted to proving that eventually we have enough precision.

### V6.1: use the wall itself

V6.1 instead computes

\[
K=-U^T\operatorname{adj}(U+\rho U^T)U
\]

and takes

\[
A=K_{\bullet 1}^{T},\qquad
F=\operatorname{sgn}(K_{11})K_{1\bullet}.
\]

The height is simply

\[
\boxed{h=A+F.}
\]

No extra irrational number. No perturbation. No rounding.

Geometrically, after projecting a root \(v\) to its Coxeter-plane coordinates \((x(v),y(v))\), the height is, up to a positive scalar,

\[
h(v)=x(v)+y(v).
\]

What's particularly nice is that the two algorithms are actually closely related: on valid frames, with the corresponding normalization and up to overall scaling and sign, v1 uses

\[
h_{\mathrm{v1}}\sim tA+F,
\]

whereas v6.1 uses

\[
h_{\mathrm{v6.1}}=A+F.
\]

**We essentially discovered that the genericity factor \(t\), which we introduced to make the mathematics work, wasn't necessary after all.**

But removing it required understanding what actually happens on the walls.

## 4. Zero-height roots are now useful

In v1, obtaining a zero height is a problem. Either the approximation is insufficiently precise or something has gone wrong.

V6.1 proves enough about the geometry of zero-height real roots to handle them directly.

In particular, on valid inputs, independent zero-height roots are mutually orthogonal.

The algorithm calls such roots **frozen**.

A frozen root:

- Can move through the ordered basis.
- Can reflect other roots.
- Is never itself changed.

Suppose \(v\) is frozen, \(w\) has positive height, and their pairing is \(c>0\). We can perform

\[
w\longmapsto w-cv.
\]

But notice that

\[
h(w-cv)=h(w)-ch(v)=h(w).
\]

**We have performed a genuine descent exchange without decreasing any height whatsoever.**

This is a substantial conceptual departure from v1.

V6.1 also permits equal positive heights at pairing one. In that situation,

\[
h(v)=h(w),\qquad (v,w)=1,
\]

and the exchange produces a new frozen root:

\[
h(w-v)=0.
\]

The new proof has to account for these stationary exchanges. The ordering and barrier arguments prevent them from continuing indefinitely.

I find this mathematically much more satisfying than artificially perturbing the functional to make them disappear.

## 5. The actual descent still looks remarkably similar

Both algorithms retain the same essential local operations.

For two roots of positive pairing \(c\), with heights \(a<b\), the ordinary move is

\[
w\longmapsto \pm(w-cv).
\]

For a close double edge,

\[
c=2,\qquad a<b<2a,
\]

put

\[
\Delta=w-v,\qquad
k=\left\lfloor\frac{a}{b-a}\right\rfloor.
\]

Then perform the accelerated exchange

\[
v'=v-k\Delta,\qquad w'=\Delta-v'.
\]

Both also use persistent labels, physical positions, priority sweeps and the barrier argument preventing repeated completed sweeps.

What changes is the scheduling.

### V1

Priority is determined by

\[
\pi(i)=\big(\operatorname{bitlength}(h_i),i\big).
\]

Whenever a height loses a bit, restart the priority epoch.

### V6.1

At the beginning of an epoch, record

\[
r_i=h_i.
\]

Sort by the actual reference heights and keep that priority order fixed until some label satisfies

\[
r_i>0,\qquad h_i\le \frac{r_i}{2}.
\]

This no longer requires integer heights at all.

It separates the mathematical idea of geometric progress by halving from its original implementation using binary representations.

## 6. A concrete example: \(Q_5\)

I ran both actual implementations on our familiar triangle

\[
B=
\begin{pmatrix}
0&12&-10\\
-12&0&2\\
10&-2&0
\end{pmatrix}.
\]

Both select the order \(1,2,3\), and both answer YES. But they take quite different routes.

### V1

The first 64-bit trial produces the signed integer heights

\[
\begin{pmatrix}
197972471728153641\\
18446744073709551616\\
-15405282140045985287
\end{pmatrix}.
\]

After orienting the columns, it performs a single accelerated double-edge crossing with quotient five.

Its final matrix is

\[
V_1=
\begin{pmatrix}
1&0&-2\\
0&1&-2\\
0&0&1
\end{pmatrix}.
\]

### V6.1

The exact heights, up to positive scaling, are simply

\[
\boxed{(0,-6,5).}
\]

Label 1 is frozen from the outset.

The algorithm performs two stationary reflections using label 1, followed by a double-edge division with quotient

\[
\left\lfloor\frac5{6-5}\right\rfloor=5.
\]

Its final matrix is

\[
V_{6.1}=
\begin{pmatrix}
1&-2&0\\
0&1&-2\\
0&0&1
\end{pmatrix}.
\]

These represent different orientations of the same underlying acyclic diagram.

Interestingly, this gives us three different behaviors across the versions:

| Version | Double-edge quotient |
|---|---:|
| V1 — generic irrational heights | 5 |
| V5.3 — one-sided perturbation | 4 |
| V6.1 — exact wall | 5 |

All three are correct.

And notice that v1 actually uses fewer compressed crossings on this particular example. The new algorithm is not necessarily faster on every input.

## 7. The polynomial-time proof is fundamentally cleaner

V1 needs to solve a difficult precision problem:

> How accurately must we approximate the observable heights to guarantee positivity in an unknown simple basis?

V6.1 replaces that question with:

> How large can the coordinates of a root become while its projected height remains bounded?

This is not immediately obvious, because a height can now completely ignore some coordinates.

The solution uses the signed-area argument. If \(p_i\) are suitable projected simple roots, two extreme rays give a new collection of quantities

\[
d_k=\det(p_k,p_i)+\det(p_j,p_k)>0.
\]

These control coordinates even in directions invisible to the chosen height.

Crucially, **these auxiliary functionals are needed only in the proof**. The algorithm never needs to discover the extreme rays.

The implementation instead uses exact algebraic comparisons, refining isolating intervals as necessary and using polynomial zero tests to resolve exact equalities.

## 8. Which algorithm would I prefer?

| Objective | My preference |
|---|---|
| Mathematical elegance | V6.1 |
| Understanding the geometry | V6.1 |
| Simplicity of the height formula | V6.1 |
| Ordinary integer arithmetic during descent | V1 |
| Avoiding repeated descent work | V6.1 |
| Existing formalization support | V1 |
| Practical runtime | Needs a direct benchmark |

Both are polynomial-time algorithms. V6.1's new mathematical arguments are still working proofs, and I wouldn't infer a better asymptotic runtime simply from its cleaner construction.

The relevant implementations are:
- [V1 — mutation_acyclic_dyadic.py](quiver-mutation/docs/dyadic-descent/src-zip/mutation_acyclic_dyadic.py)
- [V6.1 — plane.py](quiver-mutation/docs/dyadic-descent/manuscript/v6.1/plane.py)

---

The thing I personally find most exciting about this evolution is that v1 treats the walls of the Coxeter plane as **degeneracies to be avoided**, whereas v6.1 treats them as **mathematical structure to be understood and exploited**.

We started by constructing a deliberately unnatural irrational number to ensure we would never encounter a zero-height real root. We've ended up with an algorithm in which, for an entire infinite family of interesting inputs, the very first root has height exactly zero, and that's perfectly fine.
