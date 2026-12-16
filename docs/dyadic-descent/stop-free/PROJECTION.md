# How small can the projection of a root be?

**For the paper:** [Single-threshold proof, five pages](short.pdf) · [TeX](short.tex) · [Lean counting lemma](../../../lean/QuiverMutation/Plane/ProjectionBudget.lean). Run `python3 -I -B projected.py --simple --upper 12,-10,2`. This version uses the same lower bound for both kinds of roots and for division differences. The original default and `--uniform` are preserved below.

[Eight-page supplement](projected.pdf) · [TeX](projected.tex) · [Rank-independent lower bounds](RANK-FREE.md) · [Asymptotic cost](RUNTIME.md)

A polynomial variant of the [counter-free algorithm](README.md). Working proof, not formally verified. Notation and inputs from [the v6.1 paper](../manuscript/v6.1/main.pdf), especially §§3–6. The coordinate estimates in §7 are **not** used.

A positive height can nearly vanish for two different reasons. Both coordinates on the Coxeter plane could be small, or two substantial terms could nearly cancel. We will prove a gap for the first phenomenon. For the second, we will **not** need a gap: the distinct roots that can cause trouble throughout the computation must be linearly independent.

**Result.** In the counter-free algorithm keep the positive-definiteness test for insertion and reject nonhalving ordinary sign flips. Replace the prefix tests by the projection and local independence tests below, or add them to those prefix tests. With either choice, recognition takes polynomial bit time, on negative inputs as well as positive ones. There is no step, precision, quotient or stored-coordinate limit and no history of selected pairs or old columns. There are new exact spectral inequalities. The result does **not** assert polynomial time for the prefix tests alone.

## 1. The tests

Use the exact same height $h=A+F$ as in v6.1. Let $f$ be the characteristic polynomial, $\rho>1$ its largest real root, assumed simple, and $q=|K_{11}|$ for the chosen anchor (the subscript changes if using a different anchor). The spectral checks ensure $q>0$ and $f'(\rho)>0$. Use the quadratic form

$$R(v)=\frac{A(v)F(v)}{q f'(\rho)}.$$

This is the diagonal of the bilinear form $R$ in §3. It does not depend on the anchor. Define

$$D=\frac{(1+\rho)^2}{\rho},\qquad Z=1+D+\cdots+D^{n-1},\qquad \epsilon=\frac{\rho-1}{\rho+1},\qquad
L=\frac{\epsilon^2}{n^2\rho^{2n+2} D Z}.$$

1. **Projection.** Test every initial column and every replacement column $v$. Require either
   $$R(v)\ge L \qquad\text{(timelike)},$$
   or
   $$\frac1Z\le -R(v)\le \frac{(1+\rho)^{n-1}}{f'(\rho)}\qquad\text{(spacelike)}.$$
   **Before** any compressed division with shorter root $v$ and taller root $w$, also require $R(w-v)\ge L$.
2. **No three in one period.** Call a spacelike vector *central* if
   $$\rho^{-1}\le -A(v)/F(v)<\rho.$$
   If both inputs of a strict crossing are central, reject if a changed output is central too. This is local: no past vectors need to be retained.

These are restrictions on the geometry of an individual root, an isotropic direction, and a set of walls. They do not compare the number of steps, a height, or the size of any entry to an input-dependent timeout. We first prove they are necessary on valid data, then derive complexity *using the tests alone*, without assuming validity.

## 2. The vertex weights and a single period of walls

Work for now in a hidden connected indefinite acyclic system. Use $E=I-N$ with arrow matrix $N$. Let $\Phi=-E^{-1}E^T$, with positive eigenvectors $\xi,\eta$ for $\rho,1/\rho$, respectively. As in §4 write

$$a=\eta^T E,\quad b=\xi^T E,\quad g=a\xi>0,\qquad R(v)=-(av)(bv)/g.$$

The two rows $A,F$ become positive multiples of $a,-b$ after a possible common sign change. Thus their wall parameter $-A/F$ is a fixed positive multiple of $a/b$. A power of $\Phi$ preserves $R$ and multiplies this parameter by a power of $\rho^2$.

By the wall theorem every spacelike real root is of the form $\pm\Phi^kD_i$, where $D_i=E^{-T}e_i$. As $aD_i=-\eta_i/\rho$ and $bD_i=-\rho\xi_i$,

$$-R(\Phi^kD_i)=m_i,\qquad m_i=\frac{\eta_i\xi_i}{g}.$$

Furthermore, all these vectors with parameters in a fixed half-open multiplicative interval of ratio $\rho^2$ occur, up to signs, **in a single Euler-dual basis**. Indeed the proof of the wall theorem chooses one translate per vertex in $(u/\rho^2,u]$ by source and sink changes. To obtain a left-closed interval, move the right endpoint slightly down: only finitely many parameters occur locally. In particular, three pairwise nonproportional central roots must be independent. Yet in an ordinary crossing the two inputs $v,w$ and the new vector $\pm(w-cv)$ are three distinct lines in a two-dimensional space. The same holds with either changed output in a compressed division, since the two coefficients in each output are nonzero. This proves the local rejection rule. The independence statement concerns root vectors in the **full lattice**, not just their projections.

To bound $m_i$ below use the two equations

$$(1+\rho)\eta=(N+\rho N^T)\eta,\qquad (1+\rho)\xi=(\rho N+N^T)\xi.$$

For neighbors $i,j$ these imply $\eta_j\xi_j\le D\eta_i\xi_i$. List vertices by increasing distance from $i$. The vertex at zero-based position $l$ has distance at most $l$. Since $g=\eta^TE\xi\le\eta^T\xi$, summation gives $g\le Z\eta_i\xi_i$.

For the upper bound put $M=E+\rho E^T$. The diagonal cofactor at $i$ is $f'(\rho)m_i$: indeed $M=(\rho I-\Phi)^TE^T$, so $\operatorname{adj} M=f'(\rho) E^{-T}a^T\xi^T/g=f'(\rho)\eta\xi^T/g$. To bound this cofactor, diagonally conjugate $M/(1+\rho)$ by the positive kernel vector $\eta$. The result is $I-P$ for an irreducible nonnegative row-stochastic matrix $P$. Its proper principal submatrix has determinant in $(0,1]$: for the corresponding restriction $P'$ we have spectral radius below one (each index can lose mass along a path to the deletion), and

$$\log\det(I-P')=-\sum_{j\ge1}\operatorname{tr}((P')^j)/j\le0.$$

Rescaling proves the spacelike test.

## 3. A directional estimate at one vertex

We need a lower estimate on a *positive* entry of $a$. In any acyclic orientation as above,

$$a_i>0\quad\Longrightarrow\quad a_i\ge \epsilon\rho^{-n-1}\eta_i.\tag{1}$$

Here is why long stretches of degree two are the only issue. We have

$$\rho a_i=\sum_{i\to j}\eta_j-\eta_i,$$

counting parallel arrows. Each summand is at least $\rho\eta_i/(1+\rho)$ by the equation at $j$. For two or more summands (1) follows immediately; zero summands contradict positivity.

If there is just one outgoing arrow, follow it. Continue along the underlying graph through vertices of weighted degree two, never going immediately back on the same edge. Stop at the first subsequent vertex of degree different from two. This occurs after some $d\le n$ edges: a closed component of degree two would have positive semidefinite Gram matrix, and we allow a return to the starting vertex if its degree differs from two. Parallel edges count separately.

Let $u_t$ be $\eta$ at position $t$ of the walk, multiplied by $\rho$ once for every edge traversed against its orientation so far. Thus $u_0=\eta_i$ and $u_1-u_0=\rho a_i>0$. At an internal vertex the eigenvector equation becomes

$$(1+\rho)u_t=\rho u_{t-1}+u_{t+1}.$$

Define $u_{d+1}$ by the same equation at the last vertex. This last term is the sum of the remaining incident contributions, with the same rescaling. Successive differences multiply by $\rho$, so

$$u_{d+1}-u_d=\rho^{d+1}a_i>0.$$

The terminal vertex cannot be a leaf since that would give $u_{d+1}=0$. It has at least two remaining edges. Each contributes at least $\rho u_d/(1+\rho)$: use the eigenvector equation at the other endpoint, with the extra factor $\rho$ for an incoming arrow. Thus $u_{d+1}-u_d\ge\epsilon u_d\ge\epsilon\eta_i$, proving (1).

For the opposite orientation $E^T$, the contracting vector is $\xi$ and the row corresponding to $a$ is $\xi^TE^T=-b/\rho$. Hence

$$-b_i>0\quad\Longrightarrow\quad -b_i\ge\epsilon\rho^{-n}\xi_i.\tag{2}$$

This argument uses no separation bound for algebraic numbers.

## 4. The timelike gap

Choose a gap of maximum length among the at most $n$ distinct wall levels modulo a period in $\log u$. Its midpoint $u$ is at logarithmic distance at least $(\log\rho)/n$ from every wall. This choice is **only for the proof**. Pass to the associated acyclic simple basis; the transported $a,b,\xi,\eta$ obey the same equations and normalization. Indeed a source or sink change conjugates the Coxeter maps, and the transported eigenvectors remain positive since only one coordinate changes and each eigenline has a positive generator. Set

$$\theta(v)=\frac{av-u\,bv}{\sqrt{ug}}.$$

This is strictly positive on the new simple roots. We claim every such simple has

$$\theta(e_i)\ge \lambda:=\frac{\epsilon}{n\rho^{n+1}\sqrt Z}.$$

* If $e_i$ is timelike, $a_i$ and $-b_i$ are positive. Use (1), (2), $m_i\ge1/Z$ and the arithmetic-geometric mean inequality to get $\theta(e_i)\ge 2\sqrt{R(e_i)}\ge\lambda$.
* If $e_i$ is spacelike, put $s=|\log((a_i/b_i)/u)|$. Then $\theta(e_i)=2\sqrt{-R(e_i)}\sinh(s/2)\ge (\log\rho)/(n\sqrt Z)\ge\lambda$. Here $\log\rho\ge\epsilon$. Neither component can vanish on a simple root by §4 of v6.1.

Consequently $|\theta(v)|\ge\lambda$ for every nonzero integral vector of one sign in this basis. In particular this holds for every Coxeter translate of a real root.

It also holds for every translate of the division difference $\Delta=w-v$ at contact two. Indeed $v-j\Delta$ is a real root for every integer $j$ by the two-reflection recurrence. Apply any fixed $\Phi^k$, divide by $j$ and let $j\to+\infty$. The union of the two closed coordinate orthants (all nonnegative or all nonpositive) is closed. Thus $\Phi^k\Delta$ has one sign, in this or any other source/sink basis. It is nonzero and integral. Neither $a\Delta$ nor $b\Delta$ can vanish since otherwise $|\theta(\Phi^k\Delta)|$ tends to zero in one time direction. They cannot have the same sign either: this would make $\Delta$ have zero height at some positive wall parameter, hence in the corresponding simple basis be supported on the mutually nonadjacent zero-height sinks. That support is positive definite, whereas $(\Delta,\Delta)=0$. Thus $R(\Delta)>0$.

Finally, for either a timelike real root or this difference, choose $k\in\mathbb Z$ so the two positive numbers $\rho^k|av|$ and $u\rho^{-k}|bv|$ have ratio in $[\rho^{-1},\rho]$. Such a choice is possible because the ratio changes by a factor $\rho^2$ with each step. Then

$$\lambda\le |\theta(\Phi^k v)|\le (\sqrt\rho+1/\sqrt\rho)\sqrt{R(v)}=\sqrt{D R(v)}.$$

This proves $R(v)\ge L=\lambda^2/D$, including for the division difference.

## 5. Complexity without assuming a frame

Now forget the hidden coordinates and suppose only that the tests have passed so far. Put

$$B=q f'(\rho)>0,\qquad \mu=\sqrt{B L},\qquad W=\max_i|h(e_i)|.$$

Every checked column has $|A(v)F(v)|\ge\mu^2$. A timelike column has $h(v)\ge2\mu$ after orientation. For a spacelike column outside the half-open period, the larger of $|A(v)|,|F(v)|$ is at least $\rho$ times the smaller. Hence

$$h(v)\ge (1-1/\rho)\mu=:l>0.$$

**Small heights become stationary without any explicit test for smallness.** If a label's height is below $l$, its vector can never again be changed in a crossing that passes the tests. Indeed it must be central. If it were the target of an ordinary crossing then the pivot, being no taller, would also be central; so would the new target, since its height cannot increase. This contradicts the local rule. In a division the pre-check gives $h(\Delta)\ge2\mu$, while each input height is strictly larger than $h(\Delta)$.

A restart charges a label whose positive reference height at least halves. The charged references for each label decrease by a factor at least two and are bounded below by $l$. Thus even when heights arbitrarily close to zero are allowed, the number of restarts is at most

$$n\big(1+\log_2^+(W/l)\big),$$

where $\log^+ x=\max(0,\log x)$, interpreted as zero at zero. The algorithm does not compute $l$ or this number. The [local barrier proof](README.md#1-within-an-epoch-a-local-test-instead-of-a-counter) bounds the number of crossings between any two restarts by $O(n^3)$, including interrupted sweeps.

**Bit lengths.** For a spacelike column the absolute values of the coordinates $A,F$ have difference at most $W$ and product at most $q(1+\rho)^{n-1}$. For a timelike column their sum is at most $W$. Thus in either case

$$\mu\le\max(|A(v)|,|F(v)|)\le T:=W+\sqrt{q(1+\rho)^{n-1}}.$$

An accepted ordinary update has the form $w'=\pm(w-cv)$. Taking the larger coordinate of $v$ gives $c\le 2T/\mu$, **even for a frozen pivot**. In a division, the pre-check on $\Delta$ gives $h(\Delta)\ge2\mu$ since its height is positive. Consequently $k\le W/(2\mu)$, **even if the proposed columns fail**. Doubling and bisection cost logarithmically many comparisons. A rejected ordinary update can use the actual Gram entry, whose bit bound follows from the previous columns alone.

For input bit length $s$, all of $W,T,1/\mu,1/l$ are bounded by $2^{\mathrm{poly}(n,s)}$. Indeed $f$ is monic of degree $n$, with polynomial-bit coefficients. Its root and conjugates are at most singly exponential in a polynomial. The nonzero algebraic integers $q,f'(\rho),\rho-1$ and the entries of $A,F$ have polynomial-bit bounds on their conjugate magnitudes by the adjugate formulas. The norm of each nonzero element is a nonzero integer, so their reciprocals obey the same type of estimate. This also bounds $D,Z,1/\epsilon$ as required. No numerical bound needs to be precomputed.

There are therefore polynomially many crossings; each accepted crossing adds at most $O(1+\log(1+T/\mu))$ bits to the largest stored integer column entry. The Gram entries and rejected ordinary proposals have polynomial bit length too. The local test uses only the current columns’ central status, found by two comparisons once the coordinate signs are known. All tests reduce to signs of polynomial-bit expressions at the isolated $\rho$ after clearing positive denominators. Standard exact algebraic sign determination suffices; the v6.1 scalar backend works by interval refinement and exact polynomial zero testing. The optional prefix tests add polynomial work on this trajectory by the same bounds. Together with the unchanged finite branch and the v6.1 front end this gives the asserted polynomial bit complexity.

## Implementation and checks

[projected.py](projected.py) subclasses the original [counter-free on-wall routine](uncapped.py). The code works explicitly with $A(v)F(v)$: for example if $S=\rho^{n-1}Z$, the timelike check is

$$n^2\rho^{n+2}(1+\rho)^4 S\,A(v)F(v)\ \ge\ (\rho-1)^2 q f'(\rho).$$

The code rejects at the first failed check; rejected intermediate work is covered by §5. The default replaces the shadows; `--shadow` keeps them too. Use `--uniform` for the alternative mass bounds in the appendix. The proof and differential tests are for the mathematical algorithm and prototype respectively, not a Lean verification.

```sh
python3 -I -B projected.py --trace --upper 12,-10,2
python3 -I -B projected.py --trace --upper 2,-2,1,-1,-1,0,-1,-2,0,0,1,0,0,2,-2
python3 -I -B check_projected.py --full
```

The first example accepts with two stationary moves and quotient five. The second rejects **before** dividing: its proposed difference is not timelike. The [test script](check_projected.py) checks exact inequalities at their boundaries, sign and endpoint conventions on the period, local dependence rejection, the v6.1 move traces on positives, 1,000 BBH triples, 2,818 generated positive trials varying anchors and tie direction, 15,625 labelled rank-four inputs with entries of magnitude at most two, and 320 seeded higher-rank inputs. These finite checks are not a replacement for the proof.
