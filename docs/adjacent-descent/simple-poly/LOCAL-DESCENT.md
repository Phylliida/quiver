# Local progress for polynomial root descent

The [memoryless variant](STATELESS-DESCENT.md) simplifies the rule below. It computes the pivot from the present pairings, uses a quadratic estimate for each PSD component, and gives a smaller update bound. Both versions use the preprocessing and final tests in §6.

**Claim.** Given a unitriangular input companion and an integer height vector of maximum absolute entry $H_0\ge1$, the rule in §2 returns an obtuse basis or rejects in $O(n^{19}(1+\log(2+nH_0))^3)$ transitions. Each transition has polynomial bit cost. If the input basis maps to generating real roots of an acyclic model and the height is positive on its target simple system, the rule reaches that system up to order. Section 6 uses the selected order and a single rounded Perron beacon to obtain these hypotheses on wild YES instances.

This working proof uses the full root-basis state space of the polynomial decider. It allows one extra pivot, a real root of an affine subsystem of the current basis. A step can therefore mix several columns. The question about first-found *adjacent* braid moves with only Euclidean pair jumps is a separate problem. The new strategy and its count below are paper arguments. The links identify the existing results used as inputs.

## 1. The step that saves the long affine calculation

Write $(v,w)=v^T A w$ for the symmetric pairing, with $A=U+U^T$ in input coordinates. We keep an integral basis of vectors of norm 2, signed to have positive integer heights $h(v)$. Section 6 gives one such height function for the quiver problem.

Suppose we are reducing $y$ against fixed basis vectors $s_i$ that pair nonpositively with each other. On a connected affine subset $C$, their Gram matrix $G_C$ is positive semidefinite and singular. Compute its primitive positive integer null vector $d$ and put $\delta=\sum_{j\in C}d_j s_j$. For any $i\in C$ and integer $k\ge0$ the vector

$$
\beta=s_i+k\delta
$$

is a real root of this subsystem. Section 4 proves this elementary fact. One reflection in $\beta$ has the following effect, before choosing the sign. Write $p_j=(y,s_j)$ and $L=-(y,\delta)$.

$$
y'=y-(p_i-kL)(s_i+k\delta),\qquad
p'_j=p_j-(p_i-kL)(s_i,s_j)\quad(j\in C).
$$

The second identity uses $(\delta,s_j)=0$ **inside** $C$. Update $y$ by the first identity, so that pairings outside $C$ also update correctly.

When $L>0$ and $p_i$ is largest, try $k=\lfloor p_i/(2L)\rfloor$, subject to a height limit. This reflects near the middle of a string of roots with positive pairing. Taking the full value of $k$ removes at least an inverse-polynomial fraction of the positive pairings with positive roots of $C$. Hitting the height limit instead gives a constant-factor height drop. Computing the step takes a nullspace, two divisions and one reflection.

**Example.** Let the first two roots have pairing $-2$, and let $e_3$ pair with them by $(0,-1)$. Give the three simple roots height 1. Write $\delta=e_1+e_2$ and

$$
y_m=e_3+m(e_1+m\delta)=(m^2+m,m^2,1).
$$

The pairings of $y_m$ with $e_1,e_2$ are $(2m,-2m-1)$. Ordinary positive firings at $1,2$ send $y_m$ to $y_{m-1}$, costing $2m$ firings to reach $e_3$. With the pair active, $L=1$, and the proposed pivot $e_1+m\delta$ sends $y_m$ straight to $e_3$. Starting with an empty active set, the rule below takes two ordinary firings and one shifted reflection for $m\ge8$. This is a fold example in the root problem.

## 2. A single pass through the basis

An **obtuse** list has all off-diagonal symmetric pairings $\le0$. Start each pass by sorting the basis in increasing height. Process the columns in that order. The already processed prefix $S$ is obtuse. When processing the next column $y$, record its initial height $H$ and start a set $I=\varnothing$ of pivot indices in $S$. Keep $S$ fixed while processing $y$. Throughout this part, $h(s_i)\le H$ for $i\in S$ and $3H/4<h(y)\le H$.

1. Compute $p_i=(y,s_i)$ for $i\in S$. If they are all nonpositive, append $y$ to $S$ and process the next column. A pass reaching the end returns the obtuse basis.
2. Otherwise choose an index $i$ maximizing $p_i$, breaking ties by index. For every positive pairing with $S$ check the inequality below. Failure rejects the wild trial. The same check applies to any shifted pivot used in step 4.

   $$D(y,x)=h(y)^2+h(x)^2-(y,x)h(y)h(x)>0.$$

3. If $h(s_i)\ge H/2$, the pair has comparable heights. Write $(x,z)$ in increasing height order. If the pairing is 1, replace $z$ by $z-x$. If it is 2, put $t=z-x$, $j=\lfloor h(x)/h(t)\rfloor$, and replace the pair by $x-jt$ and $(j+1)t-x$. Start a new sorted pass.
4. Otherwise start with $\beta=s_i$. When $i\in I$ and its connected component $C$ of the Gram matrix on $I$ is affine, compute $d,\delta,L$ as in §1. If $h(\delta)\le H/8$, use $\beta=s_i+k\delta$ with

   $$K=\left\lceil\frac{H}{4h(\delta)}\right\rceil,\qquad
     k=\begin{cases}K&L\le0,\\
     \min\{K,\lfloor p_i/(2L)\rfloor\}&L>0.
     \end{cases}$$

   Replace $y$ by $y-(y,\beta)\beta$ and choose the sign giving positive height. If its new height is at most $3H/4$, start a new sorted pass.
5. For a continuing step insert $i$ in $I$. If the Gram matrix on the enlarged $I$ fails the positive semidefinite (PSD) test, clear $I$. Continue with the same column $y$, fixed $H$ and prefix $S$.

Reject a trial on a zero height, an undefined division, an impossible case in step 3 or a failed discriminant check. All arithmetic in a pass is integral, including floor and ceiling division. PSD and connected components use only the Gram matrix. The proof counters below require no implementation.

## 3. Why the moves work

On a valid input the beacon is positive on a simple system for which the state vectors are real roots. For any independent positive real roots $x,y$, $D(y,x)>0$. One proof chooses an obtuse positive basis of the pair lattice. To construct one, start in a chamber where $x$ is simple. If $y$ is negative there use $(x,-y)$, otherwise use $(x,s_xy)$, for $(x,y)>0$. The second root is positive by the simple-reflection sign rule. Walk to the beacon chamber. Reflect the carried pair across a crossed simple wall if one of the carried roots equals the wall root. Otherwise carry it unchanged. This keeps the lattice fixed and the pair positive and obtuse. For any norm-2 basis $(u,v)$ of this lattice, $2D(u,v)$ is the squared norm of $h(v)u-h(u)v$, a vector invariant up to sign under the basis change. In the obtuse basis $D$ is positive. See [the pair rule](../PAIR-RULE.md) and [the simple-reflection sign rule](../../combinatorial-M/EXPLAINER.md#13-reflections-the-weyl-group-real-roots).

The progress estimates use only the checks, and so cover every continuing trial, including on NO inputs.

- In step 3 the ratio of heights is at most 2. Thus $D>0$ forces the positive integer pairing to be at most 2. For pairing 1, the larger height at least halves. For pairing 2, the new heights sum to $h(t)\le h(x)$, so their product is at most a quarter of the old product. A tie at pairing 1 or a zero remainder would give a zero-height real root on a valid input. The two new roots in the division are consecutive elements of the string $x-jt$, up to signs. They generate the same lattice and reflections as the old pair since consecutive terms satisfy $v_{j+1}=2v_j-v_{j-1}=-s_{v_j}v_{j-1}$.
- In step 4 put $a=(y,\beta)>0$, $b=h(\beta)$ and $h=h(y)$. Positivity of $a$ follows from the choice of $k$. We have $b\le H/2$, since for a shift $b\le (K+1)h(\delta)\le H/4+2h(\delta)$. The discriminant gives $ab<h+b^2/h$. A sign flip therefore leaves height below $b^2/h\le H/3$. When $k=K$ in the small-null-height branch, $b\ge H/4$ and even a sign-preserving step leaves height $\le 3H/4$.
- Consequently every continuing step on $y$ is a positive subtraction $y\leftarrow y-a\beta$. Each time the pass restarts, the product of all basis heights is at most $3/4$ of its value at the start of the pass. All individual heights stay below or equal to the initial maximum $H_0$. There are at most $1+n\log_{4/3} H_0$ passes, each with at most $n$ columns to process.

A shifted pivot is an integral combination of the fixed columns of $S$ and a real root generated by them. Its reflection lies in the group generated by $S$ and is its own inverse. Changing $y$ as above therefore preserves the integral basis and the generated real roots in both directions, even if we started with an arbitrary input form. This bidirectional property is what the final certificate needs.

## 4. Polynomial progress while the active set is fixed

Here and below a **phase** starts with $I$ empty and ends upon clearing $I$, leaving the column or restarting. While $I$ remains fixed and PSD, each continuing step fires within one component of $I$. Distinct components are orthogonal, so it suffices to bound the steps on each one. A connected singular PSD component is affine. Indeed, $2I_{\rm id}-G_C$ is irreducible and nonnegative with largest eigenvalue 2, so the nullspace is spanned by a strictly positive vector. Every proper principal submatrix is positive definite.

### Two finite counts

For a component of size $r$ write $M=2(r+1)^3$. In its coefficient coordinates let the positive roots be the nonnegative integral vectors of norm 2. We recall the elementary matrix proofs of the counts used here.

- Each integral norm-2 vector has one sign. Otherwise its positive and negative parts have proper supports, each has norm at least 2 by evenness and positive definiteness on the support, and they pair nonpositively. Every positive norm-2 vector is generated by the simple reflections. Unless it is simple, some positive coordinate has positive pairing with its simple root. Reflection there keeps another positive coordinate, hence keeps the vector nonnegative, and lowers its coordinate sum. This also proves the assertion about $s_i+k\delta$ in §1.
- In finite type there are at most $M$ positive roots. In affine type there are at most $M$ classes of norm-2 vectors modulo $\mathbb Z d$. Indeed, take representatives up to sign and, in the affine case, modulo $d$. By Cauchy–Schwarz in the Euclidean quotient their distinct pairings belong to $\{-1,0,1\}$. Equality of two images in the quotient gives an integral multiple of $d$ by primitivity. The polynomials $f_v(z)=(v,z)^3-(v,z)$ evaluate to 6 at $v$ and 0 at the other representatives. Hence their number is at most $\binom{r+3}{3}$. Allowing both signs gives the stated bound.
- Each affine class of positive roots is a string $v+jd$, $j\ge0$, with $0\le v\le d$. Take the least nonnegative lift and apply the sign rule to $v-d$. Also $\|d\|_1\le 2M$. Reduce $d-e_i$ to a simple root by the preceding positive-root reduction. The path stays between 0 and $d-e_i$ coordinatewise, so all its roots differ modulo $d$. Each decrease is at most 2 by Cauchy–Schwarz, proving the bound.

These counts are related to [UGFinitePlay](../../../lean/QuiverMutation/UGFinitePlay.lean) and [Affine/Classes](../../../lean/QuiverMutation/Affine/Classes.lean).

For a component let $N(p)$ count its positive roots $v$ with $p^Tv>0$ whenever this count is finite. A simple firing with $p_i>0$ decreases $N$ by exactly one. Indeed the corresponding reflection permutes the positive roots other than $e_i$ and takes $e_i$ to $-e_i$. This settles positive definite components.

### Large null height

For affine $C$ with $h(\delta)>H/8$, choose a node $j$ with largest height in $C$. Then $h(s_j)>H/(8\|d\|_1)$. Each continuing firing there consumes at least $h(s_j)$ of height. All other firings in $C$ use the positive definite deletion $C\setminus\{j\}$. A decreasing integer rank for this component is

$$
(M+1)\left\lfloor h(y)/h(s_j)\right\rfloor+N_{C\setminus\{j\}}(p).
$$

It starts at $O(M^2)$, drops when the component fires, and cannot rise when another component fires.

### Small null height

For affine $C$ with $h(\delta)\le H/8$, $L$ is constant while $I$ is fixed. A continuing step requires $L>0$ and $k=\lfloor R/(2L)\rfloor<K$ with $R=p_i=\max_{j\in C}p_j>0$. For $L\le0$ every selected step on $C$ restarts. For $L>0$, along each positive string the pairing drops by $L$ per term. Its first value is at most $\|d\|_1 R$. Therefore

$$
N(p)\le M(1+2M R/L).
$$

**Local drop.** Put $w=e_i+kd$ in component coordinates and let $s_w$ be its reflection. On the component, $(p')^Tv=p^T s_w v$. The positive roots which stay positive are permuted by $s_w$. For those sent negative, use the involution $v\mapsto v'=-s_wv$. There are only finitely many such roots because $s_w$ fixes $d$, so on each of the finitely many strings $s_w(v+jd)=s_w(v)+jd$ is eventually positive. Each orbit has $v+v'=(v,w)w$ with positive coefficient. Since $p^Tw=R-kL>0$, this gives $p^Tv+p^Tv'>0$. Before the reflection at least one value is positive, and afterwards the two values are their negatives in reverse order. The count cannot increase on that orbit. The fixed point $w$ of the involution itself loses one.

Moreover all $e_i+jd$ for $0\le j\le2k$ are crossed. The involution sends $j$ to $2k-j$. Their old values $R-jL$ are nonnegative and at most one is zero. Their new values are nonpositive. Hence the drop $\Delta N$ satisfies

$$
\Delta N\ge \max(1,2k)\ge R/(2L),\qquad 1+N(p)\le 6M^2\Delta N.
$$

Thus $\lfloor6M^2\log(1+N(p))\rfloor$ drops by at least one, using natural logarithms. At every continuing decision, the pair check gives $R\le2H_0$ for positive $R$ since heights are positive integers. If all pairings are nonpositive then $N=0$. The rank range is $O(M^2\log(2+nH_0))$. All component ranks are evaluated only at continuing states after the pair check.

## 5. Polynomial progress when the active set clears

During a fold of one column $y$, $S$ is fixed, with symmetric Gram matrix $G$ having nonpositive off-diagonal entries. We use the repo's [pattern lemma](../../../lean/QuiverMutation/UGPattern.lean). Every non-PSD principal subset contains a set $K$ of at most ten indices with positive integer weights $v_i\le B_*=231$ and $G_Kv\le-\mathbf1$. Fix one witness for each such $K$ for the analysis. There are $O(n^{10})$ sets. The algorithm only tests PSD.

For such a witness let $P=v^Tp_K$. Each continuing update subtracts a combination of $S$ with nonnegative integer coefficient vector $t$. It sends $p$ to $p-Gt$, so $P$ never decreases, and increases by at least $\sum_{i\in K}t_i$. This is the [numbers-game charging argument](../../../lean/QuiverMutation/UGCharge.lean) applied to a combination of pivots.

For a phase ending in a clear, choose a witness inside the non-PSD set that caused it. Write $T_i$ for the total coefficient subtracted at $i$ in this phase and $T=\sum_{i\in K}T_i$. We have $1\le T\le H_0$ since each unit costs at least one height. Each node of the witness entered $I$ by an ordinary positive firing, including the last node that caused the clear. A shifted pivot uses only indices already in $I$. Thus before its first firing at $i$ the pairing can only have increased from its initial value. After that firing, total losses in this pairing are at most $2T_i$ from its value immediately before that firing. Consequently

$$
P_{\rm start}\le B_*T,\qquad P_{\rm end}\ge-2B_*T,\qquad P_{\rm end}-P_{\rm start}\ge T.
$$

Set $C_*=(2B_*+1)H_0$ and $g(P)=\operatorname{sgn}(P)\log(1+\min(|P|,C_*))$. The increase in $g$ for this witness is at least $1/(2B_*+2)$. For nonnegative start, even after clipping, the ratio of the two shifted arguments of the log is at least $1+T/(1+B_*T)$. For nonpositive end, use the reverse absolute-value ratio $1+T/(1+2B_*T)$. Across zero use integrality. For every other witness $g$ is nondecreasing. Therefore

$$
W(p)=\sum_K\left\lfloor(2B_*+2)g(v^Tp_K)\right\rfloor
$$

increases by at least one per completed clear and has range $O(n^{10}\log(2H_0))$.

**Putting the local ranks together.** At decision points the following tuple decreases lexicographically. The snapshots are for the proof only.

1. $\lfloor\log_{4/3}\prod_j h_j\rfloor$ at the start of the current pass.
2. $n-|S|$.
3. $-W(p)$ evaluated at the start of the current phase.
4. $n-|I|$.
5. Sum of the component ranks in §4, using $N$ for positive definite components and zero for components whose next step must restart.

A restart decreases item 1. Completing a column decreases item 2. Clearing $I$ decreases item 3 by the phase estimate. Adding a new index decreases item 4. All remaining steps decrease item 5. Each range is polynomial, and there are five entries regardless of rank. Shifting the ranges to start at zero and using mixed radix gives a single polynomially bounded integer decreasing at every transition.

For example, writing $Z=1+\log(2+nH_0)$, the ranges are $O(nZ),O(n),O(n^{10}Z),O(n),O(n^6 Z)$ respectively. For the last bound sum $O((r+1)^6Z)$ over disjoint components. The resulting coarse bound is $O(n^{19}Z^3)$ transitions. This count trades the sharper exponent of the Lean decider for simpler moves.

**Bit length.** Every ordinary multiplier and every shifted multiplier is at most $2H_0$ by the pair checks. All division quotients are at most $H_0+1$, and $\|d\|_1\le2M$. One step multiplies the largest basis entry in absolute value by at most a polynomial in $n,H_0$, so its bit length grows by $O(Z)$ per transition. The pairings and the PSD tests use integers of polynomial bit length. Standard exact symmetric elimination and nullspace computation suffice. This argument covers failing trials up to the rejection point too, even if a pairing computed there is very large.

## 6. Using the rule for mutation-acyclicity

**Finite and affine components.** The existing [one-vertex extension test](../../../lean/QuiverMutation/UnitAlgoDefs.lean) already has an iterative reading. For each possible last vertex, grow an acyclic induced subquiver one vertex at a time. To insert $v$, put $z_i=b_{vi}$ on the current acyclic part. A positive $z_i$ with all strict ancestors zero can be fired by mutating those ancestors as sources, then mutating $i$. The source mutations with zero entry clear the path. The positive firing is the finite numbers game and decreases the same finite count $N(z)$ of §4 by one on the positive definite part. When all entries are nonpositive, $v$ is a sink and the processed set grows. In the corank-one case one last pivot may be needed. The [blocking lemmas](../../../lean/QuiverMutation/UnitGlue.lean) guarantee a successful choice for finite or affine YES instances. Keep the existing guards, fuel and final acyclicity check for arbitrary trials.

**Wild components.** On each component still undecided keep [SELECT](../../../lean/QuiverMutation/SelectStage.lean) and the [two-test criterion](../../../lean/QuiverMutation/Frames/TwoTest.lean). A connected wild YES input supplies a selected order with a real-root frame and the Perron sign test. Require the selected companion to have the usual simple strictly dominant $\rho>1$ and the Perron sign test. Reject a wild trial on failed prerequisites.

**One integer height vector.** Use the default beacon with $s^2=2^{1/(n+1)}$ and first-nonzero-coordinate normalization of the two left eigenvectors before the relative sign choice. Normalize the resulting $\psi$ by $\|\psi\|_\infty=1$. On the valid order the existing bounds give, for the target simple roots $g_i$ in input coordinates,

$$
\|g_i\|_\infty\le G_*,\qquad \psi(g_i)\ge 1/R_*,\qquad
G_*R_*\le E=(n(1+\max|b_{ij}|))^{\lceil(2n^6+6n^5+30n^4+15n^3)/4\rceil}.
$$

These are frame and height bounds, prior to running any descent. See [CapFrame](../../../lean/QuiverMutation/UserImpl/Cap/CapFrame.lean), [CapRatio](../../../lean/QuiverMutation/UserImpl/Cap/CapRatio.lean) and [CapClosed](../../../lean/QuiverMutation/UserImpl/Cap/CapClosed.lean). Choose integer $h$ with $\|h-2nE\psi\|_\infty\le1$. Then $h(g_i)\ge2nE/R_*-nG_*>0$. Every real root has coordinates of one sign in the target basis, so $h$ picks exactly the same positive roots as $\psi$. Comparisons between heights may change. The proof above works for every positive integral weighting of that simple system. Here $H_0\le2nE+1$ has polynomial bit length. Standard real-algebraic isolation and approximation suffice for this one rounding, since the eigenvector entries are ratios of minors over $\mathbb Q(\rho)$ and adjoining $s^2$ gives degree at most $n(n+1)$. The common factor $1/s$ cancels on normalization.

**Completeness.** Start with the coordinate vectors signed by $h$. On the valid selected order the transported roots generate the whole reflection group. Every move preserves that fact and keeps the vectors real roots. The discriminant and nonzero-height arguments of §3 ensure that the local checks pass. The rank argument yields an obtuse basis. By the [obtuse generating-set theorem](../../../lean/QuiverMutation/Axioms/Dyer.lean) it is the target simple system up to order. The [Perron chamber theorem](../../combinatorial-M/PROOF.md#4-axis-chambers-are-slice-chambers) gives an acyclic Euler matrix in some order, connected and wild.

**Soundness.** At the end require the actual Euler Gram matrix to be upper unitriangular with nonpositive off-diagonal entries in some order and the corresponding quiver to be connected and wild. A topological sort and a PSD test suffice. If $P$ has the reordered final columns, then $V=P^TUP$ and $L=P^{-1}$ gives $U=L^TVL$. Reversing the moves shows that all input vectors are real roots in the final simple coordinates. For a shifted move the pivot belongs to the unchanged columns' reflection subsystem, and for a pair division the inverse follows the same rank-two string. Thus $L$ is a root frame. Together with the Perron sign test this is exactly the soundness criterion of `two_test_iff_U`. The algorithm accepts the input if every component succeeds.

The polynomial claim here concerns the modified full-root strategy, with the existing preprocessing and certificate results as inputs. The [triangle lower bound](../../../lean/QuiverMutation/LowerBound.lean) explains why the local move set includes acceleration even when the only goal is a polynomial bound.
