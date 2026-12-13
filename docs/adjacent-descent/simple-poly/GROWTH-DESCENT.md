# Growing one vector during root descent

Keep one nonnegative integer vector $b$ on columns other than the current target. Starting from zero, its support records the pivots used since the last reset. Whenever a new pivot enters, give it coefficient 1 and keep adding unit vectors at the most negative pairing among occupied labels in its component. The component's squared norm settles at 2 or 0, or becomes negative. A zero supplies the direction for division at every pivot in that component. A negative value triggers a reset. An optional initialization inserts all shorter columns to make immediate jumps available.

**Working theorem.** For integral upper unitriangular $U$, integer initial height row $h_0$, $H_0=\max_j|h_{0,j}|\ge1$ and $Z=1+\lfloor\log_2 H_0\rfloor$, the full-root loop below returns an obtuse frame or rejects in $O(n^5 Z^2)$ updates and $O(n^6 Z^2)$ integer arithmetic operations of polynomial bit cost. On a generating frame of real roots with heights positive on a target simple system it returns that system up to permutation. This paper proof uses the bounded marks of affine diagrams, the finite firing bound and the small indefinite witness lemma. The complexity covers the root loop. [Input and frame conventions](SDESC-PROOF.md) · [Earlier lazy rule](LAZY-DESCENT.md)

## Rule

Keep the current Euler matrix $E$ and height row $h$. A column operation $M$ acts by $E\gets M^TEM$, $h\gets hM$. Set $(u,v)=u^T(E+E^T)v$ and $Q(v)=(v,v)$. Use unit columns in current coordinates. Start with $E=U$, $h=h_0$, reject zero heights, and normalize negative columns by their signs.

Among distinct columns with positive pairing choose the pair $x=e_i,y$ minimizing the taller height $H=h(y)$, then maximizing $R=(y,x)$, with fixed label ties. Return if none exists. Reject equal heights. Start with $b=0$. Clear it when the target label $y$ changes or when a pair division changes both columns. The vector survives arbitrary drops in $H$ while only $y$ changes.

Use edges between nonorthogonal columns. In the following rule $b_C$ denotes the vector equal to $b$ on $C$ and zero elsewhere.

```text
if b[i] = 0:
    b[i] = 1
    C = component of i on the occupied labels
    while Q(b_C) >= 0 and the minimum of (b_C,e_j) on C is negative:
        add 1 to b[j] at any minimizer
    if Q(b_C) < 0:
        clear b

beta = x
if b[i] > 0 and the component C of i has Q(b_C) = 0:
    d = b_C
    beta = x + k d for the largest k >= 0 satisfying both half tests
```

The half tests are $2h(\beta)\le H$ and $2(y,\beta)\ge R$. Use $k=0$ if no positive $k$ fits. With $L=-(y,d)$ the height limit is $\lfloor(H-2h(x))/(2h(d))\rfloor$ and the pairing limit for $L>0$ is $\lfloor R/(2L)\rfloor$. Write $a=(y,\beta)$.

- Reflect $y\gets y-a\beta$ and normalize its sign. Reject zero height or a sign flip leaving height above $H/2$.
- For $\beta=x$ and $R=2$ use pair division instead. With $t=y-x$ and $j=\lfloor h(x)/h(t)\rfloor$, replace $(x,y)$ by $(x-jt,(j+1)t-x)$, rejecting zero heights. At $j=0$ this is the ordinary reflection.

A negative norm clears the vector and the current step uses $x$ as an ordinary pivot. The next step starts fresh. An implementation can store component membership and norm as derived data. The mathematical state in addition to $E,h$ consists of $b$ and the target label.

**Double edge.** Take three simple roots of height 1 with $(e_1,e_2)=-2$, $(v,e_1)=0$ and $(v,e_2)=-1$. Put $d=e_1+e_2$ and $y_m=v+m(e_1+md)$, $m\ge2$. Start at $(e_1,e_2,y_m)$. The first pivot $e_1$ has pairing $2m$ and gives $y'=v-me_1+m^2d$. The second pivot $e_2$ has pairing $2m-1$. Inserting it makes $b=d$ with $Q(d)=0$ and $L=1$. The half tests give $k=m-1$ and $a=m$, so

$$y'-m(e_2+(m-1)d)=v.$$

Ordinary firings at $e_1,e_2$ take $y_m$ to $y_{m-1}$. Growing $b$ reduces the $2m$ firings to two.

## Why the additions work

When a target first enters, the columns shorter than it are pairwise obtuse by the minimum-height choice. Until the target changes or a division changes both columns, all pivots come from this fixed set, since only the target changes and its height decreases. Thus even an occupied label which has become taller than the target stays in the same obtuse set. On its symmetric Gram matrix $G$ write $w_{ij}=-G_{ij}$ for $i\ne j$. On a connected set $C$ and for $b>0$ on it,

$$v^TG_Cv=\sum_{i<j} w_{ij}b_i b_j(v_i/b_i-v_j/b_j)^2+\sum_i b_i(G_C b)_i(v_i/b_i)^2.$$

Consequently $G_C b\ge0$ certifies positive semidefiniteness. A strict entry certifies positive definiteness. When $G_C b=0$, the kernel is one-dimensional and all proper principal submatrices are positive definite. Call this last case affine. The squared norm on a stabilized component is at most 2. Indeed inserting a unit vector merges some number $s$ of components of norms at most 2, subtracting at least $2s$ in cross terms. Each subsequent addition changes the norm by $2+2(b_C,e_j)\le0$. Integrality makes the norm even. A stabilized positive norm is thus 2. A stabilized zero gives $G_C b_C=0$.

The vector maintained on the occupied set is the **least positive integral vector satisfying $Gb\ge0$ there**, in coordinatewise order. To prove this, compare with any such vector $D$ on the enlarged set. Its old restriction satisfies the old inequalities, since deleting vertices removes nonpositive terms. Thus $b\le D$ immediately after insertion by induction. If $b_j=D_j$, then $(Gb)_j\ge(GD)_j\ge0$, so an addition can never exceed $D$. This proves leastness upon stabilization, independence of ties and recovery of the primitive marks on each affine component. Every positive semidefinite component admits such a $D$ with entries at most 6. [Bounded marks and graph proof](STATELESS-DESCENT.md#one-matrix-calculation-for-the-proof)

**Termination on indefinite enlargements.** A negative norm certifies indefiniteness. Conversely an indefinite enlargement must eventually produce a negative norm since stabilization would certify positive semidefiniteness. Here are the details that rule out an infinite loop. All old components are positive semidefinite. For an indefinite enlarged $C$, the pattern lemma supplies $K\subseteq C$ with $|K|\le10$ and weights $1\le v_j\le231$ with $G_Kv\le-\mathbf1$. The new label $i$ belongs to $K$, because the old set is positive semidefinite. [Pattern lemma](../../../lean/QuiverMutation/UGPattern.lean#L1441) · [Witness inequalities](../../../lean/QuiverMutation/UGCharge.lean#L43)

Whenever $\min G_C b_C=-1$,

$$-2310\le v^T(G_C b_C)_K\le-\sum_{j\in K}b_j.$$

Thus $b_i\le2310$ and $\sum_{j\ne i}w_{ij}b_j\le2b_i+1$. On the old labels $B=C\setminus\{i\}$ this gives

$$b_B^T G_B b_B=Q(b_C)-2b_i^2+2b_i\sum_{j\in B}w_{ij}b_j=O(1).$$

Each old component touches $i$ at a vertex of bounded coefficient. Apply the sum of squares with its old stabilized vector $f$, between 1 and 6, to $b_B$. For an edge $jl$ the integer $q=f_l b_j-f_j b_l$ gives

$$|b_j/f_j-b_l/f_l|=|q|/(f_j f_l)\le q^2/(f_j f_l).$$

The right side is at most that edge's contribution to the sum of squares. Along a simple path, the total variation of the ratios is therefore $O(1)$. Every coefficient is bounded by an absolute constant at such a time. The coordinate sum increases by one at each addition, so there are $O(n)$ such additions. At a minimum of at most $-2$ the norm decreases by at least 2, which can occur at most twice. This proves termination with a linear addition bound even for a failed enlargement.

There is also a shorter implementation option. Clear $b$ immediately when an addition would create a 7. The leastness proof and the bound 6 show this gives exactly the same outer updates. In this version there are at most $6n$ unit insertions and additions between clears, and the preceding termination estimate is optional.

With the sign convention $-G$, the unit addition on positive definite blocks is Laufer's computation sequence for the fundamental cycle. The same coordinatewise comparison works here when a new vertex joins and when the matrix is singular. [Nagy and Némethi, On the topology of elliptic singularities](https://arxiv.org/abs/1901.06224)

## Starting with all shorter columns

To catch a jump on the first update, initialize $b$ once at the start of each new target or after a division changing both columns. Insert every column shorter than $y$ in label order using the same growth operation. Stop at the first negative norm and clear $b$. Then process the chosen pivot normally. After any subsequent negative norm during this target, continue from the empty vector using actual pivots. In particular only the first phase can contain labels introduced by initialization. This costs at most $n$ additional insertions at the start of a stretch or before a large step.

On the double edge this gives $d$ immediately. Now $R=2m$, $L=1$, $k=m$ and $a=m$, so $y_m-m(e_1+md)=v$ in one update. More generally one initialization gives the direction for all pivots of each affine component of a positive semidefinite shorter set.

## Validity and stretches

A shift uses an affine component. The vector $e_i+kd$ has norm 2 and is a real root generated by the fixed columns. For completeness, a norm-2 integral vector in a connected affine component has one sign, since nonempty opposite parts would each have squared norm at least 2 on their proper supports and the cross term is nonnegative. A nonsimple positive vector has a positive pairing at some occupied coordinate. Reflect there. Another positive coordinate survives, so the sign rule keeps the whole vector nonnegative and its sum decreases. This reduces it to a unit vector.

All changes are unimodular and preserve the generated roots in both directions. For a valid frame the pair discriminant $H^2+h(\beta)^2-aHh(\beta)>0$ proves the flip guard, and every real root has nonzero height. Equal positive heights at a positive pair force either a zero after reflection or a nonpositive discriminant. An obtuse positive generating frame is the target simple system. These arguments use the ordinary root-system hypotheses in the companion proof. [Frame correctness and pair division](SDESC-PROOF.md#2-root-systems-correctness-on-valid-inputs)

For the proof only, call a successful step large if any height changes bit length or if the target loses at least a quarter of its height. The other steps are small. A stretch is a consecutive sequence of small steps with the same target between large steps or changes of target. A stretch can inherit $b$ from an earlier large step.

Each successful step lowers the target height and increases no height. A nontrivial pair division ends with the two heights summing to $H-h(x)\le H/2$. The height product and the sum of bit lengths bound the large steps by $O(nZ)$. Between them the target bit length cannot decrease. Only pairs containing the changed column can become new positive pairs. While a positive lower-bin pairing remains, the target's strict height drop keeps it first. Once those pairings are cleared, the frozen lower bins cannot reactivate it. Every small step uses only lower bins, since the subtracted height is below $H/4$. Thus at most $n$ stretches occur between large steps and $O(n^2 Z)$ overall. [Fixed-column argument](GRAM-DESCENT.md#correctness-and-reduction-to-a-fixed-column)

Fix a stretch. The columns in lower height bins form a fixed obtuse set $S$ with Gram matrix $G$. Write $p_j=(y,e_j)$ there. A small step has $R=p_i=\max_S p>0$ and subtracts $t=a\beta\ge0$. At an ordinary step $a=R$. At a shift $h(\beta)<H/4$ and $h(\beta+d)\le2h(\beta)$, so the pairing limit determines $k$. Then $L>0$, $k=\lfloor R/(2L)\rfloor$ and $R/2\le a\le3R/4$. Every step has

$$p'=p-Gt=p-aGe_i+u,\qquad u\ge0,\qquad u_i=0.$$

Indeed $Gd$ vanishes on its support and is nonpositive elsewhere. A pivot leaves its pairing at $R-2a\ge-R$, and other pairings can only rise.

## How often the vector clears

Divide a stretch at each negative-norm reset, including the ordinary firing which caused the reset in the phase just ending. The first phase can inherit occupied labels and the last can be incomplete. Count these two separately. Every intermediate phase starts empty. There are $O(nZ)$ phases.

For each intermediate phase choose a pattern $K,v$ on the indefinite set which caused the reset. Mark the largest firing amplitude $R$ at a pivot in $K$ during the phase and record the pivot $i$ and dyadic scale $r\le R<2r$. Every label in $K$ fired, including the newly inserted label. Thus $p_j\ge-2r$ on $K$ at phase end by the last firing at each label. Fix a recurring pair $(i,r)$ and keep the witness from its first phase. Throughout the stretch,

$$v^Tp'_K-v^Tp_K=-v^T(Gt)_K\ge\sum_{j\in K}t_j.$$

At the first phase end this score is at least $-4620r$. Just before the last marked firing it is at most $4620r$ by maximality of the pivot pairing. Every intervening mark contributes at least $r/2$ at the same label $i\in K$, even if its witness has changed. This gives at most $18482$ phases per pair and $O(nZ)$ in total. All these witnesses and marks are for the proof.

## Counting the steps of a stretch

Omit each phase's final resetting step if present. The remaining pivots together with any inherited occupied labels form a positive semidefinite set. Its connected components play independently. On a positive definite component of size $m$, only ordinary firings occur and there are at most $4m^2$. On an affine component $J$ of size $m$, every proper subset is positive definite, so at most $4m^2$ firings precede its completion. The rule uses the same primitive marks $d$ from completion onward, possibly from the start if $J$ is inherited. Write $D=\sum d_j\le6m$, $g=h(d)$ and $L=-\sum_{j\in J}d_j(y,e_j)$. During this part of the phase $L$ is constant. [Finite firing bound](../../../lean/QuiverMutation/LinN/RootCount.lean#L338)

Two tails of the affine play cost $O(m^2)$ each.

- Once $g\ge H/4$, all subsequent small steps there are ordinary. Every $4m^2+1$ local firings must use all vertices and spend at least $\sum_{j\in J}h_j\ge g/6$ height. The available height is at most $4g$.
- While $g<H/4$ every vertex of $J$ belongs to $S$, including inherited labels. If $L>DR$ at such a step, then all evaluations $p_J^Tv$ for $v\in\mathcal B=\{v\in\mathbb Z^J:0\le v\le d,\ v^TG_Jv=2\}$ are below $L$. At a full firing in $i$ the evaluations are permuted except for $e_i,d-e_i$, which go from $R,-L-R$ to $-R,R-L$. This permutation follows by reflecting both $v$ and $d-v$ and using the sign rule. Hence all evaluations stay below $L$, every pivot has $R<L$ so only full firings occur, and the count of positive evaluations falls by one each time. There are at most $8m^2$ elements in $\mathcal B$. Delete a vertex with mark 1 and use the finite root count for vectors zero there, then take complements $d-v$. [Finite count](../../../lean/QuiverMutation/LinN/RootCount.lean#L327)

Summing the finite plays, prefixes and tails gives $O(n^2)$ per phase, hence $O(n^3 Z)$ per stretch. For the remaining affine steps we have $g<H/4$ and $0<L\le DR$. Indeed $k=1$ fits the height limit, so each such step either shifts or has $L>R/2$.

### Count the remaining affine steps across phases

Fix $r\le R<2r$. For each affine support $J$ occurring at such a remaining step, use the time just before its first such step. At this time $p_j\le2r$ and the $d$-weighted negative part of $p_J$ is at most $2rD+L\le4rD$. Up to just before any later step of this scale, the total input to $J$ from outside, weighted by $d$, is at most $4rD$. Indeed $d^Tp_J$ increases from at least $-2rD$ to at most $2rD$. This counts all exterior contributions, including those from shifted steps.

Group distinct supports in order of first occurrence at this scale. Keep those disjoint from every earlier distinct support. They are pairwise disjoint.

**A kept support.** Stop just before its last counted step. Then $L>0$ throughout the interval by monotonicity. Consider

$$W(p)=\sum_{v\in\mathcal B}[p_J^Tv]_+,\qquad [s]_+=\max(s,0).$$

Initially $W\le 2rD|\mathcal B|$. A nonnegative input $u$ raises it by at most $|\mathcal B|d^Tu$. For a pivot in $J$, first use the update $p_J\gets p_J-aG_Je_i$ and then add the nonnegative input. For the terms outside $e_i,d-e_i$, convexity between the identity and full reflection and the permutation above show their sum cannot increase. The exceptional pair decreases by

$$R-[2a-R-L]_+.$$

This is nonnegative throughout the interval. At each counted step on $J$ it is at least $R/2$, by $a\le3R/4$ for shifts or $L>R/2$ for ordinary firings. The total available potential, including inputs, is $O(m^3r)$. Hence $O(m^3)$ counted steps, allowing one extra for the endpoint. The kept supports together cost $O(n^3)$.

**A support meeting an earlier one.** For each pivot $i$ count all steps of this group at $i$ together. Let $J$ produce the first such step and choose an earlier distinct affine $K$ meeting $J$. Let the endpoint be just before the last such step at $i$, on any support. Some vertex $j$ of $J\setminus K$ touches $K$ since neither affine block contains the other. The weighted input estimate on $K$ bounds the total actual subtractions at $j$ by $O(nr)$ from its earlier starting time to the endpoint.

Let $T=\sum t_J$ sum the actual subtractions from the first counted occurrence of $J$ to this endpoint. Then $G_JT\ge-b'$ where $b'_l=2r+[-p_{0,l}]_+$, so $\|b'\|_1=O(nr)$. Along a simple path from $j$ the successive differences of $T$ increase by at most $b'_l$ at vertex $l$ because the edge weights are positive integers. Thus $T_i=O(n^2r)$. Each counted firing except the endpoint contributes at least $r/2$ there. This gives $O(n^2)$ per pivot, hence $O(n^3)$ for the group.

There are $O(Z)$ scales. This proves $O(n^3 Z)$ updates per stretch, hence **$O(n^5 Z^2)$ updates overall**. The count applies to every successful finite prefix and therefore implies termination. [Shared potential in the earlier count](LAZY-DESCENT.md#a-shared-potential-for-all-pivots-of-one-isolated-affine-support)

## Arithmetic cost

Each phase has at most $n$ insertions. Each insertion can spend $O(n^2)$ finding its component, initializing products and preparing the Euler update for an affine direction. Growth on successful insertions uses at most $6n$ unit increments per phase with $O(n)$ work each by updating one Gram column at a time. The single failing insertion uses $O(n)$ increments. Thus the total preparation is $O(n^3)$ per phase, plus $O(n^3)$ per optional initialization. Cache $Ed$ and $d^TE$ outside coordinate $y$ on a completed affine component. These products stay valid since $d_y=0$ and only row and column $y$ change. A subsequent shift uses their linear combinations with the pivot column and row in $O(n)$ work. An ordinary step also costs $O(n)$.

After a small update scan the pairs containing $y$. Any positive pair with taller height strictly below the previous $H$ beats all unchanged pairs. If none exists, a full scan ends this stretch or leads to a large step or rejection. Full scans cost $O(n^2)$ each. This gives $O(n^4 Z)$ arithmetic operations per stretch, with $O(n^3)$ preparation allowed at each of $O(nZ)$ large steps, hence **$O(n^6 Z^2)$ overall**. An accepted reflection spends at most $3H/2$ before sign normalization, and the division quotient is at most $H_0$. Hence the maximum integer length of $E$ grows by $O(Z)$ bits per update. The final failing trial also has polynomial bit cost. [Euler update formulas](GRAM-DESCENT.md#the-loop)

## Exact comparisons

The table counts full-root updates across each input family. All runs recovered the simple systems. The middle column inserts pivots as they fire. The final column starts with all shorter columns, clearing on the first indefinite enlargement. [Earlier families, seeds and comparison counts](LAZY-DESCENT.md#exact-checks-and-tradeoffs)

| Inputs | Lazy with early search | Grow from zero | Initialize with shorter columns |
|---|---:|---:|---:|
| 760 triangular frames, ranks 3–8 | 13,314 | 13,155 | 13,145 |
| 28 single-jump cycles | 28 | 140 | 28 |
| 84 mixed cycles | 17,381 | 42,619 | 17,381 |

On the 84 mixed cycles the initialized version grew 84 directions and used them for 17,148 shifts. On the 760 triangular frames initialization took 25,142 total label insertions including later pivots, against 12,690 when starting empty. The smaller update bound is a worst-case result. Measured update counts omit preparation and timing.

Independent exact checks compared three tie choices on 10,800 label insertions against rational matrix tests. All agreed on the final vector or reset, with 8,898 definite, 456 affine and 1,446 indefinite insertions. Starting empty, the rule also recovered 360 signed Hurwitz frames and 360 affine-string frames from the companion generators with seed 3714. In 360 arbitrary triangular trials 35 returned an obtuse frame and 325 triggered the local rejection guards. [Frame generators](sdesc_check.py#L558)
