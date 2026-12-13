# A memoryless rule for polynomial root descent

The [Gram-only variant](GRAM-DESCENT.md) uses actual heights for selection, keeps only the current Euler matrix and height row, and shares one quadratic estimate across changes of the affine component. Its proposed update bound is $O(n^8 Z^2)$.

**Working theorem.** For an integral upper unitriangular companion $U$ and an integer height row $h$, set $A=U+U^T$, $H_0=\max_i|h(e_i)|\ge1$ and $Z=1+\log(2+nH_0)$. The rule below returns an obtuse basis or rejects in $O(n^{10}Z^3)$ updates of polynomial bit cost. For a generating real-root basis in an acyclic model, with $h$ positive on the target simple roots, it returns that simple system up to order. This is a paper proof for full root descent with shifted affine reflections. The linked Lean results supply inputs to the proof. The new rule and bound still need formal verification.

## The rule

Use $(x,y)=x^TAy$. Begin with the coordinate vectors signed to have positive height. Keep the original column labels for tie-breaking. At each step do the following.

1. Order the columns by **bit length of height**, breaking ties by label. Find the first column $y$ with positive pairing against an earlier column. If there is none, return the basis. Write $S=(s_j)$ for the earlier columns, $p_j=(y,s_j)$, $R=\max p_j$ and choose $i$ attaining $R$ by label. Put $x=s_i$ and $H=h(y)$.
2. Start with $\beta=x$. Among the earlier columns with $p_j\ge-6nR$, take the connected component $C$ of $i$, joining nonorthogonal columns. If its symmetric Gram matrix has a strictly positive null vector, take the primitive integral one $d$ and put $\delta=\sum_{j\in C}d_js_j$. Use $\beta=x+k\delta$ for the **largest integer** $k\ge1$ satisfying

   $$2(y,\beta)\ge R,\qquad 4h(\beta)\le3H.$$

   If none exists, use $x$. Both inequalities are linear in $k$, so this takes at most two divisions.
3. Check $D=H^2+h(\beta)^2-(y,\beta)Hh(\beta)>0$. Reflect $y$ in $\beta$, choosing its sign for positive height. The one exception is $\beta=x$ and $R=2$, where we do the usual Euclidean pair division below. Repeat from step 1.

Reject on a failed check, zero height or undefined division. **Pair division** orders the two columns as $u,v$ by actual increasing height, sets $t=v-u$, $j=\lfloor h(u)/h(t)\rfloor$, and replaces them in their respective slots by $u-jt,(j+1)t-u$. For $j=0$ this just reflects the taller column. All the step choices are functions of the present basis, $A$ and $h$.

**Example.** Let $e_1,e_2$ have pairing $-2$, let $e_3$ pair with them by $(0,-1)$, and give all three simple roots height 1. Set $\delta=e_1+e_2$ and $y_m=e_3+m(e_1+m\delta)$ for $m\ge1$. On $(e_1,e_2,y_m)$ the two pairings with $y_m$ are $(2m,-2m-1)$. Both earlier columns qualify, and the two inequalities give $k=m$. One reflection sends $y_m$ to $e_3$. Ordinary positive firings at $1,2$ send $y_m$ to $y_{m-1}$, costing $2m$ firings in total.

## One matrix calculation for the proof

The prefix $S$ is obtuse by the choice of $y$. Its Gram matrix $G$ has diagonal 2 and integral off-diagonal entries $\le0$. Join $i,j$ with weight $m_{ij}=-G_{ij}$ when positive. For a connected principal block $J$ and any positive $d$, expanding squares gives

$$z^TG_Jz=\sum_{i<j}m_{ij}d_i d_j(z_i/d_i-z_j/d_j)^2+\sum_i d_i(G_Jd)_i (z_i/d_i)^2.$$

Thus $G_Jd\ge0$ makes the block positive semidefinite (PSD). A strict inequality at even one vertex gives positive definiteness. If $G_Jd=0$, connectivity makes the kernel one-dimensional and all proper principal submatrices positive definite. We call this case affine. Step 2 just needs a kernel computation and sign check.

**Graph fact.** Every connected block either admits an integer $d$ with $1\le d_i\le6$ and $G_Jd\ge0$, or has an edge of weight at least 3 or a proper connected affine subgraph with these bounded marks. Both latter cases are indefinite. For the proper affine case extend its null vector by a small positive coordinate on a neighbor to get negative squared length.

Here is a direct check. A double edge or a shortest cycle of single edges carries the all-ones null vector. In a tree, four leaves around a center give a null star. Two branch vertices give the path between them with two extra leaves at each end. Use marks 2 along the path (or at the star center) and 1 on the leaves. Each such subgraph either fills the block or is proper. Paths have $d=\mathbf1$ with slack at the ends. In a remaining tripod, count arm lengths **including one extra step to an imaginary zero beyond each tip** and sort them as $a\le b\le c$. The triples $(3,3,3),(2,4,4),(2,3,6)$ carry null vectors. Use their common multiple 3, 4 or 6 at the center and decrease linearly to the three zeros. Check whether a triple fits by coordinatewise comparison. If none fits, the possibilities are $(2,2,c)$, where marks 2 everywhere except 1 on the two short tips work, and $(2,3,c)$ with $c<6$, where the restricted marks of $(2,3,6)$ work. This proves the fact and in particular bounds the primitive affine marks by 6.

## Why moves are safe

In an affine block every integral vector of squared length 2 is a real root. Its coordinates have one sign since two nonempty opposite parts would each have squared length at least 2 on their proper supports. A nonsimple nonnegative vector of squared length 2 has a positive pairing at some positive coordinate. Reflecting there keeps another positive coordinate, hence keeps all coordinates nonnegative, and lowers their sum. This proves the claim by reduction to a simple vector. In particular $x+k\delta$ is a real root generated by $S$. Its reflection is reversible using the unchanged columns. The division is reversible along the string $u-jt$ since consecutive terms satisfy $v_{j+1}=2v_j-v_{j-1}=-s_{v_j}(v_{j-1})$. Both operations preserve the integral basis and generated real roots in both directions.

On a valid positive root system the [pair discriminant](LOCAL-DESCENT.md#3-why-the-moves-work) is positive on every pair of independent positive roots, including the chosen shifted pair. A zero height would contradict positivity on the target simple system and the sign of real roots in that basis.

## Reducing the count to one column

Put $B=2^{\lfloor\log_2 H\rfloor}$, $a=(y,\beta)$ and $b=h(\beta)$. Thus $B\le H<2B$, $b<2B$ and $a\ge R/2$. The following estimates hold on all trials passing the local checks.

- If $b\ge H/2$, then $D>0$ forces $a< H/b+b/H\le5/2$. For $a=1$ the new height $|H-b|$ is below $B$. For $a=2$ a shifted pivot has $b\le3H/4$, so $|H-2b|\le H/2<B$. With an unshifted pivot the positive division outputs sum to $|H-b|<B$ and each is smaller than either input.
- If $b<H/2$, a sign flip leaves height $ab-H<b^2/H<H/4$. Otherwise the height drops by $ab$. The unshifted pair division here has $j=0$.

The bit lengths never increase. At most $O(nZ)$ updates decrease any bit length. Between these updates the order is fixed, and the first column with a positive earlier pairing can only move forward through the list. Thus there are $O(n^2 Z)$ stretches on which $y$ is the only changing column and $S$ is fixed.

In each stretch every update is a positive subtraction. Write $t\ge0$ for the coefficients of the subtracted vector in $S$, so $t=a e_i$ or $a(e_i+kd)$, extending $d$ by zero. Then

$$p'=p-Gt,\qquad t_i\ge a\ge R/2,\qquad \sum_{\text{stretch}}\|t\|_1\le H_0.$$

The sum bound follows from the positive integer heights on $S$. On $C$, $p'_j=p_j-aG_{ji}$, since $G_Cd=0$ for a shift. In particular every $j\in C$ exits this step with $p'_j\ge-12na$. Pairings outside $C$ can only increase.

## Counting changes of the components seen by the rule

For the proof only, divide a stretch into blocks. End a block as soon as the **union of the chosen components** $C$ in that block has a non-PSD Gram matrix. Each completed block has a PSD prefix and one last step. A possible trailing block is entirely PSD.

Use the following matrix bound. If $J$ is connected and non-PSD, $T\ge0$ and $G_JT\ge -b\mathbf{1}$ with $b\ge0$, then $\max T=O(n^2 b)$. By the graph fact there is a vertex with $T_i\le6nb$. On a heavy edge, add the two endpoint inequalities to get $T_i+T_j\le2b$. For a proper affine subgraph, multiply its inequalities by the positive null marks and add. The internal terms cancel, leaving $T_i\le b\sum d_j\le6nb$ at any outside neighbor. Now follow a simple path from that vertex. Along the path $T_{j+1}\le 2T_j-T_{j-1}+b$ because edge weights are at least 1, with $T_{-1}=0$. Summing the first differences gives the claimed bound.

For each completed block choose a connected non-PSD component $J$ of its union. Among steps with $C\subseteq J$ mark one having the largest $a$. Record the pivot label $i$ and the dyadic range $r\le a<2r$. Every vertex of $J$ appeared in such a step, so at the block end every pairing on $J$ is at least $-24nr$. This uses the exit estimate at the last appearance of each vertex.

Fix a label and range that recur. Take the interval from the end of the first such block until just before the marked step of the last such block. Let $T$ be the total coefficients subtracted during this interval and take $J$ from the first block. At the interval end all pairings are at most $R\le 2a<4r$. Therefore

$$G_JT_J\ge (GT)_J=(p_{\rm start}-p_{\rm end})_J\ge -(24n+4)r\mathbf{1}.$$

The matrix bound gives $T_i=O(n^3 r)$. Every intervening block marked with this label and range contributes at least $r$ to $T_i$. There are $O(n^3)$ such blocks per label and range, hence $O(n^4 Z)$ blocks per stretch. This argument allows the witness and the component to change on every block.

## Counting steps inside a PSD prefix

Take a connected component $J$ of size $r$ of the union in a PSD prefix. Use the positive vector $d$ of the graph fact, primitive in the affine case, and write $D_1=\|d\|_1\le6r$. At a step on $J$, let $T$ now denote the total coefficients on $J$ from this step through the end of the prefix, including the present $t$. We claim

$$\|T\|_1\le20rD_1^3\|t\|_1.$$

The total future work on $J$ thus falls by at least an inverse-polynomial fraction at every step on $J$. It starts at most $H_0$ and is integral.

**Energy estimate.** Use $p$ at the current step. Each subtraction preserves squared length. Since the other components are orthogonal, telescoping the squared-length changes on $J$ gives

$$E=T^TG_JT=2p_J^TT.$$

Write $W=\|T\|_1$ and $T=cd+z$. In positive definite type take $c=0$. In affine type take $c=\min_j T_j/d_j$, so $z\ge0$ has a zero coordinate. In either case $z^TG_Jz=E$. The sum of squares above controls the differences of $z_j/d_j$ along edges. It also controls one starting value, either a zero coordinate or a node with $(G_Jd)_j\ge1$. By Cauchy–Schwarz on a simple path from there, $\max_j z_j/d_j\le\sqrt{rE}$. Hence $\|z\|_1\le D_1\sqrt{rE}$.

- Whenever $c\le4$, we get $W\le4D_1+D_1\sqrt{2rR W}\le4D_1+W/2+rD_1^2R$, using $E\le2RW$. This proves the claim since $\|t\|_1\ge R/2$.
- Otherwise $J$ is affine. Put $\delta=\sum d_js_j$, $g=h(\delta)$ and $L=-p_J^Td$. Since the future height cost on $J$ is at least $cg$ and at most $H$, we have $g<H/4$. If $R\ge2L$, then $d_j p_j\ge-L-(D_1-d_j)R$ gives $p_j\ge-6nR$ throughout $J$. Thus $J\subseteq C$ and $C=J$ by the definition of this PSD prefix. There is room for $k=1$ under both step constraints. If the height constraint limits $k$, then $b+g>3H/4$, so $b>H/2$ and the bit length drops. In a continuing stretch it follows that $L>0$ and $k=\lfloor R/(2L)\rfloor\ge R/(4L)$. In the other case $R<2L$ we already have $L>0$.
- Now $E/2=p_J^Tz-cL\le R\|z\|_1-cL$. Therefore $\|z\|_1\le2rD_1^2R$, $c\le R\|z\|_1/L$, and $W\le2rD_1^2R(1+D_1R/L)$. If $R<2L$ use $\|t\|_1\ge R/2$. Otherwise use $\|t\|_1\ge (R/2)(1+D_1 R/(4L))$. Each gives the claim.

The component estimate gives $O(r^4 Z)$ steps. Summing over components gives $O(n^4Z)$ per PSD prefix. Multiplying by $O(n^4 Z)$ blocks per stretch and $O(n^2 Z)$ stretches gives $O(n^{10} Z^3)$ updates. These estimates apply to arbitrary finite prefixes of a run, so they also prove termination. Each multiplier is at most $2H_0$ by the discriminant and each division quotient is at most $H_0$. Thus basis entries gain $O(Z)$ bits per step. Finding the component and computing a primitive null vector take polynomial bit time by exact linear algebra.

## From root descent to the decider

Use the [single rounded beacon and the existing preprocessing and final tests](LOCAL-DESCENT.md#6-using-the-rule-for-mutation-acyclicity). The pass and active-set logic of the earlier proof is replaced by the three current-state choices above. On a valid selected order the output is an obtuse generating basis of positive real roots and hence the target simple system. Its Euler Gram matrix is acyclic in a suitable order by the Perron chamber theorem. For soundness, the bidirectional preservation of the root system supplies the frame for the two-test certificate. This gives a variant of the full-root decider. Its shifted pivots can involve several earlier columns and the order can change freely. The complexity of first-found adjacent braid descent with only pair division remains open.
