# Counter machines with exact quiver mutation distance

**Theorem (P6).** For the counter machines of the question there is a uniform primitive recursive encoding by all-even, all-mutable skew-symmetric matrices of order at most $5m+930s+239$. With $B_*=B(C_*)$, it satisfies

$$
 d(B(C),B_*)=
 \begin{cases}
 368\,T(C)&\text{if the run reaches }C_*,\\
 \infty&\text{otherwise}.
 \end{cases}
$$

A word of length $L$ ending at a relabelling of $B_*$ decodes to a configuration walk of at most $L/368$ edges containing the entire forward run. In the finite case

$$
 S(C)\le \sigma(B(C),B_*)\le S(C)+c'_0.
$$

The compiled shortest word attains the upper memory bound and ends with the identity permutation. Section 8 gives all constants. Section 7 and its data files give the full numerical instance. We use the question's normalization that halting means reaching $(s,0,\ldots,0)$. The graph argument below characterizes reachability of this particular sink even if the graph includes other sinks. [Problem statement](P6-COUNTER-MACHINE-DISTANCE.md)

Each branch of an instruction will have two gates $A,B$. Four gate firings in either order $ABAB$ or $BABA$ exchange the branch domain with its image and fix the other configurations. Two control rows force every successful path, after length-nonincreasing edits, to use these four-gate words. Two copies with opposite signs cancel all corrections between the outside vertices. The lower bound counts the work in **both** copies.

The proof uses radical transport and backward pairing from Tang, and develops the sign gates, weighted controls and mirror construction suggested in the supplied log. We include the normalization and extraction arguments to specify exactly which edits they use. [Tang, §§4–5](../papers/tang-2611.00158v2/Quiver_Mutation.tex) · [Collatz quiver log](<../../prover-logs/collatz quiver.txt>)

## 1. States, tests and the four-gate word

### 1.1. Removing transitions from a state to itself

Split each non-halting state $q$ having **any** branch to itself into $q^0,q^1$. Write $q^0$ for the unique copy of each unsplit state, including HALT. At each copy use the original instruction. For a branch from $q^e$ to the original state $q$, set the new destination to $q^{1-e}$. For a branch to a different state $p$, set it to $p^0$. Start the encoding of any $C$ in copy zero.

Every branch now has distinct source and destination states. Each non-halting copy still makes exactly one choice on every counter vector. Forgetting the superscripts projects each step to one original step with the identical counter update. Conversely the forward run from either copy lifts uniquely, with the same number of steps, the same counters and the unique lift of $C_*$ at termination. These statements follow one step at a time from the rule for the new destinations.

Let $p$ be the number of states after splitting, including HALT. Use a vector $z$ of length $k=m+p$ consisting of the counters followed by one-hot state coordinates. Write $z(C)$ for the encoding using copy zero. Order the copies by original state and then superscript. Enumerate the branches in this order, with the decrement branch before the zero branch. Let $J$ be the resulting number of branches, using one dummy branch if the list is empty. Thus $p\le 2s+1$ and $1\le J\le 4s+1$. The dummy has zero displacement, tests and coefficients throughout.

### 1.2. Tests for a branch

For branch $r$, let $a,b$ denote the source and destination **coordinate functions** on $z$, and $n$ the counter function of its instruction. Write $e_a,e_b,e_n$ for their unit vectors. Define $d_r=e_b-e_a+\delta e_n$ and three linear tests $\ell_{rg}$ with coefficients $\lambda_{rg}$ by the table. Within the triples we use $g=1,2,3$.

| Branch | $\delta$ | $(\ell_{r1},\ell_{r2},\ell_{r3})$ | $(\lambda_{r1},\lambda_{r2},\lambda_{r3})$ |
|---|---:|---|---|
| increment | $1$ | $(a-b,n+b,n)$ | $(1,1,-1)$ |
| decrement | $-1$ | $(a-b,n+a,n)$ | $(1,-1,1)$ |
| zero | $0$ | $(n+a,n+b,0)$ | $(1,-1,0)$ |

Set $\operatorname{sgn}(0)=0$ and

$$
 t_r(z)=\sum_{g=1}^3\lambda_{rg}\operatorname{sgn}(\ell_{rg}(z)).
$$

**Lemma 1.** On valid lifted configurations $t_r$ is $1$ on the branch domain, $-1$ on its image and $0$ elsewhere. Thus $F_r(z)=z+t_r(z)d_r$ is an involution of valid configurations and $t_r(F_r(z))=-t_r(z)$.

**Proof.** On one-hot vectors $\operatorname{sgn}(a-b)=a-b$. For $x=a,b$ and $n\ge0$ the difference $\operatorname{sgn}(n+x)-\operatorname{sgn}(n)$ is $x$ at zero and $0$ at positive $n$. Thus the three expressions in table order are

$$
 a-b\,\mathbf 1_{n>0},\qquad a\,\mathbf 1_{n>0}-b,\qquad (a-b)\mathbf 1_{n=0}.
$$

In each case the positive and negative sets are disjoint and translation by $d_r$ maps the former bijectively to the latter. The dummy fixes every configuration. $\square$

### 1.3. Gate dynamics

Use gates $A_r,B_r$ consecutively for each $r$. Write $\chi_i\in\{1,-1\}$ for the sign of gate $i$ and $\varepsilon=\prod_i\chi_i$. A firing uses the old signs and then negates just $\chi_i$, toggling $\varepsilon$. One common integer scratch variable $u$ suffices. The gate updates are

$$
 A_r:\quad u\gets u+\varepsilon t_r(z),\qquad
 B_r:\quad z\gets z-\varepsilon\operatorname{sgn}(u)d_r.
 \tag{1}
$$

Each gate preserves the other variable. Call the all-positive sign pattern the hub.

**Lemma 2.** Starting at the hub with $u=0$ and valid $z$, each of $A_rB_rA_rB_r$ and $B_rA_rB_rA_r$ returns to the hub with $(F_r(z),0)$.

**Proof.** Put $t=t_r(z)$ and $z'=F_r(z)$. In the first order the successive pairs $(z,u)$ are $(z,t),(z',t),(z',0),(z',0)$. In the second they are $(z,0),(z,-t),(z',-t),(z',0)$. This uses $\operatorname{sgn}(t)=t$ and Lemma 1. Each gate fires twice. $\square$

## 2. The matrix construction

We specify the entries using sites, with two vertices per site in each copy. Vectors on sites are written as columns for block calculations. Write $\mathbf 1_d,0_d$ for constant vectors of length $d$.

### 2.1. Sites and constants

Give each gate a block of 23 sites. Append one readout block of $k$ sites indexed by the coordinates of $z$. The number of sites and the order of the full quiver are

$$
 n_s=46J+k,\qquad N=5n_s+4.
$$

Within a gate use three successive groups of four **signal sites**, followed by two auxiliary sites, four groups of two phase sites and a last site. The local numbering is $1,\ldots,23$. Define

$$
\begin{aligned}
 H&=1024, & f&=(1,1,-1,-1)^T, & w&=(1,1,-1,1)^T,\\
 F&=(f,f,f), & \eta&=(1,-1)^T,\\
 v&=(F,1,-1,0_9), & c&=(\mathbf 1_{22},-1),\\
 h&=(\mathbf 1_{14},2,1,1,2,2,1,1,2,26).
\end{aligned}
$$

Parenthesized concatenations denote columns. For a gate $i$ define

$$
 \tau_i=\prod_{j\text{ of the same type as }i}\chi_j,
 \qquad \rho_i=\chi_{A_r}\chi_{B_r}\quad (i=A_r\text{ or }B_r),
 \qquad l_i=(0_{14},\chi_i\eta,\tau_i\eta,2\rho_i\eta,2\varepsilon\eta,0).
$$

The two types are $A$ and $B$. Two gates are partners when they are the two gates of one branch.

### 2.2. Magnitudes between sites

Define a skew matrix $E$ on the sites, zero within each block. For distinct gates $i,j$ set

$$
 |E_{ij}|=L_{ij}=Hhh^T+R_{ij},
 \tag{2}
$$

where subscripts $ij$ denote an entire block and absolute value is entrywise. Construct the symmetric $22\times22$ matrix $D$ as follows, with unspecified entries zero.

* Set $D_{a,13}=D_{13,a}=-2F_a$ for $1\le a\le12$, $D_{13,13}=22$ and $D_{14,14}=-2$.
* In the four phase groups, set the corresponding $2\times2$ diagonal submatrix to $-2I_2$ respectively under the conditions **never**, **same type**, **partners**, **always**.

Complete this to

$$
 R_{ij}=\begin{pmatrix} D&D\mathbf 1_{22}\\
 \mathbf 1_{22}^TD&\mathbf 1_{22}^TD\mathbf 1_{22}\end{pmatrix}.
 \tag{3}
$$

The row sums of $D$ are $-2F_a$ on the signals, $22,-2$ on the auxiliary sites and $0$ or $-2$ on phase sites. The total sum is $20$ minus four times the number of selected phase groups. Hence $|R_{ij,ab}|\le22$ for all entries. In particular (2) is positive and even. For gate $i$ to a readout site set the column of magnitudes to $Hh$.

### 2.3. Signs between sites

We give the signs in one orientation of each block pair. Set the reverse block to the negative transpose. For gates of the same type take the earlier gate first. For different types take $A_r$ first and $B_t$ second, in either order of the branch numbers.

In a gate-to-gate block use positive signs on entries with neither site a signal. With exactly one signal site, use signs $(1,-1,1,-1)$ according to that site's position within its group of four. Use positive signs between signals of gates of the same type.

For different types define a $4\times4$ sign matrix $U(\alpha,\beta)$ for $\alpha,\beta\in\{-1,0,1\}$. Write $e=\mathbf 1_4$. Use

$$
 U(0,0)=ee^T,\qquad U(\alpha,0)=\alpha w e^T\ (\alpha\ne0),\qquad
 U(0,\beta)=\beta e w^T\ (\beta\ne0).
$$

For both nonzero start with

$$
 U(1,1)=\begin{pmatrix}
 1&1&-1&1\\1&1&1&-1\\-1&1&-1&-1\\1&-1&-1&-1
 \end{pmatrix}.
$$

Swap the two halves of the rows if $\alpha=-1$ and of the columns if $\beta=-1$. By $e^Tf=0$, $w^Tf=2$, and multiplication of the displayed symmetric matrix by $f$, these choices satisfy

$$
 U^Tf=2\alpha e,\qquad Uf=2\beta e.
 \tag{4}
$$

Indeed the half-swap fixes $e$ and negates $f$.

From signal group $g$ of $A_r$ to the signals of $B_t$, put

$$
 b=\ell_{rg}(d_t),\qquad b_1=\operatorname{sgn}(b),\qquad b_2=b-b_1.
$$

Each test sums at most two signed coordinates and $d_t$ has entries of magnitude at most one, so $|b|\le2$. Use $U(\lambda_{rg},b_j)$ as signs to group $j=1,2$ of $B_t$. Use positive signs to its third group. All these signal-to-signal magnitudes are $H$.

Orient each gate-to-readout block toward the readout. Use positive signs except from the first four sites of $B_t$ to coordinate $a$ with $(d_t)_a\ne0$, where the column of four signs is $-(d_t)_a w$.

### 2.4. Principal and outside rows

For sites $a,b$ and $\gamma,\nu\in\{0,1\}$ set

$$
 P_{a\gamma,b\nu}=(-1)^{\gamma+\nu} E_{ab}.
$$

Order vertices by copy $+,-$, then within a copy by site and then by $0,1$. These $4n_s$ vertices will be called active. Follow them by $n_s+3$ outside vertices, ordered as data, control, phase and one marker for each site in site order. The last vertex is the guard. All vertices are mutable.

Define an unscaled outside-by-one-copy matrix $Q(z,u,\chi)$ by giving each outside row's pair of entries at each site as $(x+y,x-y)$. In a gate block $i$ use

| Row | $x$ | $y$ |
|---|---|---|
| data | $\varepsilon v$ | specified below |
| control | $\chi_i c$ | $0_{23}$ |
| phase | $l_i$ | $0_{23}$ |

The data differences $y$ on the three signal groups are constant on each group. Their three values are

$$
 2H(\ell_{r1}(z),\ell_{r2}(z),\ell_{r3}(z))\quad\text{in }A_r,
 \qquad 2H(u,u,0)\quad\text{in }B_r.
$$

The other data differences in each gate vanish. On the readout block the data row has $(x,y)=(0_k,2Hz)$, the control row $(\mathbf 1_k,0_k)$ and the phase row $(0_k,0_k)$. Marker $a$ has $x=0$ everywhere and $y$ equal to the unit vector at site $a$ across all blocks.

With outside row numbers $j=1,\ldots,n_s+3$ put $g_j=2(1+26j)$, $G=\operatorname{diag}(g_j)$, $g=(g_j)_j$ and $X=GQ(z(C),0,\mathbf 1_{2J})$. In the stated order use

$$
 \boxed{B(C)=\begin{pmatrix}
 P&0&-X^T&0\\
 0&-P&X^T&0\\
 X&-X&0&-2g\\
 0&0&2g^T&0
 \end{pmatrix}.}
 \tag{5}
$$

All entries are even. The formulas use finite lists from the program, coordinate operations and bounded loops. With signed integers encoded by pairs of naturals, these give a primitive recursive map, uniformly in the finite instruction table. The readout differences recover $z(C)$, so the map is injective.

## 3. Pair moves and gates

### 3.1. One pair

For the moment allow mutations only in the positive copy. Its principal block and outside rows evolve independently of outside-to-outside entries, by the mutation formula. Each outside row can be divided by its fixed positive scale $g_j$, since the correction

$$
 C(a,b)=[a]_+[b]_+-[-a]_+[-b]_+=\tfrac12(a|b|+|a|b)
$$

is positively homogeneous in each input. A **site move** mutates both vertices of a pair and records an exchange of their labels. They are nonadjacent. Each mutation preserves the other's incident row and column. On principal entries off the pair, the two corrections cancel by $C(-a,-b)=-C(a,b)$. The incident entries reverse, so the label exchange restores $P$.

At the selected site $a$ the outside pair becomes $(-x_a+y_a,-x_a-y_a)$ after the exchange. At site $b\ne a$ and member $\nu$, put $d=(-1)^\nu E_{ab}$. Its correction is

$$
 C(x_a+y_a,d)+C(x_a-y_a,-d)=|d|x_a+d\,\Phi(x_a,y_a),
 \qquad \Phi(x,y)=\frac{|x+y|-|x-y|}{2}.
$$

Consequently

$$
\begin{aligned}
 x'_a&=-x_a,& y'_a&=y_a,\\
 x'_b&=x_b+|E_{ab}|x_a,& y'_b&=y_b+E_{ab}\Phi(x_a,y_a).
\end{aligned}
 \tag{6}
$$

The two absolute values are the sum and the absolute difference of $|x|,|y|$, in the order determined by the sign of $xy$. Hence $\Phi(x,y)=\operatorname{sgn}(x)\operatorname{sgn}(y)\min(|x|,|y|)$. In particular $\Phi(0,y)=\Phi(x,0)=0$. All markers are fixed in these labels. All elementary letters of a block commute because their principal entries within that block vanish. Thus for a subset of sites of one block, the off-block updates add using the pre-move values. All exchanges are bookkeeping. In physical labels the same sites fire, with possibly reversed order within pairs, and the recorded permutation is the product of the exchanges. This follows by conjugating the subsequent word by each exchange and using commutation within a pair.

### 3.2. The two control rows

Call a complete firing of gate $i$ legal at $\chi$ if

$$
 \chi_i=\tau_i,\qquad \rho_i=\varepsilon.
 \tag{7}
$$

A complete firing means one site move for every site of the gate. We first verify the evolution along legal firings. Section 5 proves that all successful words reduce to these.

**Lemma 3.** Every complete gate firing toggles the sign $\chi_i$ in the control row. At a legal firing the phase and data averages also take their specified new values. In both control rows the differences stay zero.

**Proof.** The column $h$ gives

$$
 h^Tc=14+12-26=0,\qquad h^Tv=0,\qquad
 h^Tl_i=\chi_i-\tau_i+2(\rho_i-\varepsilon).
 \tag{8}
$$

The last expression vanishes precisely in (7) since the two differences belong to $\{-2,0,2\}$. Each nonempty proper subset of the contributions to $h^Tc$ has nonzero sum. There is one negative contribution and its magnitude equals the sum of all the positive ones.

By (3), $R_{ij}c=0$. Also $R_{ij}v=-2v$. On signals the result is $-2F$, on sites 13 and 14 it is $-2\cdot12+22=-2$ and $2$, and on the phase sites it is zero. The last entry is the sum of these entries, hence zero. Acting on $l_i$, $R_{ij}$ gives $-2$ times each shared phase group and zero in all other coordinates, including the last by the zero sum of each group. Here the groups shared by distinct $i,j$ are exactly those selected in (3).

Now apply (6). The fired block negates all its averages. On another gate $j$ the addition to the control row is zero and that to the data averages is $-2\varepsilon v$, since the matrices in (2) are symmetric. At a legal firing (8) kills the large term in the phase update. Each product occurring in $l_j$ that contains $\chi_i$ also occurs with the same value in the corresponding group of $l_i$ and is shared in (3). Its group is negated by the addition just computed. All other groups in $l_j$ receive zero. The four products in the fired block all contain $\chi_i$. The readout averages receive zero by (8). The difference assertion follows from $\Phi(x,0)=0$. $\square$

**Lemma 4.** A legal gate word starting at the hub and returning to it, with consecutive gates distinct, is a concatenation of the four-gate words in Lemma 2.

**Proof.** Record the set of negative signs. At the empty set every gate is legal. At a singleton the product $\varepsilon=-1$, so the second condition in (7) permits only the branch of that singleton. Both of its gates satisfy the first condition. At the two gates of one branch, both type products are negative, so the first condition permits just these two gates, and both pass the second. Thus these are all the reachable patterns. After a first firing the second must be its partner, the third must be the first gate, and the fourth its partner. The hub occurs again exactly at the fourth step. Iterating proves the claim, including the empty word. $\square$

### 3.3. Data differences

**Lemma 5.** At a legal firing the data row evolves by (1), with its new averages and differences given by Section 2.4. This holds for every integer $z,u$.

**Proof.** On any signal group storing $2Hq$ with $q\in\mathbb Z$, the vector of $\Phi$ values is exactly

$$
 \varepsilon\operatorname{sgn}(q) f,
$$

since $|2Hq|\ge1$ whenever $q\ne0$. Every other site of the fired gate has zero $\Phi$. A group contributes zero to each nonsignal site of another gate. Indeed its four magnitudes to that site are equal within the first two and within the last two positions, by (2)–(3), including the last column of (3). The alternating signs cancel on each such pair of positions. Transposing and negating the block preserves this cancellation. Equal-type signal groups also give zero by $e^Tf=0$.

For a firing of $A_r$, (4) and (6) give an addition of

$$
 2H\varepsilon\sum_g\lambda_{rg}\operatorname{sgn}(\ell_{rg}(z))\,e
   =2H\varepsilon t_r(z)e
$$

to **each** of the first two signal groups of every $B_t$. The third receives zero. The readout difference receives zero since the signs from $A_r$ are positive and the signal magnitudes are constant there.

For a firing of $B_t$, the negative transpose in $E$ and the second identity in (4) give the addition

$$
 -2H\varepsilon\operatorname{sgn}(u)(b_1+b_2)e
   =-2H\varepsilon\operatorname{sgn}(u)\ell_{rg}(d_t)e
$$

to group $g$ of every $A_r$. By $w^Tf=2$, the readout difference receives $-2H\varepsilon\operatorname{sgn}(u)d_t$. These are exactly the changes in the stored tests and vector in (1). Within the fired block the differences retain their values by (6) and the tests there depend only on the preserved variable. Lemma 3 gives the averages. $\square$

### 3.4. Compiling the run

For each step of the lifted forward run use $A_rB_rA_rB_r$ for the branch taken. For each gate mutate its 46 active vertices in order in the positive copy, then its 46 counterparts in order in the negative copy. The two active copies have zero connecting entries and retain that property. The principal and mixed blocks in the negative copy evolve as the negatives of those in the positive copy under the corresponding letters, since the mutation formula commutes with overall negation. At each matched pair of elementary events the corresponding increments on every outside-to-outside entry sum to zero by the identity for $C(-a,-b)$. The increments depend only on incidences to the selected vertex. Thus they cancel over each two-copy gate even in the specified order. The guard has zero incidence to both copies throughout.

Each four-gate word is legal by (7), returns all signs to $+1$, and uses each selected site twice in each copy. Its label exchanges cancel. Lemmas 1–5 show that after it, (5) holds with the next lifted $z$ in place of $z(C)$. At termination this is literally $B_*$. The word has $4\cdot 46\cdot 2=368$ letters per step.

## 4. Extracting pairs from unrestricted words

Let $W$ be **any** word of length $L$ with endpoint $\pi\cdot B_*$ starting from (5). All edits below are effective. The only edits needed on elementary letters are commuting consecutive letters with zero entry at the time of the interchange, and deleting adjacent equal letters. We keep the original physical labels during these edits.

### 4.1. Normalization with event tracking

We give the argument for (T2)–(T3) in the question. Write $B$ for the current matrix, let $I$ be the allowed indices, and let $v$ here be a column supported on $I$ with $(Bv)_i=0$ on $I$. At $i\in I$ put

$$
 S_i=\sum_j[b_{ij}]_+v_j=\sum_j[-b_{ij}]_+v_j.
$$

Transport replaces $v_i$ by $S_i-v_i$. For each row $j\ne i$ the off-column corrections contribute $b_{ji}S_i$ to its pairing with $v$, while replacing $b_{ji}v_i$ by $-b_{ji}(S_i-v_i)$ cancels this contribution. Row $i$ remains orthogonal. Thus all kernel equations on $I$ persist and every outside pairing is conserved. The transport is involutive since the two sums exchange.

**Lemma 6 (normalization).** Suppose the principal entries on $I$ are even, $v\ge0$, and $S_i\ge 2v_i$ initially for all $i\in I$. Any word on $I$ reduces by the stated edits to a word with nondecreasing transported coordinates. If $v_i>0$ and the initial inequalities are strict throughout $I$, each retained step is strictly increasing in the edited word.

**Proof.** At a nonnegative column, if $S_i<2v_i$ and $S_j\le2v_j$ for distinct indices, they have zero edge. Otherwise $c=|b_{ij}|\ge2$ by preserved evenness, and the two forms of each sum give $S_i\ge cv_j$, $S_j\ge cv_i$. As $v_i>0$ this forces $v_j>0$ and contradicts the product of the inequalities.

At the first strict decrease the inverse of the preceding step is a nonincrease. If the indices differ the zero-edge observation lets the decreasing step pass to its left. A zero-edge interchange preserves the other incident row and the two coordinate updates are independent, so the decrease persists there. Continuing must encounter an equal letter, since an initial strict decrease is impossible. Delete the two equal letters and repeat. This terminates by length. In the strict case, along a nondecreasing path there can be no flat direction, by induction. A strict increase leaves its own reverse strictly decreasing and forces every neighbor strictly increasing by the zero-edge observation. Every nonneighbor keeps its budget and coordinate. This proves the strict assertion. $\square$

**Event property.** Each retained mutation has the same pre-mutation incident row as at its original occurrence. Indeed at a zero-edge interchange neither mutation changes any incidence of the other. A deletion restores the matrix immediately before the deleted pair. Induction over the edits gives the property, even when the positions of retained events change. It also applies to the reverse-word interchanges used below, since reversing a zero-edge square again gives a zero-edge square.

### 4.2. Labels and the guard

**Lemma 7.** The permutation fixes every outside vertex and the guard. There is a reduction of $W$ to active letters alone.

**Proof.** Row gcds are invariant. Mutation at the row vertex negates the row, and at another index $i$ changes other entries by multiples of the row's entry in column $i$, which itself changes sign. At either endpoint each outside row has gcd $g_j$ by (5) and the presence of a unit entry of its unscaled mixed row. For data one may use site 13. The guard has gcd $4$ since consecutive $1+26j$ are coprime. Each active vertex has a marker incidence of magnitude $2(1+26j)$ and an active edge of magnitude $H$, $2H$ or $26H$ to the opposite kind of block (gate or readout). We have $\gcd(1+26j,2)=\gcd(1+26j,13)=1$. Since $H=1024=2^{10}$, this gives $\gcd(2(1+26j),H)=2$, and the same gcd for $2H$ and $26H$. Thus the active gcds are $2$ and the outside gcds are distinct and greater than $4$. The label assertion follows.

Apply Lemma 6 to all vertices with the initial column equal to one on both active copies and zero elsewhere. It lies in the kernel by the opposite columns and the opposite mixed blocks. Active budgets exceed two since each site has a neighboring block with magnitudes at least $H-22$, and all other initial inequalities hold by nonnegativity. The guard row is identical at the two endpoints because $\pi$ fixes the guard and each outside vertex, and all active columns of that row are zero in (5). Thus at the permuted endpoint the transported kernel column satisfies

$$
 \sum_{j=1}^{n_s+3}2g_jv_j=0
$$

with $v_j$ here denoting outside coordinates. Hence each outside coordinate is zero throughout the normalized word.

Before a first outside mutation the guard has zero active incidences and its coordinate stays zero. Each outside row has nonzero restriction to the active columns. This holds initially and persists since the mixed update at an active vertex negates its entry and, if that entry is zero, makes zero corrections to that row. Guard mutations also preserve the restriction. Since all active coordinates are positive, the equality of the two sums for the proposed outside mutation now gives a strictly positive budget. This would increase a zero outside coordinate, a contradiction. The remaining guard mutations commute with all active letters, and their number is even since only they reverse the fixed guard attachments. Commute and cancel them. $\square$

### 4.3. Two component words

The active principal graph starts with two connected components. Within each copy every two vertices from different blocks are adjacent. No active mutation creates a cross edge, and connectivity in each copy persists since a split could not be undone by the inverse mutation. More explicitly, at a disconnected matrix any mutation affects only the component containing its index in the principal submatrix. Applying this in both directions preserves the partition.

Thus $\pi$ carries each source copy onto a whole target copy. Commute the two component words apart, putting the positive one first. A mutation in one copy preserves every incident row at the other copy, including its mixed entries. Consequently each projected word starts with its own prescribed principal and mixed matrices and ends with the pullback of the corresponding target principal and mixed matrices. Outside-to-outside entries do not enter this statement. The sum of the two lengths is at most $L$.

### 4.4. Backward pairing and the permutation

**Lemma 8.** Each component word reduces by the stated edits to consecutive complete site moves. The endpoint permutation preserves the two components separately. In the labels of (6), after factoring the sign of the copy and the row scales, both site words carry $Q(z(C),0,\mathbf 1)$ to $Q(z(C_*),0,\mathbf 1)$ exactly.

**Proof.** Use Lemma 6 separately for each component, with $I$ its vertices and the initial column one on $I$ and zero elsewhere. All its initial budgets exceed two and its principal kernel equation holds. Every step can therefore be made strictly increasing. The component charges of **each** named marker are initially zero. They remain zero by transport. In the pulled-back target, each marker is supported in that component on its own two vertices with equal and opposite nonzero entries. The transported coordinates on these two vertices must agree. These pairs partition the component. Within each, the principal rows are opposite, hence the two budgets agree by the kernel equation.

Read the edited word backwards, transporting the column back by the inverse steps. Every step is a strict decrease. If the word is nonempty let $i$ be the next letter and $j$ its mate in the current marked pair. Both are decreasing directions by equality of coordinates and budgets. They are nonadjacent, so the decrease at $j$ persists after $i$. Until $j$ occurs, each succeeding letter is another strict decrease and must have zero edge to $j$ by Lemma 6's zero-edge observation. Its step preserves the row, budget and coordinate at $j$. The letter $j$ must occur or $j$ would still be decreasing at the initial column. Commute it back to be just after $i$. All crossed steps are still strict decreases by independence at a zero edge.

After these two reverse letters, the principal matrix has just exchanged the selected pair of labels, by the cancellation in Section 3.1. The selected marker reverses its two entries and retains its support because its off-pair corrections cancel. The other markers retain their entries. The two transported coordinates stay equal since the updates use equal budgets and are independent. Thus the same marked partition, opposite principal rows, equal coordinates and strictly decreasing remaining reverse word meet the induction hypotheses. Repeating exhausts the word. Reversing back gives the asserted pairs in the forward direction. All the interchanges preserve the event property of Section 4.1.

The marker supports at the source identify these pairs site by site, since the outside labels are fixed. Now record the within-pair exchanges of (6) along the forward word. At the end the principal matrix is the original signed $P$ of the copy, and every marker has its original orientation in these labels. The remaining map to the target, obtained from $\pi$ and the recorded exchanges, must preserve each site. For the same target copy the markers force it to preserve each member. For the opposite target copy they force it to interchange both members of **every** site. Such a simultaneous interchange preserves $P$ by its defining sign rule, whereas the two copies have opposite nonzero principal matrices. This excludes a component exchange. Removing the positive row scales and, for the negative copy, negating principal and mixed entries throughout gives exactly the two assertions about $Q$. $\square$

## 5. Forcing four-gate words and decoding the trace

### 5.1. Reduction within blocks

In each word of Lemma 8 combine successive site moves from one block. Commute them into site order and cancel duplicates modulo two. Indeed all elementary letters over a block are pairwise nonadjacent at its start and stay so during this segment. Two occurrences of a site use each of its two vertices twice and their recorded exchanges cancel as well. Remove empty segments and repeat on newly adjacent segments from the same block until each segment fires a nonempty subset of one block and consecutive segments use different blocks. These edits can all be made in physical labels. In particular they preserve the event property. Call the resulting segments syllables.

For any outside average vector $x$, firing a subset $U$ of block $i$ negates $x_a$ for $a\in U$, leaves the other entries of block $i$ fixed and adds

$$
 \sum_{a\in U}|E_{ab}|x_a
 \tag{9}
$$

to each outside-block entry $x_b$. This is (6) with commuting moves. The following argument uses just one row at a time and is independent of all counter values.

**Lemma 9.** In either reduced word every syllable fires a complete gate at a legal phase.

**Proof.** We first describe a condition that persists along the suffix of a reduced word. We may negate an entire average row for this argument since (9) is linear. Suppose after a syllable over $i$ that all entries outside $i$ are strictly positive and each is at least the total magnitude $D_-$ of the negative entries in $i$. The next syllable is over a different block, and the fired entries are positive with sum $T_0\ge D_-$, $T_0>0$. Each entry outside this next block becomes at least $-D_-+2T_0\ge T_0$ by (9) and the interblock lower bound $2$. The negative entries in the new block have total magnitude $T_0$. This proves persistence. Since there are at least two gates, the resulting row has a strictly positive entire gate block at the endpoint. For either overall sign this is impossible for the control row, whose target is mixed in sign on every gate, and for the phase row, whose target has zeros on every gate.

Suppose first that there is a first syllable other than a complete gate. Until then the control row has $x_i=\chi_i c$ on gates and ones on the readout by Lemma 3, regardless of legality. If this syllable fires a proper subset $U$ of gate $i$, the integer $\sum_{a\in U}h_a x_a$ is nonzero by (8). Choose the overall sign to make it positive. On another gate the new entries are at least

$$
 -1+H-23\cdot22=517>23
$$

by (2) and (9). On the readout they are at least $-1+H$. The total negative magnitude in the fired block is at most 23. If instead the syllable fires any nonempty subset of the readout, of size $d$, use the original sign. Every gate entry becomes at least $-1+Hd\ge d$ and the negative magnitude in the readout is $d$. Both cases give the persistent condition and a contradiction. This also excludes a firing of the whole readout, whatever its size.

Now suppose there is a first illegal complete gate. Before this syllable the phase row has exactly the specified averages by Lemma 3, with all magnitudes at most two. Choose its overall sign so $h^Tx_i$ is positive. By (8) it is at least two. Every entry on the other gates becomes at least

$$
 -2+2H-23\cdot22\cdot2=1034>46,
$$

and the readout receives at least $2H$. In the fired block the total negative magnitude is at most 46. Persistence gives the last contradiction. $\square$

By the final control row $\chi_i c=c$ for every gate, the word ends at the hub. Lemma 4 applies. Thus each projected word has reduced to a concatenation of the four-gate words in Lemma 2. Every such word costs exactly $4\cdot23\cdot 2=184$ elementary letters in its own copy. From the common initial $Q$, Lemmas 2, 3 and 5 now give valid lifted configurations at every hub. The final readout differences identify the last one as $z(C_*)$. In particular this arithmetic conclusion is obtained after the exclusions of Lemma 9, without a bound on intermediate data of the original path.

### 5.2. An explicit decoder

Given $M$, the word and the final permutation in the convention of the question, use the following algorithm.

1. Recover the source by applying the reversed word to $\pi\cdot B_*$. Divide out the positive data-row scale on the positive component and use the readout differences divided by $2H$ to recover $z(C)$. Check the source against (5). Return the empty sequence on invalid input.
2. Perform Lemma 6's first-decrease procedure on the full word. Move guard letters to the end and cancel them. Stably group the positive letters before the negative letters. In each component use the strict normalization of Section 4.4, then take successive reverse letters with their marked mates as in Lemma 8. This yields the two site lists in forward order.
3. In each list perform the reductions of Section 5.1, taking the leftmost available combination first and using increasing site order. Read each four successive gate syllables as one branch number. Starting at $z(C)$ apply the maps $F_r$ for these branch numbers, keeping the successive lifted configurations. Forget superscripts and delete consecutive repetitions.
4. Choose the shorter of the resulting two walks, breaking a tie in favor of the positive copy. One may erase loops by scanning the walk in order, keeping a list and truncating it back to the earlier occurrence whenever its next vertex already occurs on the list. Define $D$ to return the resulting simple path.

The operations terminate by the shortening and pairing arguments. Loop erasure preserves the endpoints and uses only edges of the walk. By Lemma 1 every change projects to one original configuration edge in one of its two directions. Write $n_+,n_-$ for the numbers of four-gate words before erasing repetitions. The edits give

$$
 184(n_++n_-)\le L,
 \qquad |D|_{\rm edges}\le\min(n_+,n_-)\le L/368.
 \tag{10}
$$

For completeness, membership in the set of configurations reaching $C_*$ is constant across an undirected edge, since on a directed edge the source's run first goes to the target. Every vertex of a walk ending at $C_*$ therefore reaches it. At such a directed edge the nonnegative integer $T$ decreases by one, and every nonterminal vertex has exactly one neighbor at the lower level. An undirected simple cycle would have a vertex of maximal $T$ with two lower neighbors, which is impossible. The forward run is itself simple by strict decrease. Hence it is the unique simple path to $C_*$, and loop erasure of either walk gives precisely the forward run. In particular each walk contains this run in order, with each of its steps realized by a four-gate word.

Together with Section 3.4, (10) proves equivalence, exact distance and trace extraction. For the opposite direction of the distance, reversing a path and relabelling its vertices by the endpoint identification preserves both length and peak magnitude, by permutation equivariance of the mutation formula. The same symmetry applies to $\sigma$.

## 6. Memory and bit length

### 6.1. A counter value at a retained event

Let $R$ be the maximum counter value on the forward run, using zero for the empty set of counters. Then $S=1+\log_2(1+R)$. Suppose $R>0$. Some forward step decrements a counter from $R$, since all counters end at zero and a step changes one by at most one. In the positive component walk **before** loop erasure, take a four-gate word realizing that step, as guaranteed by Section 5.2. It changes that counter by one, so its branch is an increment or decrement on this very counter, possibly used in reverse. In either case $\ell_{r3}=n$ in the table.

Immediately before the first $A_r$ of that word the counter still equals $R$. In the order beginning with $B_r$ the first $B_r$ acts at $u=0$ and preserves $z$. Thus by Section 2.4 each site in the third signal group of this $A_r$ has unscaled data difference $2HR$ and average of magnitude one. The two incident entries at this site have maximum absolute value at least $2HR$ even before applying the positive row scale. The within-pair label exchanges only permute these two entries. All 46 elementary letters in the gate have zero edges to each other, so each reads its incident data entry as it stood at the start of the firing.

These are actual retained elementary occurrences of the original word. By the event property in Section 4.1, the same magnitude appears on an incident row along the **original** path. Thus its peak memory is at least $\log_2(1+2HR)\ge 1+\log_2(1+R)$ for $R\ge1$. For $R=0$ the initial nonzero even matrix already gives a peak of at least one bit. This proves the claimed lower bound on every connecting path.

### 6.2. The simultaneous upper bound

Use constants

$$
 n_0=186s+m+47,\qquad G_0=2(1+26(n_0+3)),\qquad K=1024H G_0.
$$

Here $n_s\le n_0$ and $g_j\le G_0$. At the start of each compiled two-copy gate, principal entries have magnitude at most $26^2H+22$, up to recorded exchanges. The outside-to-outside entries can drift within a two-copy gate. At the end of each gate the mirror cancels these changes by Section 3.4, so this block is zero at every gate boundary. The guard entries have magnitude at most $2G_0$. By Lemma 2 the vector $z$ is one of two successive lifted configurations and $|u|\le1$. All test magnitudes are at most $R+1$, so the mixed entries have magnitude at most $G_0(2+2H(R+1))$. Therefore all entries at these boundaries, including both endpoints, have magnitude at most $W_0=K(1+R)$.

Within one two-copy gate the 92 selected vertices are mutually nonadjacent. Before each fires its row is as at the boundary. In that row the only incidence that can exceed $K$ is the one to the single data vertex. Every off-diagonal correction uses two distinct incidences, hence has magnitude at most $K W_0$. The diagonal stays zero by skew symmetry and a sign reversal preserves magnitude. The peak over the entire compiled word is bounded by $W_0+92K W_0$ in absolute value. Consequently

$$
 \sigma(B(C),B_*)\le \log_2(94K^2)+\log_2(1+R).
$$

The endpoint bound $K(1+R)$ holds for every input with $R$ replaced there by its initial maximum $R_{\rm in}$, directly from the same entry formulas. Allowing a sign bit and at least one digit, the bit length is at most $3+\lceil\log_2 K\rceil+\log_2(1+R_{\rm in})$, hence at most $S+2+\lceil\log_2 K\rceil$ on halting inputs.

## 7. The explicit instance

Take the two-counter program of P6(vi). State 2 alone has a transition to itself. The five lifted state coordinates have order $0,1,2^0,2^1,3$. The following table uses zero-based branch numbers, and $r_1,r_2$ denote the counters.

| $r$ | Source | Branch | Destination |
|---:|---|---|---|
| 0 | 0 | decrement $r_1$ | 1 |
| 1 | 0 | zero $r_1$ | $2^0$ |
| 2 | 1 | increment $r_2$ | 0 |
| 3 | $2^0$ | decrement $r_2$ | $2^1$ |
| 4 | $2^0$ | zero $r_2$ | 3 |
| 5 | $2^1$ | decrement $r_2$ | $2^0$ |
| 6 | $2^1$ | zero $r_2$ | 3 |

Here $J=7$, $k=7$, $n_s=329$, and **$N=1649$**. The input and terminal vectors are $(2,0,1,0,0,0,0)^T$ and $(0,0,0,0,0,0,1)^T$. The lifted run, with each triple giving state then counters, is

$$
\begin{aligned}
 (0,2,0)&\to(1,1,0)\to(0,1,1)\to(1,0,1)\to(0,0,2)\\
 &\to(2^0,0,2)\to(2^1,0,1)\to(2^0,0,0)\to(3,0,0).
\end{aligned}
$$

The four files below form the numerical appendix. Each gzip stream expands to the full matrix in decimal, one whitespace-separated row per line with all 1,649 entries including zeros and both triangles. The word and permutation use vertex indices $0,\ldots,1648$.

* $B(C)$, all 2,719,201 entries. [B_C.txt.gz](checks/p6/B_C.txt.gz)
* $B_*$, all 2,719,201 entries. [B_star.txt.gz](checks/p6/B_star.txt.gz)
* The 2,944 elementary letters, read left to right and top to bottom. [word.txt](checks/p6/word.txt)
* The final permutation $\pi(i)=i$, in order of $i$. [permutation.txt](checks/p6/permutation.txt)

Equivalently, let $I(a)$ denote the list $a,a+1,\ldots,a+45$ and $W(i)=I(46i)I(658+46i)$. The word concatenates $(W(2r)W(2r+1))^2$ for $r$ in the list $(0,2,0,2,1,3,5,4)$. Its length is the distance $368\cdot8=2944$.

The direct checker reads only these four data files, applies the elementary formula with an integer overflow check and compares all entries. The separate builder implements the displayed construction for this instance. From the repository root the replay command is `python docs/prover-prompts-2026-12-08/checks/p6/check.py` with NumPy installed. [Checker](checks/p6/check.py) · [Builder](checks/p6/build.py)

```text
OK  N=1649  mutations=2944  entries=2719201  peak_abs=479196909836
```

## 8. Constants

* There are $p=s+1+\#\{q:\text{some branch at }q\text{ returns to }q\}$ lifted states. With $J$ the lifted branch count (minimum one), $N=5(46J+m+p)+4\le 5m+930s+239$.
* $H=1024$, 23 sites per gate, two vertices per site per copy, two copies, four gate firings per instruction. The scales are $g_j=2(1+26j)$.
* $a=b=368$, $c_0=1$ for the requested positive additive constant. The exact formula has $\kappa=368$, $\kappa_0=0$ and $b/a=1$.
* $n_0=186s+m+47$, $G_0=2(1+26(n_0+3))$, $K=1024H G_0$. One can use $a'=b'=1$, $c'_0=\lceil\log_2(94K^2)\rceil$. The signed entry bit bound is $S+2+\lceil\log_2 K\rceil$.
