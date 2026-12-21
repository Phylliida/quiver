# Linear properness suffices on a family of wild quivers

Let $Q$ have three nonempty layers $L,P,R$. The induced quivers on $L$ and $R$ are acyclic, $P$ is independent, and for every $l\in L$, $u\in P$, $r\in R$ there are arrows

$$l\longrightarrow u,\qquad u\longrightarrow r,\qquad l\longrightarrow r.$$

All indicated multiplicities are arbitrary positive integers. Let $B=\mu_P(Q)$, mutating each middle vertex once. The order of these mutations is immaterial. The mixed case below uses $|P|\ge2$. Then $Q$ is wild since its symmetrized Euler form is negative on the indicator of two middle vertices, one left vertex and one right vertex.

**Theorem.** For $B$, linear properness and total linear properness are equivalent. Every passing order has an online strategy. Recognizing this family and testing an order take $O(n^3)$ arithmetic operations on $O(\log(n+1)+\log(2+\max|b_{ij}|))$-bit integers.

## Initial orders

Take the order $g$ listing $P,L,R$ in that order, using topological orders within the outer layers. In $B$ the arrows are $u\to l\to r\to u$, and $g$ cuts precisely $r\to u$. Write $d$ for the cut indicators of the proposed order.

On each triangle, LP requires the order restricted to the triangle to be a cyclic rotation of the order of a directed two-path on it. Indeed both permitted signs at the middle vertex require such a rotation, and the order of the three vertices is invariant under wiggles. In particular this triangle condition holds for $g$, by inspection of the three-layer triangles and the transitive triangles on one or two layers.

The signed sum of $d-g$ is then zero around every triangle. These triangles span the integral cycle space. To see this, split any chorded simple cycle along a chord. A chordless cycle of length at least four misses a layer, since a cycle using all three layers has three vertices forming a triangle. Cone the cycle to any vertex of a missing layer and sum the resulting triangles. Consequently $d=g+\Delta h$ for an integral potential, where $\Delta h(i\to j)=h_j-h_i$. The edge bounds give

$$h_u\le h_l\le h_r\le h_u+1\qquad(u\in P,\ l\in L,\ r\in R).\tag{1}$$

Heights increase weakly on the internal arrows of $L,R$. Every middle height is at most every outside height, and a minimum middle height and a maximum right height occur together in (1). Thus we may take $\min h=0$ and all heights binary.

### Constant middle heights

Then $h_P=0$. On $Q$ keep the heights on the two outer layers and put $q=\max_{l\in L}h_l$ at every middle vertex. This assignment, denoted $w$, is increasing along all arrows in the weak sense. Use the acyclic seed order with degrees $\Delta w$, positive c-columns at height one and negative c-columns at height zero. Concretely, start with the arrows between levels reversed and use a reverse topological sink sweep on the zero level. This gives the diagonal c-matrix with these signs. [Acyclic propagation](P10-PROOF.md#acyclic-quivers-stars-and-the-count-l1)

Mutate the middle vertices with the c-signs. Each has sign bit $1-q$, since the other middle vertices leave its column unchanged. At $u$ the new degrees on $u\to l$ and $r\to u$ are respectively

$$1-(1-q)-(q-h_l)=h_l,\qquad (1-q)-(h_r-q)=1-h_r.$$

The degree on $l\to r$ stays $h_r-h_l$. These give exactly $d$. Continuing with the c-signs works for every word.

## The reference for mixed heights

In the original acyclic presentation $Q$ take the cluster after the mutations at $P$. Its middle variables are the simples $S_u$. Indeed the dual column at $u$ becomes $-[P_u]+\sum_{u\to r}b^Q_{ur}[P_r]=-[S_u]$ by the c-update, with $P_v$ denoting the projective at $v$. The unchanged variables are shifted projectives. [Dual basis and cluster conventions](P11-HEIGHTS.md#the-seed-used-as-reference)

Each $S_u$ is regular. Write $E$ for the Euler matrix, $z'=\Phi z$ with $\Phi=-E^{-1}E^T$, and $l(z)=\sum_{v\in L}z_v$, $r(z)=\sum_{v\in R}z_v$. The cone $z\ge0$, $l(z)\ge r(z)$ is forward invariant. In reverse topological order use

$$z'_v=-z_v+\sum_{a\to v}b^Q_{av}z_a+\sum_{v\to b}b^Q_{vb}z'_b.$$

In reverse topological order on $R$, every $z'_v$ is at least $l(z)-r(z)+\sum_{u\in P}z_u$, hence at least $\sum_{u\in P}z_u$. Each new middle coordinate is at least $l(z)+r(z')-z_u\ge l(z)$. In reverse topological order on $L$, every $z'_v$ is now at least $r(z')+\sum_{u\in P}z'_u-l(z)\ge r(z')$. This proves invariance. Reversing the quiver interchanges $L,R$ and replaces $\Phi$ by $\Phi^{-1}$. Every $e_u$ lies in both cones, so its classes stay nonnegative under every power, proving regularity.

For this cluster $g$ is the preprojective reference. The seed with initial root $Q$ has positives on $L,R$ and negatives on $P$, giving the order $L,R,P$ with the same topological orders on the outer layers. The section formula expresses its degrees as those of the preprojective reference plus the difference of the indicator of $L\cup R$, since exactly the outer variables are shifted projectives here. Subtracting gives $g$. [Section formula](P11-TRANSJECTIVE.md#sections-and-the-two-reference-orders)

## Signs up to the first neutral occurrence

Write $l=l(\dim N)$ and $r=r(\dim N)$ for a module $N$, and call $r-l$ its defect in this proof. For regular cluster variables other than the middle simples we have $l+r>0$ by independence of $P$. Call such a variable neutral if $r=l$. Until a neutral variable first occurs, give regular variables other than the middle simples height one for positive defect and zero for negative defect. Give $S_u$ height $h_u$ and every transjective variable height one. By (1) this agrees with the prescribed heights at the initial cluster when the middle heights are mixed.

We use the change-of-basis differential and its contraction property from [the rank and common-sign lemmas](P11-REGULAR.md#a-rank-test-for-simple-endpoints).

**Full rank.** Choose one direct arrow for each pair in $L\times R$. On any rigid representation $N$ these maps constitute one block matrix

$$A_N:\bigoplus_{v\in L} N_v\longrightarrow\bigoplus_{v\in R} N_v.$$

Any infinitesimal variation of this entire rectangle is allowed, since the blocks belong to distinct arrows. By rigidity every variation has the form $F_R A_N-A_N F_L$, with the two $F$'s block diagonal. Such a variation always maps $\ker A_N$ into $\operatorname{im} A_N$. If the kernel and cokernel were both nonzero, a linear map taking one kernel vector outside the image would contradict surjectivity of the differential. Thus $A_N$ has full rank. It respects direct sums up to row and column permutations. Two compatible modules with opposite nonzero defects would give a rigid sum with both a kernel and a cokernel. Hence all coexisting regular variables other than the middle simples and neutral variables have the same assigned height.

**Comparison to a middle simple.** Suppose $N$ is an indecomposable regular cluster variable compatible with $S_u$, distinct from it and meeting $L\cup R$. Let $i$ be the sum over incoming arrows at $u$ of the dimensions at their tails, and $a$ the sum over outgoing arrows of the dimensions at their heads, counting multiplicities. Then $i\ge l$ and $a\ge r$. Contract $u$ and restrict to $L\cup R$. The direct arrows and shortcuts give

$$l^2+r^2>lr+ia\ge2lr.$$

The strict inequality uses the identity endomorphism of the nonzero restriction. This excludes a neutral variable in any cluster with a middle simple. If $N\to S_u$ is nonzero, the reverse Hom vanishes by acyclicity of the rigid endomorphism quiver. Hence the outgoing map is an isomorphism and $a=\dim N_u>i$. If $l\ge r$, the right side $lr+ia$ is at least $l^2+r^2$, a contradiction. Thus $N$ has height one. By duality a nonzero $S_u\to N$ forces height zero. These are exactly the two comparisons needed, for either choice at $S_u$. Distinct middle simples are Hom-orthogonal.

**Strategy.** These rules satisfy every regular Hom comparison up to the first occurrence of a neutral variable. At that request the new cluster has no middle simple. Its surviving regular variables all have a common height $e$ by full rank, since they were present before the first neutral occurrence. If there are none take $e=0$. Give the incoming neutral occurrence height $e$ too. This satisfies every regular comparison in the new cluster.

Each of these moves, including the transition to the first neutral, is legal by the occurrence-graph proof. In fact the sign bit $s_g+p'_k-p_k$ is determined by the reference step and the old and new heights. That proof of legality uses only the comparisons at the two consecutive clusters. The reference bit is independent of the sufficiently early section used to realize these reference orders, since either fixed reversed incidence determines it. Thus the decisions use only the prefix and current request. [Regular occurrence proof](P11-REGULAR.md#proof)

At the transition the degree array is $g$ for $e=1$, since all heights are then one. For $e=0$ it is $g+\Delta\mathbf1_T$, where $T$ is the current transjective set. These are exactly the two distinguished orders at the new cluster, each a seed order with c-sign propagation available for every continuation. Choose that seed and follow it thereafter. Every earlier cluster is LP because the strategy supplies a legal move for every next request. This proves the theorem even if no neutral variable ever occurs.

## Recognition

Try each possible member $u$ of $P$. In $B$ its out-neighbors are precisely $L$, its in-neighbors precisely $R$, and the remaining labels are $P$. Require all three sets nonempty, $P$ independent, the internal outer quivers acyclic, and all cross arrows in the indicated directions. For $l\in L,r\in R$ check

$$ b_{lr}-\sum_{v\in P} b_{vl} b_{rv}\ge 1.$$

For efficiency, first check $b_{lr}\ge 1+b_{ul}b_{ru}$ for every pair of opposite neighbors of the candidate $u$, before summing over the entire proposed middle layer. This costs $O(n^2)$ per candidate. In a genuine presentation a triple $u,l,r$ as above has unique largest weight $b_{lr}>b_{ul}b_{ru}$. In particular both $l$ and $r$ would fail this preliminary check on that triple if proposed as middle labels. Thus if a presentation exists, every surviving candidate identifies its true layers. Take one survivor, verify the full sums once and check all recovered layers and directions. Conversely a successful test gives $Q$ by the displayed subtraction and reversal of the middle incidences.

After recognition, integrate $d-g$ and check (1) and the internal edge bounds. The preceding arguments prove necessity and sufficiency. The input and the sums of products have the stated bit sizes. [Implementation](checks/p11_layers.py)

## A trace restriction when direct arrows may be missing

In this section allow arbitrary nonnegative multiplicities from $L$ to $R$ in $Q$, keeping both incidence families of $P$ complete. Fix $u\in P$. Let $N$ be a representation with $N\oplus S_u$ rigid. Use $l,r$ as above, let $i,a$ count the weighted dimensions at the incoming and outgoing neighbors of $u$, and put $t=\sum_{v\in P\setminus\{u\}}\dim N_v$.

**Lemma.** If $l=r>0$ or $i=a>0$, then $t=0$. Moreover the support of $N$ contains no pair $v\in L,w\in R$ joined by a direct arrow.

**Proof.** Contract $u$ as in [the common-sign lemma](P11-REGULAR.md#a-common-sign-for-compatible-summands). The composites form the blocks of an $a\times i$ matrix. In the second case take this whole matrix for $D$. In the first case select one incoming and one outgoing copy for each outer vertex and take the corresponding $r\times l$ submatrix for $D$. In either case all entries may be varied independently, so $D$ is invertible by the full-rank argument above.

Suppose $t>0$. Choose a matrix $A$ from the domain of $D$ to the sum of the remaining middle spaces by taking one arrow per block. Choose a matrix $B$ from that sum to the codomain of $D$ in the same way. If a vertex occurs with several copies, use just the first copy in each of $A,B$, putting zero blocks elsewhere. Then $\operatorname{tr}(D^{-1}BA)$ is invariant under base changes at the vertices. On the open set where $D$ is invertible this is a nonconstant rational function. Indeed one can realize a single matrix unit as $BA$ and choose $D^{-1}$ with a nonzero entry at the transposed position. Scaling $A$ then varies the trace. Rigidity gives a dense open orbit in the affine space of arrow matrices, contradicting nonconstancy. Here one may extend the field to an algebraic closure, since surjectivity of the change-of-basis differential is preserved. The dense orbit follows by the dimension formula for the orbit, whose stabilizer is the open set of invertible endomorphisms. The same trace argument with a single supported direct arrow in place of $BA$ proves the last assertion. $\square$

## An obstruction with missing direct arrows

Take $L=(0,1,2,6)$, $P=(3,4)$, $R=(5)$. All arrows in $L\to P\to R$ have multiplicity one. The only other arrows of $Q$ are $0\to2,1\to2,2\to6$, also of multiplicity one. In $B=\mu_P(Q)$ every arrow from $L$ to $R$ has multiplicity two. The order $(4,0,1,2,6,5,3)$ is LP and fails TLP.

Indeed the reference $P,L,R$ has the prescribed windings by cyclically rotating $L,R,P$, the seed order from $Q$. The proposed order has heights one except at vertex 3, of height zero. Its cuts are $30,31,32,36,54$, writing $ij$ for $i\to j$. They contain no successive pair. The table gives every reachable cut set after $t$ requests. A slash separates distinct sets. To check each row, apply matrix mutation at the listed next label, using plus when no outgoing arrow there is cut and minus when no incoming arrow there is cut. Take the union of the successors using the degree rule, including both signs whenever possible. [Degree rule](P11-TLP-GENERAL.md#31-the-cyclic-class-and-linear-properness-proved)

```text
 t  next    cut sets
 0    5     30 31 32 36 54
 1    0     04 14 24 35 64
 2    5     14 20 24 30 54 64
 3    4     04 14 15 24 25 35 64 65
 4    5     15 25 35 65
 5    0     14 24 34 64
 6    1     04 14 24 34 64 / 10 14 20 24 34 50 60 64
 7    4     01 04 21 24 31 34 54 64 / 20 21 24 31 34 50 54 60 64
 8    1     01 21 31 61 / 20 21 31 40 50 60 61
 9    2     04 24 34 / 10 20 24 34 60
10    4     02 04 14 32 34 54 62 / 10 14 32 34 50 54 60 62
11    2     02 32 62 / 10 32 40 50 60 62
12    0     04 34 64 / 10 20 34 50 60 64
13    5     14 24 34 54 64
14    0     14 15 24 25 34 64 65
15    4     04 05 14 24 34 / 10 14 20 24 34 60
16    5     05 35 / 10 20 35 40 60
17    0     01 04 31 / 31 50 60
18    6     31 54 64
19    1     14 31 54 56
20    -     no lifts
```

At time 19 the consecutive cuts $3\to1\to4$ block the last request. Exchanging the names $3,4$ gives the other mixed assignment.

**Consequence for larger layers.** Allow direct multiplicities zero in $Q$ and suppose $|P|\ge2$. If an induced subquiver of $Q$ on four left, two middle and one right vertex has the displayed form, the two middle heights must agree in every TLP order of $B$. Indeed (1) holds as before because the mutated cross layers are complete. If the selected heights differ, all the outer heights equal one. First request every middle vertex outside the selection, once each. On the selected labels the only possible changes are to the arrows from left to right. Each selected such arrow still has the two contributions from the retained middle labels, so it keeps its direction and degree. Thus every surviving lift restricts to the starting class of the table, up to the exchange of $3,4$. Request its twenty letters. Any full lift would restrict to a lift on the selected labels, a contradiction. This restriction uses only legality of each requested step, so it applies with arbitrary lookahead. The same conclusion holds on reversing the quiver and the order.

In particular, join two middle vertices when such a selection exists, in either direction. If this graph is connected, TLP is equivalent to the potential test above with constant middle heights, by the acyclic seed argument. Checking all selections in the acyclic presentation takes $O(n^7)$ operations. For arbitrary connections each connected component still gives a forced equality class.
