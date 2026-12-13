# Persistent sorting by local eviction

**Working theorem.** In the full-root loop, keep a sorted positive semidefinite set for the duration of each target call. Before admitting a conflicting vertex, remove only the old members of a small indefinite witness. With the scheduling rule below the number of admissions is $O(n^3Z)$ and the arithmetic cost is **$O(n^4 Z)$** on valid inputs, for $Z=1+\lfloor\log_2 H_0\rfloor$ and positive integer heights bounded initially by $H_0$. Sections 1–5 already give $O(n^4Z\log(2n))$ with a straightforward comparison sort. Section 6 removes the logarithm. The two counters in §7 give worst-case bounds on arbitrary trials. Validity means the generating real-root frame hypotheses of [PHASE-PROOF](PHASE-PROOF.md#01-setting). This is a paper argument for a changed schedule, not a bound on the number of letters in an ordinary firing word.

The starting points are [the rounded phase algorithm](PHASE-DESCENT.md), its [independent proof](PHASE-PROOF.md), the [height-weighted reset bound](LINEAR-PHASE-BOUND.md), and the project's [earlier persistent-folding problem](../PROVER-INSIGHTS.md#L1408). The change here is to charge a discarded label for its own time in the sorted set. Different labels can have different admission times.

## 1. Rule

Keep the outer iteration of PHASE, including close-pair operations. Its target $y$ has minimum taller height $H$ among positive pairs. The set $S=\{i:2h_i\le H\}$ is fixed and pairwise obtuse. Its Gram matrix $G$ has diagonal 2 and nonpositive integral off-diagonal entries. Inside the call $Y$ is the changing target and $p_i=(Y,e_i)$ on $S$. As before, accumulate nonnegative subtractions $Y\gets Y-\sum t_i e_i$ and write the resulting column only at call end. Use the PHASE height check: reject zero or a flip leaving absolute height above $H/2$, normalize the sign and stop at a flip or height at most $31H/32$.

Start with $A=\varnothing$. At selection times $G_A$ is positive semidefinite (PSD) and **$p_A\le0$**. Call the members of $A$ residents. If no label in $S$ is positive, end the call. Otherwise choose a positive outsider $x$ by §2 and perform one admission:

1. While $A\cup\{x\}$ is indefinite, find a connected indefinite witness $K\subseteq A\cup\{x\}$ of size at most ten. **Evict $K\setminus\{x\}$** from $A$, without changing $Y$. Each such deletion is one event. Every witness contains $x$ since $A$ was PSD. Keep the same incoming $x$ until it fits.
2. Insert $x$ in $A$. Fire $x$ once by subtracting $p_x e_x$, and check the height. If the call continues, sort just the new component $J$ containing $x$ to nonpositive pairings. A positive definite (PD) component uses an ordinary finite sort, evaluated in bulk with a final-call replay as in §3. An affine component uses the PHASE fold when $L=-d^Tp_J>0$, and the PHASE fallback if $L\le0$ and a positive label remains. Check the affine endpoint as in PHASE. Here $d$ is the positive primitive null vector of $J$.
3. Return to selection. Only the newly joined component needed attention: deletions preserve sortedness, and all other resident components are orthogonal to $J$.

The incoming vertex has not fired in this admission at the time of the event. Every evicted vertex **has** fired since its last admission. That distinction matters both for the count and for the cost. Multiple events during a single admission have disjoint old members. Pruning itself makes no change to the frame, the heights, or even the pairings. It only changes which labels we will sort together.

Use the following witness selection. With at least five resident neighbors of $x$, choose any five and $x$. The weights 9 at the center and 4 at each leaf give $G_K v\le-\mathbf1$, even with extra edges. Otherwise the tentative graph has maximum degree at most five: a PSD graph has degree at most four. Any indefinite enlargement has a connected witness containing $x$ within distance nine. Test the induced ball and, if indefinite, shrink it by dropping vertices while indefiniteness persists. An inclusion-minimal indefinite set is connected and itself supports weights $1\le v_i\le231$ by the pattern lemma. The algorithm need not compute the weights. The bounded-degree ball has absolute constant size. For a practical test, rebuild the growth vector from all ones on the tentative sparse graph. Keep a queue of negative product entries. Each unit increment updates one graph column with at most five neighbors, and trying to create a 7 certifies indefiniteness. Hence a fresh test with component identification costs $O(n)$, even after deletions. On failure in the degree-bounded case, the growth test restricted to the ball suffices for shrinking it. The weights are never searched. [Pattern lemma](../../../lean/QuiverMutation/UGPattern.lean#L1441) · [Clear-at-7 test](PHASE-PROOF.md#2-the-growth-vector-point-iii)

## 2. Selection and exterior pairings

Group admissions into blocks of $n$ within each call, the last possibly shorter. At block start take a snapshot of all positive labels in $S$. Serve these first, in any order. They stay positive until served: only their own admission can lower their pairing. Fill the block by choosing a positive outsider with the fewest resident neighbors. No pivot needs to know a witness from a previous event.

**Service guarantee.** At any event a positive label must fire within the next $2n$ admissions, including the pending admission, unless the call ends in a height stop. It cannot be lost to exhaustion without firing. In any stretch of $2n$ admissions there are at most $3n$ events, since each removes at least one resident and there are at most $n$ to start. This estimate counts all simultaneous evictions.

**Cost.** Store for each outside label a list of resident neighbors and maintain its degree. Each insertion or deletion can update these lists in $O(n)$ time by scanning one column of $G$ with direct handles for removal. Let $W_i$ be the total subtraction at resident $i$ since admission. Maintain a base vector $b$ of pairings after the contributions of all retired residences. At eviction of $i$ add $-G_{\bullet i}W_i$ to $b$, then remove the entry $W_i$. Thus for $j\notin A$,

$$p_j=b_j-\sum_{i\in A:G_{ji}\ne0}G_{ji}W_i.$$

Within the sparse resident set keep current pairings directly. At a snapshot evaluate all outsiders for $O(n^2)$ once per block. At a snapshot-driven admission the one required exterior value costs $O(n)$. Otherwise bucket outsiders by degree in $O(n)$ and scan by increasing degree until the first positive. If this occurs at degree $r$, the search costs $O(n(1+r))$. The five-neighbor rule makes at least $\lfloor r/5\rfloor$ events before that admission. The search is therefore paid by $O(n)$ per event or admission. An unsuccessful scan costs $O(n^2)$ once per call. There is no dense matrix product after each local sort.

## 3. Endpoint sorting and height safety

On positive definite components, ordinary positive firings terminate and have a unique endpoint, by the finite root count and commuting and three-letter braid diamonds. Firing totals are unique since $G_J$ is invertible. For an affine component at level $-L<0$ the analogous endpoint and its totals are unique by [PHASE-PROOF §4](PHASE-PROOF.md#4-the-rounded-fold). In both cases the sort subtracts a nonnegative integer vector, is a word in the resident reflections and preserves the generated roots in both directions.

Every vertex of $J$ has already fired in this call. Before taking its sort the incoming firing passed the height check. Write $y$ for the target at this instant. Thus

$$\sum_{i\in J}h_i\le H-h(y)<H/32.$$

This is the hypothesis of the [signed affine endpoint lemma](LINEAR-PHASE-BOUND.md#a-signed-affine-endpoint-has-large-pairing). An affine flip $y\mapsto-z$ has $(y,z)\ge2$ and $h(z)<h(y)/2$. The fallback and individual firing estimates of PHASE are unchanged.

**Finite sorts: replay once at a stop.** First compute the PD endpoint off to the side. If its signed height exceeds $31H/32$, commit it. Every intermediate positive firing would have passed the check since the signed height strictly decreases. Otherwise replay from the pre-sort state by ordinary positive firings, stopping at the very first threshold crossing. Such a crossing must occur by uniqueness. Only this final sort of a call can need replay. With bounded degree and a queue of positive labels it costs $O(n^2)$ once per call. This avoids any assumption about the depth of a finite overshoot. [PD firing bound](../../../lean/QuiverMutation/LinN/RootCount.lean#L338)

## 4. Counting local evictions

Use the [height-weighted deficit](LINEAR-PHASE-BOUND.md#a-deficit-measured-in-height-units) for a fixed witness $K$ with weights $v$ and $P(y)=\sum_{i\in K}v_i(y,e_i)$:

$$V(y)=h(y)(4620-P(y)).$$

On valid frames this is positive while the target is at least as tall as $K$. Across every unflipped total subtraction $t$ over a fixed obtuse set containing $K$, it decreases by at least $h(y')\sum_{i\in K}t_i$. A sign change with $(y,z)\ge2$ and $h(z)<h(y)/2$ cannot increase $V$, by imaginary-direction comparison. Close-pair operations are covered by the same deficit lemma.

At an event choose as charge label $j$ an **old** witness member maximizing $W_j$ among the evictees. A resident $i$ started at positive pairing and only subtractions at $i$ itself could lower that pairing. Hence $p_i\ge-2W_i$. Since the entrant has positive pairing, $P(Y)\ge-4620W_j$, whence

$$0<V(Y)\le9240u,\qquad u=h(Y)W_j.$$

All later events charged to this same label, while this witness remains valid, have disjoint residence totals at $j$ starting after this event: the label was evicted and must reenter. Each amount $h(Y_{\rm later})W_j$ is paid in full by the drop in $V$ during that residence, because heights decrease. This includes totals of whole unflipped sorts. Their sum is at most $9240u$ even if the later witnesses differ.

### Sharing height scales across calls

Use the [reference-time construction](LINEAR-PHASE-BOUND.md#grouping-resets-which-share-a-time-horizon) with eviction events in place of resets. For clarity, track slot $\ell$. List calls on it with events. Each event fails at the first outer write changing a witness member or leaving $h_\ell<2\max_{i\in K}h_i$, or after the run. Its reference time $t$ is the start of the last listed call up to and including that write. Group by $(\ell,t)$. An event in that last call is counted before the write. During later calls on the slot through $t$ the earlier witness lies in the shorter set. The slot is above $31H/32$ at every eviction, and no call continues after a flip. The preceding payment argument therefore applies throughout the group.

As before, let $s$ be the earliest call start in a group, $D=\log_2(h_\ell(s)/h_\ell(t))$. An anchor is a member causing failure, or any member for a terminal witness. Write $M=2^{D+1+2\lambda}$, where $\lambda$ is the loss of $\sum_i\log_2 h_i$ from $t$ to the next listed call, and use $M=H_0$ in the last group for the slot. The outer arguments use only minimum taller height, the fixed shorter set, exhaustion, stopping fraction and close-pair division, all unchanged. They give:

- At most $45n^2Z$ outer writes and as many groups, with $\sum D\le n^2Z$ and $\sum\log_2 M\le49n^2Z$.
- Each event's anchor $a$ satisfies $h_\ell(s)/h_a\le M$ and remains fixed through the events of the reference call.
- Splitting each group's event list after every write reducing the tracked slot by a factor at least $32/31$ gives at most $67n^2Z$ segments in all. Between events of one segment every change to the tracked slot uses nonnegative subtractions without sign changes. This includes intervening calls on the same slot, whether or not their events belong to the group.

### A delayed certificate for the new schedule

Number one segment's events $1,\ldots,m$ chronologically, including separate events at the same admission. Put $B=4n$, $c_d=m-dB$ for $0\le d\le9$. A label $i\in K_r$ qualifies at depth $d$ at event $r\le c_d$ if its total coefficient subtracted from the tracked slot **from event $r$ up to just before event $c_d$** is at most $5^d M$. Include all intervening work on the slot. The interval is empty if $r=c_d$. Every anchor qualifies at depth zero by its fixed height and the available target height. Mark the first qualifying event for each label and depth. Leave aside these at most $10n$ events and the last $9B$ events.

At a remaining event $r$, suppose $i\in K_r$ qualifies at depth $d$. It already qualified earlier at the same depth. If it is an old member now, its present residence started after that earlier event, since every old member was evicted and an incoming member did not fire until after pruning. Thus $W_i\le C=5^d M$. In either case $p_i(r)\ge-2C$.

For $d<9$ the pairing at $i$ just before $c_{d+1}$ is at most $C$. Indeed, if positive there, the service guarantee forces a firing of at least that value by the time of $c_d$: there are $4n$ more events of the segment between the cutoffs, whereas $2n$ admissions can account for at most $3n$ events. Exhaustion cannot strand a positive label and a height stop would split the segment. Throughout, $i$ is fixed and belongs to the shorter set whenever the tracked target is reduced.

Between $r$ and $c_{d+1}$ the total loss of pairing at $i$ is at most $2C$ from its own subtractions. Each coefficient at a neighbor $j\in K_r$ adds at least that coefficient, and other contributions are nonnegative. The endpoint bounds $-2C$ and $C$ therefore give a total of at most $5C$ at $j$. This is precisely qualification at depth $d+1$ at the **same event**. Starting at the anchor, connectivity reaches every member in at most nine edges. Thus its charge label has $W_j\le5^9M$ outside at most $46n$ events per segment.

### Totals

Each remaining amount satisfies $(31/32)h_\ell(t)<u\le5^9M h_\ell(s)$, giving at most $24+\log_2 M+D$ dyadic scales. For a fixed group, charge label and scale, the first event pays for at most 18,480 more. Together with the excluded events the count is at most

$$(18481\cdot1130+46\cdot67)n^3Z<2^{25}n^3Z.$$

No witness weights, charges, groups or certificates are needed at run time. Each admission puts one new label in $A$ and every eviction removes at most nine. Thus the number of admissions is at most $n$ per call plus nine per event. There are $O(n^3Z)$ admissions in total. This is why the schedule can afford a linear or near-linear cost per admission, instead of a quadratic cost per reset.

## 5. Computing the sort without replaying its word

Let $m=|J|$. Bounded-size exceptional diagrams use the old routine. For the unbounded families the following are elementary forms of the finite and affine chamber algorithms. The affine nearest-lattice formulas also occur in [Tang, § on affine reduction](https://hexagonmath.org/pdf/2611.00180v2#page=8). The scheduling and amortization below concern when these evaluations are needed.

**Coordinates.** Use the usual Euclidean unit vectors $u_i$ and take $\alpha_i=u_i-u_{i+1}$ on a path. In type $A$ there are $r$ Euclidean coordinates and $r-1$ simple roots, in the sum-zero hyperplane. In type $D$ there are $r$ coordinates and the additional simple root $\alpha_r=u_{r-1}+u_r$. The affine versions add $\alpha_0=-\theta$ with $\theta=u_1-u_r$ or $u_1+u_2$ respectively. These Gram matrices are the cycles and the two-ended forks, with the affine vertex of mark 1. Small diagrams can use constant-size routines. The remaining connected diagrams are finite paths or one-ended forks, or of bounded size, by the [graph classification](STATELESS-DESCENT.md#one-matrix-calculation-for-the-proof).

Use $p$ just after firing the entrant, before the bulk sort. Solve $p_i=\lambda\cdot\alpha_i$ at the finite vertices by running differences and the sum-zero condition or last sum; in the affine case $p_0=-L-\lambda\cdot\theta$. All old resident pairings were nonpositive and the incoming firing raises only its neighbors' pairings. Thus the differences $\lambda_i-\lambda_{i+1}$ are positive at most four times. The coordinate list consists of at most five nondecreasing runs.

**Finite sort.** In type $A$ sort coordinates increasingly. In $D$ sort absolute values decreasingly and make the entries negative except possibly the last, choosing the last sign so the number of sign changes is even. Zeros allow either parity. These are finite reflection words: successive swaps come from the differences, and the last sum reflection followed by a swap permits any pair of sign changes by conjugation. They give all finite pairings nonpositive. Merge the constant number of runs (splitting at zero for absolute values) in $O(m)$ work.

**Affine sort at $L>0$.** Work first with $X=\lambda/L$.

- In $A$ take fractional parts. Their sum $s$ is integral. Subtract 1 from the largest $s$ parts and sort increasingly. The removed integral vector has sum zero, and the residual has range at most 1.
- In $D$ round to nearest integers. If their sum is odd, change one rounding by 1 toward the residual at a coordinate with largest absolute residual (either direction at zero). The removed vector has even sum. The two largest absolute residuals sum to at most 1, since the changed magnitude is one minus the old maximum. Use the finite signed sort.

The lattice of integral combinations of the finite roots is exactly the sum-zero or even-sum lattice, respectively, by successive differences and in $D$ the last sum. Thus subtracting the removed lattice vector times $L$ is the action on the pairings of a [translation word](PHASE-DESCENT.md#why-the-rounding-is-a-legal-word). Scale the sorted residual back by $L$ to get $\lambda'$. It gives nonpositive finite pairings and $q_0=-L-\lambda'\cdot\theta\le0$. Also $\|\lambda'\|_\infty\le L$. By endpoint invariance the resulting pairings $q$ are those of the positive sort.

**Totals.** In PD type solve $G_Jt=p-q$. In affine type set $w_0=0$ and solve the finite deletion for $w_F$ with right side $p_F-q_F$. The actual total is $w+cd$ because the endpoint equations determine it modulo $d$. The norm identity $t^TG_Jt=2p^Tt$ gives

$$c=\frac{p^Tw-w^TG_Jw/2}{L}.$$

This recovers exactly the nonnegative integral total of the positive play. Tree elimination and sparse products take linear work. The rational coordinates, rounding and solves use polynomial bit lengths by the same bounds as [PHASE-PROOF §11](PHASE-PROOF.md#11-arithmetic-operations-and-bit-sizes-item-4-stated-separately). Ordinary comparison sorting gives $O(m\log(2m))$ per affine evaluation and already yields $O(n^4Z\log(2n))$ overall.

## 6. Removing the sorting logarithm

Classify only the unbounded affine families. A sort is **large** when $\|\lambda\|_2^2>256mL^2$. On all other sorts, $\sum_i |X_i|\le16m$. Split each monotone run by the integer part in $A$, or nearest integer in $D$. Each bucket contains a constant number of monotone lists of fractional parts or residual magnitudes (split at zero). Merge those lists inside each bucket. Bucket indices have absolute value $O(m)$, so direct addressing suffices. Merge the nonempty buckets in order of **decreasing absolute index**, one at a time into the running result. An element from bucket $b$ participates in at most $2|b|+2$ merges. The cost is $O(m+\sum_i|X_i|)=O(m)$. The last adjustment in $A$ needs just a rotation; in $D$ reinsert the single changed entry. Use ordinary comparison sorting only for large sorts.

### Large sorts subtract a lot at every vertex

Disregard call-ending sorts for the count; there is at most one per call. For a continuing large sort with total $t$ write $Q=t^TG_Jt$. The changes of finite pairings give $\lambda-\lambda'=\sum_{i\in J}t_i\alpha_i$, where $\alpha_0=-\theta$. Therefore

$$Q=\|\lambda-\lambda'\|_2^2>225mL^2,\qquad -q^Tt=Q/2.$$

The maximum of $t_i/d_i$ is at least $Q/(2L)$ by $q\le0$ and $-q^Td=L$. Along a simple path the sum of squares and Cauchy–Schwarz bound the variation of this ratio by $\sqrt{mQ}$. Hence

$$\min_i t_i\ge Q/(2L)-\sqrt{mQ}>64mL.$$

### Count large sorts by incidence

Repeat the reference-time grouping of §4 **for continuing large sorts only**, using the entire affine support as the tracked set. A slot's listed calls are now those with such a sort. Failure is still at the first change of a member or when the tracked height falls below twice a member's height. The outer proof never used the size or indefiniteness of the support. Thus the same bounds on groups, $D$, $\log_2 M$ and segments hold. In particular every large sort has $64mL<h_\ell(s)/h_a\le M$ by the amount spent at its anchor $a$.

For a fixed group and a fixed label, follow the large sorts containing this label, recording the quantity

$$V_J(Y)=h(Y)\big(8m-(Y,d_J)\big)$$

just after each such sort. It then equals $h(Y)(8m+L)$. The same proof as for the witness deficit applies while the support survives: the null vector is nonnegative with $G_J d_J=0$ and $h(d_J)\le 6mH/2$ at each later call on this slot. Hence $(Y,d_J)<4m$ whenever $h(Y)>31H/32$, by signed height positivity. The imaginary-direction inequality follows using that same positivity on all real roots. Close pairs and flips therefore do not raise the quantity. An unflipped subtraction at an **exterior neighbor** of $J$ decreases it by at least the coefficient there times the resulting height, since its pairing with $d_J$ is at most $-1$.

- **Different consecutive supports.** If the next support $J'$ differs, it intersects $J$ and cannot be contained in it: all proper parts of a connected affine diagram are PD. Some vertex in $J'\setminus J$ touches $J$. The next sort subtracts more than $64m'L'$ there. With endpoint height $h'$, the next recorded value $h'(8m'+L')\le9h'm'L'$ is less than half the previous value by the exterior payment. This works even across segment breaks.
- **Same support within one segment.** The level $L$ cannot increase, since all intervening changes to the slot are nonnegative subtractions. In fact the next large sort on this same support has $L'<L/2$. To see it, expand intervening sorts for the proof into positive firings. The level stays positive through the interval because it ends positive. On the norm-two box $\mathcal B=\{v\in\mathbb Z^J:0\le v\le d_J,\ v^TG_Jv=2\}$, the maximum positive evaluation starts at zero. An inside firing of size $a$ permutes the evaluations except $e_i,d_J-e_i$, changing $a,-L-a$ to $-a,a-L$ at the current level. This cannot increase the maximum. An exterior subtraction adds at most the corresponding level loss to any evaluation. Thus just before the next bulk evaluation the maximum is at most $L-L'$. Each positive finite root $v$ lies in the box: $v-d_J$ has norm 2 and a negative affine coordinate, so is nonpositive. Using both $v$ and $d_J-v$ bounds every absolute finite root evaluation by $L$. In $A$ all differences are bounded by $L$ and the sum is zero; in $D$ both sums and differences are bounded. In either case $\|\lambda_{\rm next}\|_\infty\le L$. If $L'\ge L/2$ this precludes a large sort. [Box argument](GROWTH-DESCENT.md#counting-the-steps-of-a-stretch)

For this label all recorded values are nonincreasing. They start at most $h_\ell(s)(8n+M)$ and end above $(31/32)h_\ell(t)$. So there are $O(\log(2n)+\log M+D)$ support changes. Break at each change or segment boundary. Within a piece the level at least halves per transition, so its number of transitions is at most the base-two log of its first to last level ratio. This ratio is at most $1+8n$ times the ratio of the recorded values, since $L_{\rm last}\ge1$ and heights do not increase. The log value ratios telescope even across pieces. If the group has $s_G$ segments, this gives

$$O\big((\log(2n)+\log M+D+s_G)\log(2n)\big)$$

incidences per label. Summing over groups and $n$ labels gives $O(n^3 Z\log^2(2n))$ incidences, i.e. the sum of sizes of continuing large sorts. The comparison cost is $O(n^3Z\log^3(2n))=O(n^4Z)$.

## 7. Total and cutoffs

There are $O(n^2Z)$ calls, with at most one $O(n^2)$ terminal replay or final sort apiece. The regular work is $O(n)$ per admission or event plus $O(n^2)$ per snapshot. There are $O(n^3Z)$ admissions and events, and at most one snapshot per call plus one per $n$ admissions. The large-sort estimate therefore gives **$O(n^4 Z)$ arithmetic operations**, with the same $O(n^2 Z)$ frame writes. The argument counts operations on integers of polynomial bit length, not individual bit operations.

For arbitrary trials use the following two limits. Reject if an event would take the count beyond $2^{25}n^3Z$, or if committing a continuing large sort would take the sum of such sorts' sizes beyond $4096n^3 Z b^2$, where $b=\lceil\log_2(2n)\rceil$. A failed limit ends this **trial** only. The second limit follows explicitly as follows. Per group and label the log ratio of first to last recorded value is at most $C=D+\log_2 M+5b$. There are at most $s_G+C$ pieces. Counting each first incidence and the subsequent transitions within its piece gives at most $6b(s_G+C)+C$ incidences. Now $\sum_G C\le (50+225b)n^2Z$ and $\sum_G s_G\le67n^2Z$, giving fewer than $4096n^3 Z b^2$ after summing over labels. Both limits therefore preserve every valid trajectory. The last uncommitted sort costs at most $O(n^2)$. Without the incidence counter, comparison sorting with the event limit alone gives the simpler $O(n^4Z\log(2n))$ guarantee.

## 8. Exact checks and scope

- The local eviction schedule recovered the input simple systems in 1,103 valid cases. These comprised 360 signed Hurwitz, 360 affine-string and 360 alternating-reset frames of ranks 3–8 (seed 74841) and 23 dense stars of ranks 8–30. The checks compared the final Euler congruence and height row, the exterior pairing formula and the service delay. There were 7,468 eviction events; 682 left a nonempty resident set. In 360 further arbitrary trials, 44 ended obtuse and 316 triggered local rejection guards. These tests used the [reference outer loop and endpoint routines](phase_check.py#L334) with an in-memory replacement for the call schedule, not an optimized timing implementation.
- Separately, 1,296 coordinate sorts in finite and affine $A,D$ through 54 Euclidean coordinates (seed 87413) gave exactly the reference pairings and coefficient totals. The 648 affine examples included 233 small sorts checked with the bucket merge and 415 large ones checked against $\min t_i>64mL$. On 42 repeated-cycle and 42 intersecting-cycle pairs the large-sort level and potential comparisons held (seed 90541). These last tests prescribe sorted intermediate endpoints and test the fold inequalities, not the global schedule.

The arithmetic bound applies to the changed full-root algorithm, not to the number of individual simple reflections, the first-found adjacent braid rule or the complete mutation-acyclicity decision procedure. The global counting argument and the combined fast implementation have not been formally verified.
