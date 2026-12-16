# Removing the counters from the on-wall algorithm

Working proof and prototype, not Lean-verified. The [v6.1 paper](../manuscript/v6.1/main.pdf) and its [solver](../manuscript/v6.1/plane.py) are unchanged. The two variants here use the same selector, exact height, crossings, and acceptance test. They differ in how they exclude an infinite sequence of restarts on a **negative** input.

| [Prototype](uncapped.py) | What is checked | Guarantee argued here |
|---|---|---|
| `--box` | v6.1's bound on stored **coordinates** | Polynomial bit time; no step, pair-history, round or quotient counter |
| default | Invariants on height-sorted subsets, only at epoch entry | Halting on every input without the coordinate bound either; no polynomial estimate here on negative inputs |

For the polynomial-time paper I'd use the first variant. The second gives a stopping proof independent of §7's large constants. Neither needs to count sweeps. Trace counters are purely diagnostic.

```sh
# From this directory; uses sibling files in this checkout. Python 3.10+, stdlib.
python3 -I -B uncapped.py --upper --trace 12,-10,2
python3 -I -B uncapped.py --upper --trace --box 12,-10,2
python3 -I -B uncapped.py --upper --trace 2,-2,1,-1,-1,0,-1,-2,0,0,1,0,0,2,-2
python3 -I -B check.py --full
```

The last quiver is rejected by the default solver **before its first sweep**: the four lowest labels have negative energy as defined below. For the triangle both modes do two stationary crossings, divide with quotient 5 and accept. In Python, call `uncapped.decide(B, box=True)` or `uncapped.decide(B)`.

## 1. Within an epoch: a local test instead of a counter

Keep the ordinary v6.1 requirements, including nonincreasing nonnegative heights, the restrictions on ties and frozen labels, and rejection on a blocked route. Delete the limit on completed sweeps (or in Python, the set of previously selected pairs). Add just this test:

> If an ordinary reflection needs a sign reversal, reject unless it at least halves the taller height.

Here “ordinary” excludes the compressed contact-two division. Write the heights as $a\le b$ and the contact as $c>0$. On a valid frame the new test never fails: a sign reversal outside division requires $c\ge3$ and $a>0$. The weak dihedral gap $a^2+b^2\ge cab$ (v6.1 §6, by continuity from a positive functional) gives $b>2a$ and $ca-b\le a^2/b<b/4$. The code tests just $2(ca-b)\le b$, a linear comparison. Division already leaves both outputs at most $b-a<b/2$.

**Why no input can now loop in one epoch.** These statements refer to any run that has not rejected; a frame is no longer assumed. Write $r_x,r_y$ for the recorded heights of the shorter and taller labels at a crossing. If a positive crossing does not restart, it is an ordinary subtraction with $b-ca>r_y/2\ge b/2$. Consequently

$$r_x\le 2a\le 2ca < b \le r_y.$$

This includes $a=0$: a zero present without a restart had reference zero. Hence only the later priority can change. The contact after the subtraction is $-c$.

For clarity, the remaining argument is the barrier proof of §6, now valid even on negative inputs. For selected priorities $i<j$, all priorities earlier than $j$ are mutually obtuse. Until interruption, the traveller has zero contact with intermediate labels earlier than $j$: use this obtuseness if $i$ travels, nearest choice if $j$ travels, and rejection on a negative crossing in either case. All later intermediates can only be changed by the traveller, not vice versa. Thus an uninterrupted sweep must send $i$ past $j$, changing $j$ but no earlier priority. The next target priority cannot decrease.

If $i,j$ were the first repeated completed pair, the target between those meetings would always be $j$. Ignore all later priorities. After the first meeting, $i,j$ are adjacent in this projection. An intermediate pivot nonorthogonal to $i$ cannot get past $i$. Coming from the other side of $j$ it would be trapped between them until crossing $j$ again, an earlier repetition. Thus all intervening pivots are orthogonal to $i$. They cannot change its negative pairing with $j$, ruling out the second meeting. So $\binom n2$ is a **consequence**, not an instruction. This reasoning needs no assertion that a required route is always open on a negative input.

## 2. Insertion and division do not need iteration limits

* **Semidefinite insertion.** Just before *each* insertion, including the replacement after a block, check that the old part $H$ is acyclic and $C=2I-|B_H|$ is positive definite. Reject otherwise. Appendix B of v6.1 proves these conditions on positive inputs, including after the change of reservation. On every input surviving these tests, source moves on $H$ preserve $C$. There are finitely many nonnegative integral vectors $v$ with $v^TCv=2$. For the insertion row $z$, the number of these with $zv>0$ decreases by one per firing: the associated reflection permutes the positive roots except the fired simple, which changes sign. Preparatory moves at zero preserve the count and strictly clear ancestors. The polynomial root count of Appendix B still applies. No round counter is needed. Keep the guard on arrow weights and the single change of reserved vertex; these are not timeouts.
* **Division.** At an eligible contact two the checks give $0<d=b-a<a$. Double an integer until its product with $d$ exceeds $a$, then bisect. This always finds $\lfloor a/d\rfloor$, including when the remainder is zero. No maximum quotient is needed. In `--box` mode even a proposed update subsequently rejected costs polynomially many bits: before it, $a,b$ are algebraic integers with polynomial bit bounds in every embedding, by the stored-column bound and §8. If all conjugates of $a,b$ have modulus at most $T\ge1$, the norm gives $d\ge(2T)^{1-n}$. Thus $a/d\le T(2T)^{n-1}$; the number of doublings and bisections is polynomial. This argument does not assume the proposed columns pass the box check.

With `--box`, §8's argument bounding positive halvings now proves the overall polynomial estimate just as before. In particular the total number of epochs is not tested. Without the box the following additional argument is needed.

## 3. Across epochs: no coordinate cap either

Adapt the inverse-Euler and path tests in [round 5, R5.1](../../adjacent-descent/PROVER-INSIGHTS.md) and [the earlier structural solver](../../STOPPING-CONDITION.md). The differences here are exact zeros, simultaneous two-column divisions, and the use of the barrier instead of an analysis of infinite sequences with no small heights.

At the start of each epoch, consider the prefixes $S$ of the labels sorted by increasing current height. Skip singletons and all-zero prefixes. In **physical slot order** within $S$, form the restricted Euler matrix $E$ and height row $h$. Let

$$k=|S|,\quad P=E^{-1},\quad b=k-\operatorname{tr}(PE^T),\qquad \mathcal E=hPh^T.$$

Require $b\ge0$. Set $m=\lfloor\sqrt b\rfloor$, $w=m(1+m)^{k-2}$. Require

$$0<\mathcal E\le \sum_i h_i^2+w\sum_{i<j}h_ih_j. \tag{1}$$

These tests use only the current configuration. In particular the right side of (1) changes with the state; it is not an input-size cutoff.

### Why the tests are necessary

On a positive instance, use §6's completion to make all current columns positive, with the true height nonnegative on the entire positive cone. We first show that for **any sublist** there are a unimodular nonnegative integral matrix $C$ and a strictly upper triangular nonnegative integral matrix $N$ such that

$$E=C^T(I-N)C,\qquad h=dC,\qquad d\ge0.$$

Here is a way to get this fact without a separate theorem on wide subcategories. This is for the proof only.

1. Bring the chosen terms together at the front by adjacent exchanges, always keeping the chosen vector and reflecting the term it passes. Correct signs on the other terms to keep the full basis positive. The sublist is unchanged, and the full Euler matrix remains upper unitriangular.
2. Use the sum of simple coordinates in the chosen completion as an auxiliary, strictly positive integer height. If a positive contact remains within the sublist, the shorter endpoint has a nonnegative route to the taller one by the proof of §6's route lemma applied to this full positive basis. That proof works with any strictly positive functional. Pass the zero contacts until reaching the first positive neighbor. Reflect the taller of this adjacent pair in the shorter and orient it positively. The gap lemma gives a strict drop: $0<|b'-ca'|<b'$ for shorter/taller auxiliary heights $a',b'$, since $ca'\le b'+a'^2/b'<2b'$ and a root cannot have zero auxiliary height. The total auxiliary height decreases. Repeat until obtuse. No bound on the duration of this auxiliary construction is needed.
3. The new sublist has Euler matrix $I-N$; its **actual** heights $d$ are nonnegative, possibly zero. Reverse its exchanges to express the original sublist in this basis. Each original column is a real root of the acyclic system $I-N$ (closure under signed reflections); its coordinates therefore have one sign. They cannot be nonpositive, because the auxiliary heights of both lists are strictly positive. This gives the claimed $C$, whose **columns** record the original terms. No positivity of the actual height on frozen roots was used.

Write $P_0=(I-N)^{-1}$. By congruence, $\mathcal E=dP_0d^T$ and $b=\operatorname{tr}(P_0N^T)\ge \sum N_{ij}^2$. As $P_0=I+N+\cdots+N^{k-1}$, its diagonal is one and its off-diagonal entries count weighted increasing paths. Each is at most $w$ by summing over subsets of the at most $k-2$ interior vertices. Since $C$ is invertible, some permutation selects a positive entry in every column and every row. Thus the entries of $d$ are bounded by those of $h$ after a permutation. As $h\ne0$, also $d\ne0$, proving (1).

### Why infinite restarts are impossible

Assume an infinite run. Section 1 forces infinitely many restarts. Label heights are nonnegative and nonincreasing. Let $Z$ be the labels whose limiting height is zero, **including the permanently frozen labels**. Some label triggers infinitely many restarts and so tends to zero without ever reaching it. Thus $Z$ contains a still-positive height at every late epoch. Eventually $Z$ is a height prefix, since every other label is bounded away from zero.

Its integral span eventually stops changing. Indeed, across the limiting height gap a positive contact can only use the small vector as pivot, leaving it unchanged; division across the gap is impossible once the large height exceeds twice the small one. Zero-contact swaps change positions, not vectors. Internal changes are unimodular, including divisions, and changes wholly outside $Z$ do nothing to it. So between late states the restricted data change only by

$$E\longmapsto T^TET,\qquad h\longmapsto hT,\qquad T\in\mathrm{GL}_{|Z|}(\mathbb Z).$$

Both $b$ and $\mathcal E$ are therefore constant on this prefix. For a singleton, the sole height is constant up to sign, impossible. Otherwise (1) bounds a **fixed positive** number by an expression tending to zero, since $w$ is fixed and all heights in $Z$ tend to zero. Contradiction.

This proves termination in the uncapped mode, not a polynomial bound on the time until the separation occurs. On a valid input the original coordinate bounds still hold as theorems, even without checking them. In either mode no new rejection applies on a valid frame and the unchanged acceptance criteria still certify YES.

## Checks

[check.py](check.py) tests both modes against the original v6.1 code, checks exchange replay, and compares the accepted traces. The full run covers 1,000 cyclic triples with a rank-three oracle, 2,818 positive anchor/tie trials, all 15,625 labelled rank-four inputs of magnitude at most two, and 320 seeded rank 5–8 inputs. The last two batches also compare with the supplied v1 solver. Local tests exercise the new rejection conditions and a quotient above $2^{300}$. Shared code means the differential tests are not independent proofs.
