# Proof atlas v2 · mathematical changes

[Open v2](index.html) · [v1, unchanged](../proof-map/index.html) · [local descent and the separate insertion proof](SPLIT.md)

This is a different argument for the same projection checks, not a new stopping policy or a reduced view of the old graph. The reference executable is `../stop-free/projected.py --simple`. All of the inferences below are in the paper graph. The new proof is a working argument; the separate Lean route proves the same threshold by a different estimate.

## 1. Derive the two rows without constructing projectors

[Two rows from one adjugate](index.html#tab=map&goal=rawK&read=rawK&route=orbit.published.opp.brtbridge.pivots.etrule.gamefree.rawK) → [the computed height](index.html#tab=map&goal=kernel&read=kernel&route=orbit.published.opp.brtbridge.pivots.etrule.gamefree.rawK)

For the upper unitriangular matrix V put $c=-V^{-1}V^\top$ and let $r>1$ be the simple largest real root of the characteristic polynomial. The same matrix used by the implementation is

$$K=-V^\top\operatorname{adj}(V+rV^\top)V=-\operatorname{adj}(rI-c)^\top V.$$

In the right-hand expression the adjugate before transposition is $u\lambda$, with $cu=ru$ and $\lambda c=r\lambda$. The entire computation is $K=-\lambda^\top u^\top V$. Isometry of $c$ gives $u^\top V c=r^{-1}u^\top V$. Thus a column of $K$, transposed, is expanding; a row is contracting. Use a nonzero diagonal interaction at $j$, and set $q=|K_{jj}|$, $A=K_{\bullet j}^\top$, $F=\operatorname{sgn}(K_{jj})K_{j\bullet}$. The two-by-two minors give $A^\top F=qK$. The height is $A+F$ and the mass is $A(v)F(v)/q$.

This is an identity about the rank-one adjugate, not a choice of normalization for two computed eigenvectors. The left-hand expression also makes covariance under unimodular congruence immediate. A separate determinant-derivative argument fixes the sign in the hidden basis. The triangle's metric and area interpretation remains available under **Derive the two rows → Spectral projectors**. The separate claim explaining the arrow pairing in rank three still depends on the projection identity.

## 2. One chamber; two kinds of vectors

[Full subgraph to the common threshold](index.html#tab=map&goal=onebound&read=onebound&route=orbit.published.opp.brtbridge.pivots.etrule.gamefree.rawK). The key implication is **not** that the algorithm chooses a height away from walls. Its exact on-wall height is unchanged.

In adjugate normalization $\kappa(v)=-(av)(bv)$, with $a\Phi=ra$ and $b\Phi=r^{-1}b$. Write $p=1+r$, $\epsilon=(r-1)/p$, $m_*=2^{1-n}$. The diagonal cofactors of the hidden pencil lie in $[m_*,p^{n-1}]$. The partial-row excess argument from the formal grid proof bounds any positive $a_i$ below by $\epsilon r^{-n-1}\eta_i$, and any positive $-b_i$ by $\epsilon r^{-n}\xi_i$. These estimates hold in each reflected simple system.

1. **Fix the chamber once** (`onegap`). Choose $\log u$ at the midpoint of a longest complementary interval among the wall levels modulo $2\log r$. In its positive simple basis, every simple has normalized height under $H=(a-ub)/\sqrt u$ at least

   $$d=\frac{\epsilon\sqrt{m_*}}{n r^{n+1/2}}.$$

   Indeed, a timelike simple gives at least $2\sqrt{a_i(-b_i)}$ by AM–GM, to which both directional estimates apply. A spacelike simple gives at least $\sqrt{m_*}\log(r)/n$ by the log distance to its wall. Nonvanishing of both coordinates was proved earlier, without quantitative estimates.

2. **Specify the common hypothesis** (`onesign`). Call a nonzero integral vector solid when each of its Weyl translates has one sign. Real roots are solid. So are the differences $\Delta=w-v$ at contact two: otherwise some translate of $v-j\Delta$ would have mixed signs for large $j$, impossible on the full real-root string. For the argument it suffices that all Coxeter translates have one sign in this one chamber.

3. **Vary just one integer** (`orbitbound`). Put $x=|av|/\sqrt u$ and $y=\sqrt u\,|bv|$. For every integer $k$,

   $$d\le |H(\Phi^kv)|\le r^kx+r^{-k}y.$$

   The lower inequality uses one sign and integrality, not a comparison of the two summands on the right. The tails force $x,y>0$. Choose $k$ with $1/r\le r^{2k}x/y\le r$. Dividing the squared upper bound by $xy$ gives at most $r+2+1/r$. Therefore

   $$|\kappa(v)|\ge\frac{rd^2}{(1+r)^2}=\frac{(r-1)^2 2^{1-n}}{n^2r^{2n}(1+r)^4}.$$

   The denominator here has $r^{2n}$ rather than the $r^{2n+1}$ in the original displayed balancing estimate for the same cofactor floor. This is a slightly better constant, not a runtime improvement.

4. **Restore the sign** (`onebound`). Since $p^2/r\ge4$, the last lower bound dominates $\tau^2$, where $\tau=(r-1)/p^{2n+2}$. The estimate so far is on an absolute value. But $\kappa(v-j\Delta)$ is a quadratic bounded below along the whole string by $-p^{n-1}$, by the spacelike cofactor estimate on real roots. Its leading coefficient $\kappa(\Delta)$ is nonnegative. The common floor excludes zero, so the pre-division test has the required positive sign.

The proofs of the cofactor bound, the current estimate, the wall theorem, the string and the two tails remain actual prerequisites. The new deduction combines the fixed gap from the original paper with the partial-current, solidity and quadratic arguments from the formal grid route. It does not select a different chamber per root, nor need a separate wall argument for the division direction.

## 3. Precision in the dependency graph

- The sink basis calculation is now a single shared lemma for the clock and signed-order arguments. The kernel switch uses one forward and one backward solve.
- Acceptance uses a reversed certificate and the passing sign test. It does not depend on completeness of the order search. The converse has the trial, legal sweeps and the selected guards as premises.
- The runtime route makes three previously compressed steps visible: algebraic size estimates on arbitrary trials (`arithscale`), a transient-width recurrence (`widthstep`) and the explicit sign-oracle inputs (`bill`). Important on a NO: the bound for an accepted multiplier need not hold for a failed proposal. The actual pretest bounds the probes before quotient search. The auxiliary height H is not an input to that search.
- The separate semidefinite proof by Seven still uses only 16 cards. The new spectral proofs do not enter it. The prefix-only alternatives still give fixed-rank conclusions only.

## 4. What was verified

The newer formal snapshot contains `QuiverMutation.Plane.Free.projected_in_P`. It combines the correctness of the particular uncapped scheduled solver with an all-skew-input polynomial bound on its weighted tick count. Setting $Z=n+\operatorname{size}(\max|B|)+3$, the theorem `projectedC_cost` proves $CZ^{211}$, with $C\le3^{212}$, and the headline bound is $Z^{423}$. The proof includes failed trials. This is not the guarded degree-67 ledger, not a count of machine instructions, not a verification of Python, and not a verification of every alternate proof in this atlas. `Audit.lean` checks nine endpoints, all with only Lean’s standard axioms. The full embedded closure of `Free.projected_in_P` has 6,958 project declarations across 298 project modules, plus 4,116 direct external dependencies.

`check-orbit.py` exercises the new formulas over exact quadratic rings, including multiple reflected bases. On 19 weighted stars the checks covered 77 changes of basis, 4,247 real roots and 2,830 contact-two differences. Both equal largest gaps on each star were tested in the appropriate bases; in one gap the unreflected simple list would give the wrong signs. These are sanity checks, not proof of the universal statements.
