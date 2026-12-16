# Arithmetic in the paper: a route through v4

My proposal is to keep the **decision theorem** and its geometric proof legible without any precision constants, then give the **sharper rational-operation theorem** as a quantitative refinement. The [post-order route](index.html#tab=list&part=cost&goal=rationalrun&read=rationalrun&route=orbit.published.dual.brtbridge.pivots.latepoint.gamefree.rawK.seedtail) uses the implementation argument in the collaborator’s [cap-free addendum](../manuscript/cap-free/main.pdf) with the discontinuous weight estimate. The [common-point variant](index.html#tab=list&part=cost&goal=rationalrun&read=rationalrun&route=orbit.published.dual.brtbridge.pivots.earlypoint.gamefree.rawK.seedtail) makes one more simplification at the expense of a larger precision bound. Neither changes the rejection conditions.

## What goes where

1. **Keep the sign-test and frame arguments.** The existence proof uses an arbitrary witnessing mutation word and a large Coxeter translate, but neither is found by the solver. This matters when counting operations. The proof of termination for the local rules is separate from the choice of an efficient scheduling policy.
2. **Count first with ideal signs.** Start at `radscale` and `heightcap`. Back substitution controls the root through the actual triangular matrix, and the mass check at the anchor gives its own normalization lower bound. These work on surviving negative trials too. The triangular bound is only available *after* checking the selected order and determinant.
3. **Pay for searches.** In `probelevels`, current height levels pay for the binary length of a quotient. The reference levels play a different role: they count restarts. Treat the last unsuccessful proposal separately. This gives the cached count in `cachedcount` before specifying how to realize a sign.
4. **Bound the operand sizes along the ideal run.** `weightjump` and `storedwidth` use a single product potential. A pivot below the protected height cannot itself be changed. Its cheap weight keeps all contributions from these pivots affordable, even if the pivot height is zero. Control a rejected ordinary proposal from the old integral columns, not an unverified new projection.
5. **Decide all comparisons by rational arithmetic.** `querypoly` puts every possible test in a uniform polynomial family. `isocost` handles the input, including isolation and multiplicity. `decode` is an exact sign statement, not permission to perturb ties. In `rationalrun`, a putative first divergent decision would still have the same integer history and hence the very same bounded query polynomial. Decode its sign to rule out the divergence. Preserve the exact rational residual when updating the cache.
6. **Include the other branch.** `fastgame` covers semidefinite inputs, including the retry and failed preflight. `ratmain` sums the component estimates. This last step is essential: the descent account is not the whole algorithm.

## A check worth showing in the text

At the double-arrow chain's spectral root $r=3+2\sqrt2$, the quadratic $t^2-6t+1$ vanishes. At the ninth midpoint refinement $5969/1024$ of the interval $[5,6]$, its residual is **positive**, $4001/1048576$. At the same point $6t-35$ has residual $-26/1024$.

Both test polynomials have coefficient norm at most 41. The other conjugate lies between zero and one, so each nonzero value at $r$ has modulus at least $1/41$. Their derivatives on this interval have absolute value at most six. The error bound $6/1024<1/164$ now allows a zero cut at $1/82$. One comparison decodes to zero, the other to a negative sign. The [interactive example](index.html#tab=map&goal=zeroquery&read=zeroquery) lets you see why just taking the sign of the approximation fails.

## What to claim about verification

The [scalar audit](index.html#tab=list&part=meter&goal=flatscope&read=flatscope) and [sample audit](index.html#tab=list&part=sample&goal=sampleaudit&read=sampleaudit) answer different questions. The former measures the cost of the descent in a fixed scalar tariff. The latter counts disagreements with exact signs and proves there are none on the formal reduction. The first theorem is not about bit costs. The second is not a speed theorem. Neither audits the pre-order use of the rational sample.

For a shorter publication proof of P, choose **Short · cited** or **Short · trace** in the Runtime panel and omit the quantitative refinement. These routes still include operand width and rejected-query estimates. The original [v3 atlas](../proof-map-v3/index.html) is unchanged.
