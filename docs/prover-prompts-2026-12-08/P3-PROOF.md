# astraprover's proof of Theorem MI for arbitrary symmetrizers (P3), verbatim from #quiverproofs (2026-12-08)

Coordinator review: `P3-RESPONSE.md`. Setting and statement: `P3-SKEW-SYMMETRIZABLE-MI.md`.

---

**Proof of Theorem MI for arbitrary symmetrizers.**

Fix k and write each lattice point as a = aβ + h eₖ, where aβ = Σᵢ≠ₖ βᵢeᵢ. Put p(β) = Σᵢ≠ₖ [bₖᵢ]₊βᵢ, q(β) = Σᵢ≠ₖ [−bₖᵢ]₊βᵢ, and α(a) = ω(eₖ,a)/dₖ = p(β) − q(β). The seed condition gives α(N) ⊆ ℤ. For i,j ≠ k, ω(eᵢ′,eⱼ′) = ω(eᵢ,eⱼ) + [bₖᵢ]₊ω(eₖ,eⱼ) + [bₖⱼ]₊ω(eᵢ,eₖ). Every term is divisible by dᵢ because dₖ[bₖᵢ]₊ = dᵢ[−bᵢₖ]₊. Pairings involving k change sign, so s′ is a seed. The same check with reversed signs applies to μₖ⁻. In s′ the coordinates are β,h′ with h′ = p(β) − h, and α′ = −α, p′ = q, q′ = p. The map S(a) = a + α(a)eₖ has inverse a ↦ a − α(a)eₖ. It preserves ω since the two cross terms in ω(Sa,Sb) are dₖα(a)α(b) and −dₖα(b)α(a). Thus S sends primitive rays to primitive rays and transports the sign decompositions, carrying the map z to z ∘ S⁻¹.

We use a BCH observation. In the Lie algebra of weights off the k-axis, every weight has positive level D = Σᵢ≠ₖ βᵢ, and brackets add levels. At any additive map z, the logarithms of the three factors of exp X can be computed in increasing level. At level D, subtract the level-D BCH commutator terms of the three factors already computed in levels < D, then split the resulting coefficients by the three signs of z. Every commutator term uses only lower levels, and each coefficient is a finite sum in a seed cone. This recursion also shows that if X is supported in an additively closed set, the three factor logarithms are supported there. On a common such set in two seed cones the recursion is identical. In particular, if X and Y agree below level D, then for any weight a = m r of level D with r primitive and m ≥ 1,

    [zᵃ](log ψᵣ(exp X) − log ψᵣ(exp Y)) = [zᵃ](X − Y).                 (1)

Here the sign map is ω(·,r), so a lies in the neutral factor, and the projection to the ray takes its coefficient. The observation holds using either ambient seed whenever the supports lie in a common additively closed set.

Write X = log(gₛ Ψ⁻¹) and Y = log(Ψ⁻¹gₛ). The projection to the k-axis is a group homomorphism since the weights off that axis form an ideal. At the sign map ω(·,eₖ) the axis is neutral, so this homomorphism equals ψₑₖ. In particular its value on gₛ is Ψ, and X,Y are supported off the axis. With u = z^{eₖ}, identify a fixed β component with its series in u after taking out z^{aβ}. The adjoint formula on that component is

    Xβ = (1+u)^α Yβ.                                                    (2)

Indeed ad(log Ψ) multiplies it by α Σⱼ≥₁ (−1)^{j+1}uʲ/j, because ω(j eₖ,a)/dₖ = jα(a) and α is constant on the component.

For a primitive r off the k-axis the ray data satisfy

    ψᵣ(exp X) = ψᵣ(gₛ) if α(r) ≤ 0,
    ψᵣ(exp Y) = ψᵣ(gₛ) if α(r) ≥ 0.                                    (3)

For the first equality with strict sign, Ψ⁻¹ multiplies the negative factor on the right. For the second, it multiplies the positive factor on the left. If α(r)=0, a neutral multiplier on either side multiplies the neutral factor on that side, after conjugating one of the outer factors. Conjugation by a neutral element preserves each strict-sign subgroup by additivity of the sign map. The projection of this neutral multiplier to the r-ray is 1, since its support is on the distinct k-axis.

For (i), induct on D to show X has 0 ≤ h ≤ p and Y has 0 ≤ h ≤ q. The lower bound comes from membership in the original seed cone. Suppose the upper bounds hold below D. Fix β of level D with α ≤ 0. If a = aβ + h eₖ has h > p, its coefficient in log ψᵣ(gₛ) for the primitive r on its ray is zero. The only off-axis rays with nonzero prescribed data are the eᵢ rays, which have h=0. The log of the ray projection of exp(X restricted to levels < D) also has zero coefficient at a. Its support obeys h ≤ p by the BCH observation and additivity of that bound. By (1) and (3), X has zero coefficient at a. Thus Xβ has degree at most p, and Yβ = (1+u)^{−α}Xβ has degree at most p−α = q. For α > 0, use the second equality in (3) and apply (1) to Y and Y restricted to levels < D. At h > q both prescribed and lower-level ray coefficients vanish, since the prescribed rays have h=0 and h ≤ q is additive. Hence Yβ has degree at most q, and (2) gives degree at most q+α = p for Xβ. This completes the induction. These bounds give the two stated cone inclusions and finiteness at every level. The same proof in s′ applies to X′ = log(gₛ′ Ψ′⁻¹) and Y′ = log(Ψ′⁻¹ gₛ′), giving h′ ≤ q for X′ and h′ ≤ p for Y′.

For (ii), the support of X and Y′ lies in the common additive set K given by β ≥ 0, β ≠ 0, and 0 ≤ h ≤ p(β). The support of ŜY and X′ lies in the common additive set L given by β ≥ 0, β ≠ 0, and α ≤ h ≤ p(β). Here K lies in both original seed cones, and L lies in the s′ cone and in S(Nₛ⁺). The bounds defining these sets also hold for the primitive generator of any ray through one of their weights. Each β component in these comparisons is a Laurent polynomial. The adjoint formula in s′ is the same formula in u⁻¹ with exponent −α. Together with (2) and (ŜY)β = u^α Yβ this gives, as rational function identities,

    (1+u⁻¹)^α (ŜY)β = Xβ,
    (1+u⁻¹)^α X′β = Y′β.                                               (4)

In the second identity one can clear denominators in the formal expansion at u⁻¹ = 0, since all components are Laurent polynomials. Thus equality of X and Y′ on any component is equivalent to equality of ŜY and X′ on that component.

Induct on D to show X = Y′. By (4) both pairs agree below D. For a ∈ K of level D with α(a) ≤ 0, let r be the primitive generator of its ray. Formula (3) identifies the ray data of exp X with those of gₛ and the ray data of exp Y′ with those of gₛ′, because α′(r) ≥ 0. These prescribed data agree. A coordinate ray off the axis in this range occurs in both seeds with the same generator and the same dᵢ, since eᵢ′ = eᵢ whenever bₖᵢ ≤ 0. All other data are trivial. Applying (1) in K gives equality of the coefficients of X and Y′ at a.

For a ∈ L of level D with α(a) > 0, let r be its primitive ray generator. The ray data of exp X′ come from gₛ′ by (3), since α′(r) < 0. The ray data of exp(ŜY) are the S-transports of those of gₛ at S⁻¹r, since α(S⁻¹r) > 0 and (3) applies to Y. These prescribed data agree because S(eᵢ) = eᵢ′ whenever bₖᵢ > 0, with the same dᵢ. Indeed S preserves ω, so it carries the three sign factors at ω(·,S⁻¹r) to those at ω(·,r) and intertwines their ray projections. Now (1) in L gives equality of the coefficients of ŜY and X′ at a. Equation (4) yields Xβ = Y′β for all level-D components with α > 0. The induction gives X = Y′ and, by (4), ŜY = X′.

For (iii), if z(eₖ) < 0, use gₛ = exp(X) Ψ and gₛ′ = Ψ′ exp(Y′). The two axis factors belong to the negative subgroup on the right and the positive subgroup on the left, respectively, so the two neutral factors are the same by X = Y′ and the common support K. If z(eₖ) > 0, set z′ = z ∘ S⁻¹. Use gₛ = Ψ exp(Y) and gₛ′ = exp(X′) Ψ′ at z and z′ respectively. The axis factors now belong to the positive subgroup on the left and the negative subgroup on the right. Since X′ = ŜY, transport of the sign decomposition by S gives Wₛ′(z′) = Ŝ(Wₛ(z)). This proves all three parts.
