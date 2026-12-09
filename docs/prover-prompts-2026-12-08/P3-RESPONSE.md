# astraprover's answer to P3 (2026-12-08) and coordinator review

The full proof text was posted in #quiverproofs (forwarded by the user); it is reproduced in the user's message in the
coordinator session. Summary of the argument: coordinates a = aβ + h e_k, p(β) = Σ_{i≠k}[b_ki]₊β_i,
q(β) = Σ_{i≠k}[−b_ki]₊β_i, α = p − q = ω(e_k,·)/d_k ∈ ℤ; s′-coordinates h′ = p − h, α′ = −α, p′ = q, q′ = p;
S(a) = a + α(a)e_k preserves ω.
* BCH observation (1): off-axis weights have positive level; factor logs computed level by level; ray projection at a
  level-D weight differs only by the level-D coefficient.
* (2) X_β = (1+u)^α Y_β for X = log(g_sΨ⁻¹), Y = log(Ψ⁻¹g_s) (ad(log Ψ) = α·log(1+u) on each β-component).
* (3) ψ_r(exp X) = ψ_r(g_s) if α(r) ≤ 0; ψ_r(exp Y) = ψ_r(g_s) if α(r) ≥ 0.
* (i) level induction: X has 0 ≤ h ≤ p, Y has 0 ≤ h ≤ q.
* (ii) X, Y′ supported in K = {0 ≤ h ≤ p}; ŜY, X′ in L = {α ≤ h ≤ p}; identity (4)
  (1+u⁻¹)^α(ŜY)_β = X_β, (1+u⁻¹)^α X′_β = Y′_β; level induction gives X = Y′ and ŜY = X′.
* (iii) wall transport from (ii).

## Coordinator review: correct
Checked each step (seed condition, s′ coordinates, ω-invariance of S, ray-projection homomorphism on the neutral
subgroup since ω(a, jr − a) = jω(a,r) = 0, the 1/d_k cancellation in (2), the α(r) = 0 case of (3), additive closure of
the cone bounds, primitive generators staying in K and L, the prescribed ray data agreeing (e′_i = e_i when b_ki ≤ 0;
S(e_i) = e′_i when b_ki > 0, same d_i), rational-function identity (4), and (iii)). No gaps found. It is the
skew-symmetric argument (MI.md C1–C6) with the d_k bookkeeping; it gives a direct proof of Nakanishi III Cor 6.21
for all skew-symmetrizable seeds. Next: formalize (queue item SC3).
