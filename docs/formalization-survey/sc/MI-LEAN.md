# SC: Lean plan for mutation invariance (MI.md §C) — written 2026-12-08 before formalizing

Status of the algebra layer (all in `lean/QuiverMutation/SignCoh/`, sorry-free, builds):
Basic, Series, Group, Ham, Lead, Kappa, Log, Complete, Decomp, LogS, Par, Psi, PsiBij, ThetaBij, CSD (~4100 lines).
Key API: `G B S hS` (subgroup of `(OpFam n)ˣ`), `expG/expU/logG`, `kap f d`, `zeroPart B S hS z g`, `psiR`, `thetaR`,
`ThetaD` (diagonal ψ-data, bijection `thetaD_injective/surjective`), `thetaD_perturb` (any weight `f ≥ 1` on S),
`csd hB` (ThetaD = Σ_k dilogH k), `PsiK hB k`, `Wz hB z`, `Wz_eq_PsiK` (constancy), `PsiK_ne_one`.

Notation: B skew, k fixed, B' := mutate k B (FZ rule = ω(e'_i,e'_j), e'_i = e_i + [B_ki]_+ e_k, e'_k = −e_k; checked).
`Sk := Sall ∖ ray(e_k)`; level `fk a := Σ_{i≠k} a_i` (≥ 1 on Sk); `α(a) := om B (eb k) a = Σ_j B_kj a_j`;
`p⁺(a) := Σ_{i≠k} a_i [B_ki]_+`, `p⁻(a) := Σ_{i≠k} a_i [−B_ki]_+` (so α = p⁺ − p⁻ on transverse coords);
`cone⁺ := {a ∈ Sk : a_k ≤ p⁺(a)}`, `cone⁻ := {a ∈ Sk : a_k ≤ p⁻(a)}` (AddClosed, finite per level).
`Ψ := PsiK hB k`, `g := csd hB`, `A := Ψ⁻¹ g`, `As := g Ψ⁻¹ = Ψ A Ψ⁻¹`.

Files:
1. `MISupp`: `G B ∅ = {1}`; `G B T₁ ∩ G B T₂ = G B (T₁∩T₂)` (support); `conj_mem_pos/neg` (G_{S⁰} normalizes
   G_{S^±}); mono lemmas: for `T ⊆ S`, `x ∈ G B T`: `zeroPart`, `psiR`, `thetaR`, `ThetaD` computed in `T` = in `S`.
2. `MIConj`: `φ expG(h) φ⁻¹ = expG(φ_0 h)` for φ ∈ G (Poisson); `log(Ψ X Ψ⁻¹) = Ψ_0(log X)`;
   `Ψ_0(y^a) = y^a (1+y_k)^{α(a)}` (needs expS(c·log(1+u)) = (1+u)^c); f-versions of BCH-lite/expG_eqUpTo_of
   (DegGe f statements, proof via dsum termwise, simpler than tdeg EqUpTo versions).
3. `MIRel` (one general lemma, used for (B,k) and (B',k)): τ : cone⁺_B → cone⁻_{B'}, τ(a)_i = a_i (i≠k),
   τ(a)_k = p⁺(a) − a_k; additive, ω-preserving (om B a b = om B' τa τb), weights m ↦ m' (m'_k = −m_k,
   m'_i = m_i + m_k[B_ki]_+) with pair m' (τa) = pair m a. `Rel` on cone⁺-supported series: ring hom, wbr/euler
   compatible, `Rel ∘ opExp(ham_B h m) = opExp(ham_B' (Rel h) m') ∘ Rel`. `ρ(Φ) := expG_{B'}(Rel(logG Φ))`:
   group hom G B cone⁺ → G B' cone⁻', U-values `ρ(Φ)_{m'} 1 = Rel(Φ_m 1)`, maps decompositions (z ↦ z∘τ⁻¹),
   parT, psiR, ThetaD: `ThetaD_{B'}(ρx)(τa) = ThetaD_B(x)(a)`.
4. `MIFin`: C1 `As ∈ G B Sk`, `A ∈ G B Sk` (decompose g at z0 = (1,..,0_k,..,1) / −z0, constancy);
   C2 diagonal data: `ThetaD_Sk(A)_a = ThetaD(g)_a` for α(a) ≥ 0, `ThetaD_Sk(As)_a = ThetaD(g)_a` for α(a) ≤ 0
   (cases α>0, α=0 [conj_mem_pos, parT(Ψ⁻¹)=0], α<0);
   C3 **finiteness by cones**: `A ∈ G B cone⁻`, `As ∈ G B cone⁺`. Level induction on `fk`: Zt := expU(x_{<L});
   thetaD_perturb (f = fk) gives x_L = ThetaD(A) − ThetaD(Zt) at level L; α ≥ 0 classes from A, α < 0 classes from As
   via `x_L|_c = (Ψ_0 x)_L|_c · (1+u)^{|α|}` (polynomial multiplication only; support bound a_k ≤ q + j).
   Same lemma for B' gives `Y := Ψ'⁻¹ g' ∈ G B' cone⁻'`, `Y' := g' Ψ'⁻¹ ∈ G B' cone⁺'`.
5. `MIU`: (U) `ρ⁺(As) = Y` (as units, i.e. `Rel(logG As) = logG Y`) by level induction:
   α ≤ 0 classes: ThetaD(As) vs ThetaD(Y) through ρ⁺; α > 0 classes: ThetaD(A) vs ThetaD(Y') through ρ⁻ (the general
   lemma for (B',k), since mutate k B' = B and S(s)-coords = s-coords numerically), plus the class identity
   `Rel⁺((1+u)^α w) = (1+u')^α Rel⁻(w)` (binomial symmetry, α = p⁺ − p⁻).
   Then W-transport: z_k < 0: `Wz B z ≠ 1 → Wz B' (z∘τ⁻¹) ≠ 1`; z_k > 0: via A/Y' and ρ⁻.
6. `Facet`, `Cluster`, `Main` (MI.md §D) with local NZ dualities under H(d).

Lessons: (i) avoid defeq through `coeff a H` for local lambdas (kernel timeouts) — use top-level defs + `coeff_apply`
rewriting; (ii) `Lex (Fin n → Lex (Fin n → ℤ))` needs the explicit `lexLexOrd` instance (Psi.lean);
(iii) proof arguments `(hT : AddClosed T)` that occur only in types must be explicit (not implicit) in helpers.
