## AUDIT

Scope: descent/REPORT.md, classes/REPORT.md, window/REPORT.md, checked against writeup §§2–7. Theorem M, (H5) and the
cited literature are taken as given. Every proof marked PROVED was read line by line. Independent scripts (no import
of the moonshot code except where that code was itself under test) are in `audit/code/`, outputs in `audit/out/`.

### Verdict table

| Priority | Item | Verdict |
|---|---|---|
| (i) | W(a): rows of C_m sign-coherent with sign ε(θρ^{2m}); Certify(Γ,m) ⟺ θρ^{2m} ∈ G(σ) | CORRECT |
| (i) | W(b): G is a union of open intervals with breakpoints θ_k | CORRECT WITH MINOR GAPS |
| (i) | W(c): some class of Λ(B) has G ≠ ∅, and every rational θ ∈ G (except ≤ n) certifies at m = 0 | CORRECT (modulo Thm M, (H5), Thm D set-up) |
| (i) | "The certificate window, m_0, m_*, sep are unnecessary" | CORRECT for certification. NO-side termination still needs the grid. |
| (ii) | Transport T_x = I + e_x b_x; T = s_{x1}⋯s_{xr}D; c_O = −∏T_v | CORRECT |
| (ii) | Thm 3: one descent at any class of Λ(B), plus one period walk testing all classes (R1) | CORRECT WITH MINOR GAPS |
| (iii) | R2 (≥ n+1 grid values stuck or zero at ONE class ⇒ NO) | CORRECT |
| (iii) | descent agent's n+1 rule: "n+1 impossible outcomes ⇒ σ is not a seed order" | FALSE as stated (counterexample below). Repairable; c9 and c4 verdicts unaffected. |
| (iii) | window agent's caps rule (stuck/zero/nontri/exceeded at ≥ n+1 grid values) | CORRECT WITH MINOR GAPS |
| (iv) | Lemma F, Lemma R, Theorem H′ (steps ≤ Σ(dp(w_a) − 1)) | CORRECT |
| (iv) | Corollary N′_* = n²R_* − n, T(B) ≤ (n(1+β))^{6n⁴} | CORRECT |
| (v) | Candidate branch-and-bound via M_Q = Σ b_ij P_ij | CORRECT (citation numbers off) |
| (vi) | Theorem L (lower bound k/2 on (2,k,k+2)) | CORRECT |
| (vi) | acc.py (accelerated descent): sound, ends at Π_φ at seed orders, iterations ≤ D_0 − n | CORRECT (exact-arithmetic reading) |
| (vi) | Lemma 4: fixed point O_μ = O_{G(ε)}; Thm 2: local formula for λ_+ | CORRECT |
| (vi) | Thm 5 (⇐) | CORRECT. The "(⇒)" direction is conditional on Lemma 5.15, as the report says. |
| (vi) | Normalisation: "θ_{σ1} = 1 exactly", and θ_k = abs(…) | FALSE |
| (vi) | Depth lemma; caps N(Q,σ,θ) | CORRECT (caps are float in the code) |
| — | c9 = (−2,1,0,−1,1,2,−1,2,1,1) is not mutation-acyclic | CORRECT (independently confirmed) |

### (i) Theorem W

**W(a).** Γ comes from (e_a) by moves, so the proof of Thm A (1) gives e_k ∈ W_U·{±γ_j} and c ∈ W_U. The Γ-coordinates of c^m e_k are therefore a real root of the GCM Gram(Γ), and by Kac they are sign-coherent and nonzero. Since λ_± are left eigenvectors, φ_θ(c^m e_k) = ρ^{−m}(θρ^{2m}λ_+(e_k) + λ_−(e_k)). This value is never 0, so θρ^{2m} is never a breakpoint. Only obtuseness is used here; triangularity is needed only for Thm A.
- Test (t3/t3b): 313 YES instances, all ≈1650 classes of Λ(B), about 150,000 (θ,m) pairs. 0 failures.

**W(b).** Correct. "G is unchanged under swaps" holds only up to a positive rescaling θ ↦ aθ, because λ_± are normalised by the first nonzero adjugate row.

**W(c).** The proof is the Thm D completeness argument read through W(a), and it holds.
- At σ_t, a seed order for the pattern of Q_1 = Q_{Σ_{u_1}}, the chamber Γ* is an axis chamber. So θ_1 ∈ G(σ_t).
- Prop descent plus W(a) at m = 0 then give a certificate at every generic rational θ ∈ G. At most n rational θ are non-generic (Lemma transport(c)).
- Lemma swap carries this to the class representative.

Hidden hypothesis: the statement holds only for the **Q_1-seed class**, not for every seed class.
- Counterexample to the report's open question 5 ("does every seed order have G ≠ ∅?"; t4_seed_noG.py, checked exactly with ExactG). Take B_0 = (1,0,1,0,1,1,0,1,0,1), mutate along [4,2,1,3,2,3,1], and get B = (−2,−1,3,0,−1,1,1,−2,0,−1) (YES, not acyclic).
- Its seed order σ = (0,3,2,1,4) lies in Λ(B), with c-vector signs (+,+,−,−,−). But G(σ) = ∅.
- All 10 grid descents end obtuse and triangular, and the walk certifies nothing.
- Positive addendum: combining W(a) with classes Thm 3, for a YES instance a class λ ∈ Λ(B) certifies (for some s, m) **iff** G(λ) ≠ ∅.

**Algorithmic use.** "Descend only at θ ∈ G, certify at m = 0" is sound (Thm A), and complete if at least n+1 distinct rationals of G are dovetailed. A descent at a non-generic θ need not terminate. It does not by itself give a bounded NO procedure:
- the caps of Lemma caps hold only at δ-good u;
- an interval of G may be shorter than 2δ (the report observes lengths of 0.009 periods; δ = 1/(4(2n+1)) periods);
- so NO answers must still come from the grid rules.

The m-bound |m| ≤ n log X_1/(2 log ρ) + 3 holds with the writeup's normalisation (rows of adj(c − ρ^{±1})). With the solver's ρ^{n−1}adj(ρ^{−1} − c) there is an extra factor Λ^{n−1}, which is harmless.

### (ii) Transport, one descent at one class, R1

- **Thm 1, consequences (ii)–(iii), Thm 2: verified entry by entry by hand.** Numerical tests (t5):
  - T_x^T X_O T_x = X_{O′}: 450/450;
  - c_O = −∏T_v: 450/450;
  - flip formula for λ_+: 308/308, to 40 digits;
  - the classes of Λ(B) form exactly one source/sink flip class: 120/120 (t9).
- Each flip acts on the basis as a move: T_x e_u = s_{e_x}e_u when x is a source; T_x^{−1}e_u = s_{e_x}e_u when x is a sink. Together with FN Thm 2.14 and Obs. H1→ℤ (checked in the source), this gives Thm 3(i). Prop descent uses a seed order only through (a), (c) and L e_a ∈ Δ, so Thm 3(ii) holds at every class.
- Test (t3b): at every class of Λ(B) of 313 YES instances, generic descents always ended obtuse and triangular, never stuck, non-triangular or capped.
- **Gap 1 (converse "every obtuse end is an axis chamber").** "Basis of real roots generating W" does not by itself give Δ ⊂ ±ℕΓ. What is needed is e_a ∈ ±W·Γ, and that holds because Γ comes from moves (proof of Thm A (1)).
  - With this, Kac gives Δ ⊂ ±ℕΓ. Then φ is generic, Inv(φ) is finite (Lemma axis(b)), and Dyer gives Γ = Π_φ.
  - Corollary: at a YES instance a non-generic s never ends obtuse. So R1 is valid for any s.
  - The same fix applies to Lemma 4 ("every root is sign-coherent in any obtuse chamber").
- **Gap 2.** "The caps of Lemma 6.14 apply verbatim at λ" is true for (a) and (b). It is not true for the window (c), applied to the transported vectors T e^μ_a: their Γ-coordinates are not bounded by R_1. Use W(a) instead: compute the certifying m for class μ exactly from G(μ).
- **R1 is CORRECT.** A YES instance cannot have an obtuse end whose full-period walk meets a non-triangular chamber, or certifies no class. One of the visited chambers is c^kΓ* for the Q_1-seed class.
- Wording: "passes the sign test (this property is class-invariant)" in Thm 5 is wrong if it refers to the sign test, since the report's own Conjecture U says exactly one class passes. Wild type is class-invariant.

### (iii) n+1 rules

- **R2 (classes): CORRECT.** At a YES instance every class has the transport of Thm 3(i), and a generic s gives an obtuse end, never stuck (Lemma nostuck) and never zero. At most n rational s² are non-generic. A Dynkin or affine B is `unit` at every class, because the companions are congruent.
  - It uses (H5) through Lemma axis(b)/perron(e), and Thm P. It does not use Thm M.
- **Descent agent's rule: FALSE as stated.** It lists "walk without certificate" as an outcome impossible at a seed order, and concludes "σ is not a seed order".
  - In the counterexample above, σ is a seed order and all 2n generic grid values give exactly that outcome. The completeness argument (Thm B′/D) needs the Q_1-pattern seed order.
  - Fix: conclude only "σ is not in the Q_1-seed class", and conclude NO when every class is rejected. Equivalently use R1, which tests all classes.
  - Impact: none. The c9 and c4 rejections in e10_*.out use only "stuck", which is impossible at any generic s at any seed order.
- **Window's caps rule: CORRECT WITH MINOR GAPS.**
  - The cap formula is exactly Thm H′ + dp ≤ ht ≤ φ/h_min + Lemma scale, with h_min ≥ √θ·√|κ|·g_δ at δ-good u(θ). caps.py minimises correctly, using endpoints plus the interior critical point for regular simple roots. √|κ|g_δ is intrinsic to (U, λ_±), so it is constant on a reflection class.
  - Gaps:
    - (a) t5_nocaps.py also counts "tri-noG" (triangular end with G(σ) = ∅) as impossible. That is false at general seed orders (counterexample) and true only at the Q_1-class, by W(c). So the docstring claim "σ is not a seed order of any candidate pattern" is wrong. The final NO verdicts remain valid, and in t8 no rejection needed tri-noG (726 rejected classes rechecked).
    - (b) g_δ and the caps are mpmath floats, so "provably rejected" is modulo rounding, unless an exact version is run.
- **c9 and c4 = NO**, independently confirmed with my own Λ(B), spectral data and descent at 120 digits (t7b). c9: ≥ 17 of 20 rational θ stuck at each of the 5 classes, minimal margin of a stuck decision 8.8·10⁻⁷. c4: ≥ 10 of 20 stuck at each of the 7 classes.

### (iv) Theorem H′ and the T(B) corollary

- **Lemma F (exchange / last-letter) and Lemma R (dihedral rays, Cassini monotonicity, initial segments) are correct as written.**
- Case 1 uses Lemma F with (new γ_i, γ_j) = −α. Case 2 with α ≥ 2 uses Lemma R.
- Case 2 with α = 1 is excluded **only** by the rule "maximise the absolute decrease". The solver's key min(αh_j, 2h_i − αh_j) is exactly that decrease, with ties broken by strict '>', so the rule is satisfied. A different selection rule could break H′: in A_2, the swap α_1 → α_2 keeps D constant.
- Independent test (t5): 897 descents and 6450 steps at classes of Λ(B), with depth computed by Brink–Howlett reduction. D always dropped; max steps/(D_0 − n) = 1.0.
- **Corollary:** correct. It is in fact stronger: ht(w_a) ≤ H_0/h_* ≤ R_*, so D_0 ≤ nR_*. The arithmetic log T ≤ n³L + 5n⁴L + O(log n) ≤ 6n⁴L checks for n ≥ 3, with log m_* ≤ 4n⁴L re-derived from the writeup's definitions. With W(a) the m_* term disappears altogether.

### (v) Candidate branch-and-bound

- M_Q = n − a_1 = Σ_{i<j} b_ij P_ij is elementary: it is the proof of Lemma trace.
- In candidates.py, P_ij = b_ij + Σ_{i<k<j} P_ik b_kj is final when assigned (columns left to right, rows bottom-up), the partial sums are exact lower bounds, and the final filter is the exact Coxeter polynomial. So the enumeration is exhaustive.
- Test (t6): agrees with my brute force (all upper-triangular weights with Σb² ≤ M, my own canonical forms) on 54 of 54 random Coxeter polynomials (n = 3, 4, 5). The input quiver was found every time, with 0 disagreements.
- Citation: with the `\hide{}` blocks of the source removed, Neville's Markov invariant is **Def 3.19** and the formula is **Prop 3.21**, not 3.21/3.23. (The writeup's other [Ne] numbers are consistent with this count.) Neville's Prop 3.21 is the cycle-sum form. The Σ b_ij P_ij form is its proof, P = ΣN^k.

### (vi) Remaining items

- **Theorem L: CORRECT.** Checked symbolically in k (t8_thmL_sym.py):
  - l^+(e_1)/l^+(δ) = k/2 + 2 + √2 and l^−(e_1)/l^−(δ) = k/2 + 2 − √2 (exact division);
  - the signs are as claimed;
  - the adjugate rows are (12 + 8√2)l^±;
  - the sign rule flips λ_−, with χ = −128(17 + 12√2).
  - The forced trajectory was re-derived by hand. The step counts k/2+1 and k/2+3 were reproduced for k ≤ 80 (t2).
  - Bonus: the other two classes of Λ(B) (the rotations) also need ≥ k/2 steps at every grid point. So the lower bound holds for the whole algorithm, not just one order.
- **acc.py: CORRECT.** Macro-steps repeat greedy patterns (i, j, α, e). Admissibility of all r ≤ m − 1 repetitions follows from the checks at r = 0, 1, 2, m − 1, because pairings are quadratic and heights linear in r. Pattern moves are never case-2 with α = 1, so Lemmas F and R give a depth drop of at least 1 per iteration. Termination is "no admissible pair", so Dyer gives Π_φ. The heights are mpmath floats in the experiments.
- **Lemma 4 / cut form, Thm 2: CORRECT.** Lemma 4 is subject to Gap 1.
- **Normalisation formula: FALSE.**
  - The lower-right (n−1)-block of c is c_{U′} (companion on σ_2…σ_n). So before the sign rule, λ_+(e_1) = λ_−(e_1) = f_{U′}(ρ).
  - Hence θ_{σ1} = +1 only when Spectral flips λ_−. At a seed order that happens iff w_1 is transjective; otherwise θ_{σ1} = −1 (no breakpoint).
  - t1: 69 of 269 seed orders have θ_{σ1} = −1, exactly those with regular w_1.
  - Exact example: B = (−206, 13, −2662), σ = (1,0,2), w_1 = (6,5,0), and the solver has lp[0] = lm[0].
  - Correct statement: θ_k = (|κ_−|/|κ_+|)/u(w_k), positive iff w_k is ±transjective (0 mismatches in t1). Drop the absolute value.
  - "s = 1 always gives a zero height" is false for the same reason.
  - gset.py uses the correct definition, so no computation is affected.
- **Depth lemma: CORRECT.** Φ^{±1} is a product of the n simple reflections of the slice chamber (Lemma coxeter(b)), Φ[P′_i] = −[I′_i], dp(vβ) ≤ dp(β) + ℓ(v), and slice levels.

### Recommended fixes

1. **Window, W(c) / descent rule / caps rule.** State explicitly that the class is the Q_1-seed class (Q_1 = Q_{Σ_{u_1}} of Thm B′/D).
   - Delete "walk without certificate" and "tri-noG" from the outcomes "impossible at a seed order".
   - Phrase the rejection as "σ is not in the Q_1-seed class", with NO when all classes are rejected.
   - Add the counterexample, which answers window open question 5 negatively, and the theorem "YES ⇒ (λ certifies ⟺ G(λ) ≠ ∅)".
2. **Classes, Thm 3(ii) converse and Lemma 4.** Insert "e_a ∈ ±W·Γ because Γ comes from moves". For the transported tests, replace the Lemma 6.8 window by W(a) applied to G(μ).
3. **Window, §2 normalisation.** Replace by: θ_{σ1} = ±1 (+1 iff λ_− is flipped; at a seed order iff w_1 is transjective), and θ_k = (|κ_−|/|κ_+|)/u(w_k).
4. **Window, citation.** Change Neville Def 3.21/Prop 3.23 to Def 3.19/Prop 3.21.
5. **If "descend only at θ ∈ G" goes into the solver.** Dovetail at least n+1 rationals of G per class for YES. Keep the 2n+1-grid R2/caps rule (or R1) for NO, since caps need δ-good u.
6. **Make caps.py exact.** Use Q(ρ) arithmetic or interval arithmetic, so that the "exceeded" outcomes are rigorous.

Scripts: alib.py (library), t1_theta1, t2_thmL, t3_classes_W, t4_seed_noG, t5_transport_depth, t6_candidates,
t7_c9, t8_thmL_sym.
