# PAPC journal — Paper §6 (Computing heights)

## Goal
Formalize every statement of §6 of draft 4 ("Recognizing mutation-acyclic quivers in polynomial time") in
`lean/QuiverMutation/Paper/Heights/`: def (6.1) K(U), Lemma 6.1, text after 6.1, §6.2 constants D, 𝓗 and
Lemma 6.2 (a)(b)(c), §6.3 ρ̂, δ̂, t_j, 𝓜 and interval claims, Theorem 6.3 (incl. |w_j| ≤ 3𝓗^{4n+6}),
Example 6.4 (∀ m ≥ 1, plus the four m = 2 rows). Deliver `Index.lean`, `CheckAxioms.lean`.
(§7 is also PAPC per blueprint, but this task is §6 only.)

## Current state (2026-12-18, ~15:10)
DONE, all built, `CheckAxioms.lean` clean (propext, Classical.choice, Quot.sound only), no sorry.
Build: `lake build QuiverMutation.Paper.Heights.CheckAxioms`. 15 files, 2464 lines.
Files: Defs, Rows, SizesA, SizesC, SizesM, Trial, Frame, Thm63, Thm63Main, Thm63Final, Setting, Text, Example64,
Index, CheckAxioms.
Headlines: text_6_0, lemma_6_1 (+KU_formula, rows_explicit), text_6_1, text_6_2_bits, lemma_6_2_a/b/c
(+lemma_6_2_c_frame), text_6_2_sign, text_6_3, text_6_3_round, thm_6_3, thm_6_3_bits, thm_6_3_input,
exists_free, hypH_of_free, ex_6_4, ex_6_4_rows.

Example 6.4's "all four trial rows lead the descent to a frame" DONE for m = 2 (ExampleDescent.lean,
ex_6_4_descent: explicit frames + decide real-root chains + PAPA thm_5_11/prop_5_4). FALSE for general m: authors'
descent.py fails on nearest-rounded scale-1 trial rows from m = 50 (j = 4, w = (673,-85502,83812), "nonpositive
height"); 1745/4000 fail for m ≤ 1000; floor roundings fail from m = 16. Reported to main. Also the §6.2 remark "approximations of ρ by bisection with Sturm sequences … polynomial time" (cost claim,
belongs to §8 cost model).

## Design notes
- Setting6 U Q L := IsUnitri U ∧ Standing Q ∧ Frames.IsFrame U Q L (frame with E = companion Q connected, G_E
  indefinite). text_6_0 derives it (and ρ = largest root of f_U) from thm_4_8 for B connected, mutation-acyclic,
  S indefinite and o extending U_*. thm_6_3_input = Theorem 6.3 in that input setting.
- β: hypothesis |U_ij| ≤ β off-diagonal (implied by |B_ij| ≤ β: companionAt_abs_le).
- HypH: PAPA's `Paper.HypH` (Paper/Descent/Complete.lean); my earlier local def removed.
- Lemma 6.2(a) proofs differ from the paper's (statement same): roots via library eigenvalue bound n(1+β)ⁿ < D,
  arrows via Trace.sum_sq_le_trace + |tr c_U| ≤ n(1+β)ⁿ; adjugate bound via n!cⁿ (not (n-1)!c^{n-1}); all fit 𝓗.
- Lemma 6.2(c) K(E'): stated for every simple basis f and every ordering π of it (gram (companion Q) (f ∘ π)).
  adj M(ρ): polynomial MPoly with (-t)^{-e} ↦ (-H)^e, H = -divX f (ρ'H(ρ') = 1), palindromic |1/ρ'| ≤ D.
- Theorem 6.3 proof: my Λ = 2D²𝓗^{2n+2} (paper 2nD²𝓗^{2n+2}); frame (PᵀEP, P⁻¹L) from section frame in topological
  order (frame_of_secFrame), L'⁻¹ = L⁻¹W = U⁻¹(NL)ᵀE'.
- Bits: size(w) ≤ 2 + (4n+6)·2n²·(n+1)·S, S = size n + size β + 2; size D ≤ (n+1)S+1, size 𝓗 ≤ 2n²(n+1)S+1.
- Example 6.4 for all m : ℕ (Lm_frame is ℕ-indexed); can't import Order/Example49 because of Qm name clash
  (PAPA Cert/Intro vs PAPB Order/Example44) — reported to main. ρ = ex35ρ; q = 1 since (aL)₁ = (bL)₁ = -1.

## Plan for the optional descent claim (m = 2)
Explicit HypH for each row: j=1: basis f=(-e1, e2+2e1, e3) (u ∈ (1,ρ)), ψ = w1 W2 F = (96,10,96) > 0;
j=2..4: Ex 3.5 basis (3,2,0),(-2,-1,0),(4,2,1) (u ∈ (ρ,ρ²)), e.g. ψ(w2) = (83,103,82). Frame E'' = gram in topological
order, L'' = (F P)⁻¹ L_2; real roots via SkewUG.rootTestCS_iff_cartan + decide. Then PAPA thm_5_11 + Sound
(Outputs → IsFrame U (WᵀUW) W⁻¹).

## Log
- 2026-12-18 start; read COMMON, blueprint, heights.tex, appendix proofs, coxeter.tex, cert/descent defs.
- Defs, Rows (Lemma 6.1 via library Plane.kernel_transport / residue_pos), SizesA/C/M (Lemma 6.2), Trial (§6.3),
  Frame/Thm63/Thm63Main/Thm63Final (Thm 6.3), Setting (input form), Text (sign/rounding remarks), Example64.
- Lesson: `have hS := h6.stand` makes `toSD hS` ≠ `toSD h6.stand` syntactically; keep h6.stand inside terms.
- Lesson: never let nlinarith/positivity/whnf see `Hn 3 β` with numeral n (timeouts); abstract via lemmas.
- Messages: told main about Qm/Qm_skew clash and HypH switch; Ex 6.4 scale-1 claim false for general m.
- Coordinator fixed heights.tex ("For m = 2, already with the scale 𝓜 = 1 …"); ex_6_4_descent matches. FINISHED.

## HANDOFF
All §6 headlines done (see Index.lean), incl. ex_6_4_descent (m = 2). Paper issue reported: scale-1 claim of Ex 6.4
false for general m. Not formalized: §6.2 remark on bisection/Sturm sequences/polynomial time (cost claim, §8).
