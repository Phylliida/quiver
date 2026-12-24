# ZLINK — from the descent's height bit size Z to the input size (scoping, paper only)

## Goal (coordinator, 2026-12-24)
The simple descents (`descendPh*`, `descendEv*`, `SimpleDesc/`) take `(U, h₀)` with `|h₀| < 2^Z` and are correct on
`Valid U h₀ P` (`SimpleDesc/Valid.lean`); no decider in the library calls them yet. Write a scoping note
`docs/adjacent-descent/simple-poly/ZLINK.md` (no Lean; ≤ ~250 lines) answering:
1. Which decider could call them: the paper's Algorithm 8.1 (`Paper/`, `docs/dyadic-descent/LEAN-PAPER-BLUEPRINT.md`,
   manuscript `~/math/quiver-writeups/ai-writeups/quiver-mutation-acyclicity-in-p/manuscript/final/`) and/or the
   cap-free rational solver (`Plane/Free/RationalSeven.lean`, `docs/dyadic-descent/manuscript/cap-free/`). Match
   interfaces precisely: what are `U`, `h₀`, `P` there (trial rows, slice/simple system Π_φ), is `Valid` exactly what
   those deciders know at the descent's start (check each field against Lean statements), and what replaces their
   current descent's correctness theorem.
2. The resulting `Z` in terms of the input (n, λ = bit size of β): with the paper's heights (Z = O(n⁴λ)?) and with
   the cap-free heights (O(n²λ)?). Quote the Lean theorems that bound them.
3. The resulting end-to-end operation and bit-operation counts (trial rows × descent + rest), e.g. whether
   LEVICT's n⁴Z with cap-free heights gives O(n⁶λ) or O(n⁷λ) operations overall, and what dominates.
4. A Lean plan (files, theorems, rough line counts) for the best option, flagging any missing mathematics.
Read selectively; do not edit any Lean file or any existing doc. Do not read conversation logs/transcripts.

## Current state
DONE 2026-12-24: note written, docs/adjacent-descent/simple-poly/ZLINK.md (247 lines). No Lean touched.

## Plan
1. Valid.lean + PHASE/LEVICT §0 (descent interface, Z, costs).
2. Paper Alg 8.1 Lean headlines (Paper/, blueprint): trial rows, heights, descent theorem.
3. Cap-free solver (RationalSeven, cap-free README), RUNTIME.md.
4. Write note.

## Log
- Read Valid.lean: `Valid U h₀ P` = MoveInv (U+Uᵀ) (col P) ∧ pairwise obtuse ∧ h₀·col P a > 0. Descents:
  `descendEvWK_valid_std` (budgets idle on valid, needs |h₀ j|<2^Z, 1≤Z), `descendEvWKC_cost_le` ≤ 2⁵²n⁴Z ops
  every input; `descendEvW_valid`: not rejected, output cols = col P ∘ σ, E = MtᵀUMt. PHASE:
  `descendPhKL_phaseFuel_valid`, cost `descendPhKLC_cost_le` ≤ 2.7e10 n⁶Z (PhaseCostKMain docstring).
- Paper: Alg 8.1 step 6 runs Alg 5.2 on (U, w_j), j=1..n+1. `HypH U w` (Paper/Descent/Complete.lean:276) =
  ∃ E L ψ>0 real, Paper.IsFrame U E L ∧ w = ±ψL. Match: P = ±L⁻¹ gives pos (w·L⁻¹e_a = ψ_a) and obtuse
  (Pᵀ(U+Uᵀ)P = E+Eᵀ, E Euler). MoveInv(U+Uᵀ, col L⁻¹) ⇔ reflections in cols of L generate W(E): NOT in
  IsFrame; derivable: `frame_reflProd` (Paper/Cert/Certificate.lean:62, product = cox E) + `ST.hurwitz_transitive`
  (ST/Hurwitz.lean:810) + `MoveInv.move`/`moveInv_negate`/`moveInv_comp_perm` + transport. No existing lemma.
  `IsTransport` (AnyClass) carries generation but Setting6 uses `Frames.IsFrame` (no generation).
- Paper Z: thm_6_3_input: |w_j i| ≤ 3𝓗^{4n+6}, 𝓗=(nD)^{2n²}, D=n!(β+2)ⁿ+1; text: log₂𝓗 ≤ 4n³λ, Z=O(n⁴λ).
- Cap-free: heights are real (h=A+F at ρ, ON a wall; zero heights occur) -> no Valid directly. Lean bound
  `sharp_start` (Plane/Free/SharpScale.lean:65): initial heights ≤ 2^{sharpK}·δ, sharpK=27n(n(s+1)+2)=O(n²S).
  Idea: trial rows (paper §6) with cap-free margins: |X_iY_i| = |K11|·|K(E')_ii| ≥ τ⁴ via projection bound
  |κ(v)|≥τ² (short.tex Prop "gap"; cofactor estimate), τ ≥ D^{-8n}, D=2^{n(s+1)+2}; my rough constants:
  p_i ≥ D^{-22n}, Λ ≤ D^{31n}, 𝓜 ≈ D^{54n}, |w| ≤ D^{62n} => Z = O(n²λ). NOT proved; check if Prop gap is in Lean.
  Paper's own Liouville route with sharper 𝓗'=D^{5n} only gives O(n³λ).
- Lean facts: `Correct.bounds` (Plane/Free/Correct.lean:69) = τ² ≤ |massK v| for all real roots (formalized);
  `cofactor`, `space_bounds` (Cofactors.lean). `Zrow_le` (Paper/Time/Arith.lean:156): Zrow ≤ 29n⁴λ.
  thm_8_3: front end ndBill ≤ 2e12 n¹⁵λ³ bits; rowBound ≤ 1e12 n²⁵λ⁴. Bills are bit-cost (mulBill); LEVICT cost
  is unit-op. No `descendEvWK_sound` (every input) exists -> needed. Output E of simple descents not nec.
  unitriangular -> decider must find an acyclic order (relabel) before frame/prop_4_6 soundness.
  Paper soundness: Main/Sound.lean runCore_sound uses prop_5_4 -> frame -> prop_4_6. Completeness:
  Main/Complete.lean:328-360 (thm_6_3 → thm_5_11 → prop_5_4, isConnected_of_frame, indefinite_congr).
- Bits (my analysis, not in notes): on valid inputs all LEVICT numbers O(Z + log D + n log n) bits (columns
  positive roots with height ≤ H₀ ⇒ Π-coords ℓ1 ≤ H₀); PHASE §11 validity-free bound is O(log s + n²Z²).
- Next: write the note. Use thm_6_3_frame (w = ψL' exactly, ψ ≥ 𝓗^{2n+3}) → P = L'^{-1}. PSD branch: |b_ij| ≤ 2
  so λ = O(log n) there (paper proof of Thm 8.3). Sharp-Z sketch constants: p_i ≥ D^{-20n-3}, Λ ≤ D^{25n+8},
  𝓜 ≈ D^{45n+12}, |w| ≤ D^{50n+14}, Z ≈ (50n+14)(n(s+1)+2).
