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
Started 2026-12-24. Reading inputs.

## Plan
1. Valid.lean + PHASE/LEVICT §0 (descent interface, Z, costs).
2. Paper Alg 8.1 Lean headlines (Paper/, blueprint): trial rows, heights, descent theorem.
3. Cap-free solver (RationalSeven, cap-free README), RUNTIME.md.
4. Write note.

## Log
