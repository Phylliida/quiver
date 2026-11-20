# M6 journal (noncrossing mutation, CanMutate = [ST, L 4.18])

## 2026-11-20 — start
- Read BLUEPRINT (status, §1, §2.4 B/C, §4, §5 M6, risk 2), PROGRESS (M1–M5 + advice for M6),
  descent.md §2/§5, [ST] main.tex L 4.18 (l. 852–918) and L 6.1/6.3 (l. 1040–1085).
- Next: read ST/Noncrossing.lean and Mutation.lean signatures; plan file layout.

## Plan (after reading Noncrossing.lean, Mutation.lean)
Math check of L 4.18 done on paper (all noncrossing pair checks are immediate from the M4 `_of_one`
lemmas, `ext_lmutD_lmutD_of`, `ext_*_self_eq_zero`, `ext_*D_eq_zero`, shift lemmas; no relative
positions needed). The real work: ordering + permutation bookkeeping.
- `passSet V i := univ.filter (j ≠ i ∧ if s_i = 0 then ext(V i, V j, 1) ≠ 0 else ext(V j, V i, 1) ≠ 0)`.
- Ordering, generic: `exists_isExcSeq_sep` — given an exceptional order and sets S, T with no
  ReflTransGen precedence path T ⇝ S, get an exceptional order with S before T (potential
  `[reachable from T]·m + τ⁻¹`, `acyclic_of_lt`, `exists_isExcSeq_of_acyclic`).
- No path: L2 (paths from negatives stay negative, NC3), L4 (same-sign path = reversed
  homExtArrow path, NC1/NC2), then cycle i → b ⇝ l → i (3a) / i → l ⇝ j → i (3b) contradicts
  `IsExcSeq.homExt_acyclic` (transported along τ with TransGen.lift).
  3a: S = J, T = {l ≠ i, l ∉ J, Ext^•(V i, V l) ≠ 0} (= J_3). 3b: S = {l ∉ J', Ext^•(V l, V i) ≠ 0}, T = J'.
- Exc order of ncMut: 3a `lmut_block` with p = σ⁻¹ i, q = sup' (insert i J) σ⁻¹, perm σ * cycleIcc p q;
  3b `rmut_block` with p = inf', q = σ⁻¹ i, perm σ * (cycleIcc p q)⁻¹. Then `of_X_eq`.
- Classes: for j ≠ i, (ncMut V i j).cls = c_j + E • c_i with E = ext(V i,V j,1) (3a) / ext(V j,V i,1)
  (3b), and pos(ε ω(c_i,c_j)) = E (εω = E − d, d ≥ 0, E ≠ 0 → d = 0).
- hskew/hup NOT needed for IsNoncrossing.ncMut (deviation: drop them).

## Progress
- Part 1 compiles (defs, simp facts, passSet table, `exists_isExcSeq_sep`, `homExt_acyclic`,
  chain lemmas, `pair_of_ext_ne_zero`, `exists_order_pos/neg`). Note: `obtain … := f ?_` then
  bullets misbehaved ("no goals"); use `suffices` instead.
- Next: part 2 (exc order of ncMut via lmut_block/rmut_block + cycleIcc, shifts, ext checks,
  main thm, classes, real roots).
- Part 2 compiles (lake env lean, no warnings): `exists_isExcSeq_ncMut_pos/neg`, `ncMut_s_pos/neg`,
  `ext_ncMut_pos/neg`, **`IsNoncrossing.ncMut` done** (663 lines so far).
- Next: part 3 classes (`pos_omega_pos/neg`, `cls_ncMut_of_ne_pos/neg`, `cls_ncMut`,
  `isRealRoot_ncMut`), then lake build + axioms + PROGRESS.
- Part 3 compiles; `lake build QuiverMutation.ST.CanMutate` OK, no ST warnings; axioms of all main
  decls = [propext, Classical.choice, Quot.sound]; Literature/Weyl/NZ/TheoremA/Certificate/SeedOrder/
  IgusaSchiffler not in closure. **Milestone complete (~830 lines).**
- Pitfall: inside `namespace IsNoncrossing` (after the theorem exists) `ncMut V i` resolves to the
  theorem `IsNoncrossing.ncMut`; write `ST.ncMut`.
- Next: add `cls_ncMut_self`, review file, PROGRESS.md section.
- Added `cls_ncMut_self`; refactored ω-sign proofs with `pos_eq_natCast` (no long lines). Final:
  824 lines, lake build clean, 49 decls all standard axioms. Next: PROGRESS.md M6 section.
- PROGRESS.md M6 section appended (definitions, final statements, interface, deviations, notes for
  M7/M12b). DONE.
