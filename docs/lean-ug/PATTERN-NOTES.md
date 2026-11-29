# Pattern lemma formalization: progress notes

File: `lean/QuiverMutation/UGPattern.lean`. Build: `lake env lean QuiverMutation/UGPattern.lean` (after
`lake build QuiverMutation.UGStrategy`).

## Design (decided 2026-11-28)
* `MinK A K`: GCM, K not PSD, proper subsets PSD, no small witness set inside K. Main lemma `MinK → False`.
* Patterns: generated Lean data (B, w, edge list E) from witvecs.json; `PatOK` checked by `decide`;
  generic `pat_false`; one `no_<pattern>` lemma per pattern with explicit vertices + Nodup + edge hyps.
* Paths/rays as functions `ℕ → ι` (not lists) with index bounds.
* Deviation from plan (simplification, same math): NO global "K has no cycle" step. Cycles only arise
  (a) as a ray returning to b (lollipop) and (b) as coincidences in the D~ case; each comes with a pendant
  and is killed by the cycle+pendant lemma. Tripod disjointness never needs acyclicity.
* Tripod PSD: uniform u = beta - s_i*k on arm i (k = position, k = 0 is b), conditions
  s_i(a_i+1) <= beta <= s_0+s_1+s_2.

## Progress
* Pattern section (17 patterns, decide-checked, no_<P> lemmas) compiles. Generator: scratchpad gen/genpat.py (copy kept in notes below if needed).
* u-lemma (psd_of_u), closure, Au_eq (unit-weight (Au)_i formula), MinK.nonempty compile.
* Steps 1-4 (w2, simple, deg_le4, deg_le3), psd_nbr, exists_branch, nd_tac macro compile.
* Path/Ray structures, cyc_pend (C3..C8 / T126), ray_end (maximal ray via induction on K.card - a), lollipop compile. Next: D~ section (DConf, swapx/swapy/rev symmetries, x_off, xy_ne, x_leaf, dt_false).
* D~ section through x_leaf compiles (swapx/swapy/rev, x_on, x_off, y_off, xy_ne, xx_nadj, xy_nadj, x_nadj_path, x_leaf with Dt1-4 / T126). Next: dt_false (closure + u), tripod.
* dt_false (D~ case: closure + u = 2 on path, 1 on x,y) compiles. psd_list helper. Next: tripod (TConf, perm, disj, closure, tri_psd, sorted cases) then assembly.
* Tripod infrastructure compiles: TConf, perm, on_ray, b_nbr, disj (strong induction), pos_eq, inj_iff, closure_eq, psd_false (u = beta - s_i k). Next: sorted_false, tri_false, minK_false, pattern_lemma, ug_strategy_uncond.
* sorted_false, tri_false, minK_false, pattern_lemma COMPILE (no sorry). Next: ug_strategy_uncond + #print axioms.
* DONE (2026-11-28): `ug_strategy_uncond` compiles; `lake build QuiverMutation.UGPattern` succeeds.
  `#print axioms` for `pattern_lemma` and `ug_strategy_uncond`: [propext, Classical.choice, Quot.sound].
  File length 1481 lines, no sorry/axiom/native_decide. Full file check ~23 s.

## Deviations from PATTERN-PLAN.md (none change a statement; no error found in the plan's math)
1. Plan step 5 (global "K has no cycle", with closure K = V(c) and chord argument) is NOT formalized; it
   is unnecessary. Cycles are only ever met (a) as a maximal ray from b returning to b (`lollipop`: the
   third neighbour of b is a pendant) and (b) as coincidences in the D~ case (x_i = q_d, x_i = y_j,
   x_i ~ y_j; x1 ~ x2 is C3+pend directly). Each is killed by `cyc_pend` (C3..C8+pend, or T(1,2,6) for
   length >= 9). Tripod disjointness (plan step 9) does not use acyclicity.
2. Tripod: T(1,2,6) is used when a2 >= 2 and a3 >= 6 (plan: a2 = 2; same case split overall).
3. Tripod PSD vectors written uniformly as u = beta - s_i*k at position k on arm i (k = 0 is b), with
   (beta; s) = (2;1,1,0), (6;3,2,1), (4;2,1,1), (3;1,1,1) for (1,1,c), (1,2,c<=5), (1,3,3), (2,2,2):
   identical to the plan's vectors. Side conditions s_i(a_i+1) <= beta <= s_0+s_1+s_2.
4. Ray maximality by induction on K.card - a (instead of Nat.findGreatest).

## Map of the file
patterns (generated from witvecs.json: B, w, edge list E, `PatOK` by decide, `no_<P>`), `pat_false`
(transfer) -> `psd_of_u` (u-lemma, over R) -> `closure` -> `Au_eq`, `psd_nbr`, `psd_list` -> `w2`, `simple`
(weights) -> `deg_le4`, `deg_le3` (stars) -> `exists_branch` -> `Path`, `cyc_pend`, `Ray`, `ray_end`,
`lollipop` -> `DConf` (+ swapx/swapy/rev) ... `dt_false` -> `TConf` ... `psd_false`, `sorted_false`,
`tri_false` -> `minK_false` -> `pattern_lemma` -> `ug_strategy_uncond`.
