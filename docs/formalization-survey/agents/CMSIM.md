# CMSIM journal

## Goal
P6 theorem (docs/prover-prompts-2026-12-08/P6-PROOF.md) in Lean, dir `lean/QuiverMutation/CounterSim/`.
For every counter machine M: computable C ↦ B(C), N ≤ 5m+930s+239, all-even, skew;
(i) MutEquiv (B C) (B C_*) ↔ halts; (ii) distance = 368·T(C); (iii) trace extraction; (iv) memory (later).

## Current state
Session 1 (2026-12-12). Built: Machine.lean (defs, UWalk.haltsIn), Lift.lean (uniform split,
enc, BrD tests, Lemma 1 = BrD.tval_enc), Branch.lean (brD, tv/dsp/Fm, Fm_enc, exists_Fm_of_lstep),
Gates.lean (Legal (7), Lemma 4 = blocks_of_legal, Lemma 2 = gate_word_AB/BA).
SiteMove.lean DONE: Phi, corr_pair, Msite (physical labels + flips), smove_Msite (formula (6),
needs W skew), fireList_Msite (pairwise non-adjacent list), fireList_dbl (mirror: W unchanged).
Next: Construction.lean (E, rows, B) with local sites LSite = Fin 3 × Fin 4 ⊕ Fin 11
(signals (g,pos); others k=0..10 = paper sites 13..23), then GateAlgebra.lean (Lemmas 3, 5).

## Plan
(1) machine defs + Lemma 1 + Lemma 2 + state splitting §1.1
(2) construction §2 as Lean defs
(3) §3 upper bound
(4) §4 extraction
(5) §5 Lemma 9 + Lemma 4

## Log
- 2026-12-12 session 1: start; surveying library (Basic, ReflClass, Tang/GMat, Tang/Normalize, ConnMut).

## Architecture (decided session 1)
- Uniform state split: lifted states `LState s = Option (Fin s × Bool)` (none = HALT^0); every branch
  q^e → p^{!e} (or → HALT). Branches `Br s = Option (Fin s × Bool × Bool)` (none = global dummy;
  INC states' second slot = dummy). J = 4s+1 always ⇒ N = 5(46J+m+2s+1)+4 = 5m+930s+239 exactly.
  ≥ 2 gates always (needed in Lemma 9).
- Coordinates `Coord = Fin m ⊕ LState s`. Gates `Br × Bool` (false=A). Sites `(Gate × Fin 23) ⊕ Coord`.
- KEY ABSTRACTION (physical labels, no permutations): single-copy matrix `Msite E s x y Y` on
  `S × Bool ⊕ O`: principal s_a s_b σ_γ σ_ν E_ab, mixed (o,(a,γ)) = x_o a + s_a σ_γ y_o a, outside Y.
  Site move at a (mutate (a,0),(a,1)) ↦ Msite E (s flipped at a) x' y' (Y + drift), with (6):
  x'_a=-x_a, y'_a=y_a, x'_b=x_b+|E_ab|x_a, y'_b=y_b+E_ab Φ(x_a,y_a)  (y-update independent of s!).
- Doubled system = single-copy system over sites Bool × S with E' = diag(E,-E), rows (x,-x),(y,-y),
  guard = extra outside row with zero mixed entries. Drift of + gate cancels drift of - gate.
- Lower bound chain: rowGcd ⇒ π fixes outside; normalize (full vector, LOCAL copy with length bound)
  ⇒ no outside letters; guard parity; cross-copy block stays 0 ⇒ split W=W+ ++ W-; π maps copies to
  copies (B_* copies connected, cross block 0); per copy: normalize_strict + pairing induction
  (invariant: fixed involution m on copy, opposite principal rows, equal v; uses crit_pair /
  pull_last) ⇒ pair word; marker supports invariant ⇒ m = physical mates; markers ⇒ π = sign perm,
  copy exchange impossible ⇒ exact (x,y) target. Then single-copy (x,y) site-word analysis:
  syllable normal form (push-reduce), Lemma 9, Lemma 4, Lemma 2/3/5 ⇒ valid walk, 184 letters/word.
- Machine graph lemma: undirected walk (with stutters) of length n from C to C_* ⇒ HaltsIn C t, t ≤ n.

## Construction design (session 1)
- LSite = Fin 3 × Fin 4 ⊕ Fin 11. h: sig 1; oth [1,1,2,1,1,2,2,1,1,2,26]. c: sig 1, oth k<10: 1, k=10: -1.
  v: sig f_pos, oth0 1, oth1 -1, else 0. l: oth 2,3 χη; 4,5 τη; 6,7 2ρη; 8,9 2εη (η by parity).
- D: D(sig(g,p),oth0)=D(oth0,sig)=-2f_p; D(oth0,oth0)=22; D(oth1,oth1)=-2; phase diag -2 on
  {4,5} if same type, {6,7} if partners, {8,9} always; R bordered by row sums at oth10.
- canon i j := (A,B) or (same type ∧ brIdx i < brIdx j). E(i,x)(j,y) = σ·L if canon, else -(σ·L)^T.
- σ: oth-oth +1; one signal: alt(pos) (+,-,+,-); sig-sig same type +1; A_r→B_t group g→g':
  g'=0: U(λ_rg, sgn b)[p][q]; g'=1: U(λ_rg, b - sgn b); g'=2: +1, b = ℓ_rg(d_t).
- readout: E(i,x)(ro a) = H h_x · (if i=B_t, x=sig(0,p), d_t a ≠ 0 then -d_t(a) w_p else 1).
- Rows: O = Option (Fin 3 ⊕ Site) (none = guard; inl 0/1/2 = data/ctrl/phase; inr a = marker a).
  scales g = 2(1+26j), data j=1, ctrl 2, phase 3, marker 4+idx(a).
- brIdx none=0, some(q,e,k)=1+4q+2e+k (< J=4s+1); coordIdx inl i=i, inr none=m, inr some(q,e)=m+1+2q+e.

## HANDOFF (2026-12-12, paused by coordinator for harness restart)
State: 7 files in lean/QuiverMutation/CounterSim/ (1761 lines), ALL BUILD, no sorry/native_decide:
Machine, Lift, Branch, Gates, SiteMove, Local, Construction. No CheckAxioms.lean yet (create it next).
- Construction.lean (just completed, builds): Site/Row/Vtx types, brIdx (+injective), canon
  (+asymm/total), Lmag, bco, sgnC, Egg, sgnR, Esite (+Esite_skew), xrow, yrow, lIdx/coordIdx/siteIdx/
  rowIdx, gsc, Xs, Ys, Wg (+skew), flipS, Bst, Bmat. NOTE: needed explicit instances
  `instDecEqGL`, `instDecEqSite` (DecidableEq (Site m s) is NOT found by inferInstance — synth fails).
- Local.lean: all local identities proved by `decide` (fast, ~15 s): R_c, R_v, R_l, hc_zero, hv_zero,
  hl_eq, abs_Rl_le, Rl_symm, hl_pos, Dl_diag_ll, Umat_col/row (4), abs_Umat, sum_fv, sum_wv_fv,
  alt_group_zero.
NEXT STEP: GateAlgebra.lean = Lemma 3 + Lemma 5 in the form
  fireList (dblList (gateList i)) (Bst M z u N) = Bst M z' u' (tog N i)   [Legal N i],
  (z',u') = gstep (M.tv) (M.dsp) per (1). Via fireList_dbl reduce to
  (a) fireF U (flipS N) = flipS (tog N i); (b) fireX (Esite M) U (Xs N) = Xs (tog N i) (Lemma 3);
  (c) fireY (Esite M) U (Xs N) (Ys M z u) = Ys M z' u' (Lemma 5). Needed helper lemmas:
  |Egg i j x y| = Lmag i j x y (i≠j; Lmag ≥ H-22 > 0, |sgnC|=1 needs λ, sgn b, b - sgn b ∈ {-1,0,1},
  i.e. |ℓ_rg(d_t)| ≤ 2 and d_t entries ∈ {-1,0,1}); tog lemmas for eps/chi/tau/rho;
  Phi_of_unit for data row; gateList i := lsites.map (inl (i,·)) with explicit lsites list
  (Nodup + complete by decide). Detailed case analysis of the sums is in this journal's design notes
  and P6-PROOF §3.2–3.3 (A_r→B_t uses Umat_col; B_t→A_r uses Umat_row; readout uses sum_wv_fv;
  nonsignal receivers use alt_group_zero; same type uses sum_fv).
Then: Upper.lean (compile run, 368 letters/step), then lower bound per Architecture section.

## Session 2 (2026-12-12, after restart)
- Created CheckAxioms.lean (all headlines: only propext/Classical.choice/Quot.sound).
- GateBasics.lean: lsites/gateList/sum_gate; tog lemmas (eps/chi/tau/rho); lam_cases, abs_dsp_le,
  abs_ell_le, abs_bco_le; abs_sgnC, Lmag_pos/symm, abs_Egg, abs_sgnR, Esite_gate_self.
  NOTE: needed `instDecEqLSite` explicit instance too.
- GateAlgebra.lean: **Lemma 3** = fireX_xrow (per-row lemmas fireX_data/ctrl/phase via generic
  fireX_self/other/ro); **Lemma 5** = fireY_yrow (grp lemmas grp_AB/BA/same/nonsig/ro; sum_phi_data;
  fireY_data_A/B).
- Upper.lean: wordOf/gmutateSeq_wordOf, fireX_Xs/fireY_Ys (scaling), gate_fire (92 letters),
  gates_fire, blockWord (368 letters), block_word, **upper_bound**: HaltsIn C T → ∃ ks,
  |ks| = 368 T ∧ gmutateSeq ks (Bmat M C) = Bmat M terminal (identity relabelling).
- Perf lessons: never `simp` goals containing `(gateList i).toFinset` membership (whnf timeout) — use
  split_ifs / mem_gateList; avoid `congr 1` on big Msite terms (use funext + rw or congrArg₂).
NEXT: lower bound. Order: (L1) local normalize with length bound (copy of Tang.normalize adding
|ks'| ≤ |ks|); (L2) Lemma 7 row gcds ⇒ π fixes outside+guard; guard/outside-letter elimination;
(L3) components; (L4) Lemma 8 pairing; (L5) single-copy (x,y) site-word analysis: syllables,
Lemma 9, Lemma 4 ⇒ walk. Consider doing (L5) first (pure combinatorics on x-rows, self-contained).
