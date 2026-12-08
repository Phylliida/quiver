# POLY journal (polygon-area invariant, rank 2)

## Goal
INVARIANTS B4 / OBSTRUCTIONS "rank 2 and rank 4": (1) exact statement + referee proof in
`docs/formalization-survey/polyarea/NOTE.md`, literature check; (2) Lean: realization of rank-2 skew B by
z_i in R^2 (det(z_i,z_j)=b_ij), mutation of z and of the angular order, invariance Q'(v')=Q(v) along words;
(3) Lean: Q positive definite on a codim<=1 subspace of ker B; restoring loop transport has <= 1 eigenvalue
(alg. multiplicity, complex) of modulus > 1. Dir `lean/QuiverMutation/PolyArea/`.

## Source statement (prover-logs/improved-gadget-3.txt lines 9011-9232; FLAT-DECIDABILITY.md)
- z'_k = -z_k, z'_i = z_i + [P_ik]_+ z_k; u'_k = S - u_k, S = sum_j [P_kj]_+ u_j (= Tang transport).
- angular order = order of directions of z_i (polygon_check.py: atan2 in (-pi,pi], i.e. Complex.arg).
- Thm 1: Q_{P'}(u') = Q_P(u) for all real kernel columns. Thm 2: rank 2, corank r => Q_P pos. def. on a
  subspace of dim >= r-1. Thm 3: restoring word => #{lambda in Spec(R_w) : |lambda|>1} <= 1 (alg. mult.).
- Source proof of Thm 2 uses planar Brunn-Minkowski (not formalizable cheaply) -> replaced (see Plan).

## Current state
- `PolyArea/Basic.lean` compiles: pdet, sec, `arg_lt_iff_sec`, ang/polyAbil/polyA/polyQ/IsKerZ,
  `sum_potential`, `ang_rot_potential`, `polyA_rot`, `polyA_map`.
- `PolyArea/Indep.lean` compiles: `polyA_indep`/`polyQ_indep` (same det matrix => same form on kernel).
- `PolyArea/Mutation.lean` builds (lake build OK): zmut, rtransZ, `zmut_arg_lt_iff_ne`, `zmut_arg_self`,
  `polyQ_zmut_of_negReal` (core), `polyQ_zmut` (general, via rotation), integer versions `Realizes`,
  `IsKerR`, `rtransport` (= Tang transport on Z-vectors, `rtransport_intCast`), `realizes_gmutate`,
  `isKerR_rtransport`, `polyQ_gmutate`, `zmutSeq`/`rtransportSeq`, `polyQ_gmutateSeq`.
- `PolyArea/NegSD.lean` part 1 compiles: bilinearity, `KS` (supp in S + IsKerZ), `NegSD`,
  `negSD_of_split`, `sym_single`, `negSD_zero`, `negSD_dup`, `negSD_corner`.
- NegSD part 2 done: `polyA_two_support`, `polyA_three_support_nonpos`, `exists_enum`, `negSD_all`
  (strong induction on S), `polyQ_posDef_hyperplane` (Thm 2, functional form).
- `PolyArea/Spectral.lean` compiles: `S_genEigen`, `rootMultiplicity_le_one`, `not_two_real`,
  `exists_re_im` (complex eigenvector -> real invariant pair via finBasis matrix), `not_nonreal`,
  `card_roots_norm_gt_one_le_one` (abstract Thm 3).
- `PolyArea/Realize.lean`: `plucker_of_rank_le_two`, `exists_rat_realization`, `exists_realization`,
  `rank_le_two_of_realizes`, `rank_le_two_iff_realizable`.
- `PolyArea/Theorems.lean`: `kerR`, `polyQ_eq_of_realizes`, `polyQ_posDef_codim_one`,
  `polyQ_posDef_subspace`, `rtransportL`/`rtransportSeqL`/`loopL`, `loopL_mapsTo`, `polyQ_reindex`,
  `polyQ_loopL`, `polyBil`, `loop_card_expanding_le_one`, `loop_card_expanding_le_one_of_rank`.
- `PolyArea/CheckAxioms.lean`: all 21 headline theorems -> [propext, Classical.choice, Quot.sound].
  `lake build QuiverMutation.PolyArea.Theorems QuiverMutation.PolyArea.CheckAxioms` succeeds (2026-12-07).
- `docs/formalization-survey/polyarea/NOTE.md` written: exact statement, referee proof of Thms 0-3,
  Lean map, literature (no hit; closest BBH, Casals Arf, Felikson-Tumarkin, Grabowski gradings, Chen-Li,
  Bavard-Ghys/Thurston signature (1,n-3) for polygon area forms).
- DONE. Not formalized: Markov special case n=3 (only computed in NOTE remark (b)).

## Plan (math, worked out before coding)
Notation: z : ι → ℂ, det z w = z.re*w.im - z.im*w.re, T_ij = [arg z_i < arg z_j] det(z_i,z_j),
A(u) = sum_ij T_ij u_i u_j, Q = sum u^2 - A. K = {u : B u = 0}.
1. Potential lemma: if b_ij (P'_ij - P_ij) = b_ij (f_i - f_j) for all i,j and Bu=0 then
   sum b_ij P'_ij u_i u_j = sum b_ij P_ij u_i u_j. (Since sum b_ij (f_i-f_j)u_iu_j = 0 on ker.)
2. Rotation invariance: arg(cz) = arg c + arg z + 2 pi m(z); [arg cz_i<arg cz_j]-[arg z_i<arg z_j] = m_j - m_i
   for det(z_i,z_j) != 0 -> Q_{cz} = Q_z on K (|c|=1).
3. Upper-triangular h (pos. diag): preserves sector (lower/pos real/upper/neg real) and det sign ->
   preserves arg order exactly. SL2 = rotation * upper triangular (QR) -> Q_{gz}=Q_z; realizations of
   B != 0 differ by SL2 -> Q depends only on B (needed for loops).
4. Mutation: rotate so z_k is a negative real (arg pi). Then order among i,j != k unchanged; old: k last,
   new: k at arg 0. Pointwise: for i,j != k, P'b' - Pb = [a_i<0][a_j>0] a_i a_j (a_i = b_ik);
   row/col k explicit. Algebra with p = sum_{a<0} a_i v_i, q = sum_{a>0} a_j v_j, p+q=0.
5. NegSD (replaces Brunn-Minkowski): for z on a finset S, exists linear phi with
   u in K_S, phi u = 0 -> A(u) <= 0. Induction on |S|:
   - zero vector m: e = delta_m; same-direction pair: e = relation; corner (a,m,c) consecutive in arg
     order with arg c - arg a < pi: e = 3-term relation, A(e) = -b_am b_mc b_ac < 0 and
     Asym(e,u) = -2 sum e_i h_i(u) = 0 for u in K, u_m = 0 (h_i = det(z_i, p_i), p_i = sum_{arg_j<arg_i} u_j z_j).
     phi(u) := phi'(u - (u_m/e_m) e).
   - |S| >= 5 distinct args: corner at s2 or s4 (else arg s5 - arg s1 >= 2pi). |S| <= 3: phi = u_{s1},
     2-supported kernel vectors have A = 0. |S| = 4 no interior corner: phi = u_{s2}, 3-support formula
     A(u) b_ik = -b_ij b_jk u_j^2 with signs from args.
6. Spectral: R preserves Q, Q pos def on ker phi. Non-real lambda with |lambda|>1 -> 2-dim invariant U
   (span x, Rx), Q|U=0 by 2x2 det argument; real roots: distinct -> eigenvectors; repeated -> eigenspace
   dim>=2 or Jordan chain (needs charpoly multiplicity lemma). Check Mathlib support first.

## Log
- 2026-12-07: read COMMON.md, sources (FLAT-DECIDABILITY, polygon_check.py, prover log lines 8995-9234).
  Note: a stray tool call tried to post to channel #general and failed ("not in #general"); no effect.
- 2026-12-07: Basic, Indep, Mutation, NegSD, Spectral, Realize, Theorems, CheckAxioms written and built.
  Design decisions: angular order = Complex.arg (faithful to atan2 in polygon_check.py); kernel = pdet-
  kernel (IsKerZ) = B-kernel (IsKerR) under realization; Brunn-Minkowski replaced by corner cutting;
  limits in Thm 3 replaced by algebra (genEigenspace finrank = multiplicity, complex eigenvector -> real
  invariant pair). Loop map includes relabelling sigma (sigma = 1: restoring word).
