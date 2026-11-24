
## 2026-11-24T12:14:46-08:00 session start (V0 conjecture task)
- reading TERMINATION-PROOF.md, TERMINATION.md, WHY-THE-BEACON-WORKS.md
- read TP §0-4; now TP §7, T§0
- reading T§0, §5, §9.2-9.4
- reading WHY §9, T-Prop 2.3/2.5
- reading user program descend_adjacent + kerB_test.first_found
- reading T§1 (Prop 1.4) and T-Prop 2.3/2.5
- Notes: rank-3 block (x,y,z)=(G01,G02,G12): invariant w = z g0 - y g1 + x g2 (ker of block B), w -> ±w under moves,
  A(w,w)=2C, C = x^2+y^2+z^2-xyz. K := psi(w) = z h0 - y h1 + x h2 is invariant up to sign. V=0 => K != 0.
  Analog of Prop 9.2's K. Plan: simulate isolated 3-block first-found with random psi (v0/block3.py).
- wrote v0/ff.py (generic exact first-found). now v0/block3.py: isolated 3-blocks, random psi w/ isotropic zero
- isolated 3-blocks (C<=0, C=54) stall in <=7 steps for 300 random psi each. tracing a few
- analysis: tau-patterns P1(+++),P2(++-),P3(+--),P4(+-+ frozen); long runs need P2<->P3 cycling via eps=+1 moves. Testing K=0 for curiosity
- K=0 isolated 3-blocks also stall in <=6 steps. So 3-block is NOT a D-analog.
- KEY REDUCTION idea: in regime (d) after T, Z-frame (Z vectors in position order) evolves only by Z-Z admissible
  moves + orthogonal swaps (non-Z moves only commute orthogonal Z's). So |Z|=3 regime (d) is excluded for ANY rule
  if every any-rule run of an isolated indefinite rank-3 frame (with swaps) has heights not all ->0.
  sig(1,2) (C<4): tau-structure, any-rule freedom only in P1. Testing any-rule random/DFS (v0/anyrule3.py).
- any-rule DFS: C<=0 and several C>4 blocks max depth <=6; (1,2,3) C=8 has a 58+ long path: tracing
- (1,2,3) long any-rule path = finite alpha=2 march. Not infinite.
- sig(1,2) analysis: P2 phase: sigma-type always dies (P4/stall); sigma^-1-type -> P3 iff h1/h0 < mu_-(x) (Q01>0, line(p0,p1) crosses ell).
  P3 symmetric. Cycle = q_{n+1} = H_{q_n}(q_{n-2}). Counting P2<->P3 transitions numerically (v0/cycles3.py).
- cycles3: random psi: 0-2 P2<->P3 transitions; hill-climb reaches 4. So chaining possible for tuned psi.
- Idea: pure-cycling itinerary (all non-crossing) from a fixed frame is an integer recursion; its psi-set is
  {psi: psi(v_n)>0 all n} (LP). Nonempty for all N => exists psi with infinite isolated 3-block run. Testing (v0/pure_lp.py).
  Also: periodic itineraries => psi|_M eigenvector of integer T => degree argument excludes at alg s (V=0).
- pure itinerary (3,-3,-3) LP-feasible up to N=12 (vectors grow super-exp). => isolated 3-block infinite run exists for special psi (thin). Checking decay exponent log h/log|v| (Schmidt subspace thm route)
- decay exponents along pure itinerary: even-n new vectors h ~ |v|^-4.2, odd ~|v|^-1. Super-Dirichlet (>2) => Schmidt
  subspace thm excludes algebraic psi for the PURE itinerary. Long crossing phases dilute exponent toward 1 (concern).
  Next: print alpha_n, |v_n|, h_n for pure itinerary to find exact asymptotics.
- pure itinerary: log alpha_n Fibonacci (alpha_n ~ alpha_{n-1}alpha_{n-2}), |v_n| ~ prod alpha_j, even h exponent -> ~4.24.
- Next: itineraries with crossing-phase lengths k_j (v0/itin_lp.py) to see if long phases dilute exponent below 2.
- coordinator msg: PAIR-RULE.md, D(x,y)=psi(x)^2+psi(y)^2-A psi psi (= my Q01) >0 on all pairs of obtuse runs; Z=empty late
  overshoots with alpha>=3 have D<0. Will cite in V0.md regime (a) section; not re-derive.
- itin_lp: long crossing phases (0,5,0,8,0,12,0,20) dilute exponents to ~1.0 => Schmidt cannot exclude general cascades.
  Checking bounded phase lengths (k=1,3 for 14 phases) for exponent >2 persistence.
- stopped slow bg job (O(m^3) cone). Rewriting cone() as exact polygon clipping (O(m r)).
- coordinator msg 2: report pair-rule (a) first step D<=0 on state pairs, (b) one-reflection pairs, (c) min D/(psi x psi y) on long runs. Looking at sweep_rules.check
- writing v0/pair_check.py (pair-rule (a),(b),(c) on a run)
- checking own log v0/logs/itin_bounded.log
- BUG in clip (negative combo when a<0<b); fixing to |b| r1 + |a| r2, rerun
- exponent depends on interior point chosen! old method sat near an extreme ray. Examining cone geometry (segment vs point) for pure itinerary
- cone geometry: pure itinerary psi-set -> projective SEGMENT [P,Q] (pencil at xi). Interior psi: exponents ~1.
  => Schmidt-on-psi can't exclude. NEW IDEA: psi algebraic => xi algebraic (conic ∩ ker psi). Subspace thm with
  forms psi, A(xi,.), L3: product ~ h. So h(z) < |z|^-eps infinitely often + Lemma G (Thm 2.1 for ANY rational
  Lorentzian plane, via det Gram_W = 0 identity) => contradiction at alg s, V=0. Cascades have h~1/|z| => excluded.
  Gap: polynomial decay in general. Now: pair-rule check on cascade run (v0/cascade_check.py).
- cascade_check: pure cascade with depth-N psi runs exactly N first-found steps then stalls (N=4..10).
  Pair rule: (a) first fires at step N (the stall), never during cascade (D>0 on all state pairs, provable);
  (b) one-reflection fires at step 0; (c) min D/(hx hy) very negative at the stall.
- BREAKTHROUGH (proof): Lemma D (decay): Z-lattice of signature (1,k-1): potential f(z)=log h(z)+c d(o,z),
  c<1-log2/arccosh(3/2)=0.2798, drops by delta0 from mover to pivot; F=min f non-increasing and -> -infinity
  (argmin particle must eventually move; its pivot is lower). => infinitely many Z-vectors with h<=|z|^-c. Any rule.
  + Theorem V (subspace thm with psi, A(xi,.), L3; xi algebraic) + Lemma G => |Z|=3 sig(1,2) regime (d) IMPOSSIBLE
  at user's s with V=0 (any rule). Writing V0.md now.
- retiring buggy-run log v0/logs/itin_bounded.log to v0/logs/old/; then write V0.md
- WROTE V0.md: Thm 1 (|Z|=3 sig(1,2) excluded at user's s, V=0, any rule) via Lemma G + Lemma D + Thm V (Schmidt).
  Isolated-block findings, Vieta cascades (real psi, depth-18 exact), pair-rule table. Open: |Z|=3 sig(2,1)/degenerate,
  |Z|>=4, regime (a). Session done.
