# M11 journal (descent lemma research spike)

2026-11-19 start. Read BLUEPRINT (all), journal, PROGRESS, blueprint-journal, M1-journal.
Plan:
1. Think about the math: descent lemma for size = sum |c_ij|; alternatives (g-vector potentials,
   torsion classes, mutation towards a "source" via the Coxeter element, Hubery's lambda),
   literature routes (connectivity of the exchange graph of c-vectors / support tau-tilting /
   2-term silting connectivity for hereditary algebras).
2. Numerics in scratchpad: reproduce Appendix B; test variants.
3. Write descent.md.
- Numerics (scratchpad m11/): f_lambda = sum_a |<lambda,c_a>| descends for random lambda>0 (0/23.8k
  failures). Since f_lambda(t) = <lambda, r(t)>, r(t) = sum_a |c_a| (row sums of |C|), this suggests
  componentwise descent: CONFIRMED numerically (0/49k): exists k with r(mu_k t) <= r(t), != .
  Even stronger TERMWISE descent holds (0/23.8k): exists k s.t. every |c'_a| <= |c_a| componentwise.
  Termwise k: if c_k>0 (X): no positive J2 terms, all negative J2 terms N shrink (mono X^h->N or small
  kernel); if c_k<0 (N[-1]): no negative J2 terms (Ext^1(N_j,N)=0), positive X with Hom(X,N)!=0 shrink.
  Euclid-like. Torsion view: negative terms = lower-cover labels in T, positive = upper labels in F.
- Next: mine data for a rule choosing k (python, from classes; Hom/Ext determined by chi + L4.1).
- KEY FINDINGS (numerics + proofs on paper):
  * admissible k := J2(k) nonempty and all of opposite sign. Rule R2: an admissible k of minimal
    total size is termwise descending (0 failures / 42k seeds).
  * "bad at k due to j" (some j in J2(k) with m_j|c_k| not<= 2|c_j|) ==> j admissible [PROOF: right
    exactness of Ext^1 + noncrossing Ext^1(N,X)=0] and |c_j| < |c_k| [PROOF: Riedtmann-Schofield
    mono/epi + Happel-Ringel comparability + CHAIN LEMMA: no bi-infinite chain y_{m+1}+y_{m-1}=h y_m
    of positive real roots (min-height descent with simple reflections; uses only realRoot_sign)].
  * Remaining: existence of an admissible index when not signed-simple. Testing propagation of
    Hom-partners along Ext arrows (P1/P2), and "no Hom pair => all simple".
- PROOF FOUND (paper), to verify numerically then write up:
  H := {k : passSet(k) has an opposite-sign index} (Hom-pairs X->N, symmetric).
  Thm: V nc, real-root classes, not signed-simple => H nonempty, and any k in H of minimal total
  dim is termwise descending.  (A) admissible: if X in H has Ext^1(X,Y)!=0 then a nonzero X->N is
  epi (mono would give Ext^1(N,Y)->>Ext^1(X,Y), contra NC), so |N|<|X|; dual for N.  (B) good: HR
  single map forces x<=n (else smaller H elt); universal map mono=>ok; epi=> K, HR on K->X: k<=x ok,
  x<=k => local min => chain lemma contradiction (h>=3; h=1,2 trivial).  (C) H empty => Gram
  unitriangular with offdiag<=0 => sink-induction linear algebra => all classes unit vectors.
  Chain lemma: no Z-sequence y_{m+1}+y_{m-1}=h y_m (h>=3) of nonneg real roots with (y0,y1)=h;
  min-height descent by simple reflections (uses realRoot_sign only).
- Verified numerically intermediate claims 1-7 (comparability, n<=x / x<=n under Ext, k<=x, c<=n,
  H nonempty, min-H termwise) 0 failures / 60k seeds. Chain lemma simplification: induct on ht(y_0)
  (no global min needed). Repo already has ST.reflSimple_nonneg_of_ne, IsRealRoot.bil_self.
- Next: bigger/BFS verification run (m11/verify_rule.py), then write descent.md.
- BFS depth 7 on 12 quivers (55,958 seeds) + 3 random runs (81k seeds, ranks<=8, weights<=7,
  depth<=80): min-H rule 0 failures. Chain lemma sanity: 138,800 positive real root pairs with
  (x,n)>=3, no bi-infinitely positive chain.
- Copying scripts to docs/st-formalization/m11/; now writing descent.md.
- DONE: descent.md written (verdict: PROVED, strong termwise form; rule = argmin total dim over H;
  Lemmas 0,2,3(chain),4,5,6; plan: M12a Chain.lean ~300-500, M12b Descent.lean ~1.0-1.8k; M10
  NCConnected gets real-root hypothesis; F1-F5 dropped). Scripts in m11/.
