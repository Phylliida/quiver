\\ E17: integral congruence test for unimodular (non-symmetric) bilinear lattices x~*U*y, general semisimple case.
\\ V = Q^n splits chi-orthogonally into V_p = ker p(C), p | charpoly(C), C = U^{-T}U the cosquare (an isometry of chi).
\\ Handled component types:
\\   p self-reciprocal irreducible of degree >= 2, multiplicity 1 : rank one over K_p = Q[x]/(p), sigma: x -> 1/x  (number field type)
\\   p = x-1 : chi symmetric on V_1 = ker B; definite of any rank (qfisom/qfauto) or indefinite anisotropic of rank 2 (real quadratic field type)
\\   p = x+1 : chi skew on V_{-1}; rank 2 (SL_2(Z))
\\ Isometries L2 -> L1 = phi_0 * Gamma_2 restricted by the glue condition; Gamma_2 = product of component automorphism groups acts on the
\\ finite set of lattices between L2_(+) = (+)(L2 cap V_p) and (1/N) L2_(+); BFS that orbit.
\\ congrG(U1,U2) returns [1,g] with g~*U1*g == U2 (verified), [0,0] not congruent, [-1,0] not handled.
read("src/e13_congruence.gp");
CERTIFY = 0;      \\ set to 1 to run bnfcertify (removes the GRH assumption from negative answers)
polm(p, C) = { my(n=matsize(C)[1]); sum(k=0, poldegree(p), polcoef(p,k)*C^k) };
pmult(a, p) = { my(r=poldegree(p)); matrix(r, r, i, j, polcoef(lift(a*Mod(x,p)^(j-1)), i-1)) };
sg(a, p, fl) = if(fl, Mod(subst(lift(a), x, -x), p), subst(lift(a), x, Mod(x,p)^(-1)));
tozk(nf, Lam) = { my(r=matsize(Lam)[1], p=nf.pol); lcan(matconcat(vector(r, j, nfalgtobasis(nf, Mod(sum(k=1,r, Lam[k,j]*x^(k-1)), p))))) };
blockdiag(v) = { my(n=sum(i=1,#v,matsize(v[i])[1]), M, o=0); M = matrix(n,n);
  for(i=1,#v, my(r=matsize(v[i])[1]); for(a=1,r, for(b=1,r, M[o+a,o+b] = v[i][a,b])); o += r); M };

\\ data of the component V_p of (U,C): [B, Kr, Lam, kap]; 0 if rank of ker p(C) is not deg p
compdata(U, C, p) = {
  my(r=poldegree(p), B, w, Kr, Lam, t, G, c, kap, xx=Mod(x,p));
  B = matkerint(polm(p, C));
  if(matsize(B)[2] != r, return(0));
  w = B[,1];
  Kr = matconcat(vector(r, k, C^(k-1)*w));
  Lam = matinverseimage(Kr, B);
  t = vectorv(r, j, w~*U*(C^(j-1)*w));
  G = matrix(r, r, j, k, trace(xx^(j+k-2)));
  c = G^(-1)*t;
  kap = Mod(sum(k=1, r, c[k]*x^(k-1)), p);
  for(a=0, r-1, for(b=0, r-1, if((C^a*w)~*U*(C^b*w) != trace(kap*xx^(b-a)), error("kappa check failed"))));
  [B, Kr, Lam, kap]
};

\\ all al in K = Q[x]/(p) with al*Lam2 = Lam1 and al*sg(al) = kap2/kap1.
\\ returns [0] if none, [-1] if not handled, else [1, al, vector of generators of {h : h*Lam2 = Lam2, h*sg(h) = 1}]
compiso(p, fl, Lam1, kap1, Lam2, kap2, verbose=0) = {
  my(bnf, nf, r=poldegree(p), M1, M2, I1, I2, J, pr, al, fu, ru, w, zeta, gensU, T, orb, queue, qi, cur, ecur, nxt, enxt, sch, e0, u0, s, es,
     nu, Nmat, HH, NH, HN, TT, y, xs, ev, h, tmp, K, E, auts, k0);
  bnf = bnfinit(p, 1); nf = bnf.nf;
  if(nf.pol != p, error("nf.pol changed"));
  if(CERTIFY, if(!bnfcertify(bnf), error("bnfcertify failed")));
  M1 = tozk(nf, Lam1); M2 = tozk(nf, Lam2);
  I1 = okspan(nf, M1); I2 = okspan(nf, M2);
  if(abs(matdet(M1)/matdet(I1)) != abs(matdet(M2)/matdet(I2)), if(verbose, print("  [", p, "] different indices in O_K-span")); return([0]));
  J = idealdiv(nf, idealhnf(nf, I1), idealhnf(nf, I2));
  pr = bnfisprincipal(bnf, J, 0);
  if(pr != 0, pr = [pr, 0], pr = bnfisprincipal(bnf, J, 3));
  if(pr[1] != 0, if(verbose, print("  [", p, "] ideal classes differ")); return([0]));
  al = nfbasistoalg(nf, pr[2]);
  fu = bnf.fu; ru = #fu; w = bnf.tu[1]; zeta = Mod(lift(bnf.tu[2]), p);
  gensU = List();
  for(j=1, ru, listput(gensU, [multmat(nf, fu[j]), vectorv(ru+1, i, i==j)]); listput(gensU, [multmat(nf, fu[j]^(-1)), vectorv(ru+1, i, -(i==j))]));
  listput(gensU, [multmat(nf, zeta), vectorv(ru+1, i, i==ru+1)]);
  T = lcan(multmat(nf, al^(-1))*M1);
  orb = Map(); mapput(orb, M2, vectorv(ru+1)); queue = List([M2]); qi = 1; sch = List();
  while(qi <= #queue,
    cur = queue[qi]; qi++; ecur = mapget(orb, cur);
    for(k=1, #gensU,
      nxt = lcan(gensU[k][1]*cur); enxt = ecur + gensU[k][2];
      if(mapisdefined(orb, nxt, &tmp), if(enxt != tmp, listput(sch, enxt - tmp)), mapput(orb, nxt, enxt); listput(queue, nxt)));
    if(#queue > 200000, if(verbose, print("  [", p, "] unit orbit too large")); return([-1])));
  if(!mapisdefined(orb, T, &e0), if(verbose, print("  [", p, "] not in the unit orbit (orbit size ", #queue, ")")); return([0]));
  u0 = prod(j=1, ru, fu[j]^e0[j]) * zeta^e0[ru+1];
  al = al*u0;
  if(lcan(multmat(nf, al)*M2) != M1, error("transversal check failed"));
  s = kap2/(kap1*al*sg(al, p, fl));
  if(sg(s, p, fl) != s, error("s not sigma-fixed"));
  es = bnfisunit(bnf, s);
  if(#es == 0, if(verbose, print("  [", p, "] s is not a unit")); return([0]));
  es = lift(es);
  nu = vector(ru, j, lift(bnfisunit(bnf, fu[j]*sg(fu[j], p, fl))));
  Nmat = matconcat(concat(nu, [lift(bnfisunit(bnf, zeta*sg(zeta, p, fl)))]));
  HH = matconcat(concat(Vec(sch), [vectorv(ru+1, i, w*(i==ru+1))]));
  NH = matconcat([Nmat*HH, vectorv(ru+1, i, w*(i==ru+1))]);
  [HN, TT] = mathnf(NH, 1);
  if(#HN == 0, y = if(es == vectorv(ru+1), [;], 0), y = matinverseimage(HN, es));
  if(y === 0 || (#HN > 0 && (#y == 0 || denominator(y) != 1)),
     if(verbose, print("  [", p, "] norm equation has no solution in the stabiliser units; exps(s) = ", es~)); return([0]));
  k0 = matsize(TT)[2] - #HN;
  xs = if(#HN > 0, sum(j=1, #HN, y[j]*TT[, k0+j]), vectorv(matsize(NH)[2]));
  ev = HH * xs[1..matsize(HH)[2]];
  h = prod(j=1, ru, fu[j]^ev[j]) * zeta^ev[ru+1];
  if(lcan(multmat(nf, h)*M2) != M2, error("h does not stabilise Lambda_2"));
  if(h*sg(h, p, fl) != s, error("unit norm check failed"));
  al = al*h;
  \\ automorphisms: kernel of the norm on the stabiliser
  K = matkerint(NH);
  E = if(#K == 0, matrix(ru+1, 0), HH * K[1..matsize(HH)[2], ]);
  E = mathnf(matconcat([E, vectorv(ru+1, i, w*(i==ru+1))]));
  auts = List();
  for(j=1, #E, ev = E[,j]; if(ev[ru+1] % w == 0 && vecmax(abs(ev[1..ru]~)) == 0 && ru > 0, next); if(ru == 0 && ev[1] % w == 0, next);
    h = prod(i=1, ru, fu[i]^ev[i]) * zeta^ev[ru+1];
    if(lcan(multmat(nf, h)*M2) != M2 || h*sg(h, p, fl) != 1, error("aut generator check failed"));
    listput(auts, h));
  if(verbose, print("  [", p, "] ok: unit rank ", ru, " torsion ", w, " class group ", bnf.cyc, " unit orbit ", #queue, " aut generators ", #auts));
  [1, al, Vec(auts)]
};

\\ Jordan block J_2(-1): V = ker (C+1)^2 has rank 2 and chi|V = S + A with S symmetric of rank 1 and A skew nondegenerate.
\\ returns [B, a, c]: B a Z-basis of V cap Z^n in which chi has Gram matrix [0, a; -a, c], a > 0.
\\ (a, c) is a complete isometry invariant of the rank-2 lattice; its isometry group is {+-[1, t; 0, 1]}.
j2neg(U, C) = {
  my(B = matkerint((C+1)^2), G, kk, bz, P);
  if(matsize(B)[2] != 2, error("j2neg: rank"));
  G = B~*U*B; kk = matkerint(G + G~);
  if(matsize(kk)[2] != 1, error("j2neg: symmetric part not of rank 1"));
  bz = bezout(kk[1,1], kk[2,1]);
  P = [kk[1,1], -bz[2]; kk[2,1], bz[1]];
  B = B*P; G = B~*U*B;
  if(G[1,2] < 0, B[,2] = -B[,2]; G = B~*U*B);
  if(G[1,1] != 0 || G[2,1] != -G[1,2] || G[1,2] <= 0, error("j2neg: normal form"));
  [B, G[1,2], G[2,2]]
};

congrG(U1, U2, verbose=1) = {
  my(n=matsize(U1)[1], C1=cosq(U1), C2=cosq(U2), f=charpoly(C1), fa, comps=List(), p, m, B1, B2, G1, G2, s1, s2, sgn, T0, ag, d1, d2, r, A1, A2, b1, b2,
     Dl, p2, Kr1, Kr2, M1, M2, BB1, BB2, D0, phi0, N, gens, gam, gq, start, target, st, queue, qi, cur, nxt, idx, par, gi, found, path, g, o, Dk, t);
  if(charpoly(C2) != f, if(verbose, print("different charpoly => not congruent")); return([0,0]));
  fa = factor(f);
  for(i=1, matsize(fa)[1],
    p = fa[i,1]; m = fa[i,2];
    if(p == x-1 || p == x+1,
      t = if(p == x-1, -1, 1);
      B1 = matkerint(C1+t); B2 = matkerint(C2+t);
      if(p == x+1 && m == 2 && matsize(B1)[2] == 1 && matsize(B2)[2] == 1,
        d1 = j2neg(U1, C1); d2 = j2neg(U2, C2);
        if(d1[2] != d2[2] || d1[3] != d2[3], if(verbose, print("J_2(-1) blocks differ: ", [d1[2], d1[3]], " vs ", [d2[2], d2[3]], " => not congruent")); return([0,0]));
        listput(comps, [d1[1], d2[1], d1[1], d2[1], matid(2), [-matid(2), [1,1;0,1]]]);
        next);
      if(matsize(B1)[2] != m && matsize(B2)[2] != m, if(verbose, print("non-semisimple at ", p, ": not handled")); return([-1,0]));
      if(matsize(B1)[2] != m || matsize(B2)[2] != m, if(verbose, print("Jordan structures differ at ", p, " => not congruent")); return([0,0]));
      G1 = B1~*U1*B1; G2 = B2~*U2*B2;
      if(p == x+1,
        if(G1 != -G1~ || G2 != -G2~, error("not skew"));
        if(m != 2, if(verbose, print("skew part of rank ", m, ": not handled")); return([-1,0]));
        if(abs(G1[1,2]) != abs(G2[1,2]), if(verbose, print("skew parts differ => not congruent")); return([0,0]));
        if(G1[1,2] < 0, B1 = matconcat([B1[,2], B1[,1]])); if(G2[1,2] < 0, B2 = matconcat([B2[,2], B2[,1]]));
        listput(comps, [B1, B2, B1, B2, matid(2), [[1,1;0,1], [0,-1;1,0]]]);
        next);
      if(G1 != G1~ || G2 != G2~, error("not symmetric"));
      s1 = qfsign(G1); s2 = qfsign(G2);
      if(s1 != s2 || matdet(G1) != matdet(G2), if(verbose, print("symmetric parts differ (signature/det) => not congruent")); return([0,0]));
      if(s1[1] == m || s1[2] == m,
        sgn = if(s1[1] == m, 1, -1);
        if(m == 1, T0 = matid(1); ag = [-matid(1)],
          T0 = qfisom(sgn*G1, sgn*G2);
          if(T0 === 0, if(verbose, print("definite parts not isometric => not congruent")); return([0,0]));
          if(T0~*G1*T0 != G2, T0 = T0^(-1));
          if(T0~*G1*T0 != G2, error("qfisom convention"));
          ag = qfauto(sgn*G2)[2]);
        listput(comps, [B1, B2, B1, B2, T0, ag]);
        next);
      if(m != 2, if(verbose, print("indefinite symmetric part of rank ", m, ": not handled")); return([-1,0]));
      Dl = -matdet(G1);
      if(issquare(Dl), if(verbose, print("isotropic binary symmetric part: not handled")); return([-1,0]));
      p2 = x^2 - Dl;
      A1 = G1[1,1]; b1 = G1[1,2]; A2 = G2[1,1]; b2 = G2[1,2];
      Kr1 = matconcat([B1[,1], A1*B1[,2] - b1*B1[,1]]); Kr2 = matconcat([B2[,1], A2*B2[,2] - b2*B2[,1]]);
      r = compiso(p2, 1, [1, b1/A1; 0, 1/A1], Mod(A1/2, p2), [1, b2/A2; 0, 1/A2], Mod(A2/2, p2), verbose);
      if(r[1] != 1, if(verbose, print(if(r[1]==0, "==> NOT congruent (binary symmetric component)", "not handled"))); return([r[1],0]));
      listput(comps, [Kr1, Kr2, B1, B2, pmult(r[2], p2), apply(h->pmult(h, p2), r[3])]);
      next);
    if(polrecip(p) != p, if(verbose, print("non-self-reciprocal factor ", p, ": not handled")); return([-1,0]));
    if(m > 1, if(verbose, print("repeated factor ", p, ": not handled")); return([-1,0]));
    d1 = compdata(U1, C1, p); d2 = compdata(U2, C2, p);
    r = compiso(p, 0, d1[3], d1[4], d2[3], d2[4], verbose);
    if(r[1] != 1, if(verbose, print(if(r[1]==0, "==> NOT congruent (component)", "not handled"))); return([r[1],0]));
    listput(comps, [d1[2], d2[2], d1[1], d2[1], pmult(r[2], p), apply(h->pmult(h, p), r[3])]));
  M1 = matconcat(vector(#comps, k, comps[k][1])); M2 = matconcat(vector(#comps, k, comps[k][2]));
  BB1 = matconcat(vector(#comps, k, comps[k][3])); BB2 = matconcat(vector(#comps, k, comps[k][4]));
  D0 = blockdiag(vector(#comps, k, comps[k][5]));
  phi0 = M1*D0*M2^(-1);
  N = abs(matdet(BB2));
  if(abs(matdet(BB1)) != N, if(verbose, print("glue indices differ => not congruent")); return([0,0]));
  t = BB1^(-1)*phi0*BB2; if(denominator(t) != 1 || abs(matdet(t)) != 1, error("phi0 does not map L2_(+) onto L1_(+)"));
  gens = List();
  for(k=1, #comps, for(j=1, #comps[k][6],
    Dk = blockdiag(vector(#comps, l, if(l==k, comps[k][6][j], matid(matsize(comps[l][5])[1]))));
    gam = M2*Dk*M2^(-1);
    if(gam~*U2*gam != U2, error("generator is not an isometry"));
    gq = BB2^(-1)*gam*BB2; if(denominator(gq) != 1, error("generator does not preserve L2_(+)"));
    listput(gens, [gam, gq % N])));
  start = lcan(BB2^(-1)); target = lcan(BB2^(-1)*phi0^(-1));
  if(lcan(matconcat([target, matid(n)])) != target, error("target does not contain L2_(+)"));
  idx = Map(); mapput(idx, start, 1); queue = List([start]); par = List([0]); gi = List([0]); qi = 1; found = 0;
  if(start == target, found = 1);
  while(!found && qi <= #queue,
    cur = queue[qi];
    for(k=1, #gens,
      nxt = lcan(matconcat([gens[k][2]*cur, matid(n)]));
      if(!mapisdefined(idx, nxt), listput(queue, nxt); listput(par, qi); listput(gi, k); mapput(idx, nxt, #queue);
        if(nxt == target, found = #queue; break)));
    qi++;
    if(#queue > 400000, if(verbose, print("glue orbit too large: not handled")); return([-1,0])));
  if(verbose, print(" components ", #comps, "  glue index N = ", N, "  generators ", #gens, "  glue orbit explored ", #queue));
  if(!found, if(verbose, print("==> NOT integrally congruent (glue orbit does not contain the target)")); return([0,0]));
  gam = matid(n); st = found; path = List();
  while(par[st] != 0, listput(path, gi[st]); st = par[st]);
  forstep(k=#path, 1, -1, gam = gens[path[k]][1]*gam);
  g = phi0*gam;
  if(denominator(g) != 1 || abs(matdet(g)) != 1 || g~*U1*g != U2, error("certificate check failed"));
  if(verbose, print("==> INTEGRALLY CONGRUENT; certificate verified, max entry digits ", #Str(vecmax(abs(g)))));
  [1, g]
};
