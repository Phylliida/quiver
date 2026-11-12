\\ E13: integral congruence test for unipotent companions via K=Q[x]/(charpoly cosquare), norm equation over units.
\\ Convention: U = I + strict upper(B) (as displayed in Fomin–Neville, Remark on 4-vertex collision); cosquare C = U^{-T} U.
\\ Theory: Z^n with C_i <-> fractional ideal I_i of K (cyclic vector e1); form chi_i(a,b) = Tr(kappa_i sigma(a) b), sigma: x -> 1/x.
\\ U1 ~ U2 over Z  <=>  exists alpha with alpha I2 = I1 and alpha sigma(alpha) = kappa_2/kappa_1.
Uof(B) = { my(n=matsize(B)[1]); matrix(n,n,i,j, if(i==j,1, if(i<j, B[i,j], 0))) };
cosq(U) = (U~)^(-1)*U;
krylovw(C, w) = { my(n=matsize(C)[1]); matconcat(vector(n,k, C^(k-1)*w)) };
cycvec(C) = { my(n=matsize(C)[1], w);
  for(i=1,n, w=vectorv(n,k,k==i); if(matdet(krylovw(C,w))!=0, return(w)));
  for(t=1,200, w=vectorv(n,k,random(7)-3); if(matdet(krylovw(C,w))!=0, return(w)));
  error("no cyclic vector found") };
krylov(C) = krylovw(C, cycvec(C));
setup(U, f) = {
  my(n=matsize(U)[1], C=cosq(U), e1, Kr, Ki, gens, t, G, c, kap, xx=Mod(x,f));
  e1 = cycvec(C);
  Kr = krylovw(C, e1);
  Ki = Kr^(-1);
  gens = vector(n,j, Mod(sum(k=1,n, Ki[k,j]*x^(k-1)), f));
  t = vectorv(n,j, e1~*U*(C^(j-1)*e1));
  G = matrix(n,n,j,k, trace(xx^(j+k-2)));
  c = G^(-1)*t;
  kap = Mod(sum(k=1,n, c[k]*x^(k-1)), f);
  for(a=0,n-1, for(b=0,n-1, if( (C^a*e1)~*U*(C^b*e1) != trace(kap*xx^(b-a)), error("kappa check failed"))));
  [gens, kap]
};
sig(a, f) = subst(lift(a), x, Mod(x,f)^(-1));
polmat(a, C) = { my(p=lift(a), n=matsize(C)[1]); sum(k=0, poldegree(p), polcoef(p,k)*C^k) };
\\ returns [flag, g] ; flag 1 congruent (g certificate with g~*U1*g == U2), 0 not congruent, -1 not handled
congr(B1, B2, verbose=1) = congrU(Uof(B1), Uof(B2), verbose);
\\ lattices = n x n rational matrices (columns on the integral basis nf.zk), canonical form by HNF
lcan(M) = { my(d = denominator(M)); mathnf(d*M)/d };
multmat(nf, a) = { my(n=poldegree(nf.pol)); matconcat(vector(n,k, nfalgtobasis(nf, a*Mod(nf.zk[k], nf.pol)))) };
okspan(nf, M) = { my(n=poldegree(nf.pol)); lcan(matconcat(vector(n,k, multmat(nf, Mod(nf.zk[k], nf.pol))*M))) };
\\ returns [flag, g] ; flag 1 congruent (g certificate with g~*U1*g == U2), 0 not congruent, -1 not handled
congrU(U1, U2, verbose=1) = {
  my(C1=cosq(U1), C2=cosq(U2), f=charpoly(C1), bnf, nf, n, d1, d2, I1, I2, M1, M2, J, r, al, s, fu, ru, w, zeta, gensU, gmat, T,
     orb, tr, queue, qi, cur, ecur, nxt, enxt, sch, e0, u0, es, nu, Nmat, NH, t, HN, y, x, h, u, g, found, key, ev, tmp, HH, TT, k0);
  n = matsize(U1)[1];
  if(charpoly(C2)!=f, if(verbose, print("different charpoly => not congruent")); return([0,0]));
  if(!polisirreducible(f), if(verbose, print("reducible charpoly: not handled ", factor(f)[,1]~)); return([-1,0]));
  bnf = bnfinit(f, 1); nf = bnf.nf;
  if(nf.pol != f, error("nf.pol changed"));
  d1 = setup(U1, f); d2 = setup(U2, f);
  M1 = lcan(matconcat(vector(n, j, nfalgtobasis(nf, d1[1][j]))));
  M2 = lcan(matconcat(vector(n, j, nfalgtobasis(nf, d2[1][j]))));
  I1 = okspan(nf, M1); I2 = okspan(nf, M2);
  if(verbose, print("f = ", f, "\n disc(K) = ", nf.disc, "  index[O_K:Z[x]] = ", nf.index, "  class group ", bnf.cyc, "  signature ", nf.sign,
     " regulator ", precision(bnf.reg,9), "\n lattice indices in their O_K-spans: ", abs(matdet(M1)/matdet(I1)), " ", abs(matdet(M2)/matdet(I2))));
  if(abs(matdet(M1)/matdet(I1)) != abs(matdet(M2)/matdet(I2)), if(verbose, print("different indices in O_K-span => not congruent")); return([0,0]));
  J = idealdiv(nf, idealhnf(nf, I1), idealhnf(nf, I2));
  r = bnfisprincipal(bnf, J, 0);
  if(r != 0, r = [r, 0], r = bnfisprincipal(bnf, J, 3));
  if(r[1]!=0, if(verbose, print("ideal classes differ (", r[1]~, ") => not congruent")); return([0,0]));
  al = nfbasistoalg(nf, r[2]);
  fu = bnf.fu; ru = #fu; w = bnf.tu[1]; zeta = Mod(lift(bnf.tu[2]), f);
  \\ generators of O_K^× with exponent vectors (length ru+1, last coordinate = torsion)
  gensU = List(); 
  for(j=1, ru, listput(gensU, [multmat(nf, fu[j]), vectorv(ru+1, i, i==j)]); listput(gensU, [multmat(nf, fu[j]^(-1)), vectorv(ru+1, i, -(i==j))]));
  listput(gensU, [multmat(nf, zeta), vectorv(ru+1, i, i==ru+1)]);
  T = lcan(multmat(nf, al^(-1))*M1);
  \\ orbit of M2 under O_K^×
  orb = Map(); mapput(orb, M2, vectorv(ru+1)); queue = List([M2]); qi = 1; sch = List();
  while(qi <= #queue,
    cur = queue[qi]; qi++; ecur = mapget(orb, cur);
    for(k=1, #gensU,
      nxt = lcan(gensU[k][1]*cur); enxt = ecur + gensU[k][2];
      if(mapisdefined(orb, nxt, &tmp), listput(sch, enxt - tmp), mapput(orb, nxt, enxt); listput(queue, nxt)));
    if(#queue > 200000, if(verbose, print("orbit too large: not handled")); return([-1,0])));
  if(verbose, print(" unit rank ", ru, "  torsion ", w, "  orbit of Lambda_2 under O_K^×: ", #queue));
  if(!mapisdefined(orb, T, &e0), if(verbose, print("alpha_0^-1 Lambda_1 not in the unit orbit of Lambda_2 => not congruent")); return([0,0]));
  u0 = prod(j=1, ru, fu[j]^e0[j]) * zeta^e0[ru+1];
  if(lcan(multmat(nf, al*u0)*M2) != M1, error("transversal check failed"));
  al = al*u0;
  s = d2[2]/(d1[2]*al*sig(al,f));
  if(sig(s,f)!=s, error("s not sigma-fixed"));
  if(abs(norm(s))!=1, error("s not a unit"));
  es = lift(bnfisunit(bnf, s));
  nu = vector(ru, j, lift(bnfisunit(bnf, fu[j]*sig(fu[j],f))));
  Nmat = matconcat(concat(nu, [lift(bnfisunit(bnf, zeta*sig(zeta,f)))]));     \\ (ru+1) x (ru+1), norm map on exponent vectors
  \\ H = stabiliser: generated by Schreier vectors (and w*e_tor)
  HH = matconcat(concat(Vec(sch), [vectorv(ru+1, i, w*(i==ru+1))]));
  NH = matconcat([Nmat*HH, vectorv(ru+1, i, w*(i==ru+1))]);
  [HN, TT] = mathnf(NH, 1);
  if(#HN == 0, y = if(es == vectorv(ru+1), [;], 0), y = matinverseimage(HN, es));
  if(verbose, print(" exps(s) = ", es~, "   norm lattice of stabiliser (HNF) = ", HN));
  if(y === 0 || (#HN > 0 && (#y == 0 || denominator(y) != 1)),
     if(verbose, print("==> NOT integrally congruent (norm equation has no solution in the stabiliser units)")); return([0,0]));
  \\ coefficients on the columns of NH: last #HN columns of TT
  k0 = matsize(TT)[2] - #HN;
  x = if(#HN > 0, sum(j=1, #HN, y[j]*TT[, k0+j]), vectorv(matsize(NH)[2]));
  ev = HH * x[1..matsize(HH)[2]];
  h = prod(j=1, ru, fu[j]^ev[j]) * zeta^ev[ru+1];
  if(lcan(multmat(nf, h)*M2) != M2, error("h does not stabilise Lambda_2"));
  if(h*sig(h,f) != s, error("unit norm check failed"));
  al = al*h;
  g = polmat(al, C1) * krylov(C1) * krylov(C2)^(-1);
  if(denominator(g)!=1 || abs(matdet(g))!=1 || g~*U1*g != U2, error("certificate check failed"));
  if(verbose, print("==> INTEGRALLY CONGRUENT; certificate verified: g~*U1*g == U2, det = ", matdet(g), ", max entry digits ", #Str(vecmax(abs(g)))));
  [1, g]
};
