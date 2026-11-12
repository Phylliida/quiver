"""write a gp script testing integral congruence of Euler matrices inside Coxeter-polynomial buckets of rank-4 acyclic reflection
classes with weights <= W.  usage: e15b_gen.py W > script.gp"""
import sys
sys.path.insert(0, 'src')
from acyc import *
W = int(sys.argv[1])
cl = acyclic_classes(W)
print('default(parisizemax, 8000000000);')
print('read("src/e13_congruence.gp");')
print('L = [' + ', '.join('[%d,%d,%d,%d,%d,%d]' % a for rep, a in sorted(cl.items())) + '];')
print(r"""
Ua(a) = [1,-a[1],-a[2],-a[3]; 0,1,-a[4],-a[5]; 0,0,1,-a[6]; 0,0,0,1];
P = vector(#L, i, charpoly(cosq(Ua(L[i]))));
S = Set(P); nb = 0; npair = 0; ncong = 0; nnot = 0; nun = 0; nirr = 0;
{for(b=1,#S, my(idx = select(i->P[i]==S[b], [1..#L]));
  if(#idx<2, next); nb++;
  if(polisirreducible(S[b]), nirr++);
  for(ii=1,#idx, for(jj=ii+1,#idx, npair++;
    my(r);
    iferr(r = congrU(Ua(L[idx[ii]]), Ua(L[idx[jj]]), 0), E, r = [-2,0]);
    if(r[1]==1, ncong++; print("CONGRUENT: ", L[idx[ii]], " ~ ", L[idx[jj]], "  f=", S[b], "  g=", r[2]),
       r[1]==0, nnot++,
       nun++; print("unhandled(", r[1], "): ", L[idx[ii]], " ? ", L[idx[jj]], "  f=", factor(S[b])[,1]~)))))}
print("classes ", #L, "  buckets with >=2 classes: ", nb, " (irreducible f: ", nirr, ")  pairs ", npair, "  congruent ", ncong, "  not congruent ", nnot, "  unhandled ", nun);
""")
