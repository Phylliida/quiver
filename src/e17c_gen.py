"""rerun the 'unhandled' pairs of an e15b census output with the general congruence test congrG.
usage: e17c_gen.py out_e15b_W5.txt > script.gp"""
import sys, re
pairs = []
for line in open(sys.argv[1]):
    m = re.match(r'unhandled\((-?\d+)\): (\[[^\]]*\]) \? (\[[^\]]*\])', line)
    if m:
        pairs.append((m.group(2), m.group(3)))
print('default(parisizemax, 8000000000);')
print('read("src/e17_congr_general.gp");')
print('Ua(a) = [1,-a[1],-a[2],-a[3]; 0,1,-a[4],-a[5]; 0,0,1,-a[6]; 0,0,0,1];')
print('PP = [' + ', '.join('[%s,%s]' % p for p in pairs) + '];')
print(r"""
ncong = 0; nnot = 0; nun = 0;
{for(i=1,#PP, my(r, a = PP[i][1], b = PP[i][2]);
  iferr(r = congrG(Ua(a), Ua(b), 0), E, r = [-2,0]);
  if(r[1]==1, ncong++; print("CONGRUENT: ", a, " ~ ", b, "  f=", charpoly(cosq(Ua(a))), "  g=", r[2]),
     r[1]==0, nnot++,
     nun++; print("unhandled(", r[1], "): ", a, " ? ", b, "  f=", factor(charpoly(cosq(Ua(a))))[,1]~)))}
print("pairs ", #PP, "  congruent ", ncong, "  not congruent ", nnot, "  unhandled ", nun);
""")
